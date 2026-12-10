// Copyright 2026 Can Joshua Lehmann
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

#include <algorithm>
#include <memory>
#include <system_error>
#include <fstream>
#include <map>
#include <set>
#include <sstream>

#include <llvm/IR/LLVMContext.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/CFG.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/DataLayout.h>
#include <llvm/IR/GetElementPtrTypeIterator.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/InstIterator.h>
#include <llvm/IR/IntrinsicInst.h>
#include <llvm/IR/ModuleSlotTracker.h>
#include <llvm/IR/Operator.h>
#include <llvm/IRReader/IRReader.h>
#include <llvm/Support/CommandLine.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/InitLLVM.h>
#include <llvm/Support/SourceMgr.h>
#include <llvm/Support/raw_ostream.h>

static llvm::cl::OptionCategory llvm2lean_category("llvm2lean options");

static llvm::cl::opt<std::string> input_filename(
  llvm::cl::Positional,
  llvm::cl::desc("<input .ll file>"),
  llvm::cl::Required,
  llvm::cl::cat(llvm2lean_category)
);

static llvm::cl::opt<std::string> output_filename(
  "o",
  llvm::cl::desc("Output filename"),
  llvm::cl::value_desc("filename"),
  llvm::cl::Required,
  llvm::cl::cat(llvm2lean_category)
);

static const char lean_prelude[] = {
#embed "prelude.lean" suffix(, 0)
};

class UnsupportedError: public std::exception {
private:
  std::string _message;
public:
  template <class T>
  UnsupportedError(const char* kind, T& object): _message(std::string("Unsupported ") + kind + ": ") {
    llvm::raw_string_ostream stream(_message);
    object.print(stream);
  }

  const char* what() const noexcept override {
    return _message.c_str();
  }
};

class LeanLowering {
private:
  std::ostream& _stream;
  const llvm::DataLayout& _data_layout;
  std::unordered_map<llvm::Value*, std::string> _names;
  std::unordered_map<llvm::BasicBlock*, std::vector<llvm::Instruction*>> _live_in;

  void compute_live_in(llvm::Function& function) {
    std::unordered_map<llvm::Instruction*, size_t> order;
    std::unordered_map<llvm::BasicBlock*, std::set<llvm::Instruction*>> live_in;
    for (llvm::BasicBlock& block : function) {
      for (llvm::Instruction& inst : block) {
        order[&inst] = order.size();
      }
    }

    bool changed = true;
    while (changed) {
      changed = false;
      for (llvm::BasicBlock& block : llvm::reverse(function)) {
        std::set<llvm::Instruction*> live;
        for (llvm::BasicBlock* succ : llvm::successors(&block)) {
          for (llvm::Instruction* inst : live_in[succ]) {
            live.insert(inst);
          }
          for (llvm::PHINode& phi : succ->phis()) {
            if (llvm::Instruction* incoming = llvm::dyn_cast<llvm::Instruction>(phi.getIncomingValueForBlock(&block))) {
              live.insert(incoming);
            }
          }
        }

        for (llvm::Instruction& inst : llvm::reverse(block)) {
          live.erase(&inst);
          if (llvm::isa<llvm::PHINode>(inst)) {
            continue;
          }
          for (llvm::Value* operand : inst.operands()) {
            if (llvm::Instruction* operand_inst = llvm::dyn_cast<llvm::Instruction>(operand)) {
              live.insert(operand_inst);
            }
          }
        }

        if (live != live_in[&block]) {
          live_in[&block] = live;
          changed = true;
        }
      }
    }

    for (llvm::BasicBlock& block : function) {
      std::vector<llvm::Instruction*>& sorted = _live_in[&block];
      sorted.assign(live_in[&block].begin(), live_in[&block].end());
      std::sort(sorted.begin(), sorted.end(), [&](llvm::Instruction* a, llvm::Instruction* b) {
        return order[a] < order[b];
      });
    }
  }

  static std::string lean_name(llvm::Function& function) {
    return "«" + function.getName().str() + "»";
  }

  void lower_path(std::ostream& stream, llvm::ArrayRef<unsigned> indices, const char* separator) {
    for (unsigned index : indices) {
      for (unsigned it = 0; it < index; it++) {
        stream << separator << "2";
        separator = ".";
      }
      stream << separator << "1";
      separator = ".";
    }
  }

  static const char* float_type(llvm::Type* type) {
    if (type->isFloatTy()) {
      return "Float32";
    } else if (type->isDoubleTy()) {
      return "Float";
    }
    throw UnsupportedError("floating point type", *type);
  }

  void lower_type(std::ostream& stream, llvm::Type* type) {
    if (type->isIntegerTy(1)) {
      stream << "Bool";
    } else if (type->isFloatingPointTy()) {
      stream << float_type(type);
    } else if (llvm::IntegerType* integer_type = llvm::dyn_cast<llvm::IntegerType>(type)) {
      stream << "(BitVec " << integer_type->getBitWidth() << ")";
    } else if (type->isPointerTy()) {
      stream << "Ptr";
    } else if (type->isVoidTy()) {
      stream << "Unit";
    } else if (llvm::StructType* struct_type = llvm::dyn_cast<llvm::StructType>(type)) {
      stream << "(";
      for (llvm::Type* element : struct_type->elements()) {
        lower_type(stream, element);
        stream << " × ";
      }
      stream << "Unit)";
    } else {
      throw UnsupportedError("type", *type);
    }
  }

  void lower_return_type(std::ostream& stream, llvm::Type* type) {
    if (type->isVoidTy()) {
      stream << "LLVM.M Mem";
    } else {
      stream << "LLVM.M (Mem × ";
      lower_type(stream, type);
      stream << ")";
    }
  }

  void lower_index(std::ostream& stream, llvm::Value* index) {
    unsigned width = index->getType()->getIntegerBitWidth();
    if (width == 64) {
      lower_value(stream, index);
    } else {
      stream << "(BitVec.signExtend 64 ";
      lower_value_as_bitvec(stream, index);
      stream << ")";
    }
  }

  void lower_value(std::ostream& stream, llvm::Value* value) {
    if (_names.find(value) != _names.end()) {
      stream << _names[value];
    } else if (value->getType()->isIntegerTy(1) && llvm::isa<llvm::ConstantInt>(value)) {
      stream << (llvm::cast<llvm::ConstantInt>(value)->isOne() ? "true" : "false");
    } else if (llvm::ConstantInt* constant_int = llvm::dyn_cast<llvm::ConstantInt>(value)) {
      stream << "(";
      llvm::SmallVector<char, 32> str;
      constant_int->getValue().toStringUnsigned(str, 10);
      stream << std::string(str.data(), str.size());
      stream << " : ";
      lower_type(stream, constant_int->getType());
      stream << ")";
    } else if (llvm::ConstantFP* constant_fp = llvm::dyn_cast<llvm::ConstantFP>(value)) {
      llvm::SmallVector<char, 32> str;
      constant_fp->getValueAPF().bitcastToAPInt().toStringUnsigned(str, 10);
      stream << "(" << float_type(constant_fp->getType()) << ".ofBitVec " << std::string(str.data(), str.size()) << ")";
    } else if (llvm::isa<llvm::ConstantPointerNull>(value)) {
      stream << "Ptr.null";
    } else if (llvm::isa<llvm::UndefValue>(value) || llvm::isa<llvm::ConstantAggregateZero>(value)) {
      stream << "(default : ";
      lower_type(stream, value->getType());
      stream << ")";
    } else if (llvm::ConstantStruct* constant_struct = llvm::dyn_cast<llvm::ConstantStruct>(value)) {
      stream << "(";
      for (llvm::Value* element : constant_struct->operands()) {
        lower_value(stream, element);
        stream << ", ";
      }
      stream << "())";
    } else if (llvm::GEPOperator* gep = llvm::dyn_cast<llvm::GEPOperator>(value)) {
      lower_gep(stream, gep);
    } else if (llvm::ConstantExpr* expr = llvm::dyn_cast<llvm::ConstantExpr>(value); expr && expr->isCast()) {
      lower_cast(stream, expr->getOpcode(), expr->getOperand(0), expr->getType());
    } else {
      throw UnsupportedError("value", *value);
    }
  }

  void lower_value_as_bitvec(std::ostream& stream, llvm::Value* value) {
    if (value->getType()->isIntegerTy(1)) {
      stream << "(BitVec.ofBool ";
      lower_value(stream, value);
      stream << ")";
    } else if (value->getType()->isPointerTy()) {
      stream << "(Ptr.addr ";
      lower_value(stream, value);
      stream << ")";
    } else if (value->getType()->isFloatingPointTy()) {
      stream << "(" << float_type(value->getType()) << ".toBitVec ";
      lower_value(stream, value);
      stream << ")";
    } else {
      lower_value(stream, value);
    }
  }

  void lower_cast(std::ostream& stream, unsigned opcode, llvm::Value* operand, llvm::Type* type) {
    if (opcode == llvm::Instruction::BitCast && operand->getType() == type) {
      lower_value(stream, operand);
      return;
    }
    if (type->isFloatingPointTy() || operand->getType()->isFloatingPointTy()) {
      lower_float_cast(stream, opcode, operand, type);
      return;
    }
    const char* resize;
    switch (opcode) {
      case llvm::Instruction::Trunc:
      case llvm::Instruction::ZExt:
      case llvm::Instruction::PtrToInt:
      case llvm::Instruction::PtrToAddr:
        resize = "BitVec.setWidth";
        break;
      case llvm::Instruction::SExt:
        resize = "BitVec.signExtend";
        break;
      default:
        throw std::runtime_error(std::string("Unsupported cast: ") + llvm::Instruction::getOpcodeName(opcode));
    }
    if (!type->isIntegerTy() || operand->getType()->isVectorTy()) {
      throw std::runtime_error("Unsupported cast type");
    }
    if (type->isIntegerTy(1)) {
      stream << "(BitVec.getLsbD ";
      lower_value_as_bitvec(stream, operand);
      stream << " 0)";
    } else {
      stream << "(" << resize << " " << type->getIntegerBitWidth() << " ";
      lower_value_as_bitvec(stream, operand);
      stream << ")";
    }
  }

  void lower_float_cast(std::ostream& stream, unsigned opcode, llvm::Value* operand, llvm::Type* type) {
    if (type->isIntegerTy(1) || type->isVectorTy() || operand->getType()->isVectorTy()) {
      throw std::runtime_error("Unsupported cast type");
    }
    if (type->getScalarSizeInBits() > 64 || operand->getType()->getScalarSizeInBits() > 64) {
      throw std::runtime_error("Unsupported cast width");
    }
    switch (opcode) {
      case llvm::Instruction::FPExt:
      case llvm::Instruction::FPTrunc:
        stream << "(" << float_type(operand->getType()) << ".to" << float_type(type) << " ";
        lower_value(stream, operand);
        stream << ")";
        break;
      case llvm::Instruction::SIToFP:
        stream << "(" << float_type(type) << ".ofInt (BitVec.toInt ";
        lower_value_as_bitvec(stream, operand);
        stream << "))";
        break;
      case llvm::Instruction::UIToFP:
        stream << "(" << float_type(type) << ".ofNat (BitVec.toNat ";
        lower_value_as_bitvec(stream, operand);
        stream << "))";
        break;
      case llvm::Instruction::FPToSI:
        stream << "(BitVec.ofInt " << type->getIntegerBitWidth() << " (Int64.toInt (" << float_type(operand->getType()) << ".toInt64 ";
        lower_value(stream, operand);
        stream << ")))";
        break;
      case llvm::Instruction::FPToUI:
        stream << "(BitVec.ofNat " << type->getIntegerBitWidth() << " (UInt64.toNat (" << float_type(operand->getType()) << ".toUInt64 ";
        lower_value(stream, operand);
        stream << ")))";
        break;
      case llvm::Instruction::BitCast:
        if (type->isFloatingPointTy()) {
          stream << "(" << float_type(type) << ".ofBitVec ";
          lower_value_as_bitvec(stream, operand);
          stream << ")";
        } else {
          lower_value_as_bitvec(stream, operand);
        }
        break;
      default:
        throw std::runtime_error(std::string("Unsupported cast: ") + llvm::Instruction::getOpcodeName(opcode));
    }
  }

  void lower_gep(std::ostream& stream, llvm::GEPOperator* gep) {
    stream << "(let base := ";
    lower_value(stream, gep->getPointerOperand());
    stream << "; (base.1, base.2";
    for (llvm::gep_type_iterator it = llvm::gep_type_begin(gep); it != llvm::gep_type_end(gep); ++it) {
      if (llvm::StructType* struct_type = it.getStructTypeOrNull()) {
        unsigned field = llvm::cast<llvm::ConstantInt>(it.getOperand())->getZExtValue();
        stream << " + (" << _data_layout.getStructLayout(struct_type)->getElementOffset(field).getFixedValue() << " : (BitVec 64))";
      } else {
        stream << " + (" << it.getSequentialElementStride(_data_layout).getFixedValue() << " : (BitVec 64)) * ";
        lower_index(stream, it.getOperand());
      }
    }
    stream << "))";
  }

  void lower_block_call(std::ostream& stream, llvm::BasicBlock* from, llvm::BasicBlock* to) {
    stream << "(" << _names[to] << " mem";
    for (llvm::PHINode& phi : to->phis()) {
      stream << " ";
      lower_value(stream, phi.getIncomingValueForBlock(from));
    }
    for (llvm::Instruction* inst : _live_in[to]) {
      stream << " " << _names[inst];
    }
    stream << ")";
  }

  void lower_intrinsic(std::ostream& stream, llvm::IntrinsicInst* call) {
    const char* function;
    unsigned operand_count;
    switch (call->getIntrinsicID()) {
      case llvm::Intrinsic::lifetime_start:
      case llvm::Intrinsic::lifetime_end:
      case llvm::Intrinsic::assume:
      case llvm::Intrinsic::experimental_noalias_scope_decl:
      case llvm::Intrinsic::invariant_end:
        return;
      case llvm::Intrinsic::invariant_start:
        stream << "let " << _names[call] << " := Ptr.null";
        return;
      case llvm::Intrinsic::trap:
        stream << "throw LLVM.Error.trap";
        return;
      case llvm::Intrinsic::fmuladd:
        stream << "let " << _names[call] << " := (";
        lower_value(stream, call->getArgOperand(0));
        stream << " * ";
        lower_value(stream, call->getArgOperand(1));
        stream << " + ";
        lower_value(stream, call->getArgOperand(2));
        stream << ")";
        return;

      #define float_intrinsic(ID, name, count) \
        case llvm::Intrinsic::ID: \
          stream << "let " << _names[call] << " := (" << float_type(call->getType()) << "." name; \
          for (unsigned index = 0; index < count; ++index) { \
            stream << " "; \
            lower_value(stream, call->getArgOperand(index)); \
          } \
          stream << ")"; \
          return;

      float_intrinsic(fma, "fma", 3)
      float_intrinsic(fabs, "abs", 1)
      float_intrinsic(sqrt, "sqrt", 1)

      #undef float_intrinsic

      case llvm::Intrinsic::memcpy:
        function = "Mem.memcpy";
        operand_count = 3;
        break;
      case llvm::Intrinsic::memmove:
        function = "Mem.memmove";
        operand_count = 3;
        break;
      case llvm::Intrinsic::memset:
        function = "Mem.memset";
        operand_count = 3;
        break;

      #define integer_intrinsic(ID, name, count) \
        case llvm::Intrinsic::ID: \
          function = name; \
          operand_count = count; \
          break;

      integer_intrinsic(ctpop, "LLVM.ctpop", 1)
      integer_intrinsic(cttz, "BitVec.ctz", 1)
      integer_intrinsic(ctlz, "BitVec.clz", 1)
      integer_intrinsic(abs, "BitVec.abs", 1)
      integer_intrinsic(umin, "LLVM.umin", 2)
      integer_intrinsic(umax, "LLVM.umax", 2)
      integer_intrinsic(smin, "LLVM.smin", 2)
      integer_intrinsic(smax, "LLVM.smax", 2)
      integer_intrinsic(uadd_with_overflow, "LLVM.uaddWithOverflow", 2)
      integer_intrinsic(umul_with_overflow, "LLVM.umulWithOverflow", 2)

      #undef integer_intrinsic

      default:
        throw std::runtime_error("Unsupported intrinsic: " + call->getCalledFunction()->getName().str());
    }

    llvm::Type* result = call->getType();
    if (result->isVectorTy() || call->getArgOperand(0)->getType()->isVectorTy()) {
      throw std::runtime_error("Unsupported vector intrinsic");
    }
    if (result->isVoidTy()) {
      stream << "let mem := (" << function << " mem";
    } else {
      stream << "let " << _names[call] << " := (" << function;
    }
    for (unsigned index = 0; index < operand_count; ++index) {
      stream << " ";
      lower_value_as_bitvec(stream, call->getArgOperand(index));
    }
    stream << ")";
    if (result->isIntegerTy(1)) {
      stream << ".getLsbD 0";
    }
  }

  void lower_inst(std::ostream& stream, llvm::Instruction* inst) {
    if (llvm::isa<llvm::PHINode>(inst)) {
      return;
    }
    stream << "    ";
    if (llvm::BinaryOperator* binop = llvm::dyn_cast<llvm::BinaryOperator>(inst)) {
      stream << "let " << _names[inst] << " := ";

      bool is_bool = binop->getType()->isIntegerTy(1);

      #define simple_binop(Kind, op, bool_op) \
        case llvm::Instruction::Kind: \
          stream << "("; \
          lower_value(stream, binop->getOperand(0)); \
          stream << " " << (is_bool ? bool_op : op) << " "; \
          lower_value(stream, binop->getOperand(1)); \
          stream << ")"; \
          break;
      
      #define function_binop(Kind, function) \
        case llvm::Instruction::Kind: \
          if (is_bool) { \
            throw std::runtime_error("Unsupported boolean binary operator"); \
          } \
          stream << "(" function " "; \
          lower_value(stream, binop->getOperand(0)); \
          stream << " "; \
          lower_value(stream, binop->getOperand(1)); \
          stream << ")"; \
          break;

      #define shift_binop(Kind, function) \
        case llvm::Instruction::Kind: \
          if (is_bool) { \
            stream << "("; \
          } \
          stream << "(" function " "; \
          lower_value_as_bitvec(stream, binop->getOperand(0)); \
          stream << " (BitVec.toNat "; \
          lower_value_as_bitvec(stream, binop->getOperand(1)); \
          stream << "))"; \
          if (is_bool) { \
            stream << ".getLsbD 0)"; \
          } \
          break;

      switch (binop->getOpcode()) {
        simple_binop(Add, "+", "^^")
        simple_binop(Sub, "-", "^^")
        simple_binop(Mul, "*", "&&")
        simple_binop(And, "&&&", "&&")
        simple_binop(Or, "|||", "||")
        simple_binop(Xor, "^^^", "^^")
        simple_binop(FAdd, "+", "+")
        simple_binop(FSub, "-", "-")
        simple_binop(FMul, "*", "*")
        simple_binop(FDiv, "/", "/")
        function_binop(UDiv, "BitVec.udiv")
        function_binop(SDiv, "BitVec.sdiv")
        function_binop(URem, "BitVec.umod")
        function_binop(SRem, "BitVec.srem")
        shift_binop(Shl, "BitVec.shiftLeft")
        shift_binop(LShr, "BitVec.ushiftRight")
        shift_binop(AShr, "BitVec.sshiftRight")
        default:
          throw UnsupportedError("binary operator", *binop);
      }

      #undef simple_binop
      #undef function_binop
      #undef shift_binop
    } else if (llvm::ICmpInst* icmp = llvm::dyn_cast<llvm::ICmpInst>(inst)) {
      stream << "let " << _names[inst] << " := ";

      llvm::Value* lhs = icmp->getOperand(0);
      llvm::Value* rhs = icmp->getOperand(1);

      #define simple_icmp(Pred, op, reverse_operands, lower) \
        case llvm::CmpInst::Pred: \
          if (reverse_operands) { \
            std::swap(lhs, rhs); \
          } \
          stream << "(" op " "; \
          lower(stream, lhs); \
          stream << " "; \
          lower(stream, rhs); \
          stream << ")"; \
          break;

      switch (icmp->getPredicate()) {
        simple_icmp(ICMP_EQ, "BEq.beq", false, lower_value_as_bitvec)
        simple_icmp(ICMP_NE, "bne", false, lower_value_as_bitvec)
        simple_icmp(ICMP_ULT, "BitVec.ult", false, lower_value_as_bitvec)
        simple_icmp(ICMP_ULE, "BitVec.ule", false, lower_value_as_bitvec)
        simple_icmp(ICMP_UGT, "BitVec.ult", true, lower_value_as_bitvec)
        simple_icmp(ICMP_UGE, "BitVec.ule", true, lower_value_as_bitvec)
        simple_icmp(ICMP_SLT, "BitVec.slt", false, lower_value_as_bitvec)
        simple_icmp(ICMP_SLE, "BitVec.sle", false, lower_value_as_bitvec)
        simple_icmp(ICMP_SGT, "BitVec.slt", true, lower_value_as_bitvec)
        simple_icmp(ICMP_SGE, "BitVec.sle", true, lower_value_as_bitvec)
        default:
          throw UnsupportedError("icmp predicate", *icmp);
      }

      #undef simple_icmp
    } else if (llvm::FCmpInst* fcmp = llvm::dyn_cast<llvm::FCmpInst>(inst)) {
      stream << "let " << _names[inst] << " := ";

      llvm::Value* lhs = fcmp->getOperand(0);
      llvm::Value* rhs = fcmp->getOperand(1);
      llvm::CmpInst::Predicate predicate = fcmp->getPredicate();
      bool negate = predicate >= llvm::CmpInst::FCMP_UNO;
      if (negate) {
        predicate = llvm::CmpInst::getInversePredicate(predicate);
        stream << "(!";
      }

      #define simple_fcmp(Pred, prefix, reverse_operands, infix, suffix) \
        case llvm::CmpInst::Pred: \
          if (reverse_operands) { \
            std::swap(lhs, rhs); \
          } \
          stream << prefix; \
          lower_value(stream, lhs); \
          stream << infix; \
          lower_value(stream, rhs); \
          stream << suffix; \
          break;

      switch (predicate) {
        case llvm::CmpInst::FCMP_FALSE:
          stream << "false";
          break;
        simple_fcmp(FCMP_OEQ, "(", false, " == ", ")")
        simple_fcmp(FCMP_OGT, "(decide (", true, " < ", "))")
        simple_fcmp(FCMP_OGE, "(decide (", true, " ≤ ", "))")
        simple_fcmp(FCMP_OLT, "(decide (", false, " < ", "))")
        simple_fcmp(FCMP_OLE, "(decide (", false, " ≤ ", "))")
        simple_fcmp(FCMP_ONE, "(let x := ", false, "; let y := ", "; decide (x < y) || decide (y < x))")
        simple_fcmp(FCMP_ORD, "(!(", false, ").isNaN && !(", ").isNaN)")
        default:
          throw UnsupportedError("fcmp predicate", *fcmp);
      }

      #undef simple_fcmp

      if (negate) {
        stream << ")";
      }
    } else if (llvm::UnaryOperator* unop = llvm::dyn_cast<llvm::UnaryOperator>(inst); unop && unop->getOpcode() == llvm::Instruction::FNeg) {
      stream << "let " << _names[inst] << " := (-";
      lower_value(stream, unop->getOperand(0));
      stream << ")";
    } else if (llvm::BranchInst* br = llvm::dyn_cast<llvm::BranchInst>(inst)) {
      if (br->isConditional()) {
        stream << "if ";
        lower_value(stream, br->getCondition());
        stream << " then ";
        lower_block_call(stream, br->getParent(), br->getSuccessor(0));
        stream << " else ";
        lower_block_call(stream, br->getParent(), br->getSuccessor(1));
      } else {
        lower_block_call(stream, br->getParent(), br->getSuccessor(0));
      }
    } else if (llvm::SwitchInst* sw = llvm::dyn_cast<llvm::SwitchInst>(inst)) {
      for (llvm::SwitchInst::CaseHandle handle : sw->cases()) {
        stream << "if (BEq.beq ";
        lower_value(stream, sw->getCondition());
        stream << " ";
        lower_value(stream, handle.getCaseValue());
        stream << ") then ";
        lower_block_call(stream, sw->getParent(), handle.getCaseSuccessor());
        stream << " else ";
      }
      lower_block_call(stream, sw->getParent(), sw->getDefaultDest());
    } else if (llvm::isa<llvm::UnreachableInst>(inst)) {
      stream << "throw LLVM.Error.undefined";
    } else if (llvm::SelectInst* select = llvm::dyn_cast<llvm::SelectInst>(inst)) {
      stream << "let " << _names[inst] << " := (if ";
      lower_value(stream, select->getCondition());
      stream << " then ";
      lower_value(stream, select->getTrueValue());
      stream << " else ";
      lower_value(stream, select->getFalseValue());
      stream << ")";
    } else if (llvm::ExtractValueInst* extract = llvm::dyn_cast<llvm::ExtractValueInst>(inst)) {
      stream << "let " << _names[inst] << " := ";
      lower_value(stream, extract->getAggregateOperand());
      lower_path(stream, extract->getIndices(), ".");
    } else if (llvm::InsertValueInst* insert = llvm::dyn_cast<llvm::InsertValueInst>(inst)) {
      stream << "let " << _names[inst] << " := { ";
      lower_value(stream, insert->getAggregateOperand());
      stream << " with ";
      lower_path(stream, insert->getIndices(), "");
      stream << " := ";
      lower_value(stream, insert->getInsertedValueOperand());
      stream << " }";
    } else if (llvm::CastInst* cast = llvm::dyn_cast<llvm::CastInst>(inst)) {
      stream << "let " << _names[inst] << " := ";
      lower_cast(stream, cast->getOpcode(), cast->getOperand(0), cast->getType());
    } else if (llvm::AllocaInst* alloca = llvm::dyn_cast<llvm::AllocaInst>(inst)) {
      llvm::TypeSize size = _data_layout.getTypeAllocSize(alloca->getAllocatedType());
      if (size.isScalable()) {
        throw std::runtime_error("Unsupported scalable alloca");
      }
      stream << "let (mem, " << _names[inst] << ") := Mem.malloc mem (";
      stream << "(" << size.getFixedValue() << " : BitVec 64)";
      if (alloca->isArrayAllocation()) {
        stream << " * (BitVec.setWidth 64 ";
        lower_value_as_bitvec(stream, alloca->getArraySize());
        stream << ")";
      }
      stream << ")";
    } else if (llvm::LoadInst* load = llvm::dyn_cast<llvm::LoadInst>(inst)) {
      llvm::Type* type = load->getType();
      if (type->isPointerTy()) {
        stream << "let " << _names[inst] << " := (Mem.loadPtr mem ";
        lower_value(stream, load->getPointerOperand());
        stream << ")\n";
        return;
      }
      if (type->isFloatingPointTy()) {
        stream << "let " << _names[inst] << " := (" << float_type(type) << ".ofBitVec (Mem.load mem ";
        lower_value(stream, load->getPointerOperand());
        stream << " " << type->getPrimitiveSizeInBits().getFixedValue() << "))\n";
        return;
      }
      if (!type->isIntegerTy()) {
        throw std::runtime_error("Unsupported load type");
      }
      stream << "let " << _names[inst] << " := (Mem.load mem ";
      lower_value(stream, load->getPointerOperand());
      stream << " " << type->getIntegerBitWidth() << ")";
      if (type->isIntegerTy(1)) {
        stream << " == 1#1";
      }
    } else if (llvm::StoreInst* store = llvm::dyn_cast<llvm::StoreInst>(inst)) {
      llvm::Value* value = store->getValueOperand();
      if (value->getType()->isPointerTy()) {
        stream << "let mem := (Mem.storePtr mem ";
        lower_value(stream, store->getPointerOperand());
        stream << " ";
        lower_value(stream, value);
        stream << ")\n";
        return;
      }
      if (!value->getType()->isIntegerTy() && !value->getType()->isFloatingPointTy()) {
        throw std::runtime_error("Unsupported store type");
      }
      stream << "let mem := (Mem.store mem ";
      lower_value(stream, store->getPointerOperand());
      stream << " ";
      lower_value_as_bitvec(stream, value);
      stream << ")";
    } else if (llvm::GetElementPtrInst* gep = llvm::dyn_cast<llvm::GetElementPtrInst>(inst)) {
      stream << "let " << _names[inst] << " := ";
      lower_gep(stream, llvm::cast<llvm::GEPOperator>(gep));
    } else if (auto* intrinsic = llvm::dyn_cast<llvm::IntrinsicInst>(inst)) {
      lower_intrinsic(stream, intrinsic);
    } else if (llvm::CallInst* call = llvm::dyn_cast<llvm::CallInst>(inst)) {
      llvm::Function* callee = call->getCalledFunction();
      if (callee && callee->isDeclaration() && callee->getName() == "malloc") {
        stream << "let (mem, " << _names[inst] << ") := (Mem.malloc mem ";
        lower_value(stream, call->getArgOperand(0));
        stream << ")\n";
        return;
      }
      if (callee && callee->isDeclaration() && callee->getName() == "free") {
        stream << "let mem := (Mem.free mem ";
        lower_value(stream, call->getArgOperand(0));
        stream << ")\n";
        return;
      }
      if (callee && callee->isDeclaration() && callee->getName().starts_with("__l2l_any_")) {
        stream << "let (mem, " << _names[inst] << ") := ";
        if (call->getType()->isIntegerTy(1)) {
          stream << "(Mem.anyBool mem)\n";
        } else {
          stream << "(Mem.any mem " << call->getType()->getIntegerBitWidth() << ")\n";
        }
        return;
      }
      if (callee && callee->isDeclaration() && callee->getName() == "__l2l_assert") {
        stream << "unless ";
        lower_value(stream, call->getArgOperand(0));
        stream << " do throw LLVM.Error.assertion\n";
        return;
      }
      if (callee && callee->isDeclaration() && callee->getName() == "__l2l_assume") {
        stream << "unless ";
        lower_value(stream, call->getArgOperand(0));
        stream << " do throw LLVM.Error.assumption\n";
        return;
      }
      if (!callee || callee->isDeclaration()) {
        throw std::runtime_error("Unsupported call target");
      }
      if (call->getType()->isVoidTy()) {
        stream << "let mem ← ";
      } else {
        stream << "let (mem, " << _names[inst] << ") ← ";
      }
      stream << lean_name(*callee) << " mem";
      for (llvm::Value* arg : call->args()) {
        stream << " ";
        lower_value(stream, arg);
      }
    } else if (llvm::ReturnInst* ret = llvm::dyn_cast<llvm::ReturnInst>(inst)) {
      if (llvm::Value* value = ret->getReturnValue()) {
        stream << "return (mem, ";
        lower_value(stream, value);
        stream << ")";
      } else {
        stream << "return mem";
      }
    } else {
      std::ostringstream message;
      message << "Unsupported instruction: " << inst->getOpcodeName();
      throw std::runtime_error(message.str());
    }
    stream << "\n";
  }

public:
  LeanLowering(std::ostream& stream, llvm::Module& module): _stream(stream), _data_layout(module.getDataLayout()) {
    _stream << lean_prelude;
  }

  void lower(llvm::Function& function) {
    for (llvm::BasicBlock& block : function) {
      _names[&block] = "b" + std::to_string(_names.size());
    }

    for (llvm::Argument& arg : function.args()) {
      _names[&arg] = "a" + std::to_string(_names.size());
    }

    for (llvm::Instruction& inst : llvm::instructions(function)) {
      if (!inst.getType()->isVoidTy()) {
        _names[&inst] = "v" + std::to_string(_names.size());
      }
    }

    compute_live_in(function);

    _stream << "def " << lean_name(function) << " (mem : Mem)";
    for (llvm::Argument& arg : function.args()) {
      _stream << " (" << _names[&arg] << " : ";
      lower_type(_stream, arg.getType());
      _stream << ")";
    }
    _stream << " : ";
    lower_return_type(_stream, function.getReturnType());
    _stream << " :=\n";
    _stream << "  " << _names[&function.getEntryBlock()] << " mem\n";
    _stream << "partial_fixpoint\n";
    _stream << "where\n";
    for (llvm::BasicBlock& block : function) {
      _stream << "  " << _names[&block] << " (mem : Mem)";
      for (llvm::PHINode& phi : block.phis()) {
        _stream << " (" << _names[&phi] << " : ";
        lower_type(_stream, phi.getType());
        _stream << ")";
      }
      for (llvm::Instruction* inst : _live_in[&block]) {
        _stream << " (" << _names[inst] << " : ";
        lower_type(_stream, inst->getType());
        _stream << ")";
      }
      _stream << " : ";
      lower_return_type(_stream, function.getReturnType());
      _stream << " := do\n";
      for (llvm::Instruction& inst : block) {
        lower_inst(_stream, &inst);
      }
      _stream << "  partial_fixpoint\n";
    }
  }
};

int main(int argc, char** argv) {
  llvm::InitLLVM init(argc, argv);
  llvm::cl::HideUnrelatedOptions(llvm2lean_category);
  llvm::cl::ParseCommandLineOptions(argc, argv, "llvm2lean: LLVM IR to Lean 4 translator\n");

  llvm::LLVMContext context;
  llvm::SMDiagnostic diag;
  std::unique_ptr<llvm::Module> module = llvm::parseIRFile(input_filename, diag, context);
  if (!module) {
    diag.print(argv[0], llvm::errs());
    return 1;
  }

  std::ofstream out(output_filename);
  if (!out) {
    llvm::errs() << argv[0] << ": " << output_filename << ": " << "Failed to open file for writing\n";
    return 1;
  }

  LeanLowering lowering(out, *module);
  auto definitions = llvm::make_filter_range(*module, [](const llvm::Function& function) {
    return !function.isDeclaration();
  });
  if (!definitions.empty()) {
    out << "mutual\n";
    for (llvm::Function& function : definitions) {
      lowering.lower(function);
    }
    out << "end\n";
  }

  return 0;
}
