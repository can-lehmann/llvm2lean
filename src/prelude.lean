abbrev Ptr := Nat × BitVec 64

def Ptr.null : Ptr := (0, 0)

structure Mem where
  regions : Nat → Unit ⊕ (BitVec 64 → BitVec 8 ⊕ Ptr)
  next : Nat
  addrs : Nat → BitVec 64

instance : Inhabited Mem := ⟨⟨fun _ => Sum.inl (), 1, fun id => BitVec.ofNat 64 (id * 2 ^ 32)⟩⟩

def Mem.addr (mem : Mem) (ptr : Ptr) : BitVec 64 :=
  mem.addrs ptr.1 + ptr.2

def Mem.cell (mem : Mem) (ptr : Ptr) : BitVec 8 ⊕ Ptr :=
  (mem.regions ptr.1).elim (fun _ => Sum.inl 0) (fun region => region ptr.2)

def Mem.write (mem : Mem) (ptr : Ptr) (size : Nat) (cell : Nat → BitVec 8 ⊕ Ptr) : Mem :=
  { mem with regions := fun id =>
    if id = ptr.1 then
      (mem.regions id).map (fun u => u) (fun region offset => if (offset - ptr.2).toNat < size then cell (offset - ptr.2).toNat else region offset)
    else
      mem.regions id }

def Mem.load (mem : Mem) (ptr : Ptr) (w : Nat) : BitVec w :=
  BitVec.ofNat w ((List.range ((w + 7) / 8)).foldr (fun i acc => ((mem.cell (ptr.1, ptr.2 + BitVec.ofNat 64 i)).elim id (fun _ => 0)).toNat + acc * 256) 0)

def Mem.store {w : Nat} (mem : Mem) (ptr : Ptr) (value : BitVec w) : Mem :=
  mem.write ptr ((w + 7) / 8) (fun i => Sum.inl (BitVec.setWidth 8 (value >>> (8 * i))))

def Mem.loadPtr (mem : Mem) (ptr : Ptr) : Ptr :=
  (mem.cell ptr).elim (fun _ => Ptr.null) id

def Mem.storePtr (mem : Mem) (ptr : Ptr) (value : Ptr) : Mem :=
  mem.write ptr 8 (fun _ => Sum.inr value)

def Mem.malloc (mem : Mem) (_size : BitVec 64) : Mem × Ptr :=
  ({ mem with regions := fun id => if id = mem.next then Sum.inr (fun _ => Sum.inl 0) else mem.regions id, next := mem.next + 1 }, (mem.next, 0))

def Mem.free (mem : Mem) (ptr : Ptr) : Mem :=
  { mem with regions := fun id => if id = ptr.1 then Sum.inl () else mem.regions id }

def Mem.memmove (mem : Mem) (dst src : Ptr) (size : BitVec w) : Mem :=
  mem.write dst size.toNat (fun i => mem.cell (src.1, src.2 + BitVec.ofNat 64 i))

def Mem.memcpy (mem : Mem) (dst src : Ptr) (size : BitVec w) : Mem :=
  mem.memmove dst src size

def Mem.memset (mem : Mem) (dst : Ptr) (value : BitVec 8) (size : BitVec w) : Mem :=
  mem.write dst size.toNat (fun _ => Sum.inl value)

def LLVM.ctpop (x : BitVec w) : BitVec w :=
  BitVec.ofNat w ((List.range w).countP (fun i => x.getLsbD i))

def LLVM.umin (x y : BitVec w) : BitVec w := if x.ult y then x else y
def LLVM.umax (x y : BitVec w) : BitVec w := if x.ult y then y else x
def LLVM.smin (x y : BitVec w) : BitVec w := if x.slt y then x else y
def LLVM.smax (x y : BitVec w) : BitVec w := if x.slt y then y else x
def LLVM.uaddWithOverflow (x y : BitVec w) : BitVec w × Bool × Unit := (x + y, BitVec.uaddOverflow x y, ())
def LLVM.umulWithOverflow (x y : BitVec w) : BitVec w × Bool × Unit := (x * y, BitVec.umulOverflow x y, ())

