LEAN_BIN ?= $(HOME)/.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin

all: QuickSort/Generated.lean
	$(LEAN_BIN)/lake build

quick_sort_spec.ll: quick_sort_spec.c ../../test/source/quick_sort.c ../../include/l2l.h
	clang -I../../include -O1 -Xclang -disable-llvm-passes -S -emit-llvm $< -o $@
	opt -S $@ -o $@ --passes=mem2reg

QuickSort/Generated.lean: quick_sort_spec.ll ../../bin/main
	../../bin/main $< -o $@

clean:
	rm -rf .lake quick_sort_spec.ll
