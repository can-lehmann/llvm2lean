LLVM_FLAGS := $(shell llvm-config-22 --cflags --ldflags --libs core irreader support)

bin/main: src/main.cpp src/prelude.lean
	clang++ -Wno-c23-extensions $(LLVM_FLAGS) -o $@ $<
