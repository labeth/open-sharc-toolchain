# SPDX-License-Identifier: GPL-3.0-or-later
# make [LLVM_CONFIG=llvm-config-18] [OUT=directory]   (README.md)
LLVM_CONFIG ?= llvm-config
OUT ?= ../../target/release
VERSION := $(shell $(LLVM_CONFIG) --version)
ifeq ($(VERSION),)
$(error $(LLVM_CONFIG) does not run: install the LLVM development files or name it with LLVM_CONFIG=. See README.md)
endif
MAJOR := $(firstword $(subst ., ,$(VERSION)))
ifeq ($(filter $(MAJOR),18 19 20 21 22 23),)
$(error LLVM $(VERSION) does not fit: sharc-cxx needs LLVM 18 to 23. Name another with LLVM_CONFIG=. See README.md)
endif
LIB := $(shell $(LLVM_CONFIG) --libdir)
INCLUDE := $(shell $(LLVM_CONFIG) --includedir)
CLANG := $(shell $(LLVM_CONFIG) --bindir)/clang++
ifeq ($(wildcard $(CLANG)),)
$(error there is no $(CLANG): install Clang $(MAJOR). See README.md)
endif
ifeq ($(wildcard $(INCLUDE)/clang/AST/ASTConsumer.h),)
$(error there are no Clang headers in $(INCLUDE): install libclang-$(MAJOR)-dev. See README.md)
endif
ifeq ($(wildcard $(LIB)/libclang-cpp.so $(LIB)/libclang-cpp.dylib),)
$(error there is no libclang-cpp in $(LIB): install libclang-cpp$(MAJOR)-dev. See README.md)
endif
CXXFLAGS := $(shell $(LLVM_CONFIG) --cxxflags) -std=c++20 -O2 -Wall
# The headers of LLVM are not ours to warn about.
CXXFLAGS := $(subst -I$(INCLUDE),-isystem $(INCLUDE),$(CXXFLAGS))
LDLIBS := -L$(LIB) -Wl,-rpath,$(LIB) -lLLVM
LOWER := lower values instructions loops functions prepare

all: $(OUT)/sharc-layout.so $(OUT)/sharc-lower $(OUT)/sharc-cxx.clang

$(OUT)/sharc-layout.so: $(OUT)/cxx/layout.o
	$(CXX) -shared $^ -o $@ -lclang-cpp $(LDLIBS)

$(OUT)/sharc-lower: $(LOWER:%=$(OUT)/cxx/%.o)
	$(CXX) $^ -o $@ $(LDLIBS)

# The driver runs the Clang that the plugin was built for, whatever is on PATH.
$(OUT)/sharc-cxx.clang: $(OUT)/cxx/llvm-$(VERSION)
	echo $(CLANG) > $@

# Another LLVM builds everything again.
$(OUT)/cxx/llvm-$(VERSION):
	rm -rf $(OUT)/cxx
	mkdir -p $(OUT)/cxx
	touch $@

$(OUT)/cxx/%.o: %.cpp compat.h lower.h $(OUT)/cxx/llvm-$(VERSION)
	$(CXX) $(CXXFLAGS) -fPIC -c $< -o $@

clean:
	rm -rf $(OUT)/cxx $(OUT)/sharc-layout.so $(OUT)/sharc-lower $(OUT)/sharc-cxx.clang

.PHONY: all clean
