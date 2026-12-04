# Building Lean for wasm32 via Emscripten

Lean's compiler emits C; for WebAssembly that C is compiled by Emscripten. The
build is a cross build: **stage 0 stays native but must be built for a 32-bit
pointer width**, because oleans and the emitted C encode `USize`/`size_t` and
must agree with wasm32. Stage 1 is then compiled by `emcc`/`em++` with the
Emscripten toolchain.

Requirements:

- an Emscripten SDK on `PATH` (the build was verified with 3.1.44),
- a native 32-bit toolchain: `clang`/`clang++` able to link `-m32` (on Arch,
  `lib32-glibc`, `lib32-gcc-libs`, `lib32-openssl`).

From the repository root:

```bash
mkdir -p build && cd build
emcmake cmake .. --preset release \
  -DCMAKE_C_COMPILER_WORKS=1 \
  -DSTAGE0_USE_GMP=OFF \
  -DSTAGE0_LEAN_EXTRA_CXX_FLAGS=-m32 \
  -DSTAGE0_LEANC_OPTS=-m32 \
  -DSTAGE0_CMAKE_C_FLAGS=-m32 \
  -DSTAGE0_CMAKE_CXX_COMPILER=clang++ \
  -DSTAGE0_CMAKE_C_COMPILER=clang \
  -DSTAGE0_CMAKE_EXECUTABLE_SUFFIX= \
  -DUSE_GMP=OFF -DMMAP=OFF -DSTAGE0_MMAP=OFF \
  -DCMAKE_TOOLCHAIN_FILE=<emsdk>/upstream/emscripten/cmake/Modules/Platform/Emscripten.cmake \
  -DCMAKE_AR=<emsdk>/upstream/emscripten/emar \
  -DLEAN_INSTALL_SUFFIX=-linux_wasm32 \
  -DLEAN_INSTALL_PREFIX=$PWD/..
make stage1 -j"$(nproc)"
```

`-DMMAP=OFF` is required: wasm32 has no `mmap`, and the runtime selects the
page allocator on that setting. `-DUSE_GMP=OFF` avoids a GMP build for wasm32.

The libraries come out in `lib/lean` (`libInit.a`, `libStd.a`, `libLean.a`,
`libleancpp.a`, `libleanrt.a`, all wasm32 objects) and the compiler as
`bin/lean.js` + `bin/lean.wasm`.

## Compiling a Lean program to a `.wasm` of its own

The native stage-0 compiler can emit the C for a user program; it then links
against the wasm32 libraries above, so the program runs in wasm without the
compiler being present:

```bash
# native stage 0 (32-bit pointer width), oleans of the wasm32 libraries
lean -R . -c Main.c -o Main.olean Main.lean

emcc -c Main.c -o Main.o -I <prefix>/include -O3 -pthread \
  -fwasm-exceptions -DLEAN_EMSCRIPTEN
emcc Main.o -L <prefix>/lib/lean \
  -lleancpp -lInit -lStd -lLean -lleanrt <build>/libuv/src/libuv/libuv.a -lm \
  -pthread -fwasm-exceptions -sALLOW_MEMORY_GROWTH=1 \
  -sMODULARIZE=1 -sEXPORT_NAME=createApp -o main.js
```

`int main` is part of the generated C (it calls `initialize_<Module>` and
`lean_run_main`), so no shell object is needed. Do not pass `-flto` unless the
archives were themselves compiled with it: the stage-1 archives are plain wasm
objects, and mixing them with bitcode fails in `wasm-ld` with `attempt to add
bitcode file after LTO`.

## Known constraints

- 32-bit multilib distributions put the 64-bit libraries first in
  `leanc.sh`'s `-L` list (`-L$root/lib/lean … -L/usr/lib`), so `-luv`, `-lm`,
  `-lc` resolve to 64-bit copies and the stage-0 link fails with
  `incompatible with elf64-x86-64`. Place 32-bit static archives or linker
  names in `build/stage0/lib/lean` so they are found first.
- The Emscripten build of the CLI tolerates the LibUV symbols that its patched
  build does not define (`-sERROR_ON_UNDEFINED_SYMBOLS=0`); a program that
  actually calls the missing entry points traps at run time.
