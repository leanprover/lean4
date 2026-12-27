{
  description = "Lean development flake. Not intended for end users.";

  # We use channels so we're not affected by GitHub's rate limits
  inputs.nixpkgs.url = "https://channels.nixos.org/nixos-unstable/nixexprs.tar.xz";
  # old nixpkgs used for portable release with older glibc (2.27)
  inputs.nixpkgs-old.url = "https://channels.nixos.org/nixos-19.03/nixexprs.tar.xz";
  inputs.nixpkgs-old.flake = false;
  # old nixpkgs used for portable release with older glibc (2.26)
  inputs.nixpkgs-older.url = "https://channels.nixos.org/nixos-18.03/nixexprs.tar.xz";
  inputs.nixpkgs-older.flake = false;

  outputs = inputs: builtins.foldl' inputs.nixpkgs.lib.attrsets.recursiveUpdate {} (builtins.map (system:
    let
      pkgs = import inputs.nixpkgs { inherit system; };
      # An old nixpkgs for creating releases with an old glibc
      pkgsDist-old = import inputs.nixpkgs-older { inherit system; };
      # An old nixpkgs for creating releases with an old glibc
      pkgsDist-old-aarch = import inputs.nixpkgs-old { localSystem.config = "aarch64-unknown-linux-gnu"; };

      llvmPackages = pkgs.llvmPackages_19;

      # Also provides the headers for release builds, which link `LIBUV` below built from the same
      # source. Sync version with src/CMakeLists.txt and with `LIBUV_SRC_VERSION` in
      # .github/workflows/build-template.yml, where it must also be at least the checked minimum.
      libuvPinned = pkgs.libuv.overrideAttrs {
        version = "1.53.0";
        src = pkgs.fetchFromGitHub {
          owner = "libuv";
          repo = "libuv";
          rev = "v1.53.0";
          hash = "sha256-AC1LS6PfieP8IjGhoIwm0WcLNIsUgULyP7V4HuvSqbg=";
        };
        doCheck = false;
      };

      devShellWithDist = pkgsDist: pkgs.mkShell.override {
          stdenv = pkgs.overrideCC pkgs.stdenv llvmPackages.clang;
        } ({
          buildInputs = with pkgs; [
            cmake gmp libuvPinned ccache pkg-config openssl openssl.dev
            llvmPackages.bintools  # wrapped lld
            llvmPackages.llvm  # llvm-symbolizer for asan/lsan
            gdb
            tree  # for CI
            samply  # for `lake samply` end-to-end test
          ] ++ pkgs.lib.optional pkgs.stdenv.isLinux pkgs.perf;  # for `LEAN_BOLT` profiling
          # https://github.com/NixOS/nixpkgs/issues/60919
          hardeningDisable = [ "all" ];
          # more convenient `ctest` output
          CTEST_OUTPUT_ON_FAILURE = 1;
        } // pkgs.lib.optionalAttrs pkgs.stdenv.isLinux (let
          # Build OpenSSL statically using pkgsDist's old-glibc stdenv,
          # so the resulting static libs don't require newer glibc symbols.
          # Sync version with `OPENSSL_SRC_VERSION` and major version with `openssl@4` in
          # .github/workflows/build-template.yml, and major version with script/prepare-llvm-macos.sh.
          opensslForDist = pkgsDist.stdenv.mkDerivation {
            name = "openssl-static-4.1.1";
            src = pkgs.fetchFromGitHub {
              owner = "openssl";
              repo = "openssl";
              rev = "openssl-4.1.1";
              hash = "sha256-t0xDTDPRpaQhKojQPwUFwvlbtKv1zmIoWBfhqNs/URc=";
            };
            nativeBuildInputs = [ pkgsDist.perl ];
            configurePhase = ''
              patchShebangs .
              ./config --prefix=$out no-shared no-tests
            '';
            buildPhase = "make -j$NIX_BUILD_CORES";
            installPhase = "make install_sw";
          };
        in {
          LIBUV = pkgsDist.libuv.overrideAttrs (attrs: {
            configureFlags = ["--enable-static"];
            hardeningDisable = [ "stackprotector" ];
            name = "libuv-${libuvPinned.version}";
            inherit (libuvPinned) version src;
            doCheck = false;
          });
          OPENSSL = opensslForDist;
          OPENSSL_DEV = opensslForDist;
          GLIBC = pkgsDist.glibc;
          GLIBC_DEV = pkgsDist.glibc.dev;
          GCC_LIB = pkgsDist.gcc.cc.lib;
          ZLIB = pkgsDist.zlib;
          # for CI coredumps
          GDB = pkgsDist.gdb;
        }));
    in {
      devShells.${system} = {
        # The default development shell for working on lean itself
        default = devShellWithDist pkgs;
        oldGlibc = devShellWithDist pkgsDist-old;
        oldGlibcAArch = devShellWithDist pkgsDist-old-aarch;
      };
    }) ["x86_64-linux" "aarch64-linux" "aarch64-darwin"]);
}
