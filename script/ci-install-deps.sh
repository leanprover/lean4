#!/usr/bin/env bash
# Installs the build dependencies of this revision on the CI runners without a Nix shell. CI runs it
# from the checked-out PR head, not the merge commit, so each PR gets the dependencies its sources
# need.
set -euxo pipefail

case "$RUNNER_OS" in
  Windows)
    # in the MSYS2 `clang64` environment
    p=$MINGW_PACKAGE_PREFIX
    pacman -S --noconfirm --needed make python openssl git zip unzip diffutils binutils tree tar \
      "$p-cmake" "$p-clang" "$p-ccache" "$p-libuv" "$p-zstd"
    ;;
  macOS)
    # without the update, the runner image's possibly outdated formula data considers its
    # preinstalled versions up to date; skip it on Intel, where Homebrew no longer builds bottles,
    # so updated formulae (and their dependency trees) would be built from source
    PACKAGES=(ccache tree zstd coreutils)
    if [[ "$(uname -m)" == arm64 ]]; then
      brew update
      PACKAGES+=(libuv openssl@4)
    fi
    brew install "${PACKAGES[@]}"
    ;;
  *)
    echo "unsupported runner OS: $RUNNER_OS" >&2
    exit 1
    ;;
esac
