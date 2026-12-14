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
    PACKAGES=(ccache tree zstd coreutils)
    if [[ "$(uname -m)" == arm64 ]]; then
      # without the update, the runner image's possibly outdated formula data considers its
      # preinstalled versions up to date
      brew update
      brew install "${PACKAGES[@]}" libuv openssl@4
    else
      # Homebrew stopped building Intel bottles in September 2026. With the formula data of newer
      # runner images, `ccache` and `coreutils` have no Intel bottles, and building `ccache` from
      # source pulls in asciidoctor -> ruby -> rust -> llvm, which exceeds the job timeout. So
      # install from the homebrew-core revision of the formula data of the last runner image that
      # worked (macos-15 20260824.0482.1): there, all of `PACKAGES` and their dependencies have
      # Intel bottles, which are still served.
      core_rev=383a017d079e4185ddeba11b321cc2e71d92e062
      core="$(brew --repository)/Library/Taps/homebrew/homebrew-core"
      if [[ ! -d "$core/.git" ]]; then
        mkdir -p "$core"
        git -C "$core" init -q
        git -C "$core" remote add origin https://github.com/Homebrew/homebrew-core
      fi
      git -C "$core" fetch -q --depth 1 origin "$core_rev"
      git -C "$core" checkout -q --detach "$core_rev"
      # read formulae from the tap instead of the formula API, don't move the tap ahead, and
      # don't upgrade or rebuild anything already installed
      HOMEBREW_NO_INSTALL_FROM_API=1 HOMEBREW_NO_AUTO_UPDATE=1 HOMEBREW_NO_INSTALL_UPGRADE=1 \
        HOMEBREW_NO_INSTALLED_DEPENDENTS_CHECK=1 brew install "${PACKAGES[@]}"
    fi
    ;;
  *)
    echo "unsupported runner OS: $RUNNER_OS" >&2
    exit 1
    ;;
esac
