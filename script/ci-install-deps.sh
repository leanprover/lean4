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
      # Without the update, homebrew uses the outdated formula data from when
      # the runner image was created.
      brew update
      brew install "${PACKAGES[@]}" libuv openssl@4
    else
      # Since homebrew stopped supporting Intel, we pin its formula data to a
      # commit that still has cached bottles for Intel available.
      core_rev=383a017d079e4185ddeba11b321cc2e71d92e062
      core="$(brew --repository)/Library/Taps/homebrew/homebrew-core"
      if [[ ! -d "$core/.git" ]]; then
        mkdir -p "$core"
        git -C "$core" init -q
        git -C "$core" remote add origin https://github.com/Homebrew/homebrew-core
      fi
      git -C "$core" fetch -q --depth 1 origin "$core_rev"
      git -C "$core" checkout -q --detach "$core_rev"
      HOMEBREW_NO_INSTALL_FROM_API=1 HOMEBREW_NO_AUTO_UPDATE=1 HOMEBREW_NO_INSTALL_UPGRADE=1 \
        HOMEBREW_NO_INSTALLED_DEPENDENTS_CHECK=1 brew install "${PACKAGES[@]}"
    fi
    ;;
  *)
    echo "unsupported runner OS: $RUNNER_OS" >&2
    exit 1
    ;;
esac
