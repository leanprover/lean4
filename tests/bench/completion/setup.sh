# Compiles the generator and builds the synthetic environment with `$1` percent of the declarations.
# The server finds the environment through `LEAN_PATH`.
function generate_environment {
  rm -rf _tmp_env
  mkdir _tmp_env

  # The interpreter is too slow for the generator. Compile it like the `compile` test pile does.
  LEANC_SHARED_ARGS=(-leanshared -lleanshared)
  if [[ "$OSTYPE" != "cygwin" && "$OSTYPE" != "msys" ]]; then
    # Windows locates the DLLs via `PATH`, everywhere else the binary needs an `rpath`.
    LEANC_SHARED_ARGS+=(-Wl,-rpath,"$BUILD_DIR/lib/lean")
  fi
  lean --c=_tmp_env/Generate.c -Dcompiler.postponeCompile=false Generate.lean \
    || fail "Failed to compile Generate.lean into C"
  leanc ${LEANC_OPTS-} -O3 -DNDEBUG -o _tmp_env/Generate _tmp_env/Generate.c \
    "${LEANC_SHARED_ARGS[@]}" || fail "Failed to compile the generator"

  # A panic must stop the generator. Without the variable, Lean prints the panic and continues.
  LEAN_ABORT_ON_PANIC=1 ./_tmp_env/Generate mathlib_profile.json \
    _tmp_env/SyntheticMathlib.olean "$1" || fail "Failed to generate the synthetic environment"
  export LEAN_PATH="$PWD/_tmp_env${LEAN_PATH:+:$LEAN_PATH}"
}
