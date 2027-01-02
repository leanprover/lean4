#################
## Environment ##
#################

# MSYS2 bash usually handles Windows paths relatively well, but not in all situations.
# Thus, rewrite C:/foo/bar to /C/foo/bar on Windows.
function(mangle_windows_path OUT PATH)
  if(WIN32)
    string(REGEX REPLACE "^([a-zA-Z]):" "/\\1" RESULT "${PATH}")
    # Replace with return(PROPAGATE) if we ever update to cmake 3.25+
    set("${OUT}" "${RESULT}" PARENT_SCOPE)
  else()
    # Replace with return(PROPAGATE) if we ever update to cmake 3.25+
    set("${OUT}" "${PATH}" PARENT_SCOPE)
  endif()
endfunction()

mangle_windows_path(MANGLED_BINARY_DIR "${CMAKE_BINARY_DIR}")
mangle_windows_path(MANGLED_CURRENT_BINARY_DIR "${CMAKE_CURRENT_BINARY_DIR}")
mangle_windows_path(MANGLED_SOURCE_DIR "${CMAKE_SOURCE_DIR}")
mangle_windows_path(MANGLED_CURRENT_SOURCE_DIR "${CMAKE_CURRENT_SOURCE_DIR}")

set(LEAN_BIN "${MANGLED_BINARY_DIR}/bin")

set(TEST_VARS "${LEAN_TEST_VARS}")

# Test scripts can use these to find other parts of the repo, e.g. "$TEST_DIR/measure.py"
string(APPEND TEST_VARS " STAGE='${STAGE}'") # Using this should not normally be necessary
string(APPEND TEST_VARS " SRC_DIR='${MANGLED_SOURCE_DIR}'")
string(APPEND TEST_VARS " TEST_DIR='${MANGLED_CURRENT_SOURCE_DIR}'")
string(APPEND TEST_VARS " BUILD_DIR='${MANGLED_BINARY_DIR}'")
string(APPEND TEST_VARS " SCRIPT_DIR='${MANGLED_SOURCE_DIR}/../script'")

# Use the current stage's lean binary instead of whatever lake thinks we want
string(APPEND TEST_VARS " PATH='${LEAN_BIN}':\"$PATH\"")

# The tests read and write more than Lake's sandbox lets a project's code reach
string(APPEND TEST_VARS " LAKE_INADVISABLY_NO_SANDBOX=1")

string(APPEND TEST_VARS " LEANC_OPTS='${LEANC_OPTS}'")

# LEANC_OPTS in CXX is necessary for macOS c++ to find its headers
string(APPEND TEST_VARS " CXX='${CMAKE_CXX_COMPILER} ${LEANC_OPTS}'")

# For tests that compile runtime OpenSSL sources into their own program.
if(OPENSSL_INCLUDE_DIR)
  if(CMAKE_SYSTEM_NAME MATCHES "Windows")
    # MSYS2's include directory also holds the C headers, which must come after libc++'s, as in the build.
    set(OPENSSL_TEST_FLAGS "-idirafter ${OPENSSL_INCLUDE_DIR} ${OPENSSL_LIBRARIES_STR}")
  else()
    set(OPENSSL_TEST_FLAGS "-I${OPENSSL_INCLUDE_DIR} ${OPENSSL_LIBRARIES_STR}")
  endif()
  if(LEAN_STANDALONE)
    string(APPEND OPENSSL_TEST_FLAGS " -DLEAN_STANDALONE")
  endif()
  if(CMAKE_SYSTEM_NAME MATCHES "Darwin")
    # For the tests' own calls: the runtime loads the frameworks when it first needs them.
    string(APPEND OPENSSL_TEST_FLAGS " -framework CoreFoundation -framework Security")
  elseif(CMAKE_SYSTEM_NAME MATCHES "Windows")
    string(APPEND OPENSSL_TEST_FLAGS " -DLEAN_WINDOWS -lcrypt32 -lws2_32")
    if(LEAN_STANDALONE)
      # The bundled clang++ has no MinGW libraries of its own; `prepare-llvm-mingw.sh` copies them, and
      # the static C++ runtime, into the stage's `lib`, which `leanc` links against.
      string(APPEND OPENSSL_TEST_FLAGS " -L${CMAKE_BINARY_DIR}/lib ${LEAN_CXX_STDLIB} -lunwind")
    endif()
  elseif(LEAN_STANDALONE)
    # The bundled clang++ has no C library of its own, and NixOS runners have none in `/usr`: compile against
    # the glibc headers the toolchain's flags name, and link as `leanc` links Lean itself, against the glibc
    # the stage bundles and a static libc++.
    string(REPLACE "ROOT" "${CMAKE_BINARY_DIR}" OPENSSL_TEST_LINKER_FLAGS "${LEANC_INTERNAL_LINKER_FLAGS}")
    string(APPEND OPENSSL_TEST_FLAGS " $CACHE{CMAKE_CXX_FLAGS} -nostdlib++ ${OPENSSL_TEST_LINKER_FLAGS}")
    string(APPEND OPENSSL_TEST_FLAGS " ${LEAN_EXTRA_LINKER_FLAGS} ${LEAN_CXX_STDLIB}")
  endif()
  # A sanitizer the runtime is built with also checks the runtime sources these tests compile.
  string(REGEX MATCHALL "-fsanitize=[^ ]+" OPENSSL_TEST_SANITIZERS "${LEAN_EXTRA_CXX_FLAGS}")
  foreach(flag IN LISTS OPENSSL_TEST_SANITIZERS)
    string(APPEND OPENSSL_TEST_FLAGS " ${flag}")
  endforeach()
  string(APPEND TEST_VARS " OPENSSL_TEST_FLAGS='${OPENSSL_TEST_FLAGS}'")
endif()

# Pre-elaborated header snapshots reused by tests with matching imports, gated
# by the `LEAN_HEADER_SNAPSHOTS` option. The `_lean` snapshot is for tests whose
# only import is `Lean`; the `_init` snapshot is for tests with no imports at
# all (auto-imports `Init`). Built by the `build_lean_header_snapshots.sh`
# fixture below; absent for manual `run_test.sh` runs, where
# `maybe_use_lean_header_snapshot` skips them.
option(LEAN_HEADER_SNAPSHOTS "Pre-elaborate Lean/Init header snapshots to speed up the elab test suites" OFF)
if(LEAN_HEADER_SNAPSHOTS)
  string(APPEND TEST_VARS " LEAN_HEADER_SNAPSHOT_LEAN='${MANGLED_CURRENT_BINARY_DIR}/lean_header_lean.snap'")
  string(APPEND TEST_VARS " LEAN_HEADER_SNAPSHOT_INIT='${MANGLED_CURRENT_BINARY_DIR}/lean_header_init.snap'")
endif()

set(WITH_TEST_ENV "${CMAKE_CURRENT_SOURCE_DIR}/with_stage${STAGE}_test_env.sh")
set(WITH_BENCH_ENV "${CMAKE_CURRENT_SOURCE_DIR}/with_stage${STAGE}_bench_env.sh")

configure_file(with_env.sh.in "${WITH_TEST_ENV}")

block()
  string(APPEND TEST_VARS " TEST_BENCH=1")
  configure_file(with_env.sh.in "${WITH_BENCH_ENV}")
endblock()

######################
## Helper functions ##
######################

function(glob_except OUT DIR GLOB)
  cmake_parse_arguments(ARGS "" "" EXCEPT ${ARGN})
  cmake_path(ABSOLUTE_PATH DIR NORMALIZE)

  file(GLOB ALL_FILES "${DIR}/${GLOB}")
  set(RETAINED_FILES "")

  foreach(FILE IN LISTS ALL_FILES)
    cmake_path(RELATIVE_PATH FILE BASE_DIRECTORY "${DIR}" OUTPUT_VARIABLE FILE_IN_DIR)
    # _tmp_: skip transient generated files
    if(NOT FILE_IN_DIR IN_LIST ARGS_EXCEPT AND NOT FILE_IN_DIR MATCHES "^_tmp_")
      list(APPEND RETAINED_FILES "${FILE}")
    endif()
  endforeach()

  # Replace with return(PROPAGATE) if we ever update to cmake 3.25+
  set("${OUT}" "${RETAINED_FILES}" PARENT_SCOPE)
endfunction()

function(check_test_bench_scripts DIR)
  set(RUN_TEST "${DIR}/run_test.sh")
  set(RUN_BENCH "${DIR}/run_bench.sh")

  set(RUN_TEST_EXISTS FALSE)
  set(RUN_BENCH_EXISTS FALSE)
  if(EXISTS "${RUN_TEST}")
    set(RUN_TEST_EXISTS TRUE)
  endif()
  if(EXISTS "${RUN_BENCH}")
    set(RUN_BENCH_EXISTS TRUE)
  endif()

  if(NOT RUN_TEST_EXISTS AND NOT RUN_BENCH_EXISTS)
    cmake_path(RELATIVE_PATH DIR)
    message(AUTHOR_WARNING "${DIR}: Found neither a run_test nor a run_bench file")
    return()
  endif()

  # Replace with return(PROPAGATE) if we ever update to cmake 3.25+
  set(RUN_TEST "${RUN_TEST}" PARENT_SCOPE)
  set(RUN_BENCH "${RUN_BENCH}" PARENT_SCOPE)
  set(RUN_TEST_EXISTS "${RUN_TEST_EXISTS}" PARENT_SCOPE)
  set(RUN_BENCH_EXISTS "${RUN_BENCH_EXISTS}" PARENT_SCOPE)
endfunction()

function(check_bench_argument DIR ARGS_BENCH RUN_BENCH_EXISTS)
  if(RUN_BENCH_EXISTS AND NOT ARGS_BENCH)
    cmake_path(RELATIVE_PATH DIR)
    message(FATAL_ERROR "${DIR}: run_bench file found, BENCH argument must be specified")
    return()
  endif()
  if(NOT RUN_BENCH_EXISTS AND ARGS_BENCH)
    cmake_path(RELATIVE_PATH DIR)
    message(FATAL_ERROR "${DIR}: BENCH argument specified but no run_bench file found")
    return()
  endif()
endfunction()

function(add_combined_measurements OUTPUT)
  if(NOT ARGN)
    message(AUTHOR_WARNING "No input measurements provided for ${OUTPUT}")
    add_custom_command(OUTPUT "${OUTPUT}" COMMAND "${CMAKE_COMMAND}" -E touch "${OUTPUT}")
    return()
  endif()

  add_custom_command(
    OUTPUT "${OUTPUT}"
    DEPENDS "${ARGN}"
    COMMAND "${CMAKE_CURRENT_SOURCE_DIR}/combine.py" -o "${OUTPUT}" -- ${ARGN}
  )
endfunction()

function(add_bolt_profile_run DIR MEASUREMENTS_FILE)
  list(TRANSFORM ARGN PREPEND "'")
  list(TRANSFORM ARGN APPEND "'")
  list(JOIN ARGN " " ARGS)
  # The measurements of a profiled run would otherwise count as up to date for the bench targets
  set_property(
    GLOBAL
    APPEND
    PROPERTY BOLT_PROFILE_RUNS "(cd '${DIR}' && bash '${WITH_BENCH_ENV}' ${ARGS})\nrm -f '${MEASUREMENTS_FILE}'"
  )
endfunction()

# A test pile is a directory containing many test files, each of which
# represents a separate test (or benchmark). The directory may also contain
# additional files or subdirectories required by the individual test files.
#
# If a run_test.sh script is present, each test file will be added as a test. Tests
# can be disabled on a per-file basis by creating a `<file>.no_test` file.
#
# If a run_bench.sh script is present, each test file will be added as a benchmark.
# Benchmarks can be disabled on a per-file basis by creating a `<file>.no_bench`
# file. CMake expects the bench script to produce a `<file>.measurements.jsonl`
# file next to the test file. The individual measurements will be combined into
# a single `measurements.jsonl` file in the pile directory, whose path will be
# added to the list specified by the BENCH argument.
function(add_test_pile DIR GLOB)
  cmake_parse_arguments(ARGS "" "BENCH;FIXTURES_REQUIRED" EXCEPT ${ARGN})
  cmake_path(ABSOLUTE_PATH DIR NORMALIZE)

  check_test_bench_scripts("${DIR}")
  check_bench_argument("${DIR}" "${ARGS_BENCH}" "${RUN_BENCH_EXISTS}")

  # The test files' individual measurement files that will later be combined
  # into a single measurements.jsonl file
  set(MEASUREMENTS_FILES "")

  # Iterate over all files matching the glob
  glob_except(TEST_FILES "${DIR}" "${GLOB}" EXCEPT "${ARGS_EXCEPT}")
  foreach(FILE IN LISTS TEST_FILES)
    cmake_path(RELATIVE_PATH FILE OUTPUT_VARIABLE FILE_IN_SOURCE_DIR)
    cmake_path(RELATIVE_PATH FILE BASE_DIRECTORY "${DIR}" OUTPUT_VARIABLE FILE_IN_DIR)

    if(FILE_IN_DIR MATCHES "^run_(test|bench)")
      continue()
    endif()

    if(RUN_TEST_EXISTS AND NOT EXISTS "${FILE}.no_test")
      add_test(
        NAME "${FILE_IN_SOURCE_DIR}"
        WORKING_DIRECTORY "${DIR}"
        # On Windows, we can't call the file directly, hence we always use bash.
        COMMAND bash "${WITH_TEST_ENV}" "${RUN_TEST}" "${FILE_IN_DIR}"
      )
      set_tests_properties("${FILE_IN_SOURCE_DIR}" PROPERTIES ENVIRONMENT "TEST_CTEST=1")
      if(EXISTS "${FILE}.serial")
        set_tests_properties("${FILE_IN_SOURCE_DIR}" PROPERTIES RUN_SERIAL TRUE)
      endif()
      if(ARGS_FIXTURES_REQUIRED)
        set_tests_properties("${FILE_IN_SOURCE_DIR}" PROPERTIES FIXTURES_REQUIRED "${ARGS_FIXTURES_REQUIRED}")
      endif()
    endif()

    if(RUN_BENCH_EXISTS AND NOT EXISTS "${FILE}.no_bench")
      set(MEASUREMENTS_FILE "${FILE}.measurements.jsonl")
      list(APPEND MEASUREMENTS_FILES "${MEASUREMENTS_FILE}")
      add_custom_command(
        OUTPUT "${MEASUREMENTS_FILE}"
        WORKING_DIRECTORY "${DIR}"
        COMMAND "${CMAKE_COMMAND}" -E remove -f "${MEASUREMENTS_FILE}"
        # On Windows, we can't call the file directly, hence we always use bash.
        COMMAND bash "${WITH_BENCH_ENV}" "${RUN_BENCH}" "${FILE_IN_DIR}"
      )
    endif()

    if(RUN_BENCH_EXISTS AND EXISTS "${FILE}.bolt")
      add_bolt_profile_run("${DIR}" "${FILE}.measurements.jsonl" "${RUN_BENCH}" "${FILE_IN_DIR}")
    endif()
  endforeach()

  # Combine measurements
  if(RUN_BENCH_EXISTS)
    set(MEASUREMENTS_FILE "${DIR}/measurements.jsonl")
    list(APPEND "${ARGS_BENCH}" "${MEASUREMENTS_FILE}")
    set("${ARGS_BENCH}" "${${ARGS_BENCH}}" PARENT_SCOPE)
    add_combined_measurements("${MEASUREMENTS_FILE}" "${MEASUREMENTS_FILES}")
  endif()
endfunction()

# A test directory is a directory containing a single test (or benchmark),
# alongside any additional files or subdirectories required by that test.
function(add_test_dir DIR)
  cmake_parse_arguments(ARGS "" BENCH "" ${ARGN})
  cmake_path(ABSOLUTE_PATH DIR NORMALIZE)

  check_test_bench_scripts("${DIR}")
  check_bench_argument("${DIR}" "${ARGS_BENCH}" "${RUN_BENCH_EXISTS}")

  # Add as test
  if(RUN_TEST_EXISTS)
    cmake_path(RELATIVE_PATH DIR OUTPUT_VARIABLE DIR_IN_SOURCE_DIR)
    add_test(
      NAME "${DIR_IN_SOURCE_DIR}"
      WORKING_DIRECTORY "${DIR}"
      # On Windows, we can't call the file directly, hence we always use bash.
      COMMAND bash "${WITH_TEST_ENV}" "${RUN_TEST}"
    )
    set_tests_properties("${DIR_IN_SOURCE_DIR}" PROPERTIES ENVIRONMENT "TEST_CTEST=1")
  endif()

  # Add as benchmark
  if(RUN_BENCH_EXISTS)
    set(MEASUREMENTS_FILE "${DIR}/measurements.jsonl")
    list(APPEND "${ARGS_BENCH}" "${MEASUREMENTS_FILE}")
    set("${ARGS_BENCH}" "${${ARGS_BENCH}}" PARENT_SCOPE)
    add_custom_command(
      OUTPUT "${MEASUREMENTS_FILE}"
      WORKING_DIRECTORY "${DIR}"
      COMMAND "${CMAKE_COMMAND}" -E remove -f "${MEASUREMENTS_FILE}"
      # On Windows, we can't call the file directly, hence we always use bash.
      COMMAND bash "${WITH_BENCH_ENV}" "${RUN_BENCH}"
    )
    if(EXISTS "${DIR}/bolt")
      add_bolt_profile_run("${DIR}" "${MEASUREMENTS_FILE}" "${RUN_BENCH}")
    endif()
  endif()
endfunction()

function(add_dir_of_test_dirs DIR)
  cmake_parse_arguments(ARGS "" "" EXCEPT ${ARGN})
  cmake_path(ABSOLUTE_PATH DIR NORMALIZE)

  glob_except(TEST_DIRS "${DIR}" "*" EXCEPT "${ARGS_EXCEPT}")
  foreach(TEST_DIR IN LISTS TEST_DIRS)
    if(IS_DIRECTORY "${TEST_DIR}")
      add_test_dir("${TEST_DIR}")
    endif()
  endforeach()
endfunction()

# Build the header snapshots reused by the elab* piles. Run as a CTest setup
# fixture (not in `ALL`) so it runs only after `lean` is built, never blocking
# `make`. The script itself skips the rebuild unless `lean` is newer than the
# snapshots, keeping single-test runs cheap.
if(LEAN_HEADER_SNAPSHOTS)
  add_test(
    NAME build_lean_header_snapshots.sh
    COMMAND bash "${WITH_TEST_ENV}" "${CMAKE_CURRENT_SOURCE_DIR}/build_lean_header_snapshots.sh"
  )
  set_tests_properties(build_lean_header_snapshots.sh PROPERTIES FIXTURES_SETUP lean_header_snapshot)
  set(ELAB_FIXTURES FIXTURES_REQUIRED lean_header_snapshot)
endif()

# Benchmarks are split into two parts which should be roughly equal in total runtime.
# In radar, each part is run on a different runner.
set(PART1 "")
set(PART2 "")

##########################
## Tests and benchmarks ##
##########################

# Create a lake test for each test and examples subdirectory of `lake`
# which contains a `test.sh` file, excluding the following test(s):
# bootstrap: too slow
# toolchain: requires elan to download toolchain
# online: downloads remote repositories
# samply: requires advanced permissions
option(LAKE_CI "Enable full Lake test suite (use `lake-ci` label on PRs)" OFF)
set(
  LAKE_TEST_GLOBS
  "${LEAN_SOURCE_DIR}/../tests/lake/examples/test.sh"
  "${LEAN_SOURCE_DIR}/../tests/lake/tests/test.sh"
)
# Witth `lake-ci`, add extra tests that otherwise rarely need exercising
if(LAKE_CI)
  list(APPEND LAKE_TEST_GLOBS "${LEAN_SOURCE_DIR}/../tests/lake/extra/test.sh")
endif()
file(GLOB_RECURSE LEANLAKETESTS ${LAKE_TEST_GLOBS})
foreach(T ${LEANLAKETESTS})
  if(NOT T MATCHES ".*(lake-packages|bootstrap|toolchain|online|/samply/).*")
    get_filename_component(T_DIR ${T} DIRECTORY)
    get_filename_component(DIR_NAME ${T_DIR} NAME)
    cmake_path(RELATIVE_PATH T BASE_DIRECTORY ${LEAN_SOURCE_DIR}/.. OUTPUT_VARIABLE T_PATH)
    add_test(
      NAME "${T_PATH}"
      WORKING_DIRECTORY "${T_DIR}"
      COMMAND
        bash -c
        "
               set -eu
               export ${TEST_VARS}
               LAKE=lake ./test.sh"
    )
  endif()
endforeach(T)

# The bundled checkers `con-leche` and `con-ron` pin definitions that `Init` may change, so the
# tests running them are labelled `noncritical`: CI runs them in a step that may fail.
# `check-paranoid` runs them in a part of its own, registered as a second test.
set_tests_properties(
  "tests/lake/tests/check-paranoid/test.sh"
  PROPERTIES ENVIRONMENT "CHECK_PARANOID_PART=stubs" RESOURCE_LOCK check-paranoid
)
add_test(
  NAME "tests/lake/tests/check-paranoid/bundled"
  WORKING_DIRECTORY "${LEAN_SOURCE_DIR}/../tests/lake/tests/check-paranoid"
  COMMAND
    bash -c
    "
           set -eu
           export ${TEST_VARS}
           LAKE=lake ./test.sh"
)
set_tests_properties(
  "tests/lake/tests/check-paranoid/bundled"
  PROPERTIES
    ENVIRONMENT "CHECK_PARANOID_PART=bundled"
    RESOURCE_LOCK check-paranoid
    LABELS noncritical
)

# Lint test suite and parts of the repository.
add_test(NAME lint.py COMMAND python3 lint.py WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}")

add_test_pile(../doc/examples *.lean)
add_test_pile(async/compile *.lean BENCH PART2)
add_test_pile(async/compile_bench *.lean BENCH PART2)
add_test_pile(
  async/elab
  *.lean
  EXCEPT
    async_select_channel.lean # Flaky
    sync_mutex.lean # Flaky
    ${ELAB_FIXTURES}
)
add_test_pile(compile *.lean BENCH PART2)
add_test_pile(deprecated/elab *.lean)
add_test_pile(compile_bench *.lean BENCH PART2)
add_test_pile(docparse *.txt)
add_test_pile(elab *.lean ${ELAB_FIXTURES})
add_test_pile(elab_bench *.lean BENCH PART1 ${ELAB_FIXTURES})
add_test_pile(elab_fail *.lean ${ELAB_FIXTURES})
add_test_pile(fmt *.lean)
add_test_pile(misc *.sh)
add_test_pile(misc_bench *.sh BENCH PART2)
if(WIN32)
  # Uses a shell script as the file worker.
  set(SERVER_EXCEPT EXCEPT closed_stdout_worker.lean)
endif()
add_test_pile(server *.lean ${SERVER_EXCEPT})
add_test_pile(server_interactive *.lean)

add_test_dir(markdown_conformance)
add_test_dir(../doc/examples/compiler)
add_test_dir(bench/build BENCH PART1)
add_test_dir(bench/completion BENCH PART2)
add_test_dir(bench/vcgen BENCH PART2)
add_test_dir(bench/size BENCH PART1)
add_test_dir(lake_bench/inundation BENCH PART2)
add_test_dir(verif)
set_tests_properties(verif PROPERTIES SKIP_RETURN_CODE 77)

add_dir_of_test_dirs(misc_dir)
add_dir_of_test_dirs(
  pkg
  EXCEPT
    signal # Flaky
    test_extern # Flaky
    user_ext # Test started being nondeterministic
)
set_tests_properties(pkg/con-leche pkg/con-ron PROPERTIES LABELS noncritical)

#######################
## Benchmark targets ##
#######################

set(BENCH_MEASUREMENTS_PART1 "${CMAKE_CURRENT_SOURCE_DIR}/part1.measurements.jsonl")
set(BENCH_MEASUREMENTS_PART2 "${CMAKE_CURRENT_SOURCE_DIR}/part2.measurements.jsonl")
set(BENCH_MEASUREMENTS "${CMAKE_CURRENT_SOURCE_DIR}/measurements.jsonl")

add_combined_measurements("${BENCH_MEASUREMENTS_PART1}" "${PART1}")
add_combined_measurements("${BENCH_MEASUREMENTS_PART2}" "${PART2}")
add_combined_measurements("${BENCH_MEASUREMENTS}" "${BENCH_MEASUREMENTS_PART1}" "${BENCH_MEASUREMENTS_PART2}")

add_custom_target(bench-part1 DEPENDS lean "${BENCH_MEASUREMENTS_PART1}" COMMENT "Run benchmarks (part 1)")
add_custom_target(bench-part2 DEPENDS lean "${BENCH_MEASUREMENTS_PART2}" COMMENT "Run benchmarks (part 2)")
add_custom_target(bench DEPENDS lean "${BENCH_MEASUREMENTS}" COMMENT "Run all benchmarks")

if(LEAN_BOLT)
  get_property(BOLT_PROFILE_RUNS GLOBAL PROPERTY BOLT_PROFILE_RUNS)
  if(NOT BOLT_PROFILE_RUNS)
    message(FATAL_ERROR "LEAN_BOLT is set but no benchmark is marked with a `.bolt` file")
  endif()
  list(JOIN BOLT_PROFILE_RUNS "\n" BOLT_PROFILE_RUNS)
  set(BOLT_PROFILE_DRIVER "${CMAKE_CURRENT_BINARY_DIR}/bolt_profile.sh")
  file(WRITE "${BOLT_PROFILE_DRIVER}" "set -e\n${BOLT_PROFILE_RUNS}\n")
  add_custom_target(
    bolt-profile
    DEPENDS lean
    COMMAND "${CMAKE_COMMAND}" -E rm -rf "${BOLT_PROFILE_DIR}"
    COMMAND "${CMAKE_COMMAND}" -E make_directory "${BOLT_PROFILE_DIR}"
    COMMAND "${PERF}" record -q -e cycles:u -j any,u -c 100003 -o "${BOLT_PROFILE_DIR}/bench.perf.data" -- bash "${BOLT_PROFILE_DRIVER}"
    COMMENT "Record the BOLT profile"
    VERBATIM
  )
  # Benchmark the optimized library that is shipped
  add_dependencies(bench-part1 bolt)
  add_dependencies(bench-part2 bolt)
  add_dependencies(bench bolt)
endif()
