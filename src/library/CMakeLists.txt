# Temporary, for the CI check on Windows: show what CMake knows about the C compiler.
message(STATUS "SQLite check: C compiler ${CMAKE_C_COMPILER}")
message(STATUS "SQLite check: default include directories of C: ${CMAKE_C_IMPLICIT_INCLUDE_DIRECTORIES}")
message(STATUS "SQLite check: default include directories of C++: ${CMAKE_CXX_IMPLICIT_INCLUDE_DIRECTORIES}")
message(STATUS "SQLite check: include directory of the stage: ${LEAN_BINARY_DIR}/include")
add_library(
  library
  OBJECT
  expr_lt.cpp
  constants.cpp
  module.cpp
  dynlib.cpp
  util.cpp
  print.cpp
  init_module.cpp
  profiling.cpp
  time_task.cpp
  formatter.cpp
  elab_environment.cpp
  init_attribute.cpp
  const_cache.cpp
  llvm.cpp
  ir_interpreter.cpp
  instantiate_mvars.cpp
  sqlite.c
)

# `sqlite.c` includes the SQLite amalgamation, which the top-level build fetches. It is C, so it
# gets none of the C++ flags of the other objects.
set(LEAN_SQLITE_DIR "${LEAN_BINARY_DIR}/../sqlite" CACHE PATH "Directory of the SQLite amalgamation")
# For a C compiler that does not find its headers without help. The top-level build passes the
# option to all stages after stage 0.
set(LEAN_SQLITE_C_FLAGS "" CACHE STRING "Extra C compiler flags for the SQLite binding")
set_target_properties(library PROPERTIES POSITION_INDEPENDENT_CODE ON C_VISIBILITY_PRESET hidden)
# No `SQLITE_DEBUG` in builds with assertions: with it, the FTS5 part of the amalgamation declares an
# `extern` variable, which does not compile with the `static` API of `sqlite.c`.
set(SQLITE_C_OPTIONS "-DLEAN_EXPORTING")
# The sanitizer builds (`CMakePresets.json`) set their flags only for C++.
string(REGEX MATCHALL "-fsanitize=[^ ]+" SQLITE_SANITIZE_FLAGS "${CMAKE_CXX_FLAGS}")
foreach(flag ${SQLITE_SANITIZE_FLAGS})
  string(APPEND SQLITE_C_OPTIONS " ${flag}")
endforeach()
if(CMAKE_SYSTEM_NAME MATCHES "Windows")
  string(APPEND SQLITE_C_OPTIONS " -DWIN32_LEAN_AND_MEAN")
elseif(CMAKE_SYSTEM_NAME MATCHES "Emscripten")
  string(APPEND SQLITE_C_OPTIONS " ${EMSCRIPTEN_SETTINGS}")
endif()
separate_arguments(SQLITE_C_OPTIONS)
# CMake leaves a default include directory of the C compiler out of the include paths. On Windows,
# the header directory of stage 1 is one for the copy of clang in `stage1/bin`, but a sysroot in
# `LEAN_SQLITE_C_FLAGS` takes it out of the search again. A plain option stays.
list(APPEND SQLITE_C_OPTIONS "-I${LEAN_BINARY_DIR}/include")
set_source_files_properties(
  sqlite.c
  PROPERTIES
    INCLUDE_DIRECTORIES "${LEAN_SQLITE_DIR}"
    COMPILE_OPTIONS "${SQLITE_C_OPTIONS}"
    # One string, because `COMPILE_OPTIONS` drops an argument that occurs a second time.
    COMPILE_FLAGS "${LEAN_SQLITE_C_FLAGS}"
)
