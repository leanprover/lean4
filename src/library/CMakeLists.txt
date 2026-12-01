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
set(SQLITE_C_OPTIONS "-DLEAN_EXPORTING")
if(CMAKE_BUILD_TYPE MATCHES "^(Debug|RelWithAssert)$")
  # The internal assertions of SQLite, as `LEAN_DEBUG` turns on those of Lean.
  string(APPEND SQLITE_C_OPTIONS " -DSQLITE_DEBUG")
endif()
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
set_source_files_properties(
  sqlite.c
  PROPERTIES
    INCLUDE_DIRECTORIES "${LEAN_SQLITE_DIR}"
    COMPILE_OPTIONS "${SQLITE_C_OPTIONS}"
    # One string, because `COMPILE_OPTIONS` drops an argument that occurs a second time.
    COMPILE_FLAGS "${LEAN_SQLITE_C_FLAGS}"
)
