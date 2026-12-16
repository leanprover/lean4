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
  jit/stencils.c
  instantiate_mvars.cpp
)

# `stencils.c` is the only C file here. In release builds `CMAKE_C_COMPILER` is the bundled `clang`,
# whose resource headers are installed later, so take the system and resource headers from the C++
# compiler.
execute_process(COMMAND ${CMAKE_CXX_COMPILER} -print-resource-dir OUTPUT_VARIABLE JIT_RESOURCE_DIR
  OUTPUT_STRIP_TRAILING_WHITESPACE ERROR_QUIET)
separate_arguments(JIT_CXX_FLAGS UNIX_COMMAND "${CMAKE_CXX_FLAGS}")
set(JIT_C_OPTIONS -O2 -fomit-frame-pointer)
set(JIT_KEEP_NEXT FALSE)
foreach(flag IN LISTS JIT_CXX_FLAGS)
  if(JIT_KEEP_NEXT)
    list(APPEND JIT_C_OPTIONS ${flag})
    set(JIT_KEEP_NEXT FALSE)
  elseif(flag MATCHES "^(--sysroot|-isystem|-idirafter)$")
    list(APPEND JIT_C_OPTIONS ${flag})
    set(JIT_KEEP_NEXT TRUE)
  elseif(flag MATCHES "^(--sysroot=|-isystem.|-idirafter.)")
    list(APPEND JIT_C_OPTIONS ${flag})
  endif()
endforeach()
if(JIT_RESOURCE_DIR)
  list(APPEND JIT_C_OPTIONS -isystem ${JIT_RESOURCE_DIR}/include)
endif()
set_source_files_properties(jit/stencils.c PROPERTIES COMPILE_DEFINITIONS JIT_INTERP COMPILE_OPTIONS "${JIT_C_OPTIONS}")
