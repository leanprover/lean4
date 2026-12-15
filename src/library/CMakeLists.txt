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

set_source_files_properties(jit/stencils.c PROPERTIES COMPILE_DEFINITIONS JIT_INTERP COMPILE_OPTIONS "-O2;-fomit-frame-pointer")
