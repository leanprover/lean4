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
  bytecode/handlers.cpp
  instantiate_mvars.cpp
)

# the handlers of the bytecode interpreter: `-fomit-frame-pointer` keeps them free of stack frames
set_source_files_properties(bytecode/handlers.cpp PROPERTIES COMPILE_OPTIONS "-O2;-fomit-frame-pointer;-Wno-unused-parameter")
