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
  ${CMAKE_BINARY_DIR}/library/bytecode/ext_fns.h
  instantiate_mvars.cpp
)

add_custom_command(
  OUTPUT ${CMAKE_BINARY_DIR}/library/bytecode/ext_fns.h
  COMMAND
    ${CMAKE_COMMAND} -DCC=${CMAKE_C_COMPILER} -DLEAN_H=${CMAKE_SOURCE_DIR}/include/lean/lean.h
    -DINCLUDE=${CMAKE_BINARY_DIR}/include -DOUT=${CMAKE_BINARY_DIR}/library/bytecode/ext_fns.h -P
    ${CMAKE_CURRENT_SOURCE_DIR}/bytecode/ext_fns.cmake
  DEPENDS ${CMAKE_SOURCE_DIR}/include/lean/lean.h bytecode/ext_fns.cmake
)

# the handlers of the bytecode interpreter: `-fomit-frame-pointer` keeps them free of stack frames
set_source_files_properties(bytecode/handlers.cpp PROPERTIES COMPILE_OPTIONS "-O2;-fomit-frame-pointer;-Wno-unused-parameter")
