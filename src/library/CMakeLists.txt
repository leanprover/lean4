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

# the platforms of `LEAN_BC_SUPPORTED` (see `bytecode/platform.h`) are among these
if(CMAKE_SYSTEM_NAME STREQUAL "Linux" AND CMAKE_SYSTEM_PROCESSOR STREQUAL "x86_64" AND CMAKE_CXX_COMPILER_ID MATCHES "Clang")
  add_custom_command(
    OUTPUT ${CMAKE_BINARY_DIR}/library/bytecode/ext_fns.h
    COMMAND
      ${CMAKE_COMMAND} -DCXX=${CMAKE_CXX_COMPILER} "-DFLAGS=${CMAKE_CXX_FLAGS}"
      -DLEAN_H=${CMAKE_SOURCE_DIR}/include/lean/lean.h -DINCLUDE=${CMAKE_BINARY_DIR}/include
      -DOUT=${CMAKE_BINARY_DIR}/library/bytecode/ext_fns.h -P ${CMAKE_CURRENT_SOURCE_DIR}/bytecode/ext_fns.cmake
    DEPENDS ${CMAKE_SOURCE_DIR}/include/lean/lean.h bytecode/ext_fns.cmake
    VERBATIM
  )
  target_sources(library PRIVATE ${CMAKE_BINARY_DIR}/library/bytecode/ext_fns.h)
endif()

# the handlers of the bytecode interpreter: `-fomit-frame-pointer` keeps them free of stack frames
set_source_files_properties(bytecode/handlers.cpp PROPERTIES COMPILE_OPTIONS "-O2;-fomit-frame-pointer;-Wno-unused-parameter")
