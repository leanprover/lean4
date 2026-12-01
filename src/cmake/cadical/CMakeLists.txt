cmake_minimum_required(VERSION 3.21)
# Builds cadical from the source checkout at `CADICAL_SOURCE_DIR`; driven by the cadical
# `ExternalProject_Add` in the top-level `CMakeLists.txt`, which supplies compiler and flags.
project(cadical CXX)

set(CADICAL_SOURCE_DIR "" CACHE PATH "cadical source checkout")
set(CADICAL_OUTPUT_DIR "" CACHE PATH "Directory to place `cadical` and `libcadical.a` in")
set(CADICAL_BUILD_RPATH "" CACHE STRING "Build RPATH of the cadical executable")

file(GLOB CADICAL_CXX_SRCS CONFIGURE_DEPENDS "${CADICAL_SOURCE_DIR}/src/*.cpp")
list(FILTER CADICAL_CXX_SRCS EXCLUDE REGEX "/mobical[^/]*\\.cpp$")
# `cadical.cpp` provides the command line application's `main`
set(CADICAL_MAIN "${CADICAL_SOURCE_DIR}/src/cadical.cpp")
list(REMOVE_ITEM CADICAL_CXX_SRCS "${CADICAL_MAIN}")
file(GLOB CADICAL_C_SRCS CONFIGURE_DEPENDS "${CADICAL_SOURCE_DIR}/src/*.c")

# Like upstream's makefile, C files are built by the C++ compiler driver in C mode, so that the
# compiler and flags (sysroot etc.) passed for cadical apply to them as well.
set_source_files_properties(${CADICAL_C_SRCS} PROPERTIES LANGUAGE CXX COMPILE_OPTIONS "-x;c")
set_source_files_properties(${CADICAL_CXX_SRCS} ${CADICAL_MAIN} PROPERTIES COMPILE_OPTIONS "-std=c++11")

add_library(cadical_objs OBJECT ${CADICAL_CXX_SRCS} ${CADICAL_C_SRCS})

add_library(cadical_lib STATIC $<TARGET_OBJECTS:cadical_objs>)
add_executable(cadical_exe ${CADICAL_MAIN} $<TARGET_OBJECTS:cadical_objs>)
set_target_properties(
  cadical_lib
  cadical_exe
  PROPERTIES
    OUTPUT_NAME cadical
    ARCHIVE_OUTPUT_DIRECTORY "${CADICAL_OUTPUT_DIR}"
    RUNTIME_OUTPUT_DIRECTORY "${CADICAL_OUTPUT_DIR}"
    LINKER_LANGUAGE CXX
)
if(CADICAL_BUILD_RPATH)
  set_target_properties(cadical_exe PROPERTIES BUILD_RPATH "${CADICAL_BUILD_RPATH}")
endif()

foreach(target cadical_objs cadical_exe)
  target_compile_options(${target} PRIVATE -O3)
  target_compile_definitions(${target} PRIVATE NDEBUG NBUILD)
endforeach()
