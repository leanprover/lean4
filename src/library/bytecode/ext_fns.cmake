# Writes `OUT`, the definition of `BC_EXT_FNS(X)`: `X(f)` for each `static inline` function `f` of
# `lean.h` with at most 12 parameters whose parameters and result are pointers, integers other than
# `bool`, or floating-point numbers. The result can also be `void`. `CXX` preprocesses `LEAN_H` as
# C++ with the flags `FLAGS` and the headers of `INCLUDE`.
# usage: cmake -DCXX=<c++ compiler> -DFLAGS=<flags> -DLEAN_H=<lean.h> -DINCLUDE=<dir of lean/config.h>
#   -DOUT=<file> -P ext_fns.cmake
separate_arguments(flags UNIX_COMMAND "${FLAGS}")
execute_process(
  COMMAND "${CXX}" ${flags} -x c++ -E -P -Wno-pragma-once-outside-header -DNDEBUG -I "${INCLUDE}" "${LEAN_H}"
  OUTPUT_VARIABLE src
  COMMAND_ERROR_IS_FATAL ANY
)
# `;`, `[` and `]` would split or join CMake lists; prototypes contain none of them
string(REGEX REPLACE "[][;]" " " src "${src}")
string(REGEX REPLACE "__attribute__ *\\(\\(([^()]|\\([^()]*\\))*\\)\\)" " " src "${src}")
string(REGEX REPLACE "[ \t\r\n]+" " " src "${src}")
string(REGEX MATCHALL "static inline [A-Za-z_0-9 *]*lean_[A-Za-z_0-9]* ?\\([^)]*\\) ?{" protos "${src}")

set(int_types
  lean_obj_arg b_lean_obj_arg u_lean_obj_arg lean_obj_res b_lean_obj_res uint8_t uint16_t uint32_t
  uint64_t size_t unsigned "unsigned int" int8_t int16_t int32_t int64_t int char uint8
  ptrdiff_t intptr_t uintptr_t)
# `kind` is `void`, `float`, `int` or empty for any other type `t`
function(classify t kind)
  string(REGEX REPLACE " *\\* *" " * " t " ${t} ")
  string(REGEX REPLACE " (const|static|inline) " " " t "${t}")
  string(REGEX REPLACE " \\* " " *" t "${t}")
  string(REGEX REPLACE "  +" " " t "${t}")
  string(STRIP "${t}" t)
  if(t STREQUAL "void")
    set(${kind} void PARENT_SCOPE)
  elseif(t STREQUAL "double" OR t STREQUAL "float")
    set(${kind} float PARENT_SCOPE)
  elseif(t MATCHES "\\*" OR t IN_LIST int_types)
    set(${kind} int PARENT_SCOPE)
  else()
    set(${kind} "" PARENT_SCOPE)
  endif()
endfunction()

set(fns "")
foreach(p IN LISTS protos)
  string(REGEX REPLACE "^static inline (.*[^A-Za-z_0-9])(lean_[A-Za-z_0-9]*) ?\\(([^)]*)\\) ?{$" "\\2" name "${p}")
  string(REGEX REPLACE "^static inline (.*[^A-Za-z_0-9])(lean_[A-Za-z_0-9]*) ?\\(([^)]*)\\) ?{$" "\\1" ret "${p}")
  string(REGEX REPLACE "^static inline (.*[^A-Za-z_0-9])(lean_[A-Za-z_0-9]*) ?\\(([^)]*)\\) ?{$" "\\3" params "${p}")
  if(name IN_LIST fns)
    continue()
  endif()
  classify("${ret}" kind)
  if(kind STREQUAL "")
    continue()
  endif()
  string(STRIP "${params}" params)
  set(ok TRUE)
  if(NOT (params STREQUAL "" OR params STREQUAL "void"))
    string(REPLACE "," ";" params "${params}")
    list(LENGTH params n)
    if(n GREATER 12)
      set(ok FALSE)
    endif()
    foreach(q IN LISTS params)
      # a parameter is a type followed by a name
      if(NOT q MATCHES "^(.*[^A-Za-z_0-9])[A-Za-z_][A-Za-z_0-9]* *$")
        set(ok FALSE)
        break()
      endif()
      classify("${CMAKE_MATCH_1}" k)
      if(k STREQUAL "" OR k STREQUAL "void")
        set(ok FALSE)
        break()
      endif()
    endforeach()
  endif()
  if(ok)
    list(APPEND fns "${name}")
  endif()
endforeach()

set(text "#define BC_EXT_FNS(X)")
foreach(f IN LISTS fns)
  string(APPEND text " \\\n    X(${f})")
endforeach()
file(WRITE "${OUT}" "${text}\n")
