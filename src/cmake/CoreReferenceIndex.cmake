# Writes the base file of the reference index of the language server for a core library directory,
# `LIB_DIR/lean-index/core.db`, from the module artifacts (`.ilean` files) in `LIB_DIR`.
#
# The install of a toolchain runs this script for the installed library directory. The script then
# removes the artifacts, because the base file holds their data.
#
# The test suite runs it with `KEEP_ARTIFACTS` for the library directory of a development build, so
# that the language servers of the tests do not index the core modules in each new workspace. The
# script then keeps the artifacts, and it does nothing if the base file is newer than each
# artifact. Without a run of the tests, a development build has no base file, and its language
# server indexes the artifacts itself.
#
# Arguments: `LEAN` (the `lean` executable of the build), `LIB_DIR` (`lib/lean` of the installed
# toolchain or of the build), `SOURCE_DIR` (the `src` directory), `LIST_FILE` (a file for the list
# of artifacts, outside the installed toolchain), and optionally `KEEP_ARTIFACTS`.
file(GLOB_RECURSE found LIST_DIRECTORIES false "${LIB_DIR}/*.ilean")
# The build does not delete the artifacts of a module that it no longer has, so only the artifacts
# with a source file count. Lake has its sources in `lake/`.
set(artifacts "")
foreach(artifact IN LISTS found)
  file(RELATIVE_PATH rel "${LIB_DIR}" "${artifact}")
  string(REGEX REPLACE "\\.ilean$" ".lean" source "${rel}")
  if(EXISTS "${SOURCE_DIR}/${source}" OR EXISTS "${SOURCE_DIR}/lake/${source}")
    list(APPEND artifacts "${artifact}")
  endif()
endforeach()
if(NOT artifacts)
  # An empty base file would hide that the toolchain has no reference index for core.
  message(FATAL_ERROR "no module artifact with a source file in ${LIB_DIR}")
endif()
list(JOIN artifacts "\n" content)
file(WRITE "${LIST_FILE}" "${content}\n")
set(out "${LIB_DIR}/lean-index/core.db")
if(KEEP_ARTIFACTS AND EXISTS "${out}")
  set(is_current TRUE)
  foreach(artifact IN LISTS artifacts)
    if("${artifact}" IS_NEWER_THAN "${out}")
      set(is_current FALSE)
      break()
    endif()
  endforeach()
  if(is_current)
    return()
  endif()
endif()
file(MAKE_DIRECTORY "${LIB_DIR}/lean-index")
# The temporary files of a killed run of `lean --ilean-index`, which a package made from this
# directory would ship.
file(GLOB leftovers "${LIB_DIR}/lean-index/core.db.tmp.*")
if(leftovers)
  file(REMOVE ${leftovers})
endif()
execute_process(COMMAND "${LEAN}" --ilean-index "${out}" "${LIST_FILE}" RESULT_VARIABLE result)
file(REMOVE "${LIST_FILE}")
if(result EQUAL 2)
  # The previous stage wrote the artifacts in another format, until an update of stage0. The
  # toolchain then ships the artifacts. Its language server cannot read them either, so it has no
  # reference index for core.
  file(REMOVE "${out}")
  message(WARNING "${out} is not written: the module artifacts have another format than this "
    "lean, so no reference index for core ships until stage0 is updated")
elseif(NOT result EQUAL 0)
  message(FATAL_ERROR "writing ${out} failed")
elseif(NOT KEEP_ARTIFACTS)
  file(REMOVE ${found})
endif()
