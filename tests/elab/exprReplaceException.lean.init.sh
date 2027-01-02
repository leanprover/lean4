# The interpreted callback throws a C++ exception on purpose. The interpreter cannot release the
# objects owned by the frames the exception abandons, so LSan would report them.
export ASAN_OPTIONS=detect_leaks=0
