# The shadow memory of AddressSanitizer takes a part of the range of base addresses
if [[ "$(leanc --print-cflags)" == *-fsanitize=* ]]; then TEST_ARGS=(sanitizer); fi
