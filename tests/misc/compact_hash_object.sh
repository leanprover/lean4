# Unit test for `lean_compact_hash_object`, checking that every byte (including the final word for
# all seven `9 <= sz % 16 <= 15` size residues) affects the 64-bit hash on both the 128-bit
# `lean_compact_hash_mum` path and the portable fallback path.
cat > "$TMP_DIR/test.c" <<'EOF'
#ifdef LEAN_COMPACT_TEST_NO_INT128
#undef __SIZEOF_INT128__
#endif

#include LEAN_COMPACT_HASH_HEADER

static void zero_buf(char * dst, size_t n) {
    for (size_t i = 0; i < n; ++i) dst[i] = 0;
}

static void copy_buf(char * dst, char const * src, size_t n) {
    for (size_t i = 0; i < n; ++i) dst[i] = src[i];
}

static int check_all_sizes(void) {
    _Alignas(sizeof(void*)) char a[144];
    _Alignas(sizeof(void*)) char b[144];

    for (size_t sz = 1; sz <= 136; ++sz) {
        zero_buf(a, sizeof(a));
        for (size_t i = 0; i < sz; ++i) {
            a[i] = (char)((i * 131u + sz * 17u + 1u) & 0xffu);
        }
        uint64_t ha = lean_compact_hash_object(a, sz);

        /* Flipping any bit in `[0, sz)` — in particular in the final `sizeof(void*)` word for
           `sz % 16` in `9..15` (such as 1..7-byte `ByteArray`s at `sz = 25..31` and 8..14-byte
           `String`s at `sz = 41..47`) — must change the hash. */
        for (size_t pos = 0; pos < sz; ++pos) {
            for (unsigned bit = 0; bit < 8; ++bit) {
                copy_buf(b, a, sizeof(a));
                b[pos] = (char)((uint8_t)b[pos] ^ (uint8_t)(1u << bit));
                uint64_t hb = lean_compact_hash_object(b, sz);
                if (ha == hb) {
                    return 1;
                }
            }
        }

        /* Identical zero-padded bytes with a different logical byte length `sz` vs `sz + 1`
           must also hash differently. */
        zero_buf(b, sizeof(b));
        copy_buf(b, a, sz);
        if (ha == lean_compact_hash_object(b, sz + 1)) {
            return 2;
        }
    }

    /* Explicit compacted `ByteArray` (`24 + k`, `k = 1..7`, residues `9..15`) and `String`
       (`32 + k`, `k = 9..15`, residues `9..15`) layouts differing only in their last payload byte. */
    size_t bases[2] = {24, 32};
    for (unsigned bi = 0; bi < 2; ++bi) {
        size_t base    = bases[bi];
        size_t first_k = base == 24 ? 1 : 9;
        size_t last_k  = base == 24 ? 7 : 15;
        for (size_t k = first_k; k <= last_k; ++k) {
            size_t sz = base + k;
            zero_buf(a, sizeof(a));
            zero_buf(b, sizeof(b));
            for (size_t i = 0; i < sz - 1; ++i) {
                a[i] = b[i] = (char)(0x41 + (i % 26));
            }
            a[sz - 1] = 0x01;
            b[sz - 1] = 0x02;
            if (lean_compact_hash_object(a, sz) == lean_compact_hash_object(b, sz)) {
                return 3;
            }
        }
    }

    return 0;
}

int main(void) {
    return check_all_sizes();
}
EOF

read -ra LEANC_ARGS <<< "$LEANC_OPTS"
run leanc "-DLEAN_COMPACT_HASH_HEADER=\"$SRC_DIR/runtime/compact_hash.h\"" \
  "${LEANC_ARGS[@]}" -std=c11 \
  "$TMP_DIR/test.c" -o "$TMP_DIR/test_default"
run "$TMP_DIR/test_default"

run leanc "-DLEAN_COMPACT_HASH_HEADER=\"$SRC_DIR/runtime/compact_hash.h\"" \
  -DLEAN_COMPACT_TEST_NO_INT128 \
  "${LEANC_ARGS[@]}" -std=c11 \
  "$TMP_DIR/test.c" -o "$TMP_DIR/test_portable"
run "$TMP_DIR/test_portable"
