# Unit test for `lean::object_compactor::hash_object`, checking that every byte (including the
# final word for all seven `9 <= sz % 16 <= 15` size residues) affects the 64-bit hash on both the
# 128-bit `hash_mum` path and the portable fallback path.
cat > "$TMP_DIR/test.cpp" <<'EOF'
#ifdef LEAN_COMPACT_TEST_NO_INT128
#undef __SIZEOF_INT128__
#endif

#include <cstdint>
#include <cstring>
#include "runtime/compact.h"

static int check_all_sizes() {
    alignas(sizeof(void*)) char a[144];
    alignas(sizeof(void*)) char b[144];

    for (size_t sz = 1; sz <= 136; ++sz) {
        std::memset(a, 0, sizeof(a));
        for (size_t i = 0; i < sz; ++i) {
            a[i] = static_cast<char>((i * 131u + sz * 17u + 1u) & 0xffu);
        }
        uint64_t ha = lean::object_compactor::hash_object(a, sz);

        // Flipping any bit in `[0, sz)` — in particular in the final `sizeof(void*)` word for
        // `sz % 16` in `9..15` (such as 1..7-byte `ByteArray`s at `sz = 25..31` and 8..14-byte
        // `String`s at `sz = 41..47`) — must change the hash.
        for (size_t pos = 0; pos < sz; ++pos) {
            for (unsigned bit = 0; bit < 8; ++bit) {
                std::memcpy(b, a, sizeof(a));
                b[pos] = static_cast<char>(static_cast<uint8_t>(b[pos]) ^ (1u << bit));
                uint64_t hb = lean::object_compactor::hash_object(b, sz);
                if (ha == hb) {
                    return 1;
                }
            }
        }

        // Identical zero-padded bytes with a different logical byte length `sz` vs `sz + 1`
        // must also hash differently.
        std::memset(b, 0, sizeof(b));
        std::memcpy(b, a, sz);
        if (ha == lean::object_compactor::hash_object(b, sz + 1)) {
            return 2;
        }
    }

    // Explicit compacted `ByteArray` (`24 + k`, `k = 1..7`, residues `9..15`) and `String`
    // (`32 + k`, `k = 9..15`, residues `9..15`) layouts differing only in their last payload byte.
    for (size_t base : {size_t(24), size_t(32)}) {
        size_t first_k = base == 24 ? 1 : 9;
        size_t last_k  = base == 24 ? 7 : 15;
        for (size_t k = first_k; k <= last_k; ++k) {
            size_t sz = base + k;
            std::memset(a, 0, sizeof(a));
            std::memset(b, 0, sizeof(b));
            // Shared header + prefix words
            for (size_t i = 0; i < sz - 1; ++i) {
                a[i] = b[i] = static_cast<char>(0x41 + (i % 26));
            }
            a[sz - 1] = 0x01;
            b[sz - 1] = 0x02;
            if (lean::object_compactor::hash_object(a, sz) ==
                lean::object_compactor::hash_object(b, sz)) {
                return 3;
            }
        }
    }

    return 0;
}

int main() {
    return check_all_sizes();
}
EOF

read -ra CXX_ARGS <<< "$CXX"
run "${CXX_ARGS[@]}" -std=c++20 \
  -I"$SRC_DIR" -I"$SRC_DIR/include" -I"$BUILD_DIR/include" \
  "$TMP_DIR/test.cpp" -o "$TMP_DIR/test_default"
run "$TMP_DIR/test_default"

run "${CXX_ARGS[@]}" -std=c++20 -DLEAN_COMPACT_TEST_NO_INT128 \
  -I"$SRC_DIR" -I"$SRC_DIR/include" -I"$BUILD_DIR/include" \
  "$TMP_DIR/test.cpp" -o "$TMP_DIR/test_portable"
run "$TMP_DIR/test_portable"
