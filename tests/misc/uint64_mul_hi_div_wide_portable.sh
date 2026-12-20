cat > "$TMP_DIR/test.c" <<'EOF'
#if defined(__SIZEOF_INT128__)
#define LEAN_TEST_HAS_UINT128
#undef __SIZEOF_INT128__
#endif
#include LEAN_TEST_HEADER

#include <stdint.h>

#if defined(LEAN_TEST_HAS_UINT128)
static int check(uint64_t a, uint64_t b, uint64_t d) {
    uint64_t hi = (uint64_t)(((unsigned __int128)a * (unsigned __int128)b) >> 64);
    uint64_t q = d == 0 ? 0 : (uint64_t)((((unsigned __int128)a << 64) | b) / d);
    return lean_uint64_mul_hi(a, b) == hi && lean_uint64_div_wide(a, b, d) == q;
}
#endif

/* Fixed vectors with precomputed answers. These run on every compiler, so the fallbacks are still
   checked on a platform that has no 128-bit type and therefore no oracle to compare against. */
static int check_fixed(void) {
    if (lean_uint64_mul_hi(UINT64_C(0), UINT64_C(0)) != UINT64_C(0)) return 0;
    if (lean_uint64_mul_hi(UINT64_MAX, UINT64_MAX) != UINT64_C(18446744073709551614)) return 0;
    if (lean_uint64_mul_hi(UINT64_MAX, UINT64_C(2)) != UINT64_C(1)) return 0;
    if (lean_uint64_mul_hi(UINT64_C(4294967296), UINT64_C(4294967296)) != UINT64_C(1)) return 0;
    if (lean_uint64_mul_hi(UINT64_C(2611923443488327891), UINT64_C(1376283091369227076))
            != UINT64_C(194871574997732725)) return 0;
    if (lean_uint64_mul_hi(UINT64_C(9223372036854775808), UINT64_C(9223372036854775808))
            != UINT64_C(4611686018427387904)) return 0;
    if (lean_uint64_div_wide(UINT64_C(0), UINT64_C(0), UINT64_C(0)) != UINT64_C(0)) return 0;
    if (lean_uint64_div_wide(UINT64_C(5), UINT64_C(7), UINT64_C(0)) != UINT64_C(0)) return 0;
    if (lean_uint64_div_wide(UINT64_C(0), UINT64_MAX, UINT64_C(1)) != UINT64_MAX) return 0;
    if (lean_uint64_div_wide(UINT64_C(18446744073709551614), UINT64_MAX, UINT64_MAX)
            != UINT64_MAX) return 0;
    if (lean_uint64_div_wide(UINT64_C(1), UINT64_C(0), UINT64_C(2))
            != UINT64_C(9223372036854775808)) return 0;
    if (lean_uint64_div_wide(UINT64_C(81985529216486895), UINT64_C(18364758544493064720),
            UINT64_C(9223372036854775809)) != UINT64_C(163971058432973791)) return 0;
    /* `hi ≥ d`: the quotient wraps */
    if (lean_uint64_div_wide(UINT64_MAX, UINT64_MAX, UINT64_C(3))
            != UINT64_C(6148914691236517205)) return 0;
    if (lean_uint64_div_wide(UINT64_C(10), UINT64_C(123), UINT64_C(7))
            != UINT64_C(7905747460161236424)) return 0;
    return 1;
}

int main() {
    if (!check_fixed()) return 1;
#if defined(LEAN_TEST_HAS_UINT128)
    uint64_t a = UINT64_C(0x243f6a8885a308d3);
    uint64_t b = UINT64_C(0x13198a2e03707344);
    uint64_t d = UINT64_C(0xa4093822299f31d0);
    for (unsigned i = 0; i < 1000000; ++i) {
        a ^= a << 13;
        a ^= a >> 7;
        a ^= a << 17;
        b ^= b << 7;
        b ^= b >> 9;
        b ^= b << 8;
        d ^= d << 11;
        d ^= d >> 13;
        d ^= d << 17;
        /* also small divisors, which make the quotient wrap */
        if (!check(a, b, d) || !check(a, b, d >> 40)) return 1;
    }
#endif
    return 0;
}
EOF

read -ra LEANC_ARGS <<< "$LEANC_OPTS"
run leanc "-DLEAN_TEST_HEADER=\"$SRC_DIR/include/lean/lean.h\"" \
  "${LEANC_ARGS[@]}" -std=c11 \
  "$TMP_DIR/test.c" -o "$TMP_DIR/test"
run "$TMP_DIR/test"
