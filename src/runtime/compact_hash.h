/*
Copyright (c) 2027 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include <lean/lean.h>

#if defined(__GNUC__) || defined(__clang__)
#define LEAN_COMPACT_MEMCPY __builtin_memcpy
#else
#include <string.h>
#define LEAN_COMPACT_MEMCPY memcpy
#endif

#if defined(__SIZEOF_INT128__)
#define LEAN_COMPACT_HASH_C0 UINT64_C(0xA0761D6478BD642F)
#define LEAN_COMPACT_HASH_C1 UINT64_C(0xE7037ED1A0B428DB)
#define LEAN_COMPACT_HASH_C2 UINT64_C(0x8EBC6AF09C88C6E3)
#define LEAN_COMPACT_HASH_C3 UINT64_C(0x589965CC75374CC3)

static LEAN_ALWAYS_INLINE uint64_t lean_compact_hash_mum(uint64_t a, uint64_t b) {
    unsigned __int128 r = (unsigned __int128)a * (unsigned __int128)b;
    return (uint64_t)r ^ (uint64_t)(r >> 64);
}

static LEAN_ALWAYS_INLINE uint64_t lean_compact_hash_words_2(uint64_t w0, uint64_t w1) {
    return lean_compact_hash_mum(lean_compact_hash_mum(w0 ^ LEAN_COMPACT_HASH_C0, w1 ^ LEAN_COMPACT_HASH_C1),
                                 UINT64_C(16) ^ LEAN_COMPACT_HASH_C3);
}

static LEAN_ALWAYS_INLINE uint64_t lean_compact_hash_words_3(uint64_t w0, uint64_t w1, uint64_t w2) {
    return lean_compact_hash_mum(lean_compact_hash_mum(w0 ^ LEAN_COMPACT_HASH_C0, w1 ^ LEAN_COMPACT_HASH_C1) ^
                                     (w2 ^ LEAN_COMPACT_HASH_C2),
                                 UINT64_C(24) ^ LEAN_COMPACT_HASH_C3);
}

static LEAN_ALWAYS_INLINE uint64_t lean_compact_hash_words_4(uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3) {
    return lean_compact_hash_mum(lean_compact_hash_mum(w0 ^ LEAN_COMPACT_HASH_C0, w1 ^ LEAN_COMPACT_HASH_C1),
                                 lean_compact_hash_mum(w2 ^ LEAN_COMPACT_HASH_C2, w3 ^ LEAN_COMPACT_HASH_C3));
}

static LEAN_ALWAYS_INLINE uint64_t lean_compact_hash_words_5(uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3, uint64_t w4) {
    return lean_compact_hash_mum(lean_compact_hash_mum(w0 ^ LEAN_COMPACT_HASH_C0, w1 ^ LEAN_COMPACT_HASH_C1) ^
                                     lean_compact_hash_mum(w2 ^ LEAN_COMPACT_HASH_C2, w3 ^ LEAN_COMPACT_HASH_C3),
                                 lean_compact_hash_mum(w4 ^ UINT64_C(40), LEAN_COMPACT_HASH_C3));
}
#endif

/* Hash `sz` bytes at word-aligned `p`. Any trailing bytes up to the next multiple of `sizeof(void*)` must be 0. */
static inline uint64_t lean_compact_hash_object(char const * p, size_t sz) {
#if defined(__SIZEOF_INT128__)
    if (sizeof(void*) == 8) {
        if (sz == 32) {
            uint64_t w0, w1, w2, w3;
            LEAN_COMPACT_MEMCPY(&w0, p, 8); LEAN_COMPACT_MEMCPY(&w1, p + 8, 8);
            LEAN_COMPACT_MEMCPY(&w2, p + 16, 8); LEAN_COMPACT_MEMCPY(&w3, p + 24, 8);
            return lean_compact_hash_words_4(w0, w1, w2, w3);
        }
        if (sz == 24) {
            uint64_t w0, w1, w2;
            LEAN_COMPACT_MEMCPY(&w0, p, 8); LEAN_COMPACT_MEMCPY(&w1, p + 8, 8); LEAN_COMPACT_MEMCPY(&w2, p + 16, 8);
            return lean_compact_hash_words_3(w0, w1, w2);
        }
        if (sz == 16) {
            uint64_t w0, w1;
            LEAN_COMPACT_MEMCPY(&w0, p, 8); LEAN_COMPACT_MEMCPY(&w1, p + 8, 8);
            return lean_compact_hash_words_2(w0, w1);
        }
        if (sz == 40) {
            uint64_t w0, w1, w2, w3, w4;
            LEAN_COMPACT_MEMCPY(&w0, p, 8); LEAN_COMPACT_MEMCPY(&w1, p + 8, 8);
            LEAN_COMPACT_MEMCPY(&w2, p + 16, 8); LEAN_COMPACT_MEMCPY(&w3, p + 24, 8); LEAN_COMPACT_MEMCPY(&w4, p + 32, 8);
            return lean_compact_hash_words_5(w0, w1, w2, w3, w4);
        }
        size_t aligned = (sz + (size_t)7) & ~(size_t)7;
        uint64_t h = (uint64_t)sz ^ LEAN_COMPACT_HASH_C0;
        size_t i = 0;
        for (; i + 16 <= aligned; i += 16) {
            uint64_t w0, w1;
            LEAN_COMPACT_MEMCPY(&w0, p + i, 8);
            LEAN_COMPACT_MEMCPY(&w1, p + i + 8, 8);
            h = lean_compact_hash_mum(w0 ^ h, w1 ^ LEAN_COMPACT_HASH_C1);
        }
        if (i < aligned) {
            uint64_t w0;
            LEAN_COMPACT_MEMCPY(&w0, p + i, 8);
            h = lean_compact_hash_mum(w0 ^ h, LEAN_COMPACT_HASH_C2);
        }
        return lean_compact_hash_mum(h, (uint64_t)sz ^ LEAN_COMPACT_HASH_C3);
    }
#endif
    uint64_t h = (uint64_t)sz;
    for (size_t i = 0; i < sz; i += 8) {
        uint64_t w = 0;
        size_t rem = sz - i;
        LEAN_COMPACT_MEMCPY(&w, p + i, sizeof(void*) == 8 || rem >= 8 ? 8 : rem);
        h = (((h << 5) | (h >> 59)) ^ w) * UINT64_C(0x9E3779B97F4A7C15);
    }
    h ^= h >> 30;
    h *= UINT64_C(0xBF58476D1CE4E5B9);
    return h ^ (h >> 31);
}
