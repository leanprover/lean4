/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Joachim Breitner
*/
#pragma once
#include <algorithm>
#include <cstring>
#include "runtime/object_ref.h"
namespace lean {
/* Wrapper for Lean `ByteArray` objects (scalar arrays of bytes) */
class byte_array_ref : public object_ref {
public:
    byte_array_ref(uint8 const * data, size_t n):object_ref(lean_alloc_sarray(1, n, n)) {
        if (n > 0) memcpy(lean_sarray_cptr(raw()), data, n);
    }
    byte_array_ref(byte_array_ref const & other):object_ref(other) {}
    byte_array_ref(byte_array_ref && other) noexcept:object_ref(std::move(other)) {}
    explicit byte_array_ref(obj_arg o):object_ref(o) {}
    byte_array_ref(b_obj_arg o, bool b):object_ref(o, b) {}
    byte_array_ref & operator=(byte_array_ref const & other) { object_ref::operator=(other); return *this; }
    byte_array_ref & operator=(byte_array_ref && other) noexcept { object_ref::operator=(std::move(other)); return *this; }
    size_t size() const { return lean_sarray_size(raw()); }
    uint8 const * data() const { return lean_sarray_cptr(raw()); }
    friend bool operator==(byte_array_ref const & a, byte_array_ref const & b) {
        return a.size() == b.size() && (a.size() == 0 || memcmp(a.data(), b.data(), a.size()) == 0);
    }
    friend bool operator!=(byte_array_ref const & a, byte_array_ref const & b) { return !(a == b); }
    /* Lexicographic order, as `ByteArray.lt` */
    friend bool operator<(byte_array_ref const & a, byte_array_ref const & b) {
        size_t n = std::min(a.size(), b.size());
        int c = n == 0 ? 0 : memcmp(a.data(), b.data(), n);
        return c < 0 || (c == 0 && a.size() < b.size());
    }
};
};
