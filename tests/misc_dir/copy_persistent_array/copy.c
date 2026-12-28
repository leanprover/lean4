/* Check ownership of aliased elements when copying arrays with and without reference counts. */
#include <lean/lean.h>

int printf(char const *fmt, ...);
void lean_initialize_runtime_module(void);

#define CHECK(c) do { if (!(c)) { printf("failed at line %d: %s\n", __LINE__, #c); return 1; } } while (0)

static int check_exclusive(void) {
    lean_object *v = lean_alloc_ctor(0, 0, 0);
    lean_object *a = lean_alloc_array(1, 1);
    lean_inc_ref(v);
    lean_array_set_core(a, 0, v);
    lean_object *b = lean_copy_expand_array(a, true);
    CHECK(lean_array_cptr(b)[0] == v && lean_internal_get_rc(v) == 2);
    lean_dec(b);
    CHECK(lean_is_exclusive(v));
    lean_dec(v);
    return 0;
}

static int check(unsigned mode, bool expand) {
    lean_object *v = lean_alloc_ctor(0, 0, 0);
    lean_object *a = lean_alloc_array(3, 5);
    lean_inc_ref(v);
    lean_array_set_core(a, 0, v);
    lean_array_set_core(a, 1, lean_box(4));
    lean_array_set_core(a, 2, v);
    if (mode == 1) lean_mark_mt(a);
    if (mode == 2) lean_mark_persistent(a);
    if (mode == 3) {
        lean_mark_mt(v);
        lean_mark_persistent_shared(a);
    }
    lean_inc_ref(a);
    int before = lean_internal_get_rc(v);
    lean_object *b = lean_copy_expand_array(a, expand);
    CHECK(a != b && lean_is_exclusive(b));
    CHECK(lean_array_size(b) == 3);
    CHECK(lean_array_capacity(b) == (expand ? 12 : 5));
    CHECK(lean_array_cptr(b)[0] == v && lean_array_cptr(b)[2] == v);
    CHECK(lean_array_cptr(b)[1] == lean_box(4));
    CHECK(lean_internal_get_rc(v) == (mode == 0 ? 4 : mode == 1 ? -4 : before));
    lean_dec(b);
    CHECK(lean_internal_get_rc(v) == before);
    lean_internal_set_rc(v, 2);
    lean_internal_set_rc(a, 1);
    lean_dec(a);
    return 0;
}

static int check_marking(unsigned mode, unsigned n) {
    lean_object *v = lean_alloc_ctor(0, 0, 0);
    lean_object *a = lean_alloc_ctor(5, n, 8);
    lean_object *boxes[8];
    for (unsigned i = 0; i < n; i++) {
        if (i) lean_inc_ref(v);
        boxes[i] = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(boxes[i], 0, i % 2 ? v : lean_box(i));
        lean_ctor_set(boxes[i], 1, i % 2 ? lean_box(i) : v);
        lean_ctor_set(a, i, boxes[i]);
    }
    if (mode != 1) {
        lean_mark_mt(a);
        lean_mark_mt(a);
        CHECK(lean_internal_get_rc(v) == -(int)n);
        for (unsigned i = 0; i < n; i++) CHECK(lean_internal_get_rc(boxes[i]) == -1);
    }
    if (mode == 1) lean_mark_persistent(a);
    if (mode == 2) lean_mark_persistent_shared(a);
    if (mode != 0) {
        int rc = lean_internal_get_rc(a);
        CHECK(mode == 1 ? rc == 0 : rc <= LEAN_RC_STICKY);
        CHECK(lean_internal_get_rc(v) == rc);
        for (unsigned i = 0; i < n; i++) CHECK(lean_internal_get_rc(boxes[i]) == rc);
        lean_internal_set_rc(a, 1);
        lean_internal_set_rc(v, n);
        for (unsigned i = 0; i < n; i++) lean_internal_set_rc(boxes[i], 1);
    }
    lean_dec_ref(a);
    return 0;
}

int main(void) {
    lean_initialize_runtime_module();
    CHECK(check_exclusive() == 0);
    for (unsigned mode = 0; mode < 3; mode++)
        for (unsigned n = 1; n <= 8; n++) CHECK(check_marking(mode, n) == 0);
    for (unsigned mode = 0; mode < 4; mode++) {
        CHECK(check(mode, false) == 0);
        CHECK(check(mode, true) == 0);
    }
    for (unsigned persistent = 0; persistent < 2; persistent++) {
        lean_object *a = lean_alloc_array(0, 0);
        lean_array_mark_linear_core(a);
        if (persistent) lean_mark_persistent(a);
        lean_object *b = lean_copy_expand_array(a, true);
        CHECK(lean_array_size(b) == 0 && lean_array_capacity(b) == 2);
        CHECK(lean_array_is_marked_linear(b));
        lean_dec(b);
        if (persistent) {
            CHECK(lean_is_persistent(a));
            lean_internal_set_rc(a, 1);
            lean_dec(a);
        }
    }
    return 0;
}
