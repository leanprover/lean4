/*
Exercise reference-count transfer on unknown-size constructors, including aliased fields.
*/
#include <lean/lean.h>
int printf(char const *fmt, ...);
void lean_initialize_runtime_module(void);

#define CHECK(c) do { if (!(c)) { printf("failed at line %d: %s\n", __LINE__, #c); return 1; } } while (0)

static int check(unsigned n, unsigned index, unsigned mode) {
    lean_object *v = lean_alloc_ctor(0, 0, 0);
    lean_object *p = lean_alloc_ctor(1, n, 0);
    for (unsigned i = 0; i < n; i++) {
        lean_inc_ref(v);
        lean_ctor_set(p, i, v);
    }
    if (mode == 1) lean_inc_ref(p);
    if (mode == 2) lean_mark_mt(p);
    lean_object *r = lean_ctor_take(p, index);
    CHECK(r == v);
    if (mode == 1) {
        CHECK(lean_is_exclusive(p));
        for (unsigned i = 0; i < n; i++) CHECK(lean_ctor_get(p, i) == v);
        lean_dec_ref(p);
    }
    CHECK(lean_internal_get_rc(v) == (mode == 2 ? -2 : 2));
    lean_dec(r);
    CHECK(lean_internal_get_rc(v) == (mode == 2 ? -1 : 1));
    lean_dec_ref(v);
    return 0;
}

/* Queuing a child on a 64-bit machine overwrites the header's size field. */
static int check_drop(unsigned bytes, int shared) {
    lean_object *keep = lean_alloc_ctor(0, 0, 0);
    lean_inc_ref(keep);
    lean_object *v = lean_alloc_ctor(0, 1, bytes);
    lean_ctor_set(v, 0, keep);
    lean_object *root = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(root, 0, v);
    lean_ctor_set(root, 1, lean_alloc_ctor(1, 0, 0));
    if (shared) lean_mark_mt(root);
    lean_dec_ref(root);
    CHECK(lean_internal_get_rc(keep) == (shared ? -1 : 1));
    lean_inc_ref(keep);
    v = lean_alloc_ctor(0, 1, bytes);
    lean_ctor_set(v, 0, keep);
    if (shared) lean_mark_mt(v);
    lean_dec_ref(v);
    CHECK(lean_internal_get_rc(keep) == (shared ? -1 : 1));
    lean_dec_ref(keep);
    return 0;
}

int main(void) {
    lean_initialize_runtime_module();
    for (int shared = 0; shared < 2; ++shared) {
        CHECK(check_drop(0, shared) == 0);
        CHECK(check_drop(LEAN_MAX_CTOR_SCALARS_SIZE, shared) == 0);
    }
    for (unsigned m = 0; m < 3; m++) {
        for (unsigned n = 1; n < 9; n++)
            for (unsigned j = 0; j < n; j++)
                CHECK(check(n, j, m) == 0);
        CHECK(check(LEAN_MAX_CTOR_NUM_OBJS, LEAN_MAX_CTOR_NUM_OBJS - 1, m) == 0);
    }
    lean_object *p = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(p, 0, lean_box(7));
    lean_ctor_set(p, 1, lean_box(8));
    CHECK(lean_ctor_take(p, 1) == lean_box(8));
    return 0;
}
