/* A projected read borrows the reference and returns an owned field, including for shared refs. */
#include <lean/lean.h>

int printf(char const *fmt, ...);
void lean_initialize_runtime_module(void);

#define CHECK(c) do { if (!(c)) { printf("failed at line %d: %s\n", __LINE__, #c); return 1; } } while (0)

static int check(int shared) {
    lean_object *v = lean_alloc_ctor(0, 0, 0);
    lean_object *p = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p, 0, lean_box(42));
    lean_ctor_set(p, 1, v);
    lean_object *ref = lean_st_mk_ref(p);
    if (shared) lean_mark_mt(ref);
    int sign = shared ? -1 : 1;
    CHECK(lean_st_ref_get_proj(ref, 0) == lean_box(42));
    lean_object *x = lean_st_ref_get_proj(ref, 1);
    CHECK(x == v && lean_internal_get_rc(v) == 2 * sign);
    CHECK(lean_internal_get_rc(p) == sign);
    lean_object *y = lean_st_ref_get(ref);
    CHECK(y == p && lean_internal_get_rc(p) == 2 * sign);
    lean_dec(ref);
    CHECK(lean_ctor_get(y, 1) == x);
    lean_dec(y);
    CHECK(lean_internal_get_rc(x) == sign);
    lean_dec(x);
    return 0;
}

int main(void) {
    lean_initialize_runtime_module();
    CHECK(check(0) == 0);
    CHECK(check(1) == 0);
    for (int shared = 0; shared < 2; ++shared) {
        lean_object *v = lean_alloc_ctor(0, 0, 0);
        lean_object *p = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p, 0, lean_box(12));
        lean_ctor_set(p, 1, v);
        lean_object *q = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(q, 0, p);
        lean_object *ref = lean_st_mk_ref(q);
        if (shared) lean_mark_mt(ref);
        int sign = shared ? -1 : 1;
        CHECK(lean_st_ref_get_proj2(ref, 0, 0) == lean_box(12));
        lean_object *x = lean_st_ref_get_proj2(ref, 0, 1);
        CHECK(x == v && lean_internal_get_rc(v) == 2 * sign);
        CHECK(lean_internal_get_rc(q) == sign && lean_internal_get_rc(p) == sign);
        lean_dec(ref);
        CHECK(lean_internal_get_rc(v) == sign);
        lean_dec(x);
    }
    return 0;
}
