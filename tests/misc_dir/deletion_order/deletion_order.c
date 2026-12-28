/* Check the release order of deep and wide queues, including shared children. */
#include <lean/lean.h>

void lean_initialize_runtime_module(void);
static lean_external_class *cls;
static int seen[2048];
static int values[2048];
static int count;

static void record(void *data) {
    seen[count++] = *(int *)data;
}

static void visit(void *data, b_lean_obj_arg f) {}

static lean_object *leaf(int i) {
    values[i] = i;
    return lean_alloc_external(cls, &values[i]);
}

static lean_object *pair(lean_object *x, lean_object *y) {
    lean_object *r = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(r, 0, x);
    lean_ctor_set(r, 1, y);
    return r;
}

int main(void) {
    lean_initialize_runtime_module();
    cls = lean_register_external_class(record, visit);
    for (int n = 1; n <= 1024; n *= 2) {
        count = 0;
        lean_object *tail = leaf(n);
        lean_inc_ref(tail);
        lean_object *spine = tail;
        for (int i = 0; i < n; ++i)
            spine = pair(leaf(i), spine);
        lean_dec_ref(spine);
        if (count != n) return 1;
        for (int i = 0; i < n; ++i)
            if (seen[i] != i) return 2;
        lean_dec_ref(tail);
        if (count != n + 1 || seen[n] != n) return 3;

        count = 0;
        lean_object *a = lean_alloc_array(n, n);
        for (int i = 0; i < n; ++i)
            lean_array_set_core(a, i, pair(lean_box(0), leaf(i)));
        lean_dec_ref(a);
        if (count != n) return 4;
        for (int i = 0; i < n; ++i)
            if (seen[i] != n - i - 1) return 5;
    }
    for (int mt = 0; mt < 2; ++mt) {
        count = 0;
        lean_object *shared = leaf(7);
        lean_inc_ref(shared);
        lean_object *one = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(one, 0, leaf(8));
        lean_object *tree = pair(pair(shared, shared), pair(one, leaf(9)));
        if (mt) lean_mark_mt(tree);
        lean_dec_ref(tree);
        if (count != 3 || seen[0] != 9 || seen[1] != 8 || seen[2] != 7) return 6;
    }
    for (unsigned mask = 0; mask < 256; ++mask) {
        count = 0;
        lean_object *a = lean_alloc_array(32, 32);
        lean_object *alias = leaf(32);
        int expected[32], n = 0;
        for (int i = 0; i < 32; ++i) {
            lean_object *x = lean_box(i);
            if (mask & (1u << (i % 8))) {
                if (i % 3 == 0) {
                    x = alias;
                    lean_inc(x);
                } else {
                    expected[n++] = i;
                    x = leaf(i);
                }
            }
            lean_array_set_core(a, i, x);
        }
        if (mask & 1) lean_mark_mt(a);
        lean_dec_ref(a);
        if (count != n) return 7;
        for (int i = 0; i < n; ++i)
            if (seen[i] != expected[n - i - 1]) return 8;
        lean_dec_ref(alias);
        if (count != n + 1 || seen[n] != 32) return 9;
    }
    for (int mt = 0; mt < 2; ++mt) {
        count = 0;
        lean_object *wide = lean_alloc_ctor(LeanMaxCtorTag, LEAN_MAX_CTOR_NUM_OBJS, LEAN_MAX_CTOR_SCALARS_SIZE);
        for (unsigned i = 0; i < LEAN_MAX_CTOR_NUM_OBJS; ++i)
            lean_ctor_set(wide, i, leaf(i));
        lean_object *r = pair(leaf(500), pair(wide, leaf(501)));
        if (mt) lean_mark_mt(r);
        lean_dec_ref(r);
        if (count != LEAN_MAX_CTOR_NUM_OBJS + 2 || seen[0] != 501 || seen[count - 1] != 500) return 10;
        for (int i = 1; i < count - 1; ++i)
            if (seen[i] != LEAN_MAX_CTOR_NUM_OBJS - i) return 11;
    }
    // Cover every constructor field count, with and without a large scalar area.
    for (unsigned n = 0; n <= LEAN_MAX_CTOR_NUM_OBJS; ++n) {
        count = 0;
        lean_object *a = lean_alloc_array(4, 4);
        for (unsigned k = 0; k < 4; ++k) {
            lean_object *o = lean_alloc_ctor(LeanMaxCtorTag, n, k * (LEAN_MAX_CTOR_SCALARS_SIZE / 3));
            for (unsigned i = 0; i < n; ++i) lean_ctor_set(o, i, leaf(k * n + i));
            lean_array_set_core(a, k, o);
        }
        if (n % 2) lean_mark_mt(a);
        lean_dec_ref(a);
        if (count != 4 * (int)n) return 12;
        for (int i = 0; i < count; ++i)
            if (seen[i] != count - i - 1) return 13;
    }
    return 0;
}
