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
    return 0;
}
