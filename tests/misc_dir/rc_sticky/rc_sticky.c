/*
Regression tests for the sticky reference-count paths of the runtime (#14838, #15241).

A thread-shared adjustment first checks the count against the sticky thresholds and only then
updates it with an atomic fetch-and-add, so another thread can move the count in between. The tests
replay such races deterministically: they set up the count the other thread left behind and then
apply only the atomic update.
*/
#include <lean/lean.h>

// `leanc` ships no C library headers, but links the C library.
int printf(char const * fmt, ...);

void lean_initialize_runtime_module(void);

static int g_failures = 0;

#define CHECK(c) do { \
    if (!(c)) { printf("%s:%d: check failed: %s\n", __FILE__, __LINE__, #c); g_failures++; } \
} while (0)

static int rc(lean_object * o) { return lean_internal_get_rc(o); }

#define CHECK_RC(o, expected) do { \
    int actual_ = rc(o), expected_ = (expected); \
    if (actual_ != expected_) { \
        printf("%s:%d: count of %s is %#x, expected %#x\n", __FILE__, __LINE__, #o, \
                (unsigned)actual_, (unsigned)expected_); \
        g_failures++; \
    } \
} while (0)

static lean_object * leaf(int count) {
    lean_object * o = lean_alloc_ctor(0, 0, 0);
    lean_internal_set_rc(o, count);
    return o;
}

/* Frees `o` and what it owns through the ordinary deletion path, whatever its count, so that the leak
   checker reports only real leaks. */
static void release(lean_object * o) {
    lean_internal_set_rc(o, 1);
    lean_dec(o);
}

static lean_object * box1(lean_object * child) {
    lean_object * o = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(o, 0, child);
    return o;
}

/* The atomic update of a thread-shared `lean_inc_ref_n` whose sticky check passed before the count
   moved. */
static void stale_inc(lean_object * o, int n) {
    atomic_fetch_sub_explicit(lean_get_rc_mt_addr(o), n, memory_order_relaxed);
}

/* Every count no drop may free or adjust: persistent, the band where drops stop, and the frozen range
   down to `INT_MIN`, which a single-threaded count reaches by wrapping. */
static const int g_never_freed[] = {
    0, LEAN_RC_STICKY_DROP, LEAN_RC_STICKY_DROP - 1, LEAN_RC_STICKY, LEAN_RC_STICKY - 1, INT_MIN + 1, INT_MIN,
};
#define NUM_NEVER_FREED (sizeof(g_never_freed) / sizeof(g_never_freed[0]))

static void test_drop_leaves_never_freed_counts(void) {
    for (size_t i = 0; i < NUM_NEVER_FREED; i++) {
        lean_object * o = leaf(g_never_freed[i]);
        lean_dec(o);
        CHECK_RC(o, g_never_freed[i]);
        release(o);
    }
}

/* Freeing a parent drops its children through the deletion cascade rather than `lean_dec_ref` (#15241). */
static void test_cascade_leaves_never_freed_counts(void) {
    for (size_t i = 0; i < NUM_NEVER_FREED; i++) {
        lean_object * child = leaf(g_never_freed[i]);
        lean_dec(box1(child));
        CHECK_RC(child, g_never_freed[i]);
        release(child);
    }
    for (int n = 1; n <= 5; n++) {
        lean_object * shared = leaf(-n - 1);
        lean_object * parent = lean_alloc_ctor(0, n, 0);
        for (int j = 0; j < n; j++)
            lean_ctor_set(parent, j, shared);
        lean_dec(parent);
        CHECK_RC(shared, -1);
        lean_dec(shared);
    }
}

/* Each field queues a separate box for deletion. Keep one reference to each leaf to check the cascade. */
static void test_cascade_ctor_fields(void) {
    enum { max_fields = 5 };
    for (unsigned n = 0; n <= max_fields; ++n) {
        lean_object * parent = lean_alloc_ctor(0, n, 0);
        lean_object * leaves[max_fields];
        for (unsigned i = 0; i < n; ++i) {
            leaves[i] = leaf(2);
            lean_ctor_set(parent, i, box1(leaves[i]));
        }
        lean_dec(parent);
        for (unsigned i = 0; i < n; ++i) {
            CHECK_RC(leaves[i], 1);
            release(leaves[i]);
        }
    }
}

/* Queuing a child can overwrite its size with a worklist link. Both children own
   the same leaf so its final count checks that we visited each exactly once. */
static void check_cascade_root(unsigned tag, unsigned bytes, bool shared) {
    lean_object * root;
    lean_object ** fields;
    if (tag == LeanArray) {
        root = lean_alloc_array(2, 4);
        fields = lean_array_cptr(root);
    } else if (tag == LeanClosure) {
        root = lean_alloc_closure(NULL, 3, 2);
        fields = lean_closure_arg_cptr(root);
    } else {
        root = lean_alloc_ctor(tag, 2, 0);
        fields = lean_ctor_obj_cptr(root);
    }
    lean_object * keep = leaf(3);
    fields[0] = box1(keep);
    fields[1] = lean_alloc_ctor(0, 1, bytes);
    lean_ctor_set(fields[1], 0, keep);
    if (shared) lean_mark_mt(root);
    lean_dec(root);
    CHECK_RC(keep, shared ? -1 : 1);
    lean_dec(keep);
}

/* Counts no increment may adjust: persistent, and frozen ones. */
static const int g_never_incremented[] = {0, LEAN_RC_STICKY, LEAN_RC_STICKY - 1, INT_MIN + 1, INT_MIN};

static void test_inc_leaves_frozen_counts(void) {
    for (size_t i = 0; i < sizeof(g_never_incremented) / sizeof(g_never_incremented[0]); i++) {
        lean_object * o = leaf(g_never_incremented[i]);
        lean_inc(o);
        lean_inc_n(o, LEAN_RC_INC_MAX);
        lean_inc_n(o, LEAN_RC_INC_MAX + 1);
        CHECK_RC(o, g_never_incremented[i]);
        release(o);
    }
}

/* A single-threaded count too large for the live thread-shared range freezes at `LEAN_RC_STICKY`
   when shared, not where negating it lands, which near `INT_MAX` is among the overflowed
   single-threaded counts that `lean_mark_mt` still visits. */
static void test_mark_mt_freezes_large_counts(void) {
    static const int large[] = {INT_MAX, -LEAN_RC_STUCK_ST, -LEAN_RC_STICKY_DROP};
    for (size_t i = 0; i < sizeof(large) / sizeof(large[0]); i++) {
        lean_object * child = leaf(1);
        lean_object * parent = box1(child);
        lean_internal_set_rc(parent, large[i]);
        for (int j = 0; j < 2; j++) {
            lean_mark_mt(parent);
            CHECK_RC(parent, LEAN_RC_STICKY);
            CHECK_RC(child, -1);
        }
        release(parent);
    }
    lean_object * o = leaf(-LEAN_RC_STICKY_DROP - 1);
    lean_mark_mt(o);
    CHECK_RC(o, LEAN_RC_STICKY_DROP + 1);
    release(o);
}

/* An object whose single-threaded count overflowed is still owned by one thread, so sharing it has
   to mark what it points to as well. */
static void check_mark_mt_after_overflow(lean_object * parent, lean_object * child) {
    CHECK(!lean_is_st(parent));
    for (int i = 0; i < 2; i++) {
        lean_mark_mt(parent);
        CHECK_RC(parent, LEAN_RC_STICKY);
        CHECK_RC(child, -1);
    }
    release(parent);
}

static void test_mark_mt_after_overflow(void) {
    lean_object * child = leaf(1);
    lean_object * parent = box1(child);
    lean_inc_n(parent, (size_t)INT_MAX);
    check_mark_mt_after_overflow(parent, child);

    static const size_t inline_steps[] = {1, LEAN_RC_INC_MAX};
    for (size_t i = 0; i < sizeof(inline_steps) / sizeof(inline_steps[0]); i++) {
        child = leaf(1);
        parent = box1(child);
        lean_internal_set_rc(parent, INT_MAX);
        lean_inc_n(parent, inline_steps[i]);
        check_mark_mt_after_overflow(parent, child);
    }
}

/* A thread-shared count that froze and then drifted under the most maximal increments in flight the
   frozen range admits is not mistaken for an overflowed single-threaded one. */
static void test_mark_mt_skips_drifted_shared_counts(void) {
    lean_object * o = leaf(LEAN_RC_STICKY);
    for (int i = 0; i < 4094; i++)
        stale_inc(o, LEAN_RC_INC_MAX);
    int drifted = rc(o);
    lean_mark_mt(o);
    CHECK_RC(o, drifted);
    release(o);
}

static void test_take_success(void) {
    CHECK(lean_io_result_take_value(lean_io_result_mk_ok(lean_box(17))) == lean_box(17));

    /* A redundant increment in the sticky band cannot be undone by a decrement. */
    lean_object * child = leaf(LEAN_RC_STICKY_DROP);
    CHECK(lean_io_result_take_value(lean_io_result_mk_ok(child)) == child);
    CHECK_RC(child, LEAN_RC_STICKY_DROP);
    release(child);

    child = leaf(1);
    lean_object * r = lean_io_result_mk_ok(child);
    lean_inc_ref(r);
    CHECK(lean_io_result_take_value(r) == child);
    CHECK_RC(child, 2);
    CHECK_RC(r, 1);
    lean_dec(r);
    CHECK_RC(child, 1);
    lean_dec(child);
}

static void test_local_adjustments(void) {
    lean_object * o = leaf(1);
    lean_inc_ref_n(o, 8);
    CHECK_RC(o, 9);
    for (int n = 8; n > 0; --n) {
        lean_dec_ref(o);
        CHECK_RC(o, n);
    }
    lean_internal_set_rc(o, INT_MAX - 3);
    lean_inc_ref_n(o, 3);
    CHECK_RC(o, INT_MAX);
    lean_inc_ref(o);
    CHECK_RC(o, INT_MIN);
    lean_dec_ref(o);
    CHECK_RC(o, INT_MIN);
    release(o);
}

static void test_slow_comparisons(void) {
    int counts[] = {0, -1, -2, LEAN_RC_STICKY - 1, LEAN_RC_STICKY, LEAN_RC_STICKY + 1,
                    LEAN_RC_STICKY_DROP - 1, LEAN_RC_STICKY_DROP, LEAN_RC_STICKY_DROP + 1,
                    INT_MIN, INT_MAX};
    for (size_t i = 0; i < sizeof(counts) / sizeof(*counts); ++i) {
        int n = counts[i];
        lean_object * o = leaf(n);
        CHECK(lean_internal_slow_rc_gt(o, 0) == (n != 0));
        CHECK(lean_internal_slow_rc_gt(o, (unsigned)LEAN_RC_STICKY) == (n < 0 && n > LEAN_RC_STICKY));
        CHECK_RC(o, n);
        release(o);
    }
}

int main(void) {
    lean_initialize_runtime_module();
    test_slow_comparisons();
    test_local_adjustments();
    test_take_success();
    test_drop_leaves_never_freed_counts();
    test_cascade_leaves_never_freed_counts();
    test_cascade_ctor_fields();
    unsigned tags[] = {0, LeanArray, LeanClosure};
    for (unsigned i = 0; i < sizeof(tags) / sizeof(tags[0]); ++i) {
        check_cascade_root(tags[i], 0, false);
        check_cascade_root(tags[i], LEAN_MAX_CTOR_SCALARS_SIZE, true);
    }
    test_inc_leaves_frozen_counts();
    test_mark_mt_freezes_large_counts();
    test_mark_mt_after_overflow();
    test_mark_mt_skips_drifted_shared_counts();
    if (g_failures != 0) {
        printf("%d check(s) failed\n", g_failures);
        return 1;
    }
    return 0;
}
