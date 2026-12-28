/*
Check size, initialization, and heartbeat accounting for small objects and constructors.
*/
#include <lean/lean.h>

int printf(char const *fmt, ...);
void lean_initialize_runtime_module(void);
lean_obj_res lean_io_get_num_heartbeats(void);

#define CHECK(c) do { if (!(c)) { printf("failed at line %d: %s\n", __LINE__, #c); return 1; } } while (0)

static size_t heartbeats(void) {
    return lean_unbox(lean_io_get_num_heartbeats());
}

static int check_ctor(unsigned tag, unsigned fields, unsigned bytes) {
    size_t before = heartbeats();
    lean_object *o = lean_alloc_ctor(tag, fields, bytes);
    CHECK(heartbeats() == before + 1);
    CHECK(lean_is_exclusive(o));
    CHECK(lean_ptr_tag(o) == tag);
    CHECK(lean_ctor_num_objs(o) == fields);
    unsigned size = sizeof(lean_ctor_object) + fields * sizeof(void *) + bytes;
#ifdef LEAN_MIMALLOC
    unsigned aligned = lean_align(size, LEAN_OBJECT_SIZE_DELTA);
    CHECK(lean_small_object_size(o) == aligned);
    for (unsigned i = size; i < aligned; ++i)
        CHECK(((unsigned char *)o)[i] == 0);
#else
    CHECK(lean_small_object_size(o) == size);
#endif
    for (unsigned i = 0; i < fields; ++i)
        lean_ctor_set(o, i, lean_box(i));
    lean_dec_ref_known(o, fields);
    return 0;
}

/* Keep enough constructors live to exhaust a page and force several refills. */
static int check_refills(void) {
    enum { count = 16384 };
    static lean_object *live[count];
    size_t before = heartbeats();
    for (unsigned i = 0; i < count; ++i) {
        live[i] = lean_alloc_ctor(i % 4, 2, 0);
        lean_ctor_set(live[i], 0, lean_box(i));
        lean_ctor_set(live[i], 1, lean_box(0));
    }
    CHECK(heartbeats() == before + count);
    for (unsigned i = 0; i < count; ++i) {
        CHECK(lean_is_exclusive(live[i]) && lean_ptr_tag(live[i]) == i % 4);
        CHECK(lean_ctor_num_objs(live[i]) == 2 && lean_ctor_get(live[i], 0) == lean_box(i));
        lean_del_object(live[i]);
    }
    return 0;
}

static int check_fixed(lean_object *(*alloc)(void), unsigned tag, unsigned fields, unsigned bytes) {
    enum { count = 8192 };
    static lean_object *live[count];
    unsigned size = sizeof(lean_ctor_object) + fields * sizeof(void *) + bytes;
#ifdef LEAN_MIMALLOC
    size = lean_align(size, LEAN_OBJECT_SIZE_DELTA);
#endif
    size_t before = heartbeats();
    for (unsigned i = 0; i < count; ++i) {
        lean_object *o = live[i] = alloc();
        CHECK(lean_is_exclusive(o) && lean_ptr_tag(o) == tag);
        CHECK(lean_ctor_num_objs(o) == fields && lean_small_object_size(o) == size);
        for (unsigned j = 0; j < fields; ++j)
            lean_ctor_set(o, j, lean_box(i + j));
        if (bytes) lean_ctor_set_uint64(o, fields * sizeof(void *), i);
    }
    CHECK(heartbeats() == before + count);
    for (unsigned i = 0; i < count; ++i) {
        for (unsigned j = 0; j < fields; ++j)
            CHECK(lean_ctor_get(live[i], j) == lean_box(i + j));
        if (bytes) CHECK(lean_ctor_get_uint64(live[i], fields * sizeof(void *)) == i);
        lean_dec_ref(live[i]);
    }
    return 0;
}

/* A 32-bit pointer can occupy the first half of the final alignment unit. */
static int check_initialized_padding(void) {
#ifdef LEAN_MIMALLOC
    for (unsigned fields = 1; fields <= 5; ++fields) {
        for (unsigned bytes = 0; bytes < 16; ++bytes) {
            lean_object *o = lean_alloc_ctor(0, fields, bytes);
            for (unsigned i = 0; i < fields; ++i)
                lean_ctor_set(o, i, lean_box(i + 1));
            unsigned sz = sizeof(lean_ctor_object) + fields * sizeof(void *) + bytes;
            unsigned aligned = lean_small_object_size(o);
            for (unsigned i = sz; i < aligned; ++i)
                ((unsigned char *)o)[i] = 0xff;
            lean_init_ctor_padding(o, sz, aligned);
            for (unsigned i = 0; i < fields; ++i)
                CHECK(lean_ctor_get(o, i) == lean_box(i + 1));
            for (unsigned i = sz; i < aligned; ++i)
                CHECK(((unsigned char *)o)[i] == 0);
            lean_dec_ref_known(o, fields);
        }
    }
#endif
    return 0;
}

/* Alternate layouts of the same size and keep one live object across releases. */
static int check_recycled(void) {
    lean_object *keep = lean_mk_ctor_0_1_0(lean_box(42));
    size_t before = heartbeats();
    for (unsigned i = 0; i < 10000; ++i) {
        lean_object *one = lean_mk_ctor_1_1_0(lean_box(i));
        CHECK(one != keep && lean_ctor_get(one, 0) == lean_box(i));
        lean_dec_ref_known(one, 1);
        CHECK(check_ctor(5, 0, 1) == 0);
        lean_object *two = lean_mk_ctor_0_2_0(lean_box(i), lean_box(23));
        CHECK(lean_ctor_get(two, 0) == lean_box(i));
        lean_dec_ref_known(two, 2);
        CHECK(check_ctor(7, 1, 1) == 0);
        CHECK(check_ctor(0, 3, 5) == 0);
        CHECK(check_ctor(2, 4, 0) == 0);
        CHECK(check_ctor(3, 5, 0) == 0);
        CHECK(check_ctor(0, 4, 4) == 0);
    }
    CHECK(heartbeats() == before + 80000);
    CHECK(lean_ctor_get(keep, 0) == lean_box(42));
    lean_dec_ref_known(keep, 1);
    return 0;
}

#if defined(__unix__) && !defined(__EMSCRIPTEN__)
#include <pthread.h>
void lean_initialize_thread(void);
void lean_finalize_thread(void);

static void *check_thread(void *arg) {
    for (int i = 0; i < 3; ++i) {
        lean_initialize_thread();
        int failed = check_recycled();
        lean_finalize_thread();
        if (failed) return arg;
    }
    return NULL;
}

static int check_threads(void) {
    pthread_t threads[4];
    for (int i = 0; i < 4; ++i)
        CHECK(pthread_create(&threads[i], NULL, check_thread, &threads[i]) == 0);
    for (int i = 0; i < 4; ++i) {
        void *result;
        CHECK(pthread_join(threads[i], &result) == 0 && !result);
    }
    return 0;
}
#endif

static int check_usize(void) {
    size_t values[] = {0, 1, LEAN_MAX_SMALL_NAT, LEAN_MAX_SMALL_NAT + 1, SIZE_MAX};
    for (unsigned i = 0; i < sizeof(values) / sizeof(values[0]); ++i) {
        lean_object * o = lean_box_usize(values[i]);
        CHECK(lean_is_scalar(o) == (values[i] <= LEAN_MAX_SMALL_NAT));
        CHECK(lean_unbox_usize(o) == values[i]);
        lean_dec(o);
        lean_object * boxed = lean_alloc_ctor(0, 0, sizeof(size_t));
        lean_ctor_set_usize(boxed, 0, values[i]);
        CHECK(lean_unbox_usize(boxed) == values[i]);
        lean_dec(boxed);
    }
    return 0;
}

/* Compare the allocation fast path with the scalar formula for every pair of
   depths, varying the range, flags, hash and number of object fields. */
static int check_apps(void) {
    uint64_t seed = 37;
    for (unsigned i = 0; i < 65536; ++i) {
        unsigned n = (i >> 6) & 3;
        lean_object *f = lean_alloc_ctor(1, n, 8);
        lean_object *a = lean_alloc_ctor(2, 0, 8);
        for (unsigned j = 0; j < n; ++j) lean_ctor_set(f, j, lean_box(j));
        seed = seed * UINT64_C(6364136223846793005) + 1;
        uint64_t u = (seed & ~(UINT64_C(255) << 32)) | ((uint64_t)(i >> 8) << 32);
        seed = seed * UINT64_C(6364136223846793005) + 1;
        uint64_t v = (seed & ~(UINT64_C(255) << 32)) | ((uint64_t)(i & 255) << 32);
        lean_ctor_set_uint64(f, n * sizeof(void *), u);
        lean_ctor_set_uint64(a, 0, v);
        lean_object *app = lean_mk_expr_app(f, a);
        CHECK(lean_ctor_get(app, 0) == f && lean_ctor_get(app, 1) == a);
        CHECK(lean_expr_data(app) == lean_expr_mk_app_data_core(u, v));
        lean_dec_ref(app);
    }
    return 0;
}

static int check_uint64(void) {
    uint64_t values[] = {0, 1, LEAN_MAX_SMALL_NAT, LEAN_MAX_SMALL_NAT + 1, UINT64_MAX};
    for (unsigned i = 0; i < sizeof(values) / sizeof(values[0]); ++i) {
        lean_object * o = lean_box_uint64_tagged(values[i]);
        CHECK(lean_is_scalar(o) == (values[i] <= LEAN_MAX_SMALL_NAT));
        CHECK(lean_unbox_uint64(o) == values[i]);
        lean_dec(o);
        lean_object * boxed = lean_box_uint64(values[i]);
        CHECK(!lean_is_scalar(boxed));
        CHECK(lean_unbox_uint64(boxed) == values[i]);
        lean_dec_ref(boxed);
    }
    return 0;
}

int main(void) {
    lean_initialize_runtime_module();
    CHECK(check_apps() == 0);
    CHECK(check_usize() == 0);
    CHECK(check_uint64() == 0);
    CHECK(check_initialized_padding() == 0);
    CHECK(check_recycled() == 0);
    // Alternate sizes on both sides of the small-constructor cache boundary.
    for (unsigned i = 0; i < 100; ++i) {
        CHECK(check_ctor(0, 0, 3 * LEAN_OBJECT_SIZE_DELTA) == 0);
        CHECK(check_ctor(0, 0, 3 * LEAN_OBJECT_SIZE_DELTA + 1) == 0);
        CHECK(check_ctor(1, 0, 0) == 0);
    }
#if defined(__unix__) && !defined(__EMSCRIPTEN__)
    CHECK(check_threads() == 0);
#endif
    CHECK(check_refills() == 0);
    CHECK(check_fixed(lean_alloc_ctor_0_1_0, 0, 1, 0) == 0);
    CHECK(check_fixed(lean_alloc_ctor_1_1_0, 1, 1, 0) == 0);
    CHECK(check_fixed(lean_alloc_ctor_0_2_0, 0, 2, 0) == 0);
    CHECK(check_fixed(lean_alloc_ctor_1_2_0, 1, 2, 0) == 0);
    CHECK(check_fixed(lean_alloc_ctor_5_2_8, 5, 2, 8) == 0);
    CHECK(check_ctor(0, 0, 0) == 0);
    CHECK(check_ctor(1, 1, 0) == 0);
    CHECK(check_ctor(1, 0, 1) == 0);
    CHECK(check_ctor(3, 3, 5) == 0);
    CHECK(check_ctor(LeanMaxCtorTag, LEAN_MAX_CTOR_NUM_OBJS, LEAN_MAX_CTOR_SCALARS_SIZE) == 0);
    for (unsigned bytes = 0; bytes <= LEAN_MAX_CTOR_SCALARS_SIZE; ++bytes)
        CHECK(check_ctor(2, 2, bytes) == 0);
#ifdef LEAN_MIMALLOC
    for (unsigned n = LEAN_OBJECT_SIZE_DELTA; n <= MI_SMALL_SIZE_MAX; n += LEAN_OBJECT_SIZE_DELTA) {
        size_t before = heartbeats();
        lean_object *o = lean_alloc_small_object_core(n);
        CHECK(heartbeats() == before + 1);
        CHECK(lean_small_object_size(o) == n);
        lean_free_small_object(o);
    }
#endif
    return 0;
}
