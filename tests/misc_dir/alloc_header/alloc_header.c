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

int main(void) {
    lean_initialize_runtime_module();
    CHECK(check_initialized_padding() == 0);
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
