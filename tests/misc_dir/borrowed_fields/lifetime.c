/* A retained temporary must acquire each borrowed slot, including duplicate
   slots. Shared temporaries can outlive their caller on another thread. */
#include <lean/lean.h>

void lean_initialize_runtime_module(void);

static int check(unsigned kind) {
    lean_object *source = lean_alloc_ctor(0, 0, 0);
    lean_object *owned = lean_alloc_ctor(0, 0, 0);
    lean_inc_ref(owned);
    lean_object *tmp = lean_alloc_ctor(1, 4, 0);
    lean_ctor_set(tmp, 0, source);
    lean_ctor_set(tmp, 1, owned);
    lean_ctor_set(tmp, 2, source);
    lean_ctor_set(tmp, 3, lean_box(12));
    if (kind > 0) lean_inc_ref(tmp);
    if (kind == 2) lean_mark_mt(tmp);
    lean_dec_ref_borrowed_fields(tmp, 4, 13);
    if (kind == 0) {
        if (!lean_is_exclusive(source) || !lean_is_exclusive(owned)) return 1;
    } else {
        int rc = kind == 1 ? 1 : -1;
        if (lean_internal_get_rc(source) != 3 * rc || lean_internal_get_rc(owned) != 2 * rc) return 2;
        lean_dec_ref(tmp);
        if (lean_internal_get_rc(source) != rc || lean_internal_get_rc(owned) != rc) return 3;
    }
    lean_dec_ref(owned);
    lean_dec_ref(source);
    return 0;
}

int main(void) {
    lean_initialize_runtime_module();
    return check(0) || check(1) || check(2);
}
