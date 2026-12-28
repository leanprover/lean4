/* Equality against a small natural never requires big-number arithmetic. */
#define lean_nat_big_eq counted_nat_big_eq
#include <lean/lean.h>
#undef lean_nat_big_eq

void lean_initialize_runtime_module(void);
uint8_t lean_nat_big_eq(b_lean_obj_arg, b_lean_obj_arg);
static unsigned slow_calls;

uint8_t counted_nat_big_eq(b_lean_obj_arg x, b_lean_obj_arg y) {
    slow_calls++;
    return lean_nat_big_eq(x, y);
}

int main(void) {
    lean_initialize_runtime_module();
    lean_object *small = lean_box(LEAN_MAX_SMALL_NAT);
    lean_object *large = lean_usize_to_nat(LEAN_MAX_SMALL_NAT + 1);
    lean_object *other = lean_usize_to_nat(LEAN_MAX_SMALL_NAT + 1);
    if (!lean_nat_eq(small, small) || lean_nat_eq(lean_box(0), small)) return 1;
    if (lean_nat_eq(small, large) || lean_nat_eq(large, small)) return 2;
    if (lean_nat_dec_eq(large, lean_box(0)) || !lean_nat_ne(small, large)) return 3;
    if (slow_calls != 0) return 4;
    if (!lean_nat_eq(large, other)) return 5;
    lean_dec(large);
    lean_dec(other);
    return 0;
}
