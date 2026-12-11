// Lean compiler output
// Module: Init.Data.Nat.Big.Basic
// Imports: public import Init.Data.ByteArray.Lemmas public import Init.Data.ByteArray.Extra public import Init.Data.String.Defs public import Init.Data.Ord.Basic public import Init.Data.UInt.Log2 public import Init.Data.UInt.Wide public import Init.Data.UInt.Basic public import Init.Data.Repr public import Init.Data.Array.Basic import all Init.Data.ByteArray.Extra import Init.Data.Array.Extract public import Init.Omega public import Init.ByCases public import Init.Data.UInt.Lemmas public import Init.Data.UInt.Bitwise public import Init.Data.Nat.Lemmas public import Init.Data.Nat.Bitwise.Lemmas public import Init.Data.Array.Lemmas public import Init.Data.String.Length
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
uint64_t lean_uint64_div_wide(uint64_t, uint64_t, uint64_t);
uint64_t lean_uint64_mul(uint64_t, uint64_t);
uint64_t lean_uint64_sub(uint64_t, uint64_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_left(size_t, size_t);
uint64_t lean_byte_array_uget_uint64_le(lean_object*, size_t);
lean_object* lean_byte_array_uset_uint64_le(lean_object*, size_t, uint64_t);
size_t lean_sarray_size(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
uint64_t lean_uint64_add(uint64_t, uint64_t);
uint8_t lean_uint64_dec_lt(uint64_t, uint64_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_byte_array_shrink(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_byte_array_replicate(lean_object*, uint8_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint64_t lean_uint64_mod(uint64_t, uint64_t);
uint32_t lean_uint64_to_uint32(uint64_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint64_t lean_uint64_div(uint64_t, uint64_t);
uint64_t lean_uint64_land(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint8_t lean_usize_dec_le(size_t, size_t);
uint64_t lean_uint64_mul_hi(uint64_t, uint64_t);
uint64_t lean_uint64_lor(uint64_t, uint64_t);
extern lean_object* l_System_Platform_numBits;
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_byte_array_size(lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
uint32_t lean_uint32_mul(uint32_t, uint32_t);
uint8_t lean_uint8_sub(uint8_t, uint8_t);
uint32_t lean_uint8_to_uint32(uint8_t);
uint32_t lean_uint32_add(uint32_t, uint32_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint64_t lean_uint32_to_uint64(uint32_t);
lean_object* lean_byte_array_data(lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
uint64_t lean_uint64_shift_left(uint64_t, uint64_t);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint64_t lean_uint64_log2(uint64_t);
size_t lean_uint64_to_usize(uint64_t);
uint32_t lean_uint32_sub(uint32_t, uint32_t);
size_t lean_usize_land(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
size_t lean_usize_of_nat(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_maxBytes;
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_n(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_n___boxed(lean_object*);
LEAN_EXPORT size_t l_Nat_Big_BigNat_usize(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_usize___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Nat_Big_BigNat_get___redArg(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_get___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Nat_Big_BigNat_get(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_get___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_set___redArg(lean_object*, size_t, uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_set___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_set(lean_object*, size_t, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_set___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Big_Basic_0__ByteArray_size_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Big_Basic_0__ByteArray_size_match__1_splitter(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_zeros___redArg(size_t);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_zeros___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_zeros(size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_zeros___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_empty;
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_instInhabited;
lean_object* lean_bignum_panic_out_of_memory(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_outOfMemory___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_take___redArg(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_take___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_take(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_take___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l_Nat_Big_BigNat_topNonzero___redArg(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_topNonzero___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Nat_Big_BigNat_topNonzero(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_topNonzero___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_normalize(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_addc(uint64_t, uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_addc___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_subb(uint64_t, uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_subb___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulAdd(uint64_t, uint64_t, uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_mulAdd___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_divStep(uint64_t, uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_divStep___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_Big_cmpLoop___redArg(lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_cmpLoop___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_Big_cmpLoop(lean_object*, lean_object*, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_cmpLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_Big_cmp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_cmp___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_addTail___redArg(lean_object*, size_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_addTail___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_addTail(lean_object*, size_t, size_t, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_addTail___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_addLoop___redArg(lean_object*, lean_object*, size_t, size_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_addLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_addLoop(lean_object*, lean_object*, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_addLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_addCore___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_addCore___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_addCore(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_addCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_add___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_subTail___redArg(lean_object*, size_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_subTail___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_subTail(lean_object*, size_t, size_t, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_subTail___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_subLoop___redArg(lean_object*, lean_object*, size_t, size_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_subLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_subLoop(lean_object*, lean_object*, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_subLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_subCore___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_subCore___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_subCore(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_subCore___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_sub___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_copyLoop___redArg(lean_object*, size_t, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_copyLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_copyLoop(lean_object*, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_copyLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shlLoop___redArg(lean_object*, size_t, size_t, uint64_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shlLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shlLoop(lean_object*, size_t, size_t, uint64_t, size_t, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shlLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shiftLeft(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_shiftLeft___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_copyDown___redArg(lean_object*, size_t, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_copyDown___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_copyDown(lean_object*, size_t, size_t, lean_object*, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_copyDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shrLoop___redArg(lean_object*, size_t, size_t, uint64_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shrLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shrLoop(lean_object*, size_t, size_t, uint64_t, lean_object*, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shrLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shiftRight(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_shiftRight___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Nat_Big_getOr0(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_getOr0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipWith___redArg(lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_zipWith___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipWith(lean_object*, lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_land(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_land___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_lor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_lor___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_xor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_xor___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmallLoop___redArg(lean_object*, size_t, uint64_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmallLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmallLoop(lean_object*, size_t, lean_object*, uint64_t, size_t, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmallLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmall(lean_object*, uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmall___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_div1Loop___redArg(lean_object*, uint64_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_div1Loop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_div1Loop(lean_object*, uint64_t, size_t, lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_div1Loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_divModSmall(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_divModSmall___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_ofUInt64(uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_ofUInt64___boxed(lean_object*);
LEAN_EXPORT size_t l_Nat_Big_log2(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_log2___boxed(lean_object*);
LEAN_EXPORT size_t l_Nat_Big_ctz64___redArg(uint64_t, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_ctz64___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Nat_Big_ctz64(uint64_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_ctz64___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l_Nat_Big_trailingZerosLoop___redArg(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_trailingZerosLoop___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Nat_Big_trailingZerosLoop(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_trailingZerosLoop___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l_Nat_Big_trailingZeros(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_trailingZeros___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Nat_Big_low64(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_low64___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_ofDecimalStep(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Nat_Big_ofDecimalStep___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_ofDecimalLoop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_ofDecimalLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Nat_Big_pow10(uint32_t, uint32_t);
LEAN_EXPORT lean_object* l_Nat_Big_pow10___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_ofDigits(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_ofDigits___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_chunksLoop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Nat_Big_renderDecimal_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Nat_Big_renderDecimal_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Nat_Big_renderDecimal_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_renderDecimal___boxed__const__1;
LEAN_EXPORT lean_object* l_Nat_Big_renderDecimal(lean_object*);
static lean_object* _init_l_Nat_Big_maxBytes(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; uint8_t v___x_3_; 
v___x_1_ = l_System_Platform_numBits;
v___x_2_ = lean_unsigned_to_nat(64u);
v___x_3_ = lean_nat_dec_eq(v___x_1_, v___x_2_);
if (v___x_3_ == 0)
{
lean_object* v___x_4_; 
v___x_4_ = lean_unsigned_to_nat(268435456u);
return v___x_4_;
}
else
{
lean_object* v___x_5_; 
v___x_5_ = lean_uint64_to_nat(1152921504606846976ULL);
return v___x_5_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_n(lean_object* v_a_6_){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_7_ = lean_byte_array_size(v_a_6_);
v___x_8_ = lean_unsigned_to_nat(3u);
v___x_9_ = lean_nat_shiftr(v___x_7_, v___x_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_n___boxed(lean_object* v_a_10_){
_start:
{
lean_object* v_res_11_; 
v_res_11_ = l_Nat_Big_BigNat_n(v_a_10_);
lean_dec_ref(v_a_10_);
return v_res_11_;
}
}
LEAN_EXPORT size_t l_Nat_Big_BigNat_usize(lean_object* v_a_12_){
_start:
{
size_t v___x_13_; size_t v___x_14_; size_t v___x_15_; 
v___x_13_ = lean_sarray_size(v_a_12_);
v___x_14_ = ((size_t)3ULL);
v___x_15_ = lean_usize_shift_right(v___x_13_, v___x_14_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_usize___boxed(lean_object* v_a_16_){
_start:
{
size_t v_res_17_; lean_object* v_r_18_; 
v_res_17_ = l_Nat_Big_BigNat_usize(v_a_16_);
lean_dec_ref(v_a_16_);
v_r_18_ = lean_box_usize(v_res_17_);
return v_r_18_;
}
}
LEAN_EXPORT uint64_t l_Nat_Big_BigNat_get___redArg(lean_object* v_a_19_, size_t v_i_20_){
_start:
{
size_t v___x_21_; size_t v___x_22_; uint64_t v___x_23_; 
v___x_21_ = ((size_t)3ULL);
v___x_22_ = lean_usize_shift_left(v_i_20_, v___x_21_);
v___x_23_ = lean_byte_array_uget_uint64_le(v_a_19_, v___x_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_get___redArg___boxed(lean_object* v_a_24_, lean_object* v_i_25_){
_start:
{
size_t v_i_boxed_26_; uint64_t v_res_27_; lean_object* v_r_28_; 
v_i_boxed_26_ = lean_unbox_usize(v_i_25_);
lean_dec(v_i_25_);
v_res_27_ = l_Nat_Big_BigNat_get___redArg(v_a_24_, v_i_boxed_26_);
lean_dec_ref(v_a_24_);
v_r_28_ = lean_box_uint64(v_res_27_);
return v_r_28_;
}
}
LEAN_EXPORT uint64_t l_Nat_Big_BigNat_get(lean_object* v_a_29_, size_t v_i_30_, lean_object* v_h_31_){
_start:
{
size_t v___x_32_; size_t v___x_33_; uint64_t v___x_34_; 
v___x_32_ = ((size_t)3ULL);
v___x_33_ = lean_usize_shift_left(v_i_30_, v___x_32_);
v___x_34_ = lean_byte_array_uget_uint64_le(v_a_29_, v___x_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_get___boxed(lean_object* v_a_35_, lean_object* v_i_36_, lean_object* v_h_37_){
_start:
{
size_t v_i_boxed_38_; uint64_t v_res_39_; lean_object* v_r_40_; 
v_i_boxed_38_ = lean_unbox_usize(v_i_36_);
lean_dec(v_i_36_);
v_res_39_ = l_Nat_Big_BigNat_get(v_a_35_, v_i_boxed_38_, v_h_37_);
lean_dec_ref(v_a_35_);
v_r_40_ = lean_box_uint64(v_res_39_);
return v_r_40_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_set___redArg(lean_object* v_a_41_, size_t v_i_42_, uint64_t v_v_43_){
_start:
{
size_t v___x_44_; size_t v___x_45_; lean_object* v___x_46_; 
v___x_44_ = ((size_t)3ULL);
v___x_45_ = lean_usize_shift_left(v_i_42_, v___x_44_);
v___x_46_ = lean_byte_array_uset_uint64_le(v_a_41_, v___x_45_, v_v_43_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_set___redArg___boxed(lean_object* v_a_47_, lean_object* v_i_48_, lean_object* v_v_49_){
_start:
{
size_t v_i_boxed_50_; uint64_t v_v_boxed_51_; lean_object* v_res_52_; 
v_i_boxed_50_ = lean_unbox_usize(v_i_48_);
lean_dec(v_i_48_);
v_v_boxed_51_ = lean_unbox_uint64(v_v_49_);
lean_dec_ref(v_v_49_);
v_res_52_ = l_Nat_Big_BigNat_set___redArg(v_a_47_, v_i_boxed_50_, v_v_boxed_51_);
return v_res_52_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_set(lean_object* v_a_53_, size_t v_i_54_, lean_object* v_h_55_, uint64_t v_v_56_){
_start:
{
size_t v___x_57_; size_t v___x_58_; lean_object* v___x_59_; 
v___x_57_ = ((size_t)3ULL);
v___x_58_ = lean_usize_shift_left(v_i_54_, v___x_57_);
v___x_59_ = lean_byte_array_uset_uint64_le(v_a_53_, v___x_58_, v_v_56_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_set___boxed(lean_object* v_a_60_, lean_object* v_i_61_, lean_object* v_h_62_, lean_object* v_v_63_){
_start:
{
size_t v_i_boxed_64_; uint64_t v_v_boxed_65_; lean_object* v_res_66_; 
v_i_boxed_64_ = lean_unbox_usize(v_i_61_);
lean_dec(v_i_61_);
v_v_boxed_65_ = lean_unbox_uint64(v_v_63_);
lean_dec_ref(v_v_63_);
v_res_66_ = l_Nat_Big_BigNat_set(v_a_60_, v_i_boxed_64_, v_h_62_, v_v_boxed_65_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Big_Basic_0__ByteArray_size_match__1_splitter___redArg(lean_object* v_x_67_, lean_object* v_h__1_68_){
_start:
{
lean_object* v_data_69_; lean_object* v___x_70_; 
v_data_69_ = lean_byte_array_data(v_x_67_);
v___x_70_ = lean_apply_1(v_h__1_68_, v_data_69_);
return v___x_70_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Big_Basic_0__ByteArray_size_match__1_splitter(lean_object* v_motive_71_, lean_object* v_x_72_, lean_object* v_h__1_73_){
_start:
{
lean_object* v_data_74_; lean_object* v___x_75_; 
v_data_74_ = lean_byte_array_data(v_x_72_);
v___x_75_ = lean_apply_1(v_h__1_73_, v_data_74_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_zeros___redArg(size_t v_k_76_){
_start:
{
lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; uint8_t v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_77_ = lean_usize_to_nat(v_k_76_);
v___x_78_ = lean_unsigned_to_nat(8u);
v___x_79_ = lean_nat_mul(v___x_77_, v___x_78_);
lean_dec(v___x_77_);
v___x_80_ = lean_unsigned_to_nat(1u);
v___x_81_ = lean_nat_add(v___x_79_, v___x_80_);
v___x_82_ = 0;
v___x_83_ = lean_byte_array_replicate(v___x_81_, v___x_82_);
lean_dec(v___x_81_);
v___x_84_ = lean_byte_array_shrink(v___x_83_, v___x_79_);
lean_dec(v___x_79_);
return v___x_84_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_zeros___redArg___boxed(lean_object* v_k_85_){
_start:
{
size_t v_k_boxed_86_; lean_object* v_res_87_; 
v_k_boxed_86_ = lean_unbox_usize(v_k_85_);
lean_dec(v_k_85_);
v_res_87_ = l_Nat_Big_BigNat_zeros___redArg(v_k_boxed_86_);
return v_res_87_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_zeros(size_t v_k_88_, lean_object* v_h_89_){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; uint8_t v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_90_ = lean_usize_to_nat(v_k_88_);
v___x_91_ = lean_unsigned_to_nat(8u);
v___x_92_ = lean_nat_mul(v___x_90_, v___x_91_);
lean_dec(v___x_90_);
v___x_93_ = lean_unsigned_to_nat(1u);
v___x_94_ = lean_nat_add(v___x_92_, v___x_93_);
v___x_95_ = 0;
v___x_96_ = lean_byte_array_replicate(v___x_94_, v___x_95_);
lean_dec(v___x_94_);
v___x_97_ = lean_byte_array_shrink(v___x_96_, v___x_92_);
lean_dec(v___x_92_);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_zeros___boxed(lean_object* v_k_98_, lean_object* v_h_99_){
_start:
{
size_t v_k_boxed_100_; lean_object* v_res_101_; 
v_k_boxed_100_ = lean_unbox_usize(v_k_98_);
lean_dec(v_k_98_);
v_res_101_ = l_Nat_Big_BigNat_zeros(v_k_boxed_100_, v_h_99_);
return v_res_101_;
}
}
static lean_object* _init_l_Nat_Big_BigNat_empty(void){
_start:
{
lean_object* v___x_102_; uint8_t v___x_103_; lean_object* v___x_104_; 
v___x_102_ = lean_unsigned_to_nat(0u);
v___x_103_ = 0;
v___x_104_ = lean_byte_array_replicate(v___x_102_, v___x_103_);
return v___x_104_;
}
}
static lean_object* _init_l_Nat_Big_BigNat_instInhabited(void){
_start:
{
lean_object* v___x_105_; uint8_t v___x_106_; lean_object* v___x_107_; 
v___x_105_ = lean_unsigned_to_nat(0u);
v___x_106_ = 0;
v___x_107_ = lean_byte_array_replicate(v___x_105_, v___x_106_);
return v___x_107_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_outOfMemory___boxed(lean_object* v_x_00___x40_Init_Data_Nat_Big_Basic_3677976964____hygCtx___hyg_109_){
_start:
{
lean_object* v_res_110_; 
v_res_110_ = lean_bignum_panic_out_of_memory(v_x_00___x40_Init_Data_Nat_Big_Basic_3677976964____hygCtx___hyg_109_);
return v_res_110_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_take___redArg(lean_object* v_a_111_, size_t v_k_112_){
_start:
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_113_ = lean_usize_to_nat(v_k_112_);
v___x_114_ = lean_unsigned_to_nat(8u);
v___x_115_ = lean_nat_mul(v___x_113_, v___x_114_);
lean_dec(v___x_113_);
v___x_116_ = lean_byte_array_shrink(v_a_111_, v___x_115_);
lean_dec(v___x_115_);
return v___x_116_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_take___redArg___boxed(lean_object* v_a_117_, lean_object* v_k_118_){
_start:
{
size_t v_k_boxed_119_; lean_object* v_res_120_; 
v_k_boxed_119_ = lean_unbox_usize(v_k_118_);
lean_dec(v_k_118_);
v_res_120_ = l_Nat_Big_BigNat_take___redArg(v_a_117_, v_k_boxed_119_);
return v_res_120_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_take(lean_object* v_a_121_, size_t v_k_122_, lean_object* v_hk_123_){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_124_ = lean_usize_to_nat(v_k_122_);
v___x_125_ = lean_unsigned_to_nat(8u);
v___x_126_ = lean_nat_mul(v___x_124_, v___x_125_);
lean_dec(v___x_124_);
v___x_127_ = lean_byte_array_shrink(v_a_121_, v___x_126_);
lean_dec(v___x_126_);
return v___x_127_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_take___boxed(lean_object* v_a_128_, lean_object* v_k_129_, lean_object* v_hk_130_){
_start:
{
size_t v_k_boxed_131_; lean_object* v_res_132_; 
v_k_boxed_131_ = lean_unbox_usize(v_k_129_);
lean_dec(v_k_129_);
v_res_132_ = l_Nat_Big_BigNat_take(v_a_128_, v_k_boxed_131_, v_hk_130_);
return v_res_132_;
}
}
LEAN_EXPORT size_t l_Nat_Big_BigNat_topNonzero___redArg(lean_object* v_a_133_, size_t v_k_134_){
_start:
{
lean_object* v___x_135_; lean_object* v___x_136_; uint8_t v___x_137_; 
v___x_135_ = lean_unsigned_to_nat(0u);
v___x_136_ = lean_usize_to_nat(v_k_134_);
v___x_137_ = lean_nat_dec_lt(v___x_135_, v___x_136_);
lean_dec(v___x_136_);
if (v___x_137_ == 0)
{
return v_k_134_;
}
else
{
size_t v___x_138_; size_t v___x_139_; size_t v___x_140_; size_t v___x_141_; uint64_t v___x_142_; uint64_t v___x_143_; uint8_t v___x_144_; 
v___x_138_ = ((size_t)1ULL);
v___x_139_ = lean_usize_sub(v_k_134_, v___x_138_);
v___x_140_ = ((size_t)3ULL);
v___x_141_ = lean_usize_shift_left(v___x_139_, v___x_140_);
v___x_142_ = lean_byte_array_uget_uint64_le(v_a_133_, v___x_141_);
v___x_143_ = 0ULL;
v___x_144_ = lean_uint64_dec_eq(v___x_142_, v___x_143_);
if (v___x_144_ == 0)
{
return v_k_134_;
}
else
{
v_k_134_ = v___x_139_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_topNonzero___redArg___boxed(lean_object* v_a_146_, lean_object* v_k_147_){
_start:
{
size_t v_k_boxed_148_; size_t v_res_149_; lean_object* v_r_150_; 
v_k_boxed_148_ = lean_unbox_usize(v_k_147_);
lean_dec(v_k_147_);
v_res_149_ = l_Nat_Big_BigNat_topNonzero___redArg(v_a_146_, v_k_boxed_148_);
lean_dec_ref(v_a_146_);
v_r_150_ = lean_box_usize(v_res_149_);
return v_r_150_;
}
}
LEAN_EXPORT size_t l_Nat_Big_BigNat_topNonzero(lean_object* v_a_151_, size_t v_k_152_, lean_object* v_hk_153_){
_start:
{
size_t v___x_154_; 
v___x_154_ = l_Nat_Big_BigNat_topNonzero___redArg(v_a_151_, v_k_152_);
return v___x_154_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_topNonzero___boxed(lean_object* v_a_155_, lean_object* v_k_156_, lean_object* v_hk_157_){
_start:
{
size_t v_k_boxed_158_; size_t v_res_159_; lean_object* v_r_160_; 
v_k_boxed_158_ = lean_unbox_usize(v_k_156_);
lean_dec(v_k_156_);
v_res_159_ = l_Nat_Big_BigNat_topNonzero(v_a_155_, v_k_boxed_158_, v_hk_157_);
lean_dec_ref(v_a_155_);
v_r_160_ = lean_box_usize(v_res_159_);
return v_r_160_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_normalize(lean_object* v_a_161_){
_start:
{
size_t v___x_162_; size_t v___x_163_; size_t v___x_164_; size_t v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_162_ = lean_sarray_size(v_a_161_);
v___x_163_ = ((size_t)3ULL);
v___x_164_ = lean_usize_shift_right(v___x_162_, v___x_163_);
v___x_165_ = l_Nat_Big_BigNat_topNonzero___redArg(v_a_161_, v___x_164_);
v___x_166_ = lean_usize_to_nat(v___x_165_);
v___x_167_ = lean_unsigned_to_nat(8u);
v___x_168_ = lean_nat_mul(v___x_166_, v___x_167_);
lean_dec(v___x_166_);
v___x_169_ = lean_byte_array_shrink(v_a_161_, v___x_168_);
lean_dec(v___x_168_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addc(uint64_t v_a_170_, uint64_t v_b_171_, uint64_t v_k_172_){
_start:
{
uint64_t v_s_173_; uint64_t v_t_174_; uint64_t v___y_176_; uint64_t v___y_177_; uint64_t v___y_183_; uint8_t v___x_187_; 
v_s_173_ = lean_uint64_add(v_a_170_, v_b_171_);
v_t_174_ = lean_uint64_add(v_s_173_, v_k_172_);
v___x_187_ = lean_uint64_dec_lt(v_s_173_, v_a_170_);
if (v___x_187_ == 0)
{
uint64_t v___x_188_; 
v___x_188_ = 0ULL;
v___y_183_ = v___x_188_;
goto v___jp_182_;
}
else
{
uint64_t v___x_189_; 
v___x_189_ = 1ULL;
v___y_183_ = v___x_189_;
goto v___jp_182_;
}
v___jp_175_:
{
uint64_t v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_178_ = lean_uint64_add(v___y_176_, v___y_177_);
v___x_179_ = lean_box_uint64(v_t_174_);
v___x_180_ = lean_box_uint64(v___x_178_);
v___x_181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_181_, 0, v___x_179_);
lean_ctor_set(v___x_181_, 1, v___x_180_);
return v___x_181_;
}
v___jp_182_:
{
uint8_t v___x_184_; 
v___x_184_ = lean_uint64_dec_lt(v_t_174_, v_s_173_);
if (v___x_184_ == 0)
{
uint64_t v___x_185_; 
v___x_185_ = 0ULL;
v___y_176_ = v___y_183_;
v___y_177_ = v___x_185_;
goto v___jp_175_;
}
else
{
uint64_t v___x_186_; 
v___x_186_ = 1ULL;
v___y_176_ = v___y_183_;
v___y_177_ = v___x_186_;
goto v___jp_175_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addc___boxed(lean_object* v_a_190_, lean_object* v_b_191_, lean_object* v_k_192_){
_start:
{
uint64_t v_a_boxed_193_; uint64_t v_b_boxed_194_; uint64_t v_k_boxed_195_; lean_object* v_res_196_; 
v_a_boxed_193_ = lean_unbox_uint64(v_a_190_);
lean_dec_ref(v_a_190_);
v_b_boxed_194_ = lean_unbox_uint64(v_b_191_);
lean_dec_ref(v_b_191_);
v_k_boxed_195_ = lean_unbox_uint64(v_k_192_);
lean_dec_ref(v_k_192_);
v_res_196_ = l_Nat_Big_addc(v_a_boxed_193_, v_b_boxed_194_, v_k_boxed_195_);
return v_res_196_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subb(uint64_t v_a_197_, uint64_t v_b_198_, uint64_t v_k_199_){
_start:
{
uint64_t v_d_200_; uint64_t v___x_201_; uint64_t v___y_203_; uint64_t v___y_204_; uint64_t v___y_210_; uint8_t v___x_214_; 
v_d_200_ = lean_uint64_sub(v_a_197_, v_b_198_);
v___x_201_ = lean_uint64_sub(v_d_200_, v_k_199_);
v___x_214_ = lean_uint64_dec_lt(v_a_197_, v_b_198_);
if (v___x_214_ == 0)
{
uint64_t v___x_215_; 
v___x_215_ = 0ULL;
v___y_210_ = v___x_215_;
goto v___jp_209_;
}
else
{
uint64_t v___x_216_; 
v___x_216_ = 1ULL;
v___y_210_ = v___x_216_;
goto v___jp_209_;
}
v___jp_202_:
{
uint64_t v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; 
v___x_205_ = lean_uint64_add(v___y_203_, v___y_204_);
v___x_206_ = lean_box_uint64(v___x_201_);
v___x_207_ = lean_box_uint64(v___x_205_);
v___x_208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_208_, 0, v___x_206_);
lean_ctor_set(v___x_208_, 1, v___x_207_);
return v___x_208_;
}
v___jp_209_:
{
uint8_t v___x_211_; 
v___x_211_ = lean_uint64_dec_lt(v_d_200_, v_k_199_);
if (v___x_211_ == 0)
{
uint64_t v___x_212_; 
v___x_212_ = 0ULL;
v___y_203_ = v___y_210_;
v___y_204_ = v___x_212_;
goto v___jp_202_;
}
else
{
uint64_t v___x_213_; 
v___x_213_ = 1ULL;
v___y_203_ = v___y_210_;
v___y_204_ = v___x_213_;
goto v___jp_202_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subb___boxed(lean_object* v_a_217_, lean_object* v_b_218_, lean_object* v_k_219_){
_start:
{
uint64_t v_a_boxed_220_; uint64_t v_b_boxed_221_; uint64_t v_k_boxed_222_; lean_object* v_res_223_; 
v_a_boxed_220_ = lean_unbox_uint64(v_a_217_);
lean_dec_ref(v_a_217_);
v_b_boxed_221_ = lean_unbox_uint64(v_b_218_);
lean_dec_ref(v_b_218_);
v_k_boxed_222_ = lean_unbox_uint64(v_k_219_);
lean_dec_ref(v_k_219_);
v_res_223_ = l_Nat_Big_subb(v_a_boxed_220_, v_b_boxed_221_, v_k_boxed_222_);
return v_res_223_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulAdd(uint64_t v_a_224_, uint64_t v_b_225_, uint64_t v_c_226_, uint64_t v_k_227_){
_start:
{
uint64_t v___y_229_; uint64_t v___y_230_; uint64_t v___y_231_; uint64_t v_lo_236_; uint64_t v_hi_237_; uint64_t v_l1_238_; uint64_t v___y_240_; uint8_t v___x_246_; 
v_lo_236_ = lean_uint64_mul(v_a_224_, v_b_225_);
v_hi_237_ = lean_uint64_mul_hi(v_a_224_, v_b_225_);
v_l1_238_ = lean_uint64_add(v_lo_236_, v_c_226_);
v___x_246_ = lean_uint64_dec_lt(v_l1_238_, v_lo_236_);
if (v___x_246_ == 0)
{
uint64_t v___x_247_; 
v___x_247_ = 0ULL;
v___y_240_ = v___x_247_;
goto v___jp_239_;
}
else
{
uint64_t v___x_248_; 
v___x_248_ = 1ULL;
v___y_240_ = v___x_248_;
goto v___jp_239_;
}
v___jp_228_:
{
uint64_t v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_232_ = lean_uint64_add(v___y_229_, v___y_231_);
v___x_233_ = lean_box_uint64(v___y_230_);
v___x_234_ = lean_box_uint64(v___x_232_);
v___x_235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_235_, 0, v___x_233_);
lean_ctor_set(v___x_235_, 1, v___x_234_);
return v___x_235_;
}
v___jp_239_:
{
uint64_t v_h1_241_; uint64_t v_l2_242_; uint8_t v___x_243_; 
v_h1_241_ = lean_uint64_add(v_hi_237_, v___y_240_);
v_l2_242_ = lean_uint64_add(v_l1_238_, v_k_227_);
v___x_243_ = lean_uint64_dec_lt(v_l2_242_, v_l1_238_);
if (v___x_243_ == 0)
{
uint64_t v___x_244_; 
v___x_244_ = 0ULL;
v___y_229_ = v_h1_241_;
v___y_230_ = v_l2_242_;
v___y_231_ = v___x_244_;
goto v___jp_228_;
}
else
{
uint64_t v___x_245_; 
v___x_245_ = 1ULL;
v___y_229_ = v_h1_241_;
v___y_230_ = v_l2_242_;
v___y_231_ = v___x_245_;
goto v___jp_228_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulAdd___boxed(lean_object* v_a_249_, lean_object* v_b_250_, lean_object* v_c_251_, lean_object* v_k_252_){
_start:
{
uint64_t v_a_boxed_253_; uint64_t v_b_boxed_254_; uint64_t v_c_boxed_255_; uint64_t v_k_boxed_256_; lean_object* v_res_257_; 
v_a_boxed_253_ = lean_unbox_uint64(v_a_249_);
lean_dec_ref(v_a_249_);
v_b_boxed_254_ = lean_unbox_uint64(v_b_250_);
lean_dec_ref(v_b_250_);
v_c_boxed_255_ = lean_unbox_uint64(v_c_251_);
lean_dec_ref(v_c_251_);
v_k_boxed_256_ = lean_unbox_uint64(v_k_252_);
lean_dec_ref(v_k_252_);
v_res_257_ = l_Nat_Big_mulAdd(v_a_boxed_253_, v_b_boxed_254_, v_c_boxed_255_, v_k_boxed_256_);
return v_res_257_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divStep(uint64_t v_r_258_, uint64_t v_a_259_, uint64_t v_d_260_){
_start:
{
uint64_t v_q_261_; uint64_t v___x_262_; uint64_t v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; 
v_q_261_ = lean_uint64_div_wide(v_r_258_, v_a_259_, v_d_260_);
v___x_262_ = lean_uint64_mul(v_q_261_, v_d_260_);
v___x_263_ = lean_uint64_sub(v_a_259_, v___x_262_);
v___x_264_ = lean_box_uint64(v_q_261_);
v___x_265_ = lean_box_uint64(v___x_263_);
v___x_266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_266_, 0, v___x_264_);
lean_ctor_set(v___x_266_, 1, v___x_265_);
return v___x_266_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divStep___boxed(lean_object* v_r_267_, lean_object* v_a_268_, lean_object* v_d_269_){
_start:
{
uint64_t v_r_boxed_270_; uint64_t v_a_boxed_271_; uint64_t v_d_boxed_272_; lean_object* v_res_273_; 
v_r_boxed_270_ = lean_unbox_uint64(v_r_267_);
lean_dec_ref(v_r_267_);
v_a_boxed_271_ = lean_unbox_uint64(v_a_268_);
lean_dec_ref(v_a_268_);
v_d_boxed_272_ = lean_unbox_uint64(v_d_269_);
lean_dec_ref(v_d_269_);
v_res_273_ = l_Nat_Big_divStep(v_r_boxed_270_, v_a_boxed_271_, v_d_boxed_272_);
return v_res_273_;
}
}
LEAN_EXPORT uint8_t l_Nat_Big_cmpLoop___redArg(lean_object* v_a_274_, lean_object* v_b_275_, size_t v_i_276_){
_start:
{
lean_object* v___x_277_; lean_object* v___x_278_; uint8_t v___x_279_; 
v___x_277_ = lean_unsigned_to_nat(0u);
v___x_278_ = lean_usize_to_nat(v_i_276_);
v___x_279_ = lean_nat_dec_lt(v___x_277_, v___x_278_);
lean_dec(v___x_278_);
if (v___x_279_ == 0)
{
uint8_t v___x_280_; 
v___x_280_ = 1;
return v___x_280_;
}
else
{
size_t v___x_281_; size_t v___x_282_; size_t v___x_283_; size_t v___x_284_; uint64_t v_x_285_; uint64_t v_y_286_; uint8_t v___x_287_; 
v___x_281_ = ((size_t)1ULL);
v___x_282_ = lean_usize_sub(v_i_276_, v___x_281_);
v___x_283_ = ((size_t)3ULL);
v___x_284_ = lean_usize_shift_left(v___x_282_, v___x_283_);
v_x_285_ = lean_byte_array_uget_uint64_le(v_a_274_, v___x_284_);
v_y_286_ = lean_byte_array_uget_uint64_le(v_b_275_, v___x_284_);
v___x_287_ = lean_uint64_dec_eq(v_x_285_, v_y_286_);
if (v___x_287_ == 0)
{
uint8_t v___x_288_; 
v___x_288_ = lean_uint64_dec_lt(v_x_285_, v_y_286_);
if (v___x_288_ == 0)
{
uint8_t v___x_289_; 
v___x_289_ = 2;
return v___x_289_;
}
else
{
uint8_t v___x_290_; 
v___x_290_ = 0;
return v___x_290_;
}
}
else
{
v_i_276_ = v___x_282_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_cmpLoop___redArg___boxed(lean_object* v_a_292_, lean_object* v_b_293_, lean_object* v_i_294_){
_start:
{
size_t v_i_boxed_295_; uint8_t v_res_296_; lean_object* v_r_297_; 
v_i_boxed_295_ = lean_unbox_usize(v_i_294_);
lean_dec(v_i_294_);
v_res_296_ = l_Nat_Big_cmpLoop___redArg(v_a_292_, v_b_293_, v_i_boxed_295_);
lean_dec_ref(v_b_293_);
lean_dec_ref(v_a_292_);
v_r_297_ = lean_box(v_res_296_);
return v_r_297_;
}
}
LEAN_EXPORT uint8_t l_Nat_Big_cmpLoop(lean_object* v_a_298_, lean_object* v_b_299_, size_t v_i_300_, lean_object* v_ha_301_, lean_object* v_hb_302_){
_start:
{
uint8_t v___x_303_; 
v___x_303_ = l_Nat_Big_cmpLoop___redArg(v_a_298_, v_b_299_, v_i_300_);
return v___x_303_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_cmpLoop___boxed(lean_object* v_a_304_, lean_object* v_b_305_, lean_object* v_i_306_, lean_object* v_ha_307_, lean_object* v_hb_308_){
_start:
{
size_t v_i_boxed_309_; uint8_t v_res_310_; lean_object* v_r_311_; 
v_i_boxed_309_ = lean_unbox_usize(v_i_306_);
lean_dec(v_i_306_);
v_res_310_ = l_Nat_Big_cmpLoop(v_a_304_, v_b_305_, v_i_boxed_309_, v_ha_307_, v_hb_308_);
lean_dec_ref(v_b_305_);
lean_dec_ref(v_a_304_);
v_r_311_ = lean_box(v_res_310_);
return v_r_311_;
}
}
LEAN_EXPORT uint8_t l_Nat_Big_cmp(lean_object* v_a_312_, lean_object* v_b_313_){
_start:
{
size_t v___x_314_; size_t v___x_315_; size_t v_la_316_; size_t v___x_317_; size_t v_lb_318_; uint8_t v___x_319_; 
v___x_314_ = lean_sarray_size(v_a_312_);
v___x_315_ = ((size_t)3ULL);
v_la_316_ = lean_usize_shift_right(v___x_314_, v___x_315_);
v___x_317_ = lean_sarray_size(v_b_313_);
v_lb_318_ = lean_usize_shift_right(v___x_317_, v___x_315_);
v___x_319_ = lean_usize_dec_eq(v_la_316_, v_lb_318_);
if (v___x_319_ == 0)
{
uint8_t v___x_320_; 
v___x_320_ = lean_usize_dec_lt(v_la_316_, v_lb_318_);
if (v___x_320_ == 0)
{
uint8_t v___x_321_; 
v___x_321_ = 2;
return v___x_321_;
}
else
{
uint8_t v___x_322_; 
v___x_322_ = 0;
return v___x_322_;
}
}
else
{
uint8_t v___x_323_; 
v___x_323_ = l_Nat_Big_cmpLoop___redArg(v_a_312_, v_b_313_, v_la_316_);
return v___x_323_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_cmp___boxed(lean_object* v_a_324_, lean_object* v_b_325_){
_start:
{
uint8_t v_res_326_; lean_object* v_r_327_; 
v_res_326_ = l_Nat_Big_cmp(v_a_324_, v_b_325_);
lean_dec_ref(v_b_325_);
lean_dec_ref(v_a_324_);
v_r_327_ = lean_box(v_res_326_);
return v_r_327_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addTail___redArg(lean_object* v_a_328_, size_t v_la_329_, size_t v_i_330_, uint64_t v_k_331_, lean_object* v_c_332_){
_start:
{
uint8_t v___x_333_; 
v___x_333_ = lean_usize_dec_lt(v_i_330_, v_la_329_);
if (v___x_333_ == 0)
{
size_t v___x_334_; size_t v___x_335_; lean_object* v___x_336_; 
v___x_334_ = ((size_t)3ULL);
v___x_335_ = lean_usize_shift_left(v_i_330_, v___x_334_);
v___x_336_ = lean_byte_array_uset_uint64_le(v_c_332_, v___x_335_, v_k_331_);
return v___x_336_;
}
else
{
size_t v___x_337_; size_t v___x_338_; uint64_t v_s_339_; uint64_t v_t_340_; uint64_t v___y_342_; uint64_t v___y_343_; uint64_t v___y_350_; uint8_t v___x_354_; 
v___x_337_ = ((size_t)3ULL);
v___x_338_ = lean_usize_shift_left(v_i_330_, v___x_337_);
v_s_339_ = lean_byte_array_uget_uint64_le(v_a_328_, v___x_338_);
v_t_340_ = lean_uint64_add(v_s_339_, v_k_331_);
v___x_354_ = lean_uint64_dec_lt(v_s_339_, v_s_339_);
if (v___x_354_ == 0)
{
uint64_t v___x_355_; 
v___x_355_ = 0ULL;
v___y_350_ = v___x_355_;
goto v___jp_349_;
}
else
{
uint64_t v___x_356_; 
v___x_356_ = 1ULL;
v___y_350_ = v___x_356_;
goto v___jp_349_;
}
v___jp_341_:
{
uint64_t v___x_344_; size_t v___x_345_; size_t v___x_346_; lean_object* v___x_347_; 
v___x_344_ = lean_uint64_add(v___y_342_, v___y_343_);
v___x_345_ = ((size_t)1ULL);
v___x_346_ = lean_usize_add(v_i_330_, v___x_345_);
v___x_347_ = lean_byte_array_uset_uint64_le(v_c_332_, v___x_338_, v_t_340_);
v_i_330_ = v___x_346_;
v_k_331_ = v___x_344_;
v_c_332_ = v___x_347_;
goto _start;
}
v___jp_349_:
{
uint8_t v___x_351_; 
v___x_351_ = lean_uint64_dec_lt(v_t_340_, v_s_339_);
if (v___x_351_ == 0)
{
uint64_t v___x_352_; 
v___x_352_ = 0ULL;
v___y_342_ = v___y_350_;
v___y_343_ = v___x_352_;
goto v___jp_341_;
}
else
{
uint64_t v___x_353_; 
v___x_353_ = 1ULL;
v___y_342_ = v___y_350_;
v___y_343_ = v___x_353_;
goto v___jp_341_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addTail___redArg___boxed(lean_object* v_a_357_, lean_object* v_la_358_, lean_object* v_i_359_, lean_object* v_k_360_, lean_object* v_c_361_){
_start:
{
size_t v_la_boxed_362_; size_t v_i_boxed_363_; uint64_t v_k_boxed_364_; lean_object* v_res_365_; 
v_la_boxed_362_ = lean_unbox_usize(v_la_358_);
lean_dec(v_la_358_);
v_i_boxed_363_ = lean_unbox_usize(v_i_359_);
lean_dec(v_i_359_);
v_k_boxed_364_ = lean_unbox_uint64(v_k_360_);
lean_dec_ref(v_k_360_);
v_res_365_ = l_Nat_Big_addTail___redArg(v_a_357_, v_la_boxed_362_, v_i_boxed_363_, v_k_boxed_364_, v_c_361_);
lean_dec_ref(v_a_357_);
return v_res_365_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addTail(lean_object* v_a_366_, size_t v_la_367_, size_t v_i_368_, lean_object* v_hla_369_, uint64_t v_k_370_, lean_object* v_c_371_, lean_object* v_hc_372_, lean_object* v_hi_373_){
_start:
{
lean_object* v___x_374_; 
v___x_374_ = l_Nat_Big_addTail___redArg(v_a_366_, v_la_367_, v_i_368_, v_k_370_, v_c_371_);
return v___x_374_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addTail___boxed(lean_object* v_a_375_, lean_object* v_la_376_, lean_object* v_i_377_, lean_object* v_hla_378_, lean_object* v_k_379_, lean_object* v_c_380_, lean_object* v_hc_381_, lean_object* v_hi_382_){
_start:
{
size_t v_la_boxed_383_; size_t v_i_boxed_384_; uint64_t v_k_boxed_385_; lean_object* v_res_386_; 
v_la_boxed_383_ = lean_unbox_usize(v_la_376_);
lean_dec(v_la_376_);
v_i_boxed_384_ = lean_unbox_usize(v_i_377_);
lean_dec(v_i_377_);
v_k_boxed_385_ = lean_unbox_uint64(v_k_379_);
lean_dec_ref(v_k_379_);
v_res_386_ = l_Nat_Big_addTail(v_a_375_, v_la_boxed_383_, v_i_boxed_384_, v_hla_378_, v_k_boxed_385_, v_c_380_, v_hc_381_, v_hi_382_);
lean_dec_ref(v_a_375_);
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addLoop___redArg(lean_object* v_a_387_, lean_object* v_b_388_, size_t v_la_389_, size_t v_lb_390_, size_t v_i_391_, uint64_t v_k_392_, lean_object* v_c_393_){
_start:
{
uint8_t v___x_394_; 
v___x_394_ = lean_usize_dec_lt(v_i_391_, v_lb_390_);
if (v___x_394_ == 0)
{
lean_object* v___x_395_; 
v___x_395_ = l_Nat_Big_addTail___redArg(v_a_387_, v_la_389_, v_i_391_, v_k_392_, v_c_393_);
return v___x_395_;
}
else
{
size_t v___x_396_; size_t v___x_397_; uint64_t v___x_398_; uint64_t v___x_399_; uint64_t v_s_400_; uint64_t v_t_401_; uint64_t v___y_403_; uint64_t v___y_404_; uint64_t v___y_411_; uint8_t v___x_415_; 
v___x_396_ = ((size_t)3ULL);
v___x_397_ = lean_usize_shift_left(v_i_391_, v___x_396_);
v___x_398_ = lean_byte_array_uget_uint64_le(v_a_387_, v___x_397_);
v___x_399_ = lean_byte_array_uget_uint64_le(v_b_388_, v___x_397_);
v_s_400_ = lean_uint64_add(v___x_398_, v___x_399_);
v_t_401_ = lean_uint64_add(v_s_400_, v_k_392_);
v___x_415_ = lean_uint64_dec_lt(v_s_400_, v___x_398_);
if (v___x_415_ == 0)
{
uint64_t v___x_416_; 
v___x_416_ = 0ULL;
v___y_411_ = v___x_416_;
goto v___jp_410_;
}
else
{
uint64_t v___x_417_; 
v___x_417_ = 1ULL;
v___y_411_ = v___x_417_;
goto v___jp_410_;
}
v___jp_402_:
{
uint64_t v___x_405_; size_t v___x_406_; size_t v___x_407_; lean_object* v___x_408_; 
v___x_405_ = lean_uint64_add(v___y_403_, v___y_404_);
v___x_406_ = ((size_t)1ULL);
v___x_407_ = lean_usize_add(v_i_391_, v___x_406_);
v___x_408_ = lean_byte_array_uset_uint64_le(v_c_393_, v___x_397_, v_t_401_);
v_i_391_ = v___x_407_;
v_k_392_ = v___x_405_;
v_c_393_ = v___x_408_;
goto _start;
}
v___jp_410_:
{
uint8_t v___x_412_; 
v___x_412_ = lean_uint64_dec_lt(v_t_401_, v_s_400_);
if (v___x_412_ == 0)
{
uint64_t v___x_413_; 
v___x_413_ = 0ULL;
v___y_403_ = v___y_411_;
v___y_404_ = v___x_413_;
goto v___jp_402_;
}
else
{
uint64_t v___x_414_; 
v___x_414_ = 1ULL;
v___y_403_ = v___y_411_;
v___y_404_ = v___x_414_;
goto v___jp_402_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addLoop___redArg___boxed(lean_object* v_a_418_, lean_object* v_b_419_, lean_object* v_la_420_, lean_object* v_lb_421_, lean_object* v_i_422_, lean_object* v_k_423_, lean_object* v_c_424_){
_start:
{
size_t v_la_boxed_425_; size_t v_lb_boxed_426_; size_t v_i_boxed_427_; uint64_t v_k_boxed_428_; lean_object* v_res_429_; 
v_la_boxed_425_ = lean_unbox_usize(v_la_420_);
lean_dec(v_la_420_);
v_lb_boxed_426_ = lean_unbox_usize(v_lb_421_);
lean_dec(v_lb_421_);
v_i_boxed_427_ = lean_unbox_usize(v_i_422_);
lean_dec(v_i_422_);
v_k_boxed_428_ = lean_unbox_uint64(v_k_423_);
lean_dec_ref(v_k_423_);
v_res_429_ = l_Nat_Big_addLoop___redArg(v_a_418_, v_b_419_, v_la_boxed_425_, v_lb_boxed_426_, v_i_boxed_427_, v_k_boxed_428_, v_c_424_);
lean_dec_ref(v_b_419_);
lean_dec_ref(v_a_418_);
return v_res_429_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addLoop(lean_object* v_a_430_, lean_object* v_b_431_, size_t v_la_432_, size_t v_lb_433_, size_t v_i_434_, lean_object* v_hla_435_, lean_object* v_hlb_436_, lean_object* v_hab_437_, uint64_t v_k_438_, lean_object* v_c_439_, lean_object* v_hc_440_, lean_object* v_hi_441_){
_start:
{
lean_object* v___x_442_; 
v___x_442_ = l_Nat_Big_addLoop___redArg(v_a_430_, v_b_431_, v_la_432_, v_lb_433_, v_i_434_, v_k_438_, v_c_439_);
return v___x_442_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addLoop___boxed(lean_object* v_a_443_, lean_object* v_b_444_, lean_object* v_la_445_, lean_object* v_lb_446_, lean_object* v_i_447_, lean_object* v_hla_448_, lean_object* v_hlb_449_, lean_object* v_hab_450_, lean_object* v_k_451_, lean_object* v_c_452_, lean_object* v_hc_453_, lean_object* v_hi_454_){
_start:
{
size_t v_la_boxed_455_; size_t v_lb_boxed_456_; size_t v_i_boxed_457_; uint64_t v_k_boxed_458_; lean_object* v_res_459_; 
v_la_boxed_455_ = lean_unbox_usize(v_la_445_);
lean_dec(v_la_445_);
v_lb_boxed_456_ = lean_unbox_usize(v_lb_446_);
lean_dec(v_lb_446_);
v_i_boxed_457_ = lean_unbox_usize(v_i_447_);
lean_dec(v_i_447_);
v_k_boxed_458_ = lean_unbox_uint64(v_k_451_);
lean_dec_ref(v_k_451_);
v_res_459_ = l_Nat_Big_addLoop(v_a_443_, v_b_444_, v_la_boxed_455_, v_lb_boxed_456_, v_i_boxed_457_, v_hla_448_, v_hlb_449_, v_hab_450_, v_k_boxed_458_, v_c_452_, v_hc_453_, v_hi_454_);
lean_dec_ref(v_b_444_);
lean_dec_ref(v_a_443_);
return v_res_459_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addCore___redArg(lean_object* v_a_460_, lean_object* v_b_461_){
_start:
{
size_t v___x_462_; size_t v___x_463_; size_t v___x_464_; size_t v___x_465_; size_t v___x_466_; size_t v___x_467_; uint64_t v___x_468_; size_t v___x_469_; size_t v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; uint8_t v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_462_ = lean_sarray_size(v_a_460_);
v___x_463_ = ((size_t)3ULL);
v___x_464_ = lean_usize_shift_right(v___x_462_, v___x_463_);
v___x_465_ = lean_sarray_size(v_b_461_);
v___x_466_ = lean_usize_shift_right(v___x_465_, v___x_463_);
v___x_467_ = ((size_t)0ULL);
v___x_468_ = 0ULL;
v___x_469_ = ((size_t)1ULL);
v___x_470_ = lean_usize_add(v___x_464_, v___x_469_);
v___x_471_ = lean_usize_to_nat(v___x_470_);
v___x_472_ = lean_unsigned_to_nat(8u);
v___x_473_ = lean_nat_mul(v___x_471_, v___x_472_);
lean_dec(v___x_471_);
v___x_474_ = lean_unsigned_to_nat(1u);
v___x_475_ = lean_nat_add(v___x_473_, v___x_474_);
v___x_476_ = 0;
v___x_477_ = lean_byte_array_replicate(v___x_475_, v___x_476_);
lean_dec(v___x_475_);
v___x_478_ = lean_byte_array_shrink(v___x_477_, v___x_473_);
lean_dec(v___x_473_);
v___x_479_ = l_Nat_Big_addLoop___redArg(v_a_460_, v_b_461_, v___x_464_, v___x_466_, v___x_467_, v___x_468_, v___x_478_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addCore___redArg___boxed(lean_object* v_a_480_, lean_object* v_b_481_){
_start:
{
lean_object* v_res_482_; 
v_res_482_ = l_Nat_Big_addCore___redArg(v_a_480_, v_b_481_);
lean_dec_ref(v_b_481_);
lean_dec_ref(v_a_480_);
return v_res_482_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addCore(lean_object* v_a_483_, lean_object* v_b_484_, lean_object* v_hab_485_, lean_object* v_h_486_){
_start:
{
lean_object* v___x_487_; 
v___x_487_ = l_Nat_Big_addCore___redArg(v_a_483_, v_b_484_);
return v___x_487_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addCore___boxed(lean_object* v_a_488_, lean_object* v_b_489_, lean_object* v_hab_490_, lean_object* v_h_491_){
_start:
{
lean_object* v_res_492_; 
v_res_492_ = l_Nat_Big_addCore(v_a_488_, v_b_489_, v_hab_490_, v_h_491_);
lean_dec_ref(v_b_489_);
lean_dec_ref(v_a_488_);
return v_res_492_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_add(lean_object* v_a_493_, lean_object* v_b_494_){
_start:
{
lean_object* v___x_495_; lean_object* v___x_496_; uint8_t v___x_497_; 
v___x_495_ = l_Nat_Big_BigNat_n(v_b_494_);
v___x_496_ = l_Nat_Big_BigNat_n(v_a_493_);
v___x_497_ = lean_nat_dec_le(v___x_495_, v___x_496_);
if (v___x_497_ == 0)
{
lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___y_503_; lean_object* v___x_515_; lean_object* v___x_516_; uint8_t v___x_517_; 
lean_dec(v___x_496_);
v___x_498_ = lean_unsigned_to_nat(1u);
v___x_499_ = lean_nat_add(v___x_495_, v___x_498_);
lean_dec(v___x_495_);
v___x_500_ = lean_unsigned_to_nat(8u);
v___x_501_ = lean_nat_mul(v___x_499_, v___x_500_);
lean_dec(v___x_499_);
v___x_515_ = l_System_Platform_numBits;
v___x_516_ = lean_unsigned_to_nat(64u);
v___x_517_ = lean_nat_dec_eq(v___x_515_, v___x_516_);
if (v___x_517_ == 0)
{
lean_object* v___x_518_; 
v___x_518_ = lean_unsigned_to_nat(268435456u);
v___y_503_ = v___x_518_;
goto v___jp_502_;
}
else
{
lean_object* v___x_519_; 
v___x_519_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_503_ = v___x_519_;
goto v___jp_502_;
}
v___jp_502_:
{
uint8_t v___x_504_; 
v___x_504_ = lean_nat_dec_le(v___x_501_, v___y_503_);
lean_dec(v___y_503_);
lean_dec(v___x_501_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_505_ = lean_box(0);
v___x_506_ = lean_bignum_panic_out_of_memory(v___x_505_);
return v___x_506_;
}
else
{
lean_object* v___x_507_; size_t v___x_508_; size_t v___x_509_; size_t v___x_510_; size_t v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; 
v___x_507_ = l_Nat_Big_addCore___redArg(v_b_494_, v_a_493_);
v___x_508_ = lean_sarray_size(v___x_507_);
v___x_509_ = ((size_t)3ULL);
v___x_510_ = lean_usize_shift_right(v___x_508_, v___x_509_);
v___x_511_ = l_Nat_Big_BigNat_topNonzero___redArg(v___x_507_, v___x_510_);
v___x_512_ = lean_usize_to_nat(v___x_511_);
v___x_513_ = lean_nat_mul(v___x_512_, v___x_500_);
lean_dec(v___x_512_);
v___x_514_ = lean_byte_array_shrink(v___x_507_, v___x_513_);
lean_dec(v___x_513_);
return v___x_514_;
}
}
}
else
{
lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___y_525_; lean_object* v___x_537_; lean_object* v___x_538_; uint8_t v___x_539_; 
lean_dec(v___x_495_);
v___x_520_ = lean_unsigned_to_nat(1u);
v___x_521_ = lean_nat_add(v___x_496_, v___x_520_);
lean_dec(v___x_496_);
v___x_522_ = lean_unsigned_to_nat(8u);
v___x_523_ = lean_nat_mul(v___x_521_, v___x_522_);
lean_dec(v___x_521_);
v___x_537_ = l_System_Platform_numBits;
v___x_538_ = lean_unsigned_to_nat(64u);
v___x_539_ = lean_nat_dec_eq(v___x_537_, v___x_538_);
if (v___x_539_ == 0)
{
lean_object* v___x_540_; 
v___x_540_ = lean_unsigned_to_nat(268435456u);
v___y_525_ = v___x_540_;
goto v___jp_524_;
}
else
{
lean_object* v___x_541_; 
v___x_541_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_525_ = v___x_541_;
goto v___jp_524_;
}
v___jp_524_:
{
uint8_t v___x_526_; 
v___x_526_ = lean_nat_dec_le(v___x_523_, v___y_525_);
lean_dec(v___y_525_);
lean_dec(v___x_523_);
if (v___x_526_ == 0)
{
lean_object* v___x_527_; lean_object* v___x_528_; 
v___x_527_ = lean_box(0);
v___x_528_ = lean_bignum_panic_out_of_memory(v___x_527_);
return v___x_528_;
}
else
{
lean_object* v___x_529_; size_t v___x_530_; size_t v___x_531_; size_t v___x_532_; size_t v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; 
v___x_529_ = l_Nat_Big_addCore___redArg(v_a_493_, v_b_494_);
v___x_530_ = lean_sarray_size(v___x_529_);
v___x_531_ = ((size_t)3ULL);
v___x_532_ = lean_usize_shift_right(v___x_530_, v___x_531_);
v___x_533_ = l_Nat_Big_BigNat_topNonzero___redArg(v___x_529_, v___x_532_);
v___x_534_ = lean_usize_to_nat(v___x_533_);
v___x_535_ = lean_nat_mul(v___x_534_, v___x_522_);
lean_dec(v___x_534_);
v___x_536_ = lean_byte_array_shrink(v___x_529_, v___x_535_);
lean_dec(v___x_535_);
return v___x_536_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_add___boxed(lean_object* v_a_542_, lean_object* v_b_543_){
_start:
{
lean_object* v_res_544_; 
v_res_544_ = l_Nat_Big_add(v_a_542_, v_b_543_);
lean_dec_ref(v_b_543_);
lean_dec_ref(v_a_542_);
return v_res_544_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subTail___redArg(lean_object* v_a_545_, size_t v_la_546_, size_t v_i_547_, uint64_t v_k_548_, lean_object* v_c_549_){
_start:
{
uint8_t v___x_550_; 
v___x_550_ = lean_usize_dec_lt(v_i_547_, v_la_546_);
if (v___x_550_ == 0)
{
return v_c_549_;
}
else
{
size_t v___x_551_; size_t v___x_552_; uint64_t v_d_553_; uint64_t v___x_554_; uint64_t v___x_555_; uint64_t v___y_557_; uint64_t v___y_558_; uint64_t v___y_565_; uint8_t v___x_568_; 
v___x_551_ = ((size_t)3ULL);
v___x_552_ = lean_usize_shift_left(v_i_547_, v___x_551_);
v_d_553_ = lean_byte_array_uget_uint64_le(v_a_545_, v___x_552_);
v___x_554_ = 0ULL;
v___x_555_ = lean_uint64_sub(v_d_553_, v_k_548_);
v___x_568_ = lean_uint64_dec_lt(v_d_553_, v___x_554_);
if (v___x_568_ == 0)
{
v___y_565_ = v___x_554_;
goto v___jp_564_;
}
else
{
uint64_t v___x_569_; 
v___x_569_ = 1ULL;
v___y_565_ = v___x_569_;
goto v___jp_564_;
}
v___jp_556_:
{
uint64_t v___x_559_; size_t v___x_560_; size_t v___x_561_; lean_object* v___x_562_; 
v___x_559_ = lean_uint64_add(v___y_557_, v___y_558_);
v___x_560_ = ((size_t)1ULL);
v___x_561_ = lean_usize_add(v_i_547_, v___x_560_);
v___x_562_ = lean_byte_array_uset_uint64_le(v_c_549_, v___x_552_, v___x_555_);
v_i_547_ = v___x_561_;
v_k_548_ = v___x_559_;
v_c_549_ = v___x_562_;
goto _start;
}
v___jp_564_:
{
uint8_t v___x_566_; 
v___x_566_ = lean_uint64_dec_lt(v_d_553_, v_k_548_);
if (v___x_566_ == 0)
{
v___y_557_ = v___y_565_;
v___y_558_ = v___x_554_;
goto v___jp_556_;
}
else
{
uint64_t v___x_567_; 
v___x_567_ = 1ULL;
v___y_557_ = v___y_565_;
v___y_558_ = v___x_567_;
goto v___jp_556_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subTail___redArg___boxed(lean_object* v_a_570_, lean_object* v_la_571_, lean_object* v_i_572_, lean_object* v_k_573_, lean_object* v_c_574_){
_start:
{
size_t v_la_boxed_575_; size_t v_i_boxed_576_; uint64_t v_k_boxed_577_; lean_object* v_res_578_; 
v_la_boxed_575_ = lean_unbox_usize(v_la_571_);
lean_dec(v_la_571_);
v_i_boxed_576_ = lean_unbox_usize(v_i_572_);
lean_dec(v_i_572_);
v_k_boxed_577_ = lean_unbox_uint64(v_k_573_);
lean_dec_ref(v_k_573_);
v_res_578_ = l_Nat_Big_subTail___redArg(v_a_570_, v_la_boxed_575_, v_i_boxed_576_, v_k_boxed_577_, v_c_574_);
lean_dec_ref(v_a_570_);
return v_res_578_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subTail(lean_object* v_a_579_, size_t v_la_580_, size_t v_i_581_, lean_object* v_hla_582_, uint64_t v_k_583_, lean_object* v_c_584_, lean_object* v_hc_585_, lean_object* v___hi_586_){
_start:
{
lean_object* v___x_587_; 
v___x_587_ = l_Nat_Big_subTail___redArg(v_a_579_, v_la_580_, v_i_581_, v_k_583_, v_c_584_);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subTail___boxed(lean_object* v_a_588_, lean_object* v_la_589_, lean_object* v_i_590_, lean_object* v_hla_591_, lean_object* v_k_592_, lean_object* v_c_593_, lean_object* v_hc_594_, lean_object* v___hi_595_){
_start:
{
size_t v_la_boxed_596_; size_t v_i_boxed_597_; uint64_t v_k_boxed_598_; lean_object* v_res_599_; 
v_la_boxed_596_ = lean_unbox_usize(v_la_589_);
lean_dec(v_la_589_);
v_i_boxed_597_ = lean_unbox_usize(v_i_590_);
lean_dec(v_i_590_);
v_k_boxed_598_ = lean_unbox_uint64(v_k_592_);
lean_dec_ref(v_k_592_);
v_res_599_ = l_Nat_Big_subTail(v_a_588_, v_la_boxed_596_, v_i_boxed_597_, v_hla_591_, v_k_boxed_598_, v_c_593_, v_hc_594_, v___hi_595_);
lean_dec_ref(v_a_588_);
return v_res_599_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subLoop___redArg(lean_object* v_a_600_, lean_object* v_b_601_, size_t v_la_602_, size_t v_lb_603_, size_t v_i_604_, uint64_t v_k_605_, lean_object* v_c_606_){
_start:
{
uint8_t v___x_607_; 
v___x_607_ = lean_usize_dec_lt(v_i_604_, v_lb_603_);
if (v___x_607_ == 0)
{
lean_object* v___x_608_; 
v___x_608_ = l_Nat_Big_subTail___redArg(v_a_600_, v_la_602_, v_i_604_, v_k_605_, v_c_606_);
return v___x_608_;
}
else
{
size_t v___x_609_; size_t v___x_610_; uint64_t v___x_611_; uint64_t v___x_612_; uint64_t v_d_613_; uint64_t v___x_614_; uint64_t v___y_616_; uint64_t v___y_617_; uint64_t v___y_624_; uint8_t v___x_628_; 
v___x_609_ = ((size_t)3ULL);
v___x_610_ = lean_usize_shift_left(v_i_604_, v___x_609_);
v___x_611_ = lean_byte_array_uget_uint64_le(v_a_600_, v___x_610_);
v___x_612_ = lean_byte_array_uget_uint64_le(v_b_601_, v___x_610_);
v_d_613_ = lean_uint64_sub(v___x_611_, v___x_612_);
v___x_614_ = lean_uint64_sub(v_d_613_, v_k_605_);
v___x_628_ = lean_uint64_dec_lt(v___x_611_, v___x_612_);
if (v___x_628_ == 0)
{
uint64_t v___x_629_; 
v___x_629_ = 0ULL;
v___y_624_ = v___x_629_;
goto v___jp_623_;
}
else
{
uint64_t v___x_630_; 
v___x_630_ = 1ULL;
v___y_624_ = v___x_630_;
goto v___jp_623_;
}
v___jp_615_:
{
uint64_t v___x_618_; size_t v___x_619_; size_t v___x_620_; lean_object* v___x_621_; 
v___x_618_ = lean_uint64_add(v___y_616_, v___y_617_);
v___x_619_ = ((size_t)1ULL);
v___x_620_ = lean_usize_add(v_i_604_, v___x_619_);
v___x_621_ = lean_byte_array_uset_uint64_le(v_c_606_, v___x_610_, v___x_614_);
v_i_604_ = v___x_620_;
v_k_605_ = v___x_618_;
v_c_606_ = v___x_621_;
goto _start;
}
v___jp_623_:
{
uint8_t v___x_625_; 
v___x_625_ = lean_uint64_dec_lt(v_d_613_, v_k_605_);
if (v___x_625_ == 0)
{
uint64_t v___x_626_; 
v___x_626_ = 0ULL;
v___y_616_ = v___y_624_;
v___y_617_ = v___x_626_;
goto v___jp_615_;
}
else
{
uint64_t v___x_627_; 
v___x_627_ = 1ULL;
v___y_616_ = v___y_624_;
v___y_617_ = v___x_627_;
goto v___jp_615_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subLoop___redArg___boxed(lean_object* v_a_631_, lean_object* v_b_632_, lean_object* v_la_633_, lean_object* v_lb_634_, lean_object* v_i_635_, lean_object* v_k_636_, lean_object* v_c_637_){
_start:
{
size_t v_la_boxed_638_; size_t v_lb_boxed_639_; size_t v_i_boxed_640_; uint64_t v_k_boxed_641_; lean_object* v_res_642_; 
v_la_boxed_638_ = lean_unbox_usize(v_la_633_);
lean_dec(v_la_633_);
v_lb_boxed_639_ = lean_unbox_usize(v_lb_634_);
lean_dec(v_lb_634_);
v_i_boxed_640_ = lean_unbox_usize(v_i_635_);
lean_dec(v_i_635_);
v_k_boxed_641_ = lean_unbox_uint64(v_k_636_);
lean_dec_ref(v_k_636_);
v_res_642_ = l_Nat_Big_subLoop___redArg(v_a_631_, v_b_632_, v_la_boxed_638_, v_lb_boxed_639_, v_i_boxed_640_, v_k_boxed_641_, v_c_637_);
lean_dec_ref(v_b_632_);
lean_dec_ref(v_a_631_);
return v_res_642_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subLoop(lean_object* v_a_643_, lean_object* v_b_644_, size_t v_la_645_, size_t v_lb_646_, size_t v_i_647_, lean_object* v_hla_648_, lean_object* v_hlb_649_, lean_object* v_hab_650_, uint64_t v_k_651_, lean_object* v_c_652_, lean_object* v_hc_653_, lean_object* v_hi_654_){
_start:
{
lean_object* v___x_655_; 
v___x_655_ = l_Nat_Big_subLoop___redArg(v_a_643_, v_b_644_, v_la_645_, v_lb_646_, v_i_647_, v_k_651_, v_c_652_);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subLoop___boxed(lean_object* v_a_656_, lean_object* v_b_657_, lean_object* v_la_658_, lean_object* v_lb_659_, lean_object* v_i_660_, lean_object* v_hla_661_, lean_object* v_hlb_662_, lean_object* v_hab_663_, lean_object* v_k_664_, lean_object* v_c_665_, lean_object* v_hc_666_, lean_object* v_hi_667_){
_start:
{
size_t v_la_boxed_668_; size_t v_lb_boxed_669_; size_t v_i_boxed_670_; uint64_t v_k_boxed_671_; lean_object* v_res_672_; 
v_la_boxed_668_ = lean_unbox_usize(v_la_658_);
lean_dec(v_la_658_);
v_lb_boxed_669_ = lean_unbox_usize(v_lb_659_);
lean_dec(v_lb_659_);
v_i_boxed_670_ = lean_unbox_usize(v_i_660_);
lean_dec(v_i_660_);
v_k_boxed_671_ = lean_unbox_uint64(v_k_664_);
lean_dec_ref(v_k_664_);
v_res_672_ = l_Nat_Big_subLoop(v_a_656_, v_b_657_, v_la_boxed_668_, v_lb_boxed_669_, v_i_boxed_670_, v_hla_661_, v_hlb_662_, v_hab_663_, v_k_boxed_671_, v_c_665_, v_hc_666_, v_hi_667_);
lean_dec_ref(v_b_657_);
lean_dec_ref(v_a_656_);
return v_res_672_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subCore___redArg(lean_object* v_a_673_, lean_object* v_b_674_){
_start:
{
size_t v___x_675_; size_t v___x_676_; size_t v___x_677_; size_t v___x_678_; size_t v___x_679_; size_t v___x_680_; uint64_t v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; uint8_t v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; 
v___x_675_ = lean_sarray_size(v_a_673_);
v___x_676_ = ((size_t)3ULL);
v___x_677_ = lean_usize_shift_right(v___x_675_, v___x_676_);
v___x_678_ = lean_sarray_size(v_b_674_);
v___x_679_ = lean_usize_shift_right(v___x_678_, v___x_676_);
v___x_680_ = ((size_t)0ULL);
v___x_681_ = 0ULL;
v___x_682_ = lean_usize_to_nat(v___x_677_);
v___x_683_ = lean_unsigned_to_nat(8u);
v___x_684_ = lean_nat_mul(v___x_682_, v___x_683_);
lean_dec(v___x_682_);
v___x_685_ = lean_unsigned_to_nat(1u);
v___x_686_ = lean_nat_add(v___x_684_, v___x_685_);
v___x_687_ = 0;
v___x_688_ = lean_byte_array_replicate(v___x_686_, v___x_687_);
lean_dec(v___x_686_);
v___x_689_ = lean_byte_array_shrink(v___x_688_, v___x_684_);
lean_dec(v___x_684_);
v___x_690_ = l_Nat_Big_subLoop___redArg(v_a_673_, v_b_674_, v___x_677_, v___x_679_, v___x_680_, v___x_681_, v___x_689_);
return v___x_690_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subCore___redArg___boxed(lean_object* v_a_691_, lean_object* v_b_692_){
_start:
{
lean_object* v_res_693_; 
v_res_693_ = l_Nat_Big_subCore___redArg(v_a_691_, v_b_692_);
lean_dec_ref(v_b_692_);
lean_dec_ref(v_a_691_);
return v_res_693_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subCore(lean_object* v_a_694_, lean_object* v_b_695_, lean_object* v_hab_696_){
_start:
{
lean_object* v___x_697_; 
v___x_697_ = l_Nat_Big_subCore___redArg(v_a_694_, v_b_695_);
return v___x_697_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subCore___boxed(lean_object* v_a_698_, lean_object* v_b_699_, lean_object* v_hab_700_){
_start:
{
lean_object* v_res_701_; 
v_res_701_ = l_Nat_Big_subCore(v_a_698_, v_b_699_, v_hab_700_);
lean_dec_ref(v_b_699_);
lean_dec_ref(v_a_698_);
return v_res_701_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_sub(lean_object* v_a_702_, lean_object* v_b_703_){
_start:
{
uint8_t v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; uint8_t v___x_708_; 
v___x_704_ = l_Nat_Big_cmp(v_a_702_, v_b_703_);
v___x_705_ = lean_box(v___x_704_);
v___x_706_ = lean_obj_tag_nat(v___x_705_);
lean_dec(v___x_705_);
v___x_707_ = lean_unsigned_to_nat(0u);
v___x_708_ = lean_nat_dec_eq(v___x_706_, v___x_707_);
if (v___x_708_ == 0)
{
lean_object* v___x_709_; lean_object* v___x_710_; uint8_t v___x_711_; 
v___x_709_ = l_Nat_Big_BigNat_n(v_b_703_);
v___x_710_ = l_Nat_Big_BigNat_n(v_a_702_);
v___x_711_ = lean_nat_dec_le(v___x_709_, v___x_710_);
lean_dec(v___x_710_);
lean_dec(v___x_709_);
if (v___x_711_ == 0)
{
uint8_t v___x_712_; lean_object* v___x_713_; 
v___x_712_ = 0;
v___x_713_ = lean_byte_array_replicate(v___x_707_, v___x_712_);
return v___x_713_;
}
else
{
lean_object* v___x_714_; size_t v___x_715_; size_t v___x_716_; size_t v___x_717_; size_t v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; 
v___x_714_ = l_Nat_Big_subCore___redArg(v_a_702_, v_b_703_);
v___x_715_ = lean_sarray_size(v___x_714_);
v___x_716_ = ((size_t)3ULL);
v___x_717_ = lean_usize_shift_right(v___x_715_, v___x_716_);
v___x_718_ = l_Nat_Big_BigNat_topNonzero___redArg(v___x_714_, v___x_717_);
v___x_719_ = lean_usize_to_nat(v___x_718_);
v___x_720_ = lean_unsigned_to_nat(8u);
v___x_721_ = lean_nat_mul(v___x_719_, v___x_720_);
lean_dec(v___x_719_);
v___x_722_ = lean_byte_array_shrink(v___x_714_, v___x_721_);
lean_dec(v___x_721_);
return v___x_722_;
}
}
else
{
uint8_t v___x_723_; lean_object* v___x_724_; 
v___x_723_ = 0;
v___x_724_ = lean_byte_array_replicate(v___x_707_, v___x_723_);
return v___x_724_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_sub___boxed(lean_object* v_a_725_, lean_object* v_b_726_){
_start:
{
lean_object* v_res_727_; 
v_res_727_ = l_Nat_Big_sub(v_a_725_, v_b_726_);
lean_dec_ref(v_b_726_);
lean_dec_ref(v_a_725_);
return v_res_727_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_copyLoop___redArg(lean_object* v_a_728_, size_t v_la_729_, size_t v_q_730_, size_t v_i_731_, lean_object* v_c_732_){
_start:
{
uint8_t v___x_733_; 
v___x_733_ = lean_usize_dec_lt(v_i_731_, v_la_729_);
if (v___x_733_ == 0)
{
return v_c_732_;
}
else
{
size_t v___x_734_; size_t v___x_735_; size_t v___x_736_; size_t v___x_737_; size_t v___x_738_; uint64_t v___x_739_; size_t v___x_740_; lean_object* v___x_741_; 
v___x_734_ = ((size_t)1ULL);
v___x_735_ = lean_usize_add(v_i_731_, v___x_734_);
v___x_736_ = lean_usize_add(v_q_730_, v_i_731_);
v___x_737_ = ((size_t)3ULL);
v___x_738_ = lean_usize_shift_left(v_i_731_, v___x_737_);
v___x_739_ = lean_byte_array_uget_uint64_le(v_a_728_, v___x_738_);
v___x_740_ = lean_usize_shift_left(v___x_736_, v___x_737_);
v___x_741_ = lean_byte_array_uset_uint64_le(v_c_732_, v___x_740_, v___x_739_);
v_i_731_ = v___x_735_;
v_c_732_ = v___x_741_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_copyLoop___redArg___boxed(lean_object* v_a_743_, lean_object* v_la_744_, lean_object* v_q_745_, lean_object* v_i_746_, lean_object* v_c_747_){
_start:
{
size_t v_la_boxed_748_; size_t v_q_boxed_749_; size_t v_i_boxed_750_; lean_object* v_res_751_; 
v_la_boxed_748_ = lean_unbox_usize(v_la_744_);
lean_dec(v_la_744_);
v_q_boxed_749_ = lean_unbox_usize(v_q_745_);
lean_dec(v_q_745_);
v_i_boxed_750_ = lean_unbox_usize(v_i_746_);
lean_dec(v_i_746_);
v_res_751_ = l_Nat_Big_copyLoop___redArg(v_a_743_, v_la_boxed_748_, v_q_boxed_749_, v_i_boxed_750_, v_c_747_);
lean_dec_ref(v_a_743_);
return v_res_751_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_copyLoop(lean_object* v_a_752_, size_t v_la_753_, size_t v_q_754_, size_t v_i_755_, lean_object* v_hla_756_, lean_object* v_c_757_, lean_object* v_hc_758_, lean_object* v___hi_759_){
_start:
{
lean_object* v___x_760_; 
v___x_760_ = l_Nat_Big_copyLoop___redArg(v_a_752_, v_la_753_, v_q_754_, v_i_755_, v_c_757_);
return v___x_760_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_copyLoop___boxed(lean_object* v_a_761_, lean_object* v_la_762_, lean_object* v_q_763_, lean_object* v_i_764_, lean_object* v_hla_765_, lean_object* v_c_766_, lean_object* v_hc_767_, lean_object* v___hi_768_){
_start:
{
size_t v_la_boxed_769_; size_t v_q_boxed_770_; size_t v_i_boxed_771_; lean_object* v_res_772_; 
v_la_boxed_769_ = lean_unbox_usize(v_la_762_);
lean_dec(v_la_762_);
v_q_boxed_770_ = lean_unbox_usize(v_q_763_);
lean_dec(v_q_763_);
v_i_boxed_771_ = lean_unbox_usize(v_i_764_);
lean_dec(v_i_764_);
v_res_772_ = l_Nat_Big_copyLoop(v_a_761_, v_la_boxed_769_, v_q_boxed_770_, v_i_boxed_771_, v_hla_765_, v_c_766_, v_hc_767_, v___hi_768_);
lean_dec_ref(v_a_761_);
return v_res_772_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shlLoop___redArg(lean_object* v_a_773_, size_t v_la_774_, size_t v_q_775_, uint64_t v_s_776_, size_t v_i_777_, uint64_t v_prev_778_, lean_object* v_c_779_){
_start:
{
uint8_t v___x_780_; 
v___x_780_ = lean_usize_dec_lt(v_i_777_, v_la_774_);
if (v___x_780_ == 0)
{
size_t v___x_781_; uint64_t v___x_782_; uint64_t v___x_783_; uint64_t v___x_784_; size_t v___x_785_; size_t v___x_786_; lean_object* v___x_787_; 
v___x_781_ = lean_usize_add(v_q_775_, v_la_774_);
v___x_782_ = 64ULL;
v___x_783_ = lean_uint64_sub(v___x_782_, v_s_776_);
v___x_784_ = lean_uint64_shift_right(v_prev_778_, v___x_783_);
v___x_785_ = ((size_t)3ULL);
v___x_786_ = lean_usize_shift_left(v___x_781_, v___x_785_);
v___x_787_ = lean_byte_array_uset_uint64_le(v_c_779_, v___x_786_, v___x_784_);
return v___x_787_;
}
else
{
size_t v___x_788_; size_t v___x_789_; uint64_t v_x_790_; size_t v___x_791_; size_t v___x_792_; size_t v___x_793_; uint64_t v___x_794_; uint64_t v___x_795_; uint64_t v___x_796_; uint64_t v___x_797_; uint64_t v___x_798_; size_t v___x_799_; lean_object* v___x_800_; 
v___x_788_ = ((size_t)3ULL);
v___x_789_ = lean_usize_shift_left(v_i_777_, v___x_788_);
v_x_790_ = lean_byte_array_uget_uint64_le(v_a_773_, v___x_789_);
v___x_791_ = ((size_t)1ULL);
v___x_792_ = lean_usize_add(v_i_777_, v___x_791_);
v___x_793_ = lean_usize_add(v_q_775_, v_i_777_);
v___x_794_ = lean_uint64_shift_left(v_x_790_, v_s_776_);
v___x_795_ = 64ULL;
v___x_796_ = lean_uint64_sub(v___x_795_, v_s_776_);
v___x_797_ = lean_uint64_shift_right(v_prev_778_, v___x_796_);
v___x_798_ = lean_uint64_lor(v___x_794_, v___x_797_);
v___x_799_ = lean_usize_shift_left(v___x_793_, v___x_788_);
v___x_800_ = lean_byte_array_uset_uint64_le(v_c_779_, v___x_799_, v___x_798_);
v_i_777_ = v___x_792_;
v_prev_778_ = v_x_790_;
v_c_779_ = v___x_800_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shlLoop___redArg___boxed(lean_object* v_a_802_, lean_object* v_la_803_, lean_object* v_q_804_, lean_object* v_s_805_, lean_object* v_i_806_, lean_object* v_prev_807_, lean_object* v_c_808_){
_start:
{
size_t v_la_boxed_809_; size_t v_q_boxed_810_; uint64_t v_s_boxed_811_; size_t v_i_boxed_812_; uint64_t v_prev_boxed_813_; lean_object* v_res_814_; 
v_la_boxed_809_ = lean_unbox_usize(v_la_803_);
lean_dec(v_la_803_);
v_q_boxed_810_ = lean_unbox_usize(v_q_804_);
lean_dec(v_q_804_);
v_s_boxed_811_ = lean_unbox_uint64(v_s_805_);
lean_dec_ref(v_s_805_);
v_i_boxed_812_ = lean_unbox_usize(v_i_806_);
lean_dec(v_i_806_);
v_prev_boxed_813_ = lean_unbox_uint64(v_prev_807_);
lean_dec_ref(v_prev_807_);
v_res_814_ = l_Nat_Big_shlLoop___redArg(v_a_802_, v_la_boxed_809_, v_q_boxed_810_, v_s_boxed_811_, v_i_boxed_812_, v_prev_boxed_813_, v_c_808_);
lean_dec_ref(v_a_802_);
return v_res_814_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shlLoop(lean_object* v_a_815_, size_t v_la_816_, size_t v_q_817_, uint64_t v_s_818_, size_t v_i_819_, lean_object* v_hla_820_, uint64_t v_prev_821_, lean_object* v_c_822_, lean_object* v_hc_823_, lean_object* v___hi_824_){
_start:
{
lean_object* v___x_825_; 
v___x_825_ = l_Nat_Big_shlLoop___redArg(v_a_815_, v_la_816_, v_q_817_, v_s_818_, v_i_819_, v_prev_821_, v_c_822_);
return v___x_825_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shlLoop___boxed(lean_object* v_a_826_, lean_object* v_la_827_, lean_object* v_q_828_, lean_object* v_s_829_, lean_object* v_i_830_, lean_object* v_hla_831_, lean_object* v_prev_832_, lean_object* v_c_833_, lean_object* v_hc_834_, lean_object* v___hi_835_){
_start:
{
size_t v_la_boxed_836_; size_t v_q_boxed_837_; uint64_t v_s_boxed_838_; size_t v_i_boxed_839_; uint64_t v_prev_boxed_840_; lean_object* v_res_841_; 
v_la_boxed_836_ = lean_unbox_usize(v_la_827_);
lean_dec(v_la_827_);
v_q_boxed_837_ = lean_unbox_usize(v_q_828_);
lean_dec(v_q_828_);
v_s_boxed_838_ = lean_unbox_uint64(v_s_829_);
lean_dec_ref(v_s_829_);
v_i_boxed_839_ = lean_unbox_usize(v_i_830_);
lean_dec(v_i_830_);
v_prev_boxed_840_ = lean_unbox_uint64(v_prev_832_);
lean_dec_ref(v_prev_832_);
v_res_841_ = l_Nat_Big_shlLoop(v_a_826_, v_la_boxed_836_, v_q_boxed_837_, v_s_boxed_838_, v_i_boxed_839_, v_hla_831_, v_prev_boxed_840_, v_c_833_, v_hc_834_, v___hi_835_);
lean_dec_ref(v_a_826_);
return v_res_841_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftLeft(lean_object* v_a_842_, size_t v_sh_843_){
_start:
{
lean_object* v___y_845_; size_t v___x_854_; size_t v_q_855_; size_t v___x_856_; size_t v___x_857_; uint64_t v_s_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___y_867_; lean_object* v___x_889_; lean_object* v___x_890_; uint8_t v___x_891_; 
v___x_854_ = ((size_t)6ULL);
v_q_855_ = lean_usize_shift_right(v_sh_843_, v___x_854_);
v___x_856_ = ((size_t)63ULL);
v___x_857_ = lean_usize_land(v_sh_843_, v___x_856_);
v_s_858_ = lean_usize_to_uint64(v___x_857_);
v___x_859_ = l_Nat_Big_BigNat_n(v_a_842_);
v___x_860_ = lean_usize_to_nat(v_q_855_);
v___x_861_ = lean_nat_add(v___x_859_, v___x_860_);
lean_dec(v___x_860_);
lean_dec(v___x_859_);
v___x_862_ = lean_unsigned_to_nat(1u);
v___x_863_ = lean_nat_add(v___x_861_, v___x_862_);
lean_dec(v___x_861_);
v___x_864_ = lean_unsigned_to_nat(8u);
v___x_865_ = lean_nat_mul(v___x_863_, v___x_864_);
lean_dec(v___x_863_);
v___x_889_ = l_System_Platform_numBits;
v___x_890_ = lean_unsigned_to_nat(64u);
v___x_891_ = lean_nat_dec_eq(v___x_889_, v___x_890_);
if (v___x_891_ == 0)
{
lean_object* v___x_892_; 
v___x_892_ = lean_unsigned_to_nat(268435456u);
v___y_867_ = v___x_892_;
goto v___jp_866_;
}
else
{
lean_object* v___x_893_; 
v___x_893_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_867_ = v___x_893_;
goto v___jp_866_;
}
v___jp_844_:
{
size_t v___x_846_; size_t v___x_847_; size_t v___x_848_; size_t v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; 
v___x_846_ = lean_sarray_size(v___y_845_);
v___x_847_ = ((size_t)3ULL);
v___x_848_ = lean_usize_shift_right(v___x_846_, v___x_847_);
v___x_849_ = l_Nat_Big_BigNat_topNonzero___redArg(v___y_845_, v___x_848_);
v___x_850_ = lean_usize_to_nat(v___x_849_);
v___x_851_ = lean_unsigned_to_nat(8u);
v___x_852_ = lean_nat_mul(v___x_850_, v___x_851_);
lean_dec(v___x_850_);
v___x_853_ = lean_byte_array_shrink(v___y_845_, v___x_852_);
lean_dec(v___x_852_);
return v___x_853_;
}
v___jp_866_:
{
uint8_t v___x_868_; 
v___x_868_ = lean_nat_dec_le(v___x_865_, v___y_867_);
lean_dec(v___y_867_);
lean_dec(v___x_865_);
if (v___x_868_ == 0)
{
lean_object* v___x_869_; lean_object* v___x_870_; 
v___x_869_ = lean_box(0);
v___x_870_ = lean_bignum_panic_out_of_memory(v___x_869_);
return v___x_870_;
}
else
{
size_t v___x_871_; size_t v___x_872_; size_t v___x_873_; size_t v___x_874_; size_t v___x_875_; size_t v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; uint8_t v___x_880_; lean_object* v___x_881_; lean_object* v_c_882_; uint64_t v___x_883_; uint8_t v___x_884_; 
v___x_871_ = lean_sarray_size(v_a_842_);
v___x_872_ = ((size_t)3ULL);
v___x_873_ = lean_usize_shift_right(v___x_871_, v___x_872_);
v___x_874_ = lean_usize_add(v___x_873_, v_q_855_);
v___x_875_ = ((size_t)1ULL);
v___x_876_ = lean_usize_add(v___x_874_, v___x_875_);
v___x_877_ = lean_usize_to_nat(v___x_876_);
v___x_878_ = lean_nat_mul(v___x_877_, v___x_864_);
lean_dec(v___x_877_);
v___x_879_ = lean_nat_add(v___x_878_, v___x_862_);
v___x_880_ = 0;
v___x_881_ = lean_byte_array_replicate(v___x_879_, v___x_880_);
lean_dec(v___x_879_);
v_c_882_ = lean_byte_array_shrink(v___x_881_, v___x_878_);
lean_dec(v___x_878_);
v___x_883_ = 0ULL;
v___x_884_ = lean_uint64_dec_eq(v_s_858_, v___x_883_);
if (v___x_884_ == 0)
{
size_t v___x_885_; lean_object* v___x_886_; 
v___x_885_ = ((size_t)0ULL);
v___x_886_ = l_Nat_Big_shlLoop___redArg(v_a_842_, v___x_873_, v_q_855_, v_s_858_, v___x_885_, v___x_883_, v_c_882_);
v___y_845_ = v___x_886_;
goto v___jp_844_;
}
else
{
size_t v___x_887_; lean_object* v___x_888_; 
v___x_887_ = ((size_t)0ULL);
v___x_888_ = l_Nat_Big_copyLoop___redArg(v_a_842_, v___x_873_, v_q_855_, v___x_887_, v_c_882_);
v___y_845_ = v___x_888_;
goto v___jp_844_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftLeft___boxed(lean_object* v_a_894_, lean_object* v_sh_895_){
_start:
{
size_t v_sh_boxed_896_; lean_object* v_res_897_; 
v_sh_boxed_896_ = lean_unbox_usize(v_sh_895_);
lean_dec(v_sh_895_);
v_res_897_ = l_Nat_Big_shiftLeft(v_a_894_, v_sh_boxed_896_);
lean_dec_ref(v_a_894_);
return v_res_897_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_copyDown___redArg(lean_object* v_a_898_, size_t v_q_899_, size_t v_n_900_, size_t v_i_901_, lean_object* v_c_902_){
_start:
{
uint8_t v___x_903_; 
v___x_903_ = lean_usize_dec_lt(v_i_901_, v_n_900_);
if (v___x_903_ == 0)
{
return v_c_902_;
}
else
{
size_t v___x_904_; size_t v___x_905_; size_t v___x_906_; size_t v___x_907_; size_t v___x_908_; uint64_t v___x_909_; size_t v___x_910_; lean_object* v___x_911_; 
v___x_904_ = ((size_t)1ULL);
v___x_905_ = lean_usize_add(v_i_901_, v___x_904_);
v___x_906_ = lean_usize_add(v_q_899_, v_i_901_);
v___x_907_ = ((size_t)3ULL);
v___x_908_ = lean_usize_shift_left(v___x_906_, v___x_907_);
v___x_909_ = lean_byte_array_uget_uint64_le(v_a_898_, v___x_908_);
v___x_910_ = lean_usize_shift_left(v_i_901_, v___x_907_);
v___x_911_ = lean_byte_array_uset_uint64_le(v_c_902_, v___x_910_, v___x_909_);
v_i_901_ = v___x_905_;
v_c_902_ = v___x_911_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_copyDown___redArg___boxed(lean_object* v_a_913_, lean_object* v_q_914_, lean_object* v_n_915_, lean_object* v_i_916_, lean_object* v_c_917_){
_start:
{
size_t v_q_boxed_918_; size_t v_n_boxed_919_; size_t v_i_boxed_920_; lean_object* v_res_921_; 
v_q_boxed_918_ = lean_unbox_usize(v_q_914_);
lean_dec(v_q_914_);
v_n_boxed_919_ = lean_unbox_usize(v_n_915_);
lean_dec(v_n_915_);
v_i_boxed_920_ = lean_unbox_usize(v_i_916_);
lean_dec(v_i_916_);
v_res_921_ = l_Nat_Big_copyDown___redArg(v_a_913_, v_q_boxed_918_, v_n_boxed_919_, v_i_boxed_920_, v_c_917_);
lean_dec_ref(v_a_913_);
return v_res_921_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_copyDown(lean_object* v_a_922_, size_t v_q_923_, size_t v_n_924_, lean_object* v_hqn_925_, size_t v_i_926_, lean_object* v_c_927_, lean_object* v_hc_928_, lean_object* v___hi_929_){
_start:
{
lean_object* v___x_930_; 
v___x_930_ = l_Nat_Big_copyDown___redArg(v_a_922_, v_q_923_, v_n_924_, v_i_926_, v_c_927_);
return v___x_930_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_copyDown___boxed(lean_object* v_a_931_, lean_object* v_q_932_, lean_object* v_n_933_, lean_object* v_hqn_934_, lean_object* v_i_935_, lean_object* v_c_936_, lean_object* v_hc_937_, lean_object* v___hi_938_){
_start:
{
size_t v_q_boxed_939_; size_t v_n_boxed_940_; size_t v_i_boxed_941_; lean_object* v_res_942_; 
v_q_boxed_939_ = lean_unbox_usize(v_q_932_);
lean_dec(v_q_932_);
v_n_boxed_940_ = lean_unbox_usize(v_n_933_);
lean_dec(v_n_933_);
v_i_boxed_941_ = lean_unbox_usize(v_i_935_);
lean_dec(v_i_935_);
v_res_942_ = l_Nat_Big_copyDown(v_a_931_, v_q_boxed_939_, v_n_boxed_940_, v_hqn_934_, v_i_boxed_941_, v_c_936_, v_hc_937_, v___hi_938_);
lean_dec_ref(v_a_931_);
return v_res_942_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shrLoop___redArg(lean_object* v_a_943_, size_t v_q_944_, size_t v_n_945_, uint64_t v_s_946_, size_t v_i_947_, lean_object* v_c_948_){
_start:
{
uint8_t v___x_949_; 
v___x_949_ = lean_usize_dec_lt(v_i_947_, v_n_945_);
if (v___x_949_ == 0)
{
return v_c_948_;
}
else
{
size_t v___x_950_; size_t v___x_951_; size_t v___x_952_; uint64_t v_x_953_; size_t v___x_954_; size_t v___x_955_; uint64_t v___y_957_; uint8_t v___x_966_; 
v___x_950_ = lean_usize_add(v_q_944_, v_i_947_);
v___x_951_ = ((size_t)3ULL);
v___x_952_ = lean_usize_shift_left(v___x_950_, v___x_951_);
v_x_953_ = lean_byte_array_uget_uint64_le(v_a_943_, v___x_952_);
v___x_954_ = ((size_t)1ULL);
v___x_955_ = lean_usize_add(v_i_947_, v___x_954_);
v___x_966_ = lean_usize_dec_lt(v___x_955_, v_n_945_);
if (v___x_966_ == 0)
{
uint64_t v___x_967_; 
v___x_967_ = 0ULL;
v___y_957_ = v___x_967_;
goto v___jp_956_;
}
else
{
size_t v___x_968_; size_t v___x_969_; uint64_t v___x_970_; 
v___x_968_ = lean_usize_add(v___x_950_, v___x_954_);
v___x_969_ = lean_usize_shift_left(v___x_968_, v___x_951_);
v___x_970_ = lean_byte_array_uget_uint64_le(v_a_943_, v___x_969_);
v___y_957_ = v___x_970_;
goto v___jp_956_;
}
v___jp_956_:
{
uint64_t v___x_958_; uint64_t v___x_959_; uint64_t v___x_960_; uint64_t v___x_961_; uint64_t v___x_962_; size_t v___x_963_; lean_object* v___x_964_; 
v___x_958_ = lean_uint64_shift_right(v_x_953_, v_s_946_);
v___x_959_ = 64ULL;
v___x_960_ = lean_uint64_sub(v___x_959_, v_s_946_);
v___x_961_ = lean_uint64_shift_left(v___y_957_, v___x_960_);
v___x_962_ = lean_uint64_lor(v___x_958_, v___x_961_);
v___x_963_ = lean_usize_shift_left(v_i_947_, v___x_951_);
v___x_964_ = lean_byte_array_uset_uint64_le(v_c_948_, v___x_963_, v___x_962_);
v_i_947_ = v___x_955_;
v_c_948_ = v___x_964_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shrLoop___redArg___boxed(lean_object* v_a_971_, lean_object* v_q_972_, lean_object* v_n_973_, lean_object* v_s_974_, lean_object* v_i_975_, lean_object* v_c_976_){
_start:
{
size_t v_q_boxed_977_; size_t v_n_boxed_978_; uint64_t v_s_boxed_979_; size_t v_i_boxed_980_; lean_object* v_res_981_; 
v_q_boxed_977_ = lean_unbox_usize(v_q_972_);
lean_dec(v_q_972_);
v_n_boxed_978_ = lean_unbox_usize(v_n_973_);
lean_dec(v_n_973_);
v_s_boxed_979_ = lean_unbox_uint64(v_s_974_);
lean_dec_ref(v_s_974_);
v_i_boxed_980_ = lean_unbox_usize(v_i_975_);
lean_dec(v_i_975_);
v_res_981_ = l_Nat_Big_shrLoop___redArg(v_a_971_, v_q_boxed_977_, v_n_boxed_978_, v_s_boxed_979_, v_i_boxed_980_, v_c_976_);
lean_dec_ref(v_a_971_);
return v_res_981_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shrLoop(lean_object* v_a_982_, size_t v_q_983_, size_t v_n_984_, uint64_t v_s_985_, lean_object* v_hqn_986_, size_t v_i_987_, lean_object* v_c_988_, lean_object* v_hc_989_, lean_object* v___hi_990_){
_start:
{
lean_object* v___x_991_; 
v___x_991_ = l_Nat_Big_shrLoop___redArg(v_a_982_, v_q_983_, v_n_984_, v_s_985_, v_i_987_, v_c_988_);
return v___x_991_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shrLoop___boxed(lean_object* v_a_992_, lean_object* v_q_993_, lean_object* v_n_994_, lean_object* v_s_995_, lean_object* v_hqn_996_, lean_object* v_i_997_, lean_object* v_c_998_, lean_object* v_hc_999_, lean_object* v___hi_1000_){
_start:
{
size_t v_q_boxed_1001_; size_t v_n_boxed_1002_; uint64_t v_s_boxed_1003_; size_t v_i_boxed_1004_; lean_object* v_res_1005_; 
v_q_boxed_1001_ = lean_unbox_usize(v_q_993_);
lean_dec(v_q_993_);
v_n_boxed_1002_ = lean_unbox_usize(v_n_994_);
lean_dec(v_n_994_);
v_s_boxed_1003_ = lean_unbox_uint64(v_s_995_);
lean_dec_ref(v_s_995_);
v_i_boxed_1004_ = lean_unbox_usize(v_i_997_);
lean_dec(v_i_997_);
v_res_1005_ = l_Nat_Big_shrLoop(v_a_992_, v_q_boxed_1001_, v_n_boxed_1002_, v_s_boxed_1003_, v_hqn_996_, v_i_boxed_1004_, v_c_998_, v_hc_999_, v___hi_1000_);
lean_dec_ref(v_a_992_);
return v_res_1005_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftRight(lean_object* v_a_1006_, size_t v_sh_1007_){
_start:
{
lean_object* v___y_1009_; size_t v___x_1018_; size_t v_q_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; uint8_t v___x_1022_; 
v___x_1018_ = ((size_t)6ULL);
v_q_1019_ = lean_usize_shift_right(v_sh_1007_, v___x_1018_);
v___x_1020_ = lean_usize_to_nat(v_q_1019_);
v___x_1021_ = l_Nat_Big_BigNat_n(v_a_1006_);
v___x_1022_ = lean_nat_dec_lt(v___x_1020_, v___x_1021_);
lean_dec(v___x_1021_);
lean_dec(v___x_1020_);
if (v___x_1022_ == 0)
{
lean_object* v___x_1023_; uint8_t v___x_1024_; lean_object* v___x_1025_; 
v___x_1023_ = lean_unsigned_to_nat(0u);
v___x_1024_ = 0;
v___x_1025_ = lean_byte_array_replicate(v___x_1023_, v___x_1024_);
return v___x_1025_;
}
else
{
size_t v___x_1026_; size_t v___x_1027_; uint64_t v_s_1028_; size_t v___x_1029_; size_t v___x_1030_; size_t v___x_1031_; size_t v_n_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; uint8_t v___x_1038_; lean_object* v___x_1039_; lean_object* v_c_1040_; uint64_t v___x_1041_; uint8_t v___x_1042_; 
v___x_1026_ = ((size_t)63ULL);
v___x_1027_ = lean_usize_land(v_sh_1007_, v___x_1026_);
v_s_1028_ = lean_usize_to_uint64(v___x_1027_);
v___x_1029_ = lean_sarray_size(v_a_1006_);
v___x_1030_ = ((size_t)3ULL);
v___x_1031_ = lean_usize_shift_right(v___x_1029_, v___x_1030_);
v_n_1032_ = lean_usize_sub(v___x_1031_, v_q_1019_);
v___x_1033_ = lean_usize_to_nat(v_n_1032_);
v___x_1034_ = lean_unsigned_to_nat(8u);
v___x_1035_ = lean_nat_mul(v___x_1033_, v___x_1034_);
lean_dec(v___x_1033_);
v___x_1036_ = lean_unsigned_to_nat(1u);
v___x_1037_ = lean_nat_add(v___x_1035_, v___x_1036_);
v___x_1038_ = 0;
v___x_1039_ = lean_byte_array_replicate(v___x_1037_, v___x_1038_);
lean_dec(v___x_1037_);
v_c_1040_ = lean_byte_array_shrink(v___x_1039_, v___x_1035_);
lean_dec(v___x_1035_);
v___x_1041_ = 0ULL;
v___x_1042_ = lean_uint64_dec_eq(v_s_1028_, v___x_1041_);
if (v___x_1042_ == 0)
{
size_t v___x_1043_; lean_object* v___x_1044_; 
v___x_1043_ = ((size_t)0ULL);
v___x_1044_ = l_Nat_Big_shrLoop___redArg(v_a_1006_, v_q_1019_, v_n_1032_, v_s_1028_, v___x_1043_, v_c_1040_);
v___y_1009_ = v___x_1044_;
goto v___jp_1008_;
}
else
{
size_t v___x_1045_; lean_object* v___x_1046_; 
v___x_1045_ = ((size_t)0ULL);
v___x_1046_ = l_Nat_Big_copyDown___redArg(v_a_1006_, v_q_1019_, v_n_1032_, v___x_1045_, v_c_1040_);
v___y_1009_ = v___x_1046_;
goto v___jp_1008_;
}
}
v___jp_1008_:
{
size_t v___x_1010_; size_t v___x_1011_; size_t v___x_1012_; size_t v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; 
v___x_1010_ = lean_sarray_size(v___y_1009_);
v___x_1011_ = ((size_t)3ULL);
v___x_1012_ = lean_usize_shift_right(v___x_1010_, v___x_1011_);
v___x_1013_ = l_Nat_Big_BigNat_topNonzero___redArg(v___y_1009_, v___x_1012_);
v___x_1014_ = lean_usize_to_nat(v___x_1013_);
v___x_1015_ = lean_unsigned_to_nat(8u);
v___x_1016_ = lean_nat_mul(v___x_1014_, v___x_1015_);
lean_dec(v___x_1014_);
v___x_1017_ = lean_byte_array_shrink(v___y_1009_, v___x_1016_);
lean_dec(v___x_1016_);
return v___x_1017_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftRight___boxed(lean_object* v_a_1047_, lean_object* v_sh_1048_){
_start:
{
size_t v_sh_boxed_1049_; lean_object* v_res_1050_; 
v_sh_boxed_1049_ = lean_unbox_usize(v_sh_1048_);
lean_dec(v_sh_1048_);
v_res_1050_ = l_Nat_Big_shiftRight(v_a_1047_, v_sh_boxed_1049_);
lean_dec_ref(v_a_1047_);
return v_res_1050_;
}
}
LEAN_EXPORT uint64_t l_Nat_Big_getOr0(lean_object* v_a_1051_, size_t v_i_1052_){
_start:
{
size_t v___x_1053_; size_t v___x_1054_; size_t v___x_1055_; uint8_t v___x_1056_; 
v___x_1053_ = lean_sarray_size(v_a_1051_);
v___x_1054_ = ((size_t)3ULL);
v___x_1055_ = lean_usize_shift_right(v___x_1053_, v___x_1054_);
v___x_1056_ = lean_usize_dec_lt(v_i_1052_, v___x_1055_);
if (v___x_1056_ == 0)
{
uint64_t v___x_1057_; 
v___x_1057_ = 0ULL;
return v___x_1057_;
}
else
{
size_t v___x_1058_; uint64_t v___x_1059_; 
v___x_1058_ = lean_usize_shift_left(v_i_1052_, v___x_1054_);
v___x_1059_ = lean_byte_array_uget_uint64_le(v_a_1051_, v___x_1058_);
return v___x_1059_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_getOr0___boxed(lean_object* v_a_1060_, lean_object* v_i_1061_){
_start:
{
size_t v_i_boxed_1062_; uint64_t v_res_1063_; lean_object* v_r_1064_; 
v_i_boxed_1062_ = lean_unbox_usize(v_i_1061_);
lean_dec(v_i_1061_);
v_res_1063_ = l_Nat_Big_getOr0(v_a_1060_, v_i_boxed_1062_);
lean_dec_ref(v_a_1060_);
v_r_1064_ = lean_box_uint64(v_res_1063_);
return v_r_1064_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___redArg(lean_object* v_f_1065_, lean_object* v_a_1066_, lean_object* v_b_1067_, size_t v_n_1068_, size_t v_i_1069_, lean_object* v_c_1070_){
_start:
{
uint8_t v___x_1071_; 
v___x_1071_ = lean_usize_dec_lt(v_i_1069_, v_n_1068_);
if (v___x_1071_ == 0)
{
lean_dec_ref(v_f_1065_);
return v_c_1070_;
}
else
{
size_t v___x_1072_; size_t v___x_1073_; uint64_t v___y_1075_; uint64_t v___y_1076_; uint64_t v___y_1086_; size_t v___x_1094_; size_t v___x_1095_; size_t v___x_1096_; uint8_t v___x_1097_; 
v___x_1072_ = ((size_t)1ULL);
v___x_1073_ = lean_usize_add(v_i_1069_, v___x_1072_);
v___x_1094_ = lean_sarray_size(v_a_1066_);
v___x_1095_ = ((size_t)3ULL);
v___x_1096_ = lean_usize_shift_right(v___x_1094_, v___x_1095_);
v___x_1097_ = lean_usize_dec_lt(v_i_1069_, v___x_1096_);
if (v___x_1097_ == 0)
{
uint64_t v___x_1098_; 
v___x_1098_ = 0ULL;
v___y_1086_ = v___x_1098_;
goto v___jp_1085_;
}
else
{
size_t v___x_1099_; uint64_t v___x_1100_; 
v___x_1099_ = lean_usize_shift_left(v_i_1069_, v___x_1095_);
v___x_1100_ = lean_byte_array_uget_uint64_le(v_a_1066_, v___x_1099_);
v___y_1086_ = v___x_1100_;
goto v___jp_1085_;
}
v___jp_1074_:
{
lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; size_t v___x_1080_; size_t v___x_1081_; uint64_t v___x_1082_; lean_object* v___x_1083_; 
v___x_1077_ = lean_box_uint64(v___y_1075_);
v___x_1078_ = lean_box_uint64(v___y_1076_);
lean_inc_ref(v_f_1065_);
v___x_1079_ = lean_apply_2(v_f_1065_, v___x_1077_, v___x_1078_);
v___x_1080_ = ((size_t)3ULL);
v___x_1081_ = lean_usize_shift_left(v_i_1069_, v___x_1080_);
v___x_1082_ = lean_unbox_uint64(v___x_1079_);
lean_dec_ref(v___x_1079_);
v___x_1083_ = lean_byte_array_uset_uint64_le(v_c_1070_, v___x_1081_, v___x_1082_);
v_i_1069_ = v___x_1073_;
v_c_1070_ = v___x_1083_;
goto _start;
}
v___jp_1085_:
{
size_t v___x_1087_; size_t v___x_1088_; size_t v___x_1089_; uint8_t v___x_1090_; 
v___x_1087_ = lean_sarray_size(v_b_1067_);
v___x_1088_ = ((size_t)3ULL);
v___x_1089_ = lean_usize_shift_right(v___x_1087_, v___x_1088_);
v___x_1090_ = lean_usize_dec_lt(v_i_1069_, v___x_1089_);
if (v___x_1090_ == 0)
{
uint64_t v___x_1091_; 
v___x_1091_ = 0ULL;
v___y_1075_ = v___y_1086_;
v___y_1076_ = v___x_1091_;
goto v___jp_1074_;
}
else
{
size_t v___x_1092_; uint64_t v___x_1093_; 
v___x_1092_ = lean_usize_shift_left(v_i_1069_, v___x_1088_);
v___x_1093_ = lean_byte_array_uget_uint64_le(v_b_1067_, v___x_1092_);
v___y_1075_ = v___y_1086_;
v___y_1076_ = v___x_1093_;
goto v___jp_1074_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___redArg___boxed(lean_object* v_f_1101_, lean_object* v_a_1102_, lean_object* v_b_1103_, lean_object* v_n_1104_, lean_object* v_i_1105_, lean_object* v_c_1106_){
_start:
{
size_t v_n_boxed_1107_; size_t v_i_boxed_1108_; lean_object* v_res_1109_; 
v_n_boxed_1107_ = lean_unbox_usize(v_n_1104_);
lean_dec(v_n_1104_);
v_i_boxed_1108_ = lean_unbox_usize(v_i_1105_);
lean_dec(v_i_1105_);
v_res_1109_ = l_Nat_Big_zipLoop___redArg(v_f_1101_, v_a_1102_, v_b_1103_, v_n_boxed_1107_, v_i_boxed_1108_, v_c_1106_);
lean_dec_ref(v_b_1103_);
lean_dec_ref(v_a_1102_);
return v_res_1109_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop(lean_object* v_f_1110_, lean_object* v_a_1111_, lean_object* v_b_1112_, size_t v_n_1113_, size_t v_i_1114_, lean_object* v_c_1115_, lean_object* v_hc_1116_, lean_object* v___hi_1117_){
_start:
{
lean_object* v___x_1118_; 
v___x_1118_ = l_Nat_Big_zipLoop___redArg(v_f_1110_, v_a_1111_, v_b_1112_, v_n_1113_, v_i_1114_, v_c_1115_);
return v___x_1118_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___boxed(lean_object* v_f_1119_, lean_object* v_a_1120_, lean_object* v_b_1121_, lean_object* v_n_1122_, lean_object* v_i_1123_, lean_object* v_c_1124_, lean_object* v_hc_1125_, lean_object* v___hi_1126_){
_start:
{
size_t v_n_boxed_1127_; size_t v_i_boxed_1128_; lean_object* v_res_1129_; 
v_n_boxed_1127_ = lean_unbox_usize(v_n_1122_);
lean_dec(v_n_1122_);
v_i_boxed_1128_ = lean_unbox_usize(v_i_1123_);
lean_dec(v_i_1123_);
v_res_1129_ = l_Nat_Big_zipLoop(v_f_1119_, v_a_1120_, v_b_1121_, v_n_boxed_1127_, v_i_boxed_1128_, v_c_1124_, v_hc_1125_, v___hi_1126_);
lean_dec_ref(v_b_1121_);
lean_dec_ref(v_a_1120_);
return v_res_1129_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipWith___redArg(lean_object* v_f_1130_, lean_object* v_a_1131_, lean_object* v_b_1132_, size_t v_n_1133_){
_start:
{
size_t v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; uint8_t v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; 
v___x_1134_ = ((size_t)0ULL);
v___x_1135_ = lean_usize_to_nat(v_n_1133_);
v___x_1136_ = lean_unsigned_to_nat(8u);
v___x_1137_ = lean_nat_mul(v___x_1135_, v___x_1136_);
lean_dec(v___x_1135_);
v___x_1138_ = lean_unsigned_to_nat(1u);
v___x_1139_ = lean_nat_add(v___x_1137_, v___x_1138_);
v___x_1140_ = 0;
v___x_1141_ = lean_byte_array_replicate(v___x_1139_, v___x_1140_);
lean_dec(v___x_1139_);
v___x_1142_ = lean_byte_array_shrink(v___x_1141_, v___x_1137_);
lean_dec(v___x_1137_);
v___x_1143_ = l_Nat_Big_zipLoop___redArg(v_f_1130_, v_a_1131_, v_b_1132_, v_n_1133_, v___x_1134_, v___x_1142_);
return v___x_1143_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipWith___redArg___boxed(lean_object* v_f_1144_, lean_object* v_a_1145_, lean_object* v_b_1146_, lean_object* v_n_1147_){
_start:
{
size_t v_n_boxed_1148_; lean_object* v_res_1149_; 
v_n_boxed_1148_ = lean_unbox_usize(v_n_1147_);
lean_dec(v_n_1147_);
v_res_1149_ = l_Nat_Big_zipWith___redArg(v_f_1144_, v_a_1145_, v_b_1146_, v_n_boxed_1148_);
lean_dec_ref(v_b_1146_);
lean_dec_ref(v_a_1145_);
return v_res_1149_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipWith(lean_object* v_f_1150_, lean_object* v_a_1151_, lean_object* v_b_1152_, size_t v_n_1153_, lean_object* v_hn_1154_){
_start:
{
size_t v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; uint8_t v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___x_1155_ = ((size_t)0ULL);
v___x_1156_ = lean_usize_to_nat(v_n_1153_);
v___x_1157_ = lean_unsigned_to_nat(8u);
v___x_1158_ = lean_nat_mul(v___x_1156_, v___x_1157_);
lean_dec(v___x_1156_);
v___x_1159_ = lean_unsigned_to_nat(1u);
v___x_1160_ = lean_nat_add(v___x_1158_, v___x_1159_);
v___x_1161_ = 0;
v___x_1162_ = lean_byte_array_replicate(v___x_1160_, v___x_1161_);
lean_dec(v___x_1160_);
v___x_1163_ = lean_byte_array_shrink(v___x_1162_, v___x_1158_);
lean_dec(v___x_1158_);
v___x_1164_ = l_Nat_Big_zipLoop___redArg(v_f_1150_, v_a_1151_, v_b_1152_, v_n_1153_, v___x_1155_, v___x_1163_);
return v___x_1164_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipWith___boxed(lean_object* v_f_1165_, lean_object* v_a_1166_, lean_object* v_b_1167_, lean_object* v_n_1168_, lean_object* v_hn_1169_){
_start:
{
size_t v_n_boxed_1170_; lean_object* v_res_1171_; 
v_n_boxed_1170_ = lean_unbox_usize(v_n_1168_);
lean_dec(v_n_1168_);
v_res_1171_ = l_Nat_Big_zipWith(v_f_1165_, v_a_1166_, v_b_1167_, v_n_boxed_1170_, v_hn_1169_);
lean_dec_ref(v_b_1167_);
lean_dec_ref(v_a_1166_);
return v_res_1171_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0___redArg(lean_object* v_a_1172_, lean_object* v_b_1173_, size_t v_n_1174_, size_t v_i_1175_, lean_object* v_c_1176_){
_start:
{
uint8_t v___x_1177_; 
v___x_1177_ = lean_usize_dec_lt(v_i_1175_, v_n_1174_);
if (v___x_1177_ == 0)
{
return v_c_1176_;
}
else
{
size_t v___x_1178_; size_t v___x_1179_; uint64_t v___y_1181_; uint64_t v___y_1182_; uint64_t v___y_1189_; size_t v___x_1197_; size_t v___x_1198_; size_t v___x_1199_; uint8_t v___x_1200_; 
v___x_1178_ = ((size_t)1ULL);
v___x_1179_ = lean_usize_add(v_i_1175_, v___x_1178_);
v___x_1197_ = lean_sarray_size(v_a_1172_);
v___x_1198_ = ((size_t)3ULL);
v___x_1199_ = lean_usize_shift_right(v___x_1197_, v___x_1198_);
v___x_1200_ = lean_usize_dec_lt(v_i_1175_, v___x_1199_);
if (v___x_1200_ == 0)
{
uint64_t v___x_1201_; 
v___x_1201_ = 0ULL;
v___y_1189_ = v___x_1201_;
goto v___jp_1188_;
}
else
{
size_t v___x_1202_; uint64_t v___x_1203_; 
v___x_1202_ = lean_usize_shift_left(v_i_1175_, v___x_1198_);
v___x_1203_ = lean_byte_array_uget_uint64_le(v_a_1172_, v___x_1202_);
v___y_1189_ = v___x_1203_;
goto v___jp_1188_;
}
v___jp_1180_:
{
uint64_t v___x_1183_; size_t v___x_1184_; size_t v___x_1185_; lean_object* v___x_1186_; 
v___x_1183_ = lean_uint64_land(v___y_1181_, v___y_1182_);
v___x_1184_ = ((size_t)3ULL);
v___x_1185_ = lean_usize_shift_left(v_i_1175_, v___x_1184_);
v___x_1186_ = lean_byte_array_uset_uint64_le(v_c_1176_, v___x_1185_, v___x_1183_);
v_i_1175_ = v___x_1179_;
v_c_1176_ = v___x_1186_;
goto _start;
}
v___jp_1188_:
{
size_t v___x_1190_; size_t v___x_1191_; size_t v___x_1192_; uint8_t v___x_1193_; 
v___x_1190_ = lean_sarray_size(v_b_1173_);
v___x_1191_ = ((size_t)3ULL);
v___x_1192_ = lean_usize_shift_right(v___x_1190_, v___x_1191_);
v___x_1193_ = lean_usize_dec_lt(v_i_1175_, v___x_1192_);
if (v___x_1193_ == 0)
{
uint64_t v___x_1194_; 
v___x_1194_ = 0ULL;
v___y_1181_ = v___y_1189_;
v___y_1182_ = v___x_1194_;
goto v___jp_1180_;
}
else
{
size_t v___x_1195_; uint64_t v___x_1196_; 
v___x_1195_ = lean_usize_shift_left(v_i_1175_, v___x_1191_);
v___x_1196_ = lean_byte_array_uget_uint64_le(v_b_1173_, v___x_1195_);
v___y_1181_ = v___y_1189_;
v___y_1182_ = v___x_1196_;
goto v___jp_1180_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0___redArg___boxed(lean_object* v_a_1204_, lean_object* v_b_1205_, lean_object* v_n_1206_, lean_object* v_i_1207_, lean_object* v_c_1208_){
_start:
{
size_t v_n_boxed_1209_; size_t v_i_boxed_1210_; lean_object* v_res_1211_; 
v_n_boxed_1209_ = lean_unbox_usize(v_n_1206_);
lean_dec(v_n_1206_);
v_i_boxed_1210_ = lean_unbox_usize(v_i_1207_);
lean_dec(v_i_1207_);
v_res_1211_ = l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0___redArg(v_a_1204_, v_b_1205_, v_n_boxed_1209_, v_i_boxed_1210_, v_c_1208_);
lean_dec_ref(v_b_1205_);
lean_dec_ref(v_a_1204_);
return v_res_1211_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_land(lean_object* v_a_1212_, lean_object* v_b_1213_){
_start:
{
size_t v___y_1215_; size_t v___x_1233_; size_t v___x_1234_; size_t v___x_1235_; size_t v___x_1236_; size_t v___x_1237_; uint8_t v___x_1238_; 
v___x_1233_ = lean_sarray_size(v_a_1212_);
v___x_1234_ = ((size_t)3ULL);
v___x_1235_ = lean_usize_shift_right(v___x_1233_, v___x_1234_);
v___x_1236_ = lean_sarray_size(v_b_1213_);
v___x_1237_ = lean_usize_shift_right(v___x_1236_, v___x_1234_);
v___x_1238_ = lean_usize_dec_le(v___x_1235_, v___x_1237_);
if (v___x_1238_ == 0)
{
v___y_1215_ = v___x_1237_;
goto v___jp_1214_;
}
else
{
v___y_1215_ = v___x_1235_;
goto v___jp_1214_;
}
v___jp_1214_:
{
size_t v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; uint8_t v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; size_t v___x_1226_; size_t v___x_1227_; size_t v___x_1228_; size_t v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; 
v___x_1216_ = ((size_t)0ULL);
v___x_1217_ = lean_usize_to_nat(v___y_1215_);
v___x_1218_ = lean_unsigned_to_nat(8u);
v___x_1219_ = lean_nat_mul(v___x_1217_, v___x_1218_);
lean_dec(v___x_1217_);
v___x_1220_ = lean_unsigned_to_nat(1u);
v___x_1221_ = lean_nat_add(v___x_1219_, v___x_1220_);
v___x_1222_ = 0;
v___x_1223_ = lean_byte_array_replicate(v___x_1221_, v___x_1222_);
lean_dec(v___x_1221_);
v___x_1224_ = lean_byte_array_shrink(v___x_1223_, v___x_1219_);
lean_dec(v___x_1219_);
v___x_1225_ = l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0___redArg(v_a_1212_, v_b_1213_, v___y_1215_, v___x_1216_, v___x_1224_);
v___x_1226_ = lean_sarray_size(v___x_1225_);
v___x_1227_ = ((size_t)3ULL);
v___x_1228_ = lean_usize_shift_right(v___x_1226_, v___x_1227_);
v___x_1229_ = l_Nat_Big_BigNat_topNonzero___redArg(v___x_1225_, v___x_1228_);
v___x_1230_ = lean_usize_to_nat(v___x_1229_);
v___x_1231_ = lean_nat_mul(v___x_1230_, v___x_1218_);
lean_dec(v___x_1230_);
v___x_1232_ = lean_byte_array_shrink(v___x_1225_, v___x_1231_);
lean_dec(v___x_1231_);
return v___x_1232_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_land___boxed(lean_object* v_a_1239_, lean_object* v_b_1240_){
_start:
{
lean_object* v_res_1241_; 
v_res_1241_ = l_Nat_Big_land(v_a_1239_, v_b_1240_);
lean_dec_ref(v_b_1240_);
lean_dec_ref(v_a_1239_);
return v_res_1241_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0(lean_object* v_a_1242_, lean_object* v_b_1243_, size_t v_n_1244_, size_t v_i_1245_, lean_object* v_c_1246_, lean_object* v_hc_1247_, lean_object* v___hi_1248_){
_start:
{
lean_object* v___x_1249_; 
v___x_1249_ = l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0___redArg(v_a_1242_, v_b_1243_, v_n_1244_, v_i_1245_, v_c_1246_);
return v___x_1249_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0___boxed(lean_object* v_a_1250_, lean_object* v_b_1251_, lean_object* v_n_1252_, lean_object* v_i_1253_, lean_object* v_c_1254_, lean_object* v_hc_1255_, lean_object* v___hi_1256_){
_start:
{
size_t v_n_boxed_1257_; size_t v_i_boxed_1258_; lean_object* v_res_1259_; 
v_n_boxed_1257_ = lean_unbox_usize(v_n_1252_);
lean_dec(v_n_1252_);
v_i_boxed_1258_ = lean_unbox_usize(v_i_1253_);
lean_dec(v_i_1253_);
v_res_1259_ = l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0(v_a_1250_, v_b_1251_, v_n_boxed_1257_, v_i_boxed_1258_, v_c_1254_, v_hc_1255_, v___hi_1256_);
lean_dec_ref(v_b_1251_);
lean_dec_ref(v_a_1250_);
return v_res_1259_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0___redArg(lean_object* v_a_1260_, lean_object* v_b_1261_, size_t v_n_1262_, size_t v_i_1263_, lean_object* v_c_1264_){
_start:
{
uint8_t v___x_1265_; 
v___x_1265_ = lean_usize_dec_lt(v_i_1263_, v_n_1262_);
if (v___x_1265_ == 0)
{
return v_c_1264_;
}
else
{
size_t v___x_1266_; size_t v___x_1267_; uint64_t v___y_1269_; uint64_t v___y_1270_; uint64_t v___y_1277_; size_t v___x_1285_; size_t v___x_1286_; size_t v___x_1287_; uint8_t v___x_1288_; 
v___x_1266_ = ((size_t)1ULL);
v___x_1267_ = lean_usize_add(v_i_1263_, v___x_1266_);
v___x_1285_ = lean_sarray_size(v_a_1260_);
v___x_1286_ = ((size_t)3ULL);
v___x_1287_ = lean_usize_shift_right(v___x_1285_, v___x_1286_);
v___x_1288_ = lean_usize_dec_lt(v_i_1263_, v___x_1287_);
if (v___x_1288_ == 0)
{
uint64_t v___x_1289_; 
v___x_1289_ = 0ULL;
v___y_1277_ = v___x_1289_;
goto v___jp_1276_;
}
else
{
size_t v___x_1290_; uint64_t v___x_1291_; 
v___x_1290_ = lean_usize_shift_left(v_i_1263_, v___x_1286_);
v___x_1291_ = lean_byte_array_uget_uint64_le(v_a_1260_, v___x_1290_);
v___y_1277_ = v___x_1291_;
goto v___jp_1276_;
}
v___jp_1268_:
{
uint64_t v___x_1271_; size_t v___x_1272_; size_t v___x_1273_; lean_object* v___x_1274_; 
v___x_1271_ = lean_uint64_lor(v___y_1269_, v___y_1270_);
v___x_1272_ = ((size_t)3ULL);
v___x_1273_ = lean_usize_shift_left(v_i_1263_, v___x_1272_);
v___x_1274_ = lean_byte_array_uset_uint64_le(v_c_1264_, v___x_1273_, v___x_1271_);
v_i_1263_ = v___x_1267_;
v_c_1264_ = v___x_1274_;
goto _start;
}
v___jp_1276_:
{
size_t v___x_1278_; size_t v___x_1279_; size_t v___x_1280_; uint8_t v___x_1281_; 
v___x_1278_ = lean_sarray_size(v_b_1261_);
v___x_1279_ = ((size_t)3ULL);
v___x_1280_ = lean_usize_shift_right(v___x_1278_, v___x_1279_);
v___x_1281_ = lean_usize_dec_lt(v_i_1263_, v___x_1280_);
if (v___x_1281_ == 0)
{
uint64_t v___x_1282_; 
v___x_1282_ = 0ULL;
v___y_1269_ = v___y_1277_;
v___y_1270_ = v___x_1282_;
goto v___jp_1268_;
}
else
{
size_t v___x_1283_; uint64_t v___x_1284_; 
v___x_1283_ = lean_usize_shift_left(v_i_1263_, v___x_1279_);
v___x_1284_ = lean_byte_array_uget_uint64_le(v_b_1261_, v___x_1283_);
v___y_1269_ = v___y_1277_;
v___y_1270_ = v___x_1284_;
goto v___jp_1268_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0___redArg___boxed(lean_object* v_a_1292_, lean_object* v_b_1293_, lean_object* v_n_1294_, lean_object* v_i_1295_, lean_object* v_c_1296_){
_start:
{
size_t v_n_boxed_1297_; size_t v_i_boxed_1298_; lean_object* v_res_1299_; 
v_n_boxed_1297_ = lean_unbox_usize(v_n_1294_);
lean_dec(v_n_1294_);
v_i_boxed_1298_ = lean_unbox_usize(v_i_1295_);
lean_dec(v_i_1295_);
v_res_1299_ = l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0___redArg(v_a_1292_, v_b_1293_, v_n_boxed_1297_, v_i_boxed_1298_, v_c_1296_);
lean_dec_ref(v_b_1293_);
lean_dec_ref(v_a_1292_);
return v_res_1299_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_lor(lean_object* v_a_1300_, lean_object* v_b_1301_){
_start:
{
size_t v___y_1303_; size_t v___x_1314_; size_t v___x_1315_; size_t v___x_1316_; size_t v___x_1317_; size_t v___x_1318_; uint8_t v___x_1319_; 
v___x_1314_ = lean_sarray_size(v_a_1300_);
v___x_1315_ = ((size_t)3ULL);
v___x_1316_ = lean_usize_shift_right(v___x_1314_, v___x_1315_);
v___x_1317_ = lean_sarray_size(v_b_1301_);
v___x_1318_ = lean_usize_shift_right(v___x_1317_, v___x_1315_);
v___x_1319_ = lean_usize_dec_le(v___x_1316_, v___x_1318_);
if (v___x_1319_ == 0)
{
v___y_1303_ = v___x_1316_;
goto v___jp_1302_;
}
else
{
v___y_1303_ = v___x_1318_;
goto v___jp_1302_;
}
v___jp_1302_:
{
size_t v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; uint8_t v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; 
v___x_1304_ = ((size_t)0ULL);
v___x_1305_ = lean_usize_to_nat(v___y_1303_);
v___x_1306_ = lean_unsigned_to_nat(8u);
v___x_1307_ = lean_nat_mul(v___x_1305_, v___x_1306_);
lean_dec(v___x_1305_);
v___x_1308_ = lean_unsigned_to_nat(1u);
v___x_1309_ = lean_nat_add(v___x_1307_, v___x_1308_);
v___x_1310_ = 0;
v___x_1311_ = lean_byte_array_replicate(v___x_1309_, v___x_1310_);
lean_dec(v___x_1309_);
v___x_1312_ = lean_byte_array_shrink(v___x_1311_, v___x_1307_);
lean_dec(v___x_1307_);
v___x_1313_ = l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0___redArg(v_a_1300_, v_b_1301_, v___y_1303_, v___x_1304_, v___x_1312_);
return v___x_1313_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_lor___boxed(lean_object* v_a_1320_, lean_object* v_b_1321_){
_start:
{
lean_object* v_res_1322_; 
v_res_1322_ = l_Nat_Big_lor(v_a_1320_, v_b_1321_);
lean_dec_ref(v_b_1321_);
lean_dec_ref(v_a_1320_);
return v_res_1322_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0(lean_object* v_a_1323_, lean_object* v_b_1324_, size_t v_n_1325_, size_t v_i_1326_, lean_object* v_c_1327_, lean_object* v_hc_1328_, lean_object* v___hi_1329_){
_start:
{
lean_object* v___x_1330_; 
v___x_1330_ = l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0___redArg(v_a_1323_, v_b_1324_, v_n_1325_, v_i_1326_, v_c_1327_);
return v___x_1330_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0___boxed(lean_object* v_a_1331_, lean_object* v_b_1332_, lean_object* v_n_1333_, lean_object* v_i_1334_, lean_object* v_c_1335_, lean_object* v_hc_1336_, lean_object* v___hi_1337_){
_start:
{
size_t v_n_boxed_1338_; size_t v_i_boxed_1339_; lean_object* v_res_1340_; 
v_n_boxed_1338_ = lean_unbox_usize(v_n_1333_);
lean_dec(v_n_1333_);
v_i_boxed_1339_ = lean_unbox_usize(v_i_1334_);
lean_dec(v_i_1334_);
v_res_1340_ = l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0(v_a_1331_, v_b_1332_, v_n_boxed_1338_, v_i_boxed_1339_, v_c_1335_, v_hc_1336_, v___hi_1337_);
lean_dec_ref(v_b_1332_);
lean_dec_ref(v_a_1331_);
return v_res_1340_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0___redArg(lean_object* v_a_1341_, lean_object* v_b_1342_, size_t v_n_1343_, size_t v_i_1344_, lean_object* v_c_1345_){
_start:
{
uint8_t v___x_1346_; 
v___x_1346_ = lean_usize_dec_lt(v_i_1344_, v_n_1343_);
if (v___x_1346_ == 0)
{
return v_c_1345_;
}
else
{
size_t v___x_1347_; size_t v___x_1348_; uint64_t v___y_1350_; uint64_t v___y_1351_; uint64_t v___y_1358_; size_t v___x_1366_; size_t v___x_1367_; size_t v___x_1368_; uint8_t v___x_1369_; 
v___x_1347_ = ((size_t)1ULL);
v___x_1348_ = lean_usize_add(v_i_1344_, v___x_1347_);
v___x_1366_ = lean_sarray_size(v_a_1341_);
v___x_1367_ = ((size_t)3ULL);
v___x_1368_ = lean_usize_shift_right(v___x_1366_, v___x_1367_);
v___x_1369_ = lean_usize_dec_lt(v_i_1344_, v___x_1368_);
if (v___x_1369_ == 0)
{
uint64_t v___x_1370_; 
v___x_1370_ = 0ULL;
v___y_1358_ = v___x_1370_;
goto v___jp_1357_;
}
else
{
size_t v___x_1371_; uint64_t v___x_1372_; 
v___x_1371_ = lean_usize_shift_left(v_i_1344_, v___x_1367_);
v___x_1372_ = lean_byte_array_uget_uint64_le(v_a_1341_, v___x_1371_);
v___y_1358_ = v___x_1372_;
goto v___jp_1357_;
}
v___jp_1349_:
{
uint64_t v___x_1352_; size_t v___x_1353_; size_t v___x_1354_; lean_object* v___x_1355_; 
v___x_1352_ = lean_uint64_xor(v___y_1350_, v___y_1351_);
v___x_1353_ = ((size_t)3ULL);
v___x_1354_ = lean_usize_shift_left(v_i_1344_, v___x_1353_);
v___x_1355_ = lean_byte_array_uset_uint64_le(v_c_1345_, v___x_1354_, v___x_1352_);
v_i_1344_ = v___x_1348_;
v_c_1345_ = v___x_1355_;
goto _start;
}
v___jp_1357_:
{
size_t v___x_1359_; size_t v___x_1360_; size_t v___x_1361_; uint8_t v___x_1362_; 
v___x_1359_ = lean_sarray_size(v_b_1342_);
v___x_1360_ = ((size_t)3ULL);
v___x_1361_ = lean_usize_shift_right(v___x_1359_, v___x_1360_);
v___x_1362_ = lean_usize_dec_lt(v_i_1344_, v___x_1361_);
if (v___x_1362_ == 0)
{
uint64_t v___x_1363_; 
v___x_1363_ = 0ULL;
v___y_1350_ = v___y_1358_;
v___y_1351_ = v___x_1363_;
goto v___jp_1349_;
}
else
{
size_t v___x_1364_; uint64_t v___x_1365_; 
v___x_1364_ = lean_usize_shift_left(v_i_1344_, v___x_1360_);
v___x_1365_ = lean_byte_array_uget_uint64_le(v_b_1342_, v___x_1364_);
v___y_1350_ = v___y_1358_;
v___y_1351_ = v___x_1365_;
goto v___jp_1349_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0___redArg___boxed(lean_object* v_a_1373_, lean_object* v_b_1374_, lean_object* v_n_1375_, lean_object* v_i_1376_, lean_object* v_c_1377_){
_start:
{
size_t v_n_boxed_1378_; size_t v_i_boxed_1379_; lean_object* v_res_1380_; 
v_n_boxed_1378_ = lean_unbox_usize(v_n_1375_);
lean_dec(v_n_1375_);
v_i_boxed_1379_ = lean_unbox_usize(v_i_1376_);
lean_dec(v_i_1376_);
v_res_1380_ = l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0___redArg(v_a_1373_, v_b_1374_, v_n_boxed_1378_, v_i_boxed_1379_, v_c_1377_);
lean_dec_ref(v_b_1374_);
lean_dec_ref(v_a_1373_);
return v_res_1380_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_xor(lean_object* v_a_1381_, lean_object* v_b_1382_){
_start:
{
size_t v___y_1384_; size_t v___x_1402_; size_t v___x_1403_; size_t v___x_1404_; size_t v___x_1405_; size_t v___x_1406_; uint8_t v___x_1407_; 
v___x_1402_ = lean_sarray_size(v_a_1381_);
v___x_1403_ = ((size_t)3ULL);
v___x_1404_ = lean_usize_shift_right(v___x_1402_, v___x_1403_);
v___x_1405_ = lean_sarray_size(v_b_1382_);
v___x_1406_ = lean_usize_shift_right(v___x_1405_, v___x_1403_);
v___x_1407_ = lean_usize_dec_le(v___x_1404_, v___x_1406_);
if (v___x_1407_ == 0)
{
v___y_1384_ = v___x_1404_;
goto v___jp_1383_;
}
else
{
v___y_1384_ = v___x_1406_;
goto v___jp_1383_;
}
v___jp_1383_:
{
size_t v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; uint8_t v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; size_t v___x_1395_; size_t v___x_1396_; size_t v___x_1397_; size_t v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; 
v___x_1385_ = ((size_t)0ULL);
v___x_1386_ = lean_usize_to_nat(v___y_1384_);
v___x_1387_ = lean_unsigned_to_nat(8u);
v___x_1388_ = lean_nat_mul(v___x_1386_, v___x_1387_);
lean_dec(v___x_1386_);
v___x_1389_ = lean_unsigned_to_nat(1u);
v___x_1390_ = lean_nat_add(v___x_1388_, v___x_1389_);
v___x_1391_ = 0;
v___x_1392_ = lean_byte_array_replicate(v___x_1390_, v___x_1391_);
lean_dec(v___x_1390_);
v___x_1393_ = lean_byte_array_shrink(v___x_1392_, v___x_1388_);
lean_dec(v___x_1388_);
v___x_1394_ = l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0___redArg(v_a_1381_, v_b_1382_, v___y_1384_, v___x_1385_, v___x_1393_);
v___x_1395_ = lean_sarray_size(v___x_1394_);
v___x_1396_ = ((size_t)3ULL);
v___x_1397_ = lean_usize_shift_right(v___x_1395_, v___x_1396_);
v___x_1398_ = l_Nat_Big_BigNat_topNonzero___redArg(v___x_1394_, v___x_1397_);
v___x_1399_ = lean_usize_to_nat(v___x_1398_);
v___x_1400_ = lean_nat_mul(v___x_1399_, v___x_1387_);
lean_dec(v___x_1399_);
v___x_1401_ = lean_byte_array_shrink(v___x_1394_, v___x_1400_);
lean_dec(v___x_1400_);
return v___x_1401_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_xor___boxed(lean_object* v_a_1408_, lean_object* v_b_1409_){
_start:
{
lean_object* v_res_1410_; 
v_res_1410_ = l_Nat_Big_xor(v_a_1408_, v_b_1409_);
lean_dec_ref(v_b_1409_);
lean_dec_ref(v_a_1408_);
return v_res_1410_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0(lean_object* v_a_1411_, lean_object* v_b_1412_, size_t v_n_1413_, size_t v_i_1414_, lean_object* v_c_1415_, lean_object* v_hc_1416_, lean_object* v___hi_1417_){
_start:
{
lean_object* v___x_1418_; 
v___x_1418_ = l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0___redArg(v_a_1411_, v_b_1412_, v_n_1413_, v_i_1414_, v_c_1415_);
return v___x_1418_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0___boxed(lean_object* v_a_1419_, lean_object* v_b_1420_, lean_object* v_n_1421_, lean_object* v_i_1422_, lean_object* v_c_1423_, lean_object* v_hc_1424_, lean_object* v___hi_1425_){
_start:
{
size_t v_n_boxed_1426_; size_t v_i_boxed_1427_; lean_object* v_res_1428_; 
v_n_boxed_1426_ = lean_unbox_usize(v_n_1421_);
lean_dec(v_n_1421_);
v_i_boxed_1427_ = lean_unbox_usize(v_i_1422_);
lean_dec(v_i_1422_);
v_res_1428_ = l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0(v_a_1419_, v_b_1420_, v_n_boxed_1426_, v_i_boxed_1427_, v_c_1423_, v_hc_1424_, v___hi_1425_);
lean_dec_ref(v_b_1420_);
lean_dec_ref(v_a_1419_);
return v_res_1428_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmallLoop___redArg(lean_object* v_a_1429_, size_t v_la_1430_, uint64_t v_m_1431_, size_t v_i_1432_, uint64_t v_k_1433_, lean_object* v_c_1434_){
_start:
{
uint8_t v___x_1435_; 
v___x_1435_ = lean_usize_dec_lt(v_i_1432_, v_la_1430_);
if (v___x_1435_ == 0)
{
size_t v___x_1436_; size_t v___x_1437_; lean_object* v___x_1438_; 
v___x_1436_ = ((size_t)3ULL);
v___x_1437_ = lean_usize_shift_left(v_la_1430_, v___x_1436_);
v___x_1438_ = lean_byte_array_uset_uint64_le(v_c_1434_, v___x_1437_, v_k_1433_);
return v___x_1438_;
}
else
{
size_t v___x_1439_; size_t v___x_1440_; uint64_t v___y_1442_; uint64_t v___y_1443_; uint64_t v___y_1444_; uint64_t v___x_1450_; uint64_t v_lo_1451_; uint64_t v_hi_1452_; uint64_t v___y_1454_; uint8_t v___x_1460_; 
v___x_1439_ = ((size_t)3ULL);
v___x_1440_ = lean_usize_shift_left(v_i_1432_, v___x_1439_);
v___x_1450_ = lean_byte_array_uget_uint64_le(v_a_1429_, v___x_1440_);
v_lo_1451_ = lean_uint64_mul(v___x_1450_, v_m_1431_);
v_hi_1452_ = lean_uint64_mul_hi(v___x_1450_, v_m_1431_);
v___x_1460_ = lean_uint64_dec_lt(v_lo_1451_, v_lo_1451_);
if (v___x_1460_ == 0)
{
uint64_t v___x_1461_; 
v___x_1461_ = 0ULL;
v___y_1454_ = v___x_1461_;
goto v___jp_1453_;
}
else
{
uint64_t v___x_1462_; 
v___x_1462_ = 1ULL;
v___y_1454_ = v___x_1462_;
goto v___jp_1453_;
}
v___jp_1441_:
{
uint64_t v___x_1445_; size_t v___x_1446_; size_t v___x_1447_; lean_object* v___x_1448_; 
v___x_1445_ = lean_uint64_add(v___y_1442_, v___y_1444_);
v___x_1446_ = ((size_t)1ULL);
v___x_1447_ = lean_usize_add(v_i_1432_, v___x_1446_);
v___x_1448_ = lean_byte_array_uset_uint64_le(v_c_1434_, v___x_1440_, v___y_1443_);
v_i_1432_ = v___x_1447_;
v_k_1433_ = v___x_1445_;
v_c_1434_ = v___x_1448_;
goto _start;
}
v___jp_1453_:
{
uint64_t v_h1_1455_; uint64_t v_l2_1456_; uint8_t v___x_1457_; 
v_h1_1455_ = lean_uint64_add(v_hi_1452_, v___y_1454_);
v_l2_1456_ = lean_uint64_add(v_lo_1451_, v_k_1433_);
v___x_1457_ = lean_uint64_dec_lt(v_l2_1456_, v_lo_1451_);
if (v___x_1457_ == 0)
{
uint64_t v___x_1458_; 
v___x_1458_ = 0ULL;
v___y_1442_ = v_h1_1455_;
v___y_1443_ = v_l2_1456_;
v___y_1444_ = v___x_1458_;
goto v___jp_1441_;
}
else
{
uint64_t v___x_1459_; 
v___x_1459_ = 1ULL;
v___y_1442_ = v_h1_1455_;
v___y_1443_ = v_l2_1456_;
v___y_1444_ = v___x_1459_;
goto v___jp_1441_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmallLoop___redArg___boxed(lean_object* v_a_1463_, lean_object* v_la_1464_, lean_object* v_m_1465_, lean_object* v_i_1466_, lean_object* v_k_1467_, lean_object* v_c_1468_){
_start:
{
size_t v_la_boxed_1469_; uint64_t v_m_boxed_1470_; size_t v_i_boxed_1471_; uint64_t v_k_boxed_1472_; lean_object* v_res_1473_; 
v_la_boxed_1469_ = lean_unbox_usize(v_la_1464_);
lean_dec(v_la_1464_);
v_m_boxed_1470_ = lean_unbox_uint64(v_m_1465_);
lean_dec_ref(v_m_1465_);
v_i_boxed_1471_ = lean_unbox_usize(v_i_1466_);
lean_dec(v_i_1466_);
v_k_boxed_1472_ = lean_unbox_uint64(v_k_1467_);
lean_dec_ref(v_k_1467_);
v_res_1473_ = l_Nat_Big_mulAddSmallLoop___redArg(v_a_1463_, v_la_boxed_1469_, v_m_boxed_1470_, v_i_boxed_1471_, v_k_boxed_1472_, v_c_1468_);
lean_dec_ref(v_a_1463_);
return v_res_1473_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmallLoop(lean_object* v_a_1474_, size_t v_la_1475_, lean_object* v_hla_1476_, uint64_t v_m_1477_, size_t v_i_1478_, uint64_t v_k_1479_, lean_object* v_c_1480_, lean_object* v_hc_1481_, lean_object* v___hi_1482_){
_start:
{
lean_object* v___x_1483_; 
v___x_1483_ = l_Nat_Big_mulAddSmallLoop___redArg(v_a_1474_, v_la_1475_, v_m_1477_, v_i_1478_, v_k_1479_, v_c_1480_);
return v___x_1483_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmallLoop___boxed(lean_object* v_a_1484_, lean_object* v_la_1485_, lean_object* v_hla_1486_, lean_object* v_m_1487_, lean_object* v_i_1488_, lean_object* v_k_1489_, lean_object* v_c_1490_, lean_object* v_hc_1491_, lean_object* v___hi_1492_){
_start:
{
size_t v_la_boxed_1493_; uint64_t v_m_boxed_1494_; size_t v_i_boxed_1495_; uint64_t v_k_boxed_1496_; lean_object* v_res_1497_; 
v_la_boxed_1493_ = lean_unbox_usize(v_la_1485_);
lean_dec(v_la_1485_);
v_m_boxed_1494_ = lean_unbox_uint64(v_m_1487_);
lean_dec_ref(v_m_1487_);
v_i_boxed_1495_ = lean_unbox_usize(v_i_1488_);
lean_dec(v_i_1488_);
v_k_boxed_1496_ = lean_unbox_uint64(v_k_1489_);
lean_dec_ref(v_k_1489_);
v_res_1497_ = l_Nat_Big_mulAddSmallLoop(v_a_1484_, v_la_boxed_1493_, v_hla_1486_, v_m_boxed_1494_, v_i_boxed_1495_, v_k_boxed_1496_, v_c_1490_, v_hc_1491_, v___hi_1492_);
lean_dec_ref(v_a_1484_);
return v_res_1497_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmall(lean_object* v_a_1498_, uint64_t v_m_1499_, uint64_t v_k_1500_){
_start:
{
lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___y_1507_; lean_object* v___x_1530_; lean_object* v___x_1531_; uint8_t v___x_1532_; 
v___x_1501_ = l_Nat_Big_BigNat_n(v_a_1498_);
v___x_1502_ = lean_unsigned_to_nat(1u);
v___x_1503_ = lean_nat_add(v___x_1501_, v___x_1502_);
lean_dec(v___x_1501_);
v___x_1504_ = lean_unsigned_to_nat(8u);
v___x_1505_ = lean_nat_mul(v___x_1503_, v___x_1504_);
lean_dec(v___x_1503_);
v___x_1530_ = l_System_Platform_numBits;
v___x_1531_ = lean_unsigned_to_nat(64u);
v___x_1532_ = lean_nat_dec_eq(v___x_1530_, v___x_1531_);
if (v___x_1532_ == 0)
{
lean_object* v___x_1533_; 
v___x_1533_ = lean_unsigned_to_nat(268435456u);
v___y_1507_ = v___x_1533_;
goto v___jp_1506_;
}
else
{
lean_object* v___x_1534_; 
v___x_1534_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_1507_ = v___x_1534_;
goto v___jp_1506_;
}
v___jp_1506_:
{
uint8_t v___x_1508_; 
v___x_1508_ = lean_nat_dec_le(v___x_1505_, v___y_1507_);
lean_dec(v___y_1507_);
lean_dec(v___x_1505_);
if (v___x_1508_ == 0)
{
lean_object* v___x_1509_; lean_object* v___x_1510_; 
v___x_1509_ = lean_box(0);
v___x_1510_ = lean_bignum_panic_out_of_memory(v___x_1509_);
return v___x_1510_;
}
else
{
size_t v___x_1511_; size_t v___x_1512_; size_t v___x_1513_; size_t v___x_1514_; size_t v___x_1515_; size_t v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; uint8_t v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; size_t v___x_1524_; size_t v___x_1525_; size_t v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; 
v___x_1511_ = lean_sarray_size(v_a_1498_);
v___x_1512_ = ((size_t)3ULL);
v___x_1513_ = lean_usize_shift_right(v___x_1511_, v___x_1512_);
v___x_1514_ = ((size_t)0ULL);
v___x_1515_ = ((size_t)1ULL);
v___x_1516_ = lean_usize_add(v___x_1513_, v___x_1515_);
v___x_1517_ = lean_usize_to_nat(v___x_1516_);
v___x_1518_ = lean_nat_mul(v___x_1517_, v___x_1504_);
lean_dec(v___x_1517_);
v___x_1519_ = lean_nat_add(v___x_1518_, v___x_1502_);
v___x_1520_ = 0;
v___x_1521_ = lean_byte_array_replicate(v___x_1519_, v___x_1520_);
lean_dec(v___x_1519_);
v___x_1522_ = lean_byte_array_shrink(v___x_1521_, v___x_1518_);
lean_dec(v___x_1518_);
v___x_1523_ = l_Nat_Big_mulAddSmallLoop___redArg(v_a_1498_, v___x_1513_, v_m_1499_, v___x_1514_, v_k_1500_, v___x_1522_);
v___x_1524_ = lean_sarray_size(v___x_1523_);
v___x_1525_ = lean_usize_shift_right(v___x_1524_, v___x_1512_);
v___x_1526_ = l_Nat_Big_BigNat_topNonzero___redArg(v___x_1523_, v___x_1525_);
v___x_1527_ = lean_usize_to_nat(v___x_1526_);
v___x_1528_ = lean_nat_mul(v___x_1527_, v___x_1504_);
lean_dec(v___x_1527_);
v___x_1529_ = lean_byte_array_shrink(v___x_1523_, v___x_1528_);
lean_dec(v___x_1528_);
return v___x_1529_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmall___boxed(lean_object* v_a_1535_, lean_object* v_m_1536_, lean_object* v_k_1537_){
_start:
{
uint64_t v_m_boxed_1538_; uint64_t v_k_boxed_1539_; lean_object* v_res_1540_; 
v_m_boxed_1538_ = lean_unbox_uint64(v_m_1536_);
lean_dec_ref(v_m_1536_);
v_k_boxed_1539_ = lean_unbox_uint64(v_k_1537_);
lean_dec_ref(v_k_1537_);
v_res_1540_ = l_Nat_Big_mulAddSmall(v_a_1535_, v_m_boxed_1538_, v_k_boxed_1539_);
lean_dec_ref(v_a_1535_);
return v_res_1540_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_div1Loop___redArg(lean_object* v_a_1541_, uint64_t v_d_1542_, size_t v_j_1543_, uint64_t v_r_1544_, lean_object* v_q_1545_){
_start:
{
size_t v___x_1546_; uint8_t v___x_1547_; 
v___x_1546_ = ((size_t)0ULL);
v___x_1547_ = lean_usize_dec_lt(v___x_1546_, v_j_1543_);
if (v___x_1547_ == 0)
{
lean_object* v___x_1548_; lean_object* v___x_1549_; 
v___x_1548_ = lean_box_uint64(v_r_1544_);
v___x_1549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1549_, 0, v_q_1545_);
lean_ctor_set(v___x_1549_, 1, v___x_1548_);
return v___x_1549_;
}
else
{
size_t v___x_1550_; size_t v___x_1551_; size_t v___x_1552_; size_t v___x_1553_; uint64_t v___x_1554_; uint64_t v_q_1555_; uint64_t v___x_1556_; uint64_t v___x_1557_; lean_object* v___x_1558_; 
v___x_1550_ = ((size_t)1ULL);
v___x_1551_ = lean_usize_sub(v_j_1543_, v___x_1550_);
v___x_1552_ = ((size_t)3ULL);
v___x_1553_ = lean_usize_shift_left(v___x_1551_, v___x_1552_);
v___x_1554_ = lean_byte_array_uget_uint64_le(v_a_1541_, v___x_1553_);
v_q_1555_ = lean_uint64_div_wide(v_r_1544_, v___x_1554_, v_d_1542_);
v___x_1556_ = lean_uint64_mul(v_q_1555_, v_d_1542_);
v___x_1557_ = lean_uint64_sub(v___x_1554_, v___x_1556_);
v___x_1558_ = lean_byte_array_uset_uint64_le(v_q_1545_, v___x_1553_, v_q_1555_);
v_j_1543_ = v___x_1551_;
v_r_1544_ = v___x_1557_;
v_q_1545_ = v___x_1558_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_div1Loop___redArg___boxed(lean_object* v_a_1560_, lean_object* v_d_1561_, lean_object* v_j_1562_, lean_object* v_r_1563_, lean_object* v_q_1564_){
_start:
{
uint64_t v_d_boxed_1565_; size_t v_j_boxed_1566_; uint64_t v_r_boxed_1567_; lean_object* v_res_1568_; 
v_d_boxed_1565_ = lean_unbox_uint64(v_d_1561_);
lean_dec_ref(v_d_1561_);
v_j_boxed_1566_ = lean_unbox_usize(v_j_1562_);
lean_dec(v_j_1562_);
v_r_boxed_1567_ = lean_unbox_uint64(v_r_1563_);
lean_dec_ref(v_r_1563_);
v_res_1568_ = l_Nat_Big_div1Loop___redArg(v_a_1560_, v_d_boxed_1565_, v_j_boxed_1566_, v_r_boxed_1567_, v_q_1564_);
lean_dec_ref(v_a_1560_);
return v_res_1568_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_div1Loop(lean_object* v_a_1569_, uint64_t v_d_1570_, size_t v_j_1571_, lean_object* v_hj_1572_, uint64_t v_r_1573_, lean_object* v_q_1574_, lean_object* v_hq_1575_){
_start:
{
lean_object* v___x_1576_; 
v___x_1576_ = l_Nat_Big_div1Loop___redArg(v_a_1569_, v_d_1570_, v_j_1571_, v_r_1573_, v_q_1574_);
return v___x_1576_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_div1Loop___boxed(lean_object* v_a_1577_, lean_object* v_d_1578_, lean_object* v_j_1579_, lean_object* v_hj_1580_, lean_object* v_r_1581_, lean_object* v_q_1582_, lean_object* v_hq_1583_){
_start:
{
uint64_t v_d_boxed_1584_; size_t v_j_boxed_1585_; uint64_t v_r_boxed_1586_; lean_object* v_res_1587_; 
v_d_boxed_1584_ = lean_unbox_uint64(v_d_1578_);
lean_dec_ref(v_d_1578_);
v_j_boxed_1585_ = lean_unbox_usize(v_j_1579_);
lean_dec(v_j_1579_);
v_r_boxed_1586_ = lean_unbox_uint64(v_r_1581_);
lean_dec_ref(v_r_1581_);
v_res_1587_ = l_Nat_Big_div1Loop(v_a_1577_, v_d_boxed_1584_, v_j_boxed_1585_, v_hj_1580_, v_r_boxed_1586_, v_q_1582_, v_hq_1583_);
lean_dec_ref(v_a_1577_);
return v_res_1587_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divModSmall(lean_object* v_a_1588_, uint64_t v_d_1589_){
_start:
{
size_t v___x_1590_; size_t v___x_1591_; size_t v___x_1592_; uint64_t v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; uint8_t v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v_p_1602_; lean_object* v_fst_1603_; lean_object* v_snd_1604_; lean_object* v___x_1606_; uint8_t v_isShared_1607_; uint8_t v_isSharedCheck_1617_; 
v___x_1590_ = lean_sarray_size(v_a_1588_);
v___x_1591_ = ((size_t)3ULL);
v___x_1592_ = lean_usize_shift_right(v___x_1590_, v___x_1591_);
v___x_1593_ = 0ULL;
v___x_1594_ = lean_usize_to_nat(v___x_1592_);
v___x_1595_ = lean_unsigned_to_nat(8u);
v___x_1596_ = lean_nat_mul(v___x_1594_, v___x_1595_);
lean_dec(v___x_1594_);
v___x_1597_ = lean_unsigned_to_nat(1u);
v___x_1598_ = lean_nat_add(v___x_1596_, v___x_1597_);
v___x_1599_ = 0;
v___x_1600_ = lean_byte_array_replicate(v___x_1598_, v___x_1599_);
lean_dec(v___x_1598_);
v___x_1601_ = lean_byte_array_shrink(v___x_1600_, v___x_1596_);
lean_dec(v___x_1596_);
v_p_1602_ = l_Nat_Big_div1Loop___redArg(v_a_1588_, v_d_1589_, v___x_1592_, v___x_1593_, v___x_1601_);
v_fst_1603_ = lean_ctor_get(v_p_1602_, 0);
v_snd_1604_ = lean_ctor_get(v_p_1602_, 1);
v_isSharedCheck_1617_ = !lean_is_exclusive(v_p_1602_);
if (v_isSharedCheck_1617_ == 0)
{
v___x_1606_ = v_p_1602_;
v_isShared_1607_ = v_isSharedCheck_1617_;
goto v_resetjp_1605_;
}
else
{
lean_inc(v_snd_1604_);
lean_inc(v_fst_1603_);
lean_dec(v_p_1602_);
v___x_1606_ = lean_box(0);
v_isShared_1607_ = v_isSharedCheck_1617_;
goto v_resetjp_1605_;
}
v_resetjp_1605_:
{
size_t v___x_1608_; size_t v___x_1609_; size_t v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1615_; 
v___x_1608_ = lean_sarray_size(v_fst_1603_);
v___x_1609_ = lean_usize_shift_right(v___x_1608_, v___x_1591_);
v___x_1610_ = l_Nat_Big_BigNat_topNonzero___redArg(v_fst_1603_, v___x_1609_);
v___x_1611_ = lean_usize_to_nat(v___x_1610_);
v___x_1612_ = lean_nat_mul(v___x_1611_, v___x_1595_);
lean_dec(v___x_1611_);
v___x_1613_ = lean_byte_array_shrink(v_fst_1603_, v___x_1612_);
lean_dec(v___x_1612_);
if (v_isShared_1607_ == 0)
{
lean_ctor_set(v___x_1606_, 0, v___x_1613_);
v___x_1615_ = v___x_1606_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v___x_1613_);
lean_ctor_set(v_reuseFailAlloc_1616_, 1, v_snd_1604_);
v___x_1615_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
return v___x_1615_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divModSmall___boxed(lean_object* v_a_1618_, lean_object* v_d_1619_){
_start:
{
uint64_t v_d_boxed_1620_; lean_object* v_res_1621_; 
v_d_boxed_1620_ = lean_unbox_uint64(v_d_1619_);
lean_dec_ref(v_d_1619_);
v_res_1621_ = l_Nat_Big_divModSmall(v_a_1618_, v_d_boxed_1620_);
lean_dec_ref(v_a_1618_);
return v_res_1621_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofUInt64(uint64_t v_x_1622_){
_start:
{
lean_object* v___x_1623_; lean_object* v___x_1624_; uint8_t v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; size_t v___x_1628_; lean_object* v___x_1629_; size_t v___x_1630_; size_t v___x_1631_; size_t v___x_1632_; size_t v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; 
v___x_1623_ = lean_unsigned_to_nat(8u);
v___x_1624_ = lean_unsigned_to_nat(9u);
v___x_1625_ = 0;
v___x_1626_ = lean_byte_array_replicate(v___x_1624_, v___x_1625_);
v___x_1627_ = lean_byte_array_shrink(v___x_1626_, v___x_1623_);
v___x_1628_ = ((size_t)0ULL);
v___x_1629_ = lean_byte_array_uset_uint64_le(v___x_1627_, v___x_1628_, v_x_1622_);
v___x_1630_ = lean_sarray_size(v___x_1629_);
v___x_1631_ = ((size_t)3ULL);
v___x_1632_ = lean_usize_shift_right(v___x_1630_, v___x_1631_);
v___x_1633_ = l_Nat_Big_BigNat_topNonzero___redArg(v___x_1629_, v___x_1632_);
v___x_1634_ = lean_usize_to_nat(v___x_1633_);
v___x_1635_ = lean_nat_mul(v___x_1634_, v___x_1623_);
lean_dec(v___x_1634_);
v___x_1636_ = lean_byte_array_shrink(v___x_1629_, v___x_1635_);
lean_dec(v___x_1635_);
return v___x_1636_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofUInt64___boxed(lean_object* v_x_1637_){
_start:
{
uint64_t v_x_boxed_1638_; lean_object* v_res_1639_; 
v_x_boxed_1638_ = lean_unbox_uint64(v_x_1637_);
lean_dec_ref(v_x_1637_);
v_res_1639_ = l_Nat_Big_ofUInt64(v_x_boxed_1638_);
return v_res_1639_;
}
}
LEAN_EXPORT size_t l_Nat_Big_log2(lean_object* v_a_1640_){
_start:
{
size_t v___x_1641_; size_t v___x_1642_; size_t v_n_1643_; size_t v___x_1644_; uint8_t v___x_1645_; 
v___x_1641_ = lean_sarray_size(v_a_1640_);
v___x_1642_ = ((size_t)3ULL);
v_n_1643_ = lean_usize_shift_right(v___x_1641_, v___x_1642_);
v___x_1644_ = ((size_t)0ULL);
v___x_1645_ = lean_usize_dec_eq(v_n_1643_, v___x_1644_);
if (v___x_1645_ == 0)
{
size_t v___x_1646_; size_t v___x_1647_; size_t v___x_1648_; size_t v___x_1649_; size_t v___x_1650_; uint64_t v___x_1651_; uint64_t v___x_1652_; size_t v___x_1653_; size_t v___x_1654_; 
v___x_1646_ = ((size_t)1ULL);
v___x_1647_ = lean_usize_sub(v_n_1643_, v___x_1646_);
v___x_1648_ = ((size_t)6ULL);
v___x_1649_ = lean_usize_shift_left(v___x_1647_, v___x_1648_);
v___x_1650_ = lean_usize_shift_left(v___x_1647_, v___x_1642_);
v___x_1651_ = lean_byte_array_uget_uint64_le(v_a_1640_, v___x_1650_);
v___x_1652_ = lean_uint64_log2(v___x_1651_);
v___x_1653_ = lean_uint64_to_usize(v___x_1652_);
v___x_1654_ = lean_usize_add(v___x_1649_, v___x_1653_);
return v___x_1654_;
}
else
{
return v___x_1644_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_log2___boxed(lean_object* v_a_1655_){
_start:
{
size_t v_res_1656_; lean_object* v_r_1657_; 
v_res_1656_ = l_Nat_Big_log2(v_a_1655_);
lean_dec_ref(v_a_1655_);
v_r_1657_ = lean_box_usize(v_res_1656_);
return v_r_1657_;
}
}
LEAN_EXPORT size_t l_Nat_Big_ctz64___redArg(uint64_t v_x_1658_, size_t v_i_1659_){
_start:
{
size_t v___x_1660_; uint8_t v___x_1661_; 
v___x_1660_ = ((size_t)64ULL);
v___x_1661_ = lean_usize_dec_lt(v_i_1659_, v___x_1660_);
if (v___x_1661_ == 0)
{
return v_i_1659_;
}
else
{
uint64_t v___x_1662_; uint64_t v___x_1663_; uint64_t v___x_1664_; uint8_t v___x_1665_; 
v___x_1662_ = 1ULL;
v___x_1663_ = lean_uint64_land(v_x_1658_, v___x_1662_);
v___x_1664_ = 0ULL;
v___x_1665_ = lean_uint64_dec_eq(v___x_1663_, v___x_1664_);
if (v___x_1665_ == 0)
{
return v_i_1659_;
}
else
{
uint64_t v___x_1666_; size_t v___x_1667_; size_t v___x_1668_; 
v___x_1666_ = lean_uint64_shift_right(v_x_1658_, v___x_1662_);
v___x_1667_ = ((size_t)1ULL);
v___x_1668_ = lean_usize_add(v_i_1659_, v___x_1667_);
v_x_1658_ = v___x_1666_;
v_i_1659_ = v___x_1668_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ctz64___redArg___boxed(lean_object* v_x_1670_, lean_object* v_i_1671_){
_start:
{
uint64_t v_x_boxed_1672_; size_t v_i_boxed_1673_; size_t v_res_1674_; lean_object* v_r_1675_; 
v_x_boxed_1672_ = lean_unbox_uint64(v_x_1670_);
lean_dec_ref(v_x_1670_);
v_i_boxed_1673_ = lean_unbox_usize(v_i_1671_);
lean_dec(v_i_1671_);
v_res_1674_ = l_Nat_Big_ctz64___redArg(v_x_boxed_1672_, v_i_boxed_1673_);
v_r_1675_ = lean_box_usize(v_res_1674_);
return v_r_1675_;
}
}
LEAN_EXPORT size_t l_Nat_Big_ctz64(uint64_t v_x_1676_, size_t v_i_1677_, lean_object* v_hi_1678_){
_start:
{
size_t v___x_1679_; 
v___x_1679_ = l_Nat_Big_ctz64___redArg(v_x_1676_, v_i_1677_);
return v___x_1679_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ctz64___boxed(lean_object* v_x_1680_, lean_object* v_i_1681_, lean_object* v_hi_1682_){
_start:
{
uint64_t v_x_boxed_1683_; size_t v_i_boxed_1684_; size_t v_res_1685_; lean_object* v_r_1686_; 
v_x_boxed_1683_ = lean_unbox_uint64(v_x_1680_);
lean_dec_ref(v_x_1680_);
v_i_boxed_1684_ = lean_unbox_usize(v_i_1681_);
lean_dec(v_i_1681_);
v_res_1685_ = l_Nat_Big_ctz64(v_x_boxed_1683_, v_i_boxed_1684_, v_hi_1682_);
v_r_1686_ = lean_box_usize(v_res_1685_);
return v_r_1686_;
}
}
LEAN_EXPORT size_t l_Nat_Big_trailingZerosLoop___redArg(lean_object* v_a_1687_, size_t v_i_1688_){
_start:
{
size_t v___x_1689_; size_t v___x_1690_; size_t v___x_1691_; uint8_t v___x_1692_; 
v___x_1689_ = lean_sarray_size(v_a_1687_);
v___x_1690_ = ((size_t)3ULL);
v___x_1691_ = lean_usize_shift_right(v___x_1689_, v___x_1690_);
v___x_1692_ = lean_usize_dec_lt(v_i_1688_, v___x_1691_);
if (v___x_1692_ == 0)
{
size_t v___x_1693_; 
v___x_1693_ = ((size_t)0ULL);
return v___x_1693_;
}
else
{
size_t v___x_1694_; uint64_t v_x_1695_; uint64_t v___x_1696_; uint8_t v___x_1697_; 
v___x_1694_ = lean_usize_shift_left(v_i_1688_, v___x_1690_);
v_x_1695_ = lean_byte_array_uget_uint64_le(v_a_1687_, v___x_1694_);
v___x_1696_ = 0ULL;
v___x_1697_ = lean_uint64_dec_eq(v_x_1695_, v___x_1696_);
if (v___x_1697_ == 0)
{
size_t v___x_1698_; size_t v___x_1699_; size_t v___x_1700_; size_t v___x_1701_; size_t v___x_1702_; 
v___x_1698_ = ((size_t)6ULL);
v___x_1699_ = lean_usize_shift_left(v_i_1688_, v___x_1698_);
v___x_1700_ = ((size_t)0ULL);
v___x_1701_ = l_Nat_Big_ctz64___redArg(v_x_1695_, v___x_1700_);
v___x_1702_ = lean_usize_add(v___x_1699_, v___x_1701_);
return v___x_1702_;
}
else
{
size_t v___x_1703_; size_t v___x_1704_; 
v___x_1703_ = ((size_t)1ULL);
v___x_1704_ = lean_usize_add(v_i_1688_, v___x_1703_);
v_i_1688_ = v___x_1704_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_trailingZerosLoop___redArg___boxed(lean_object* v_a_1706_, lean_object* v_i_1707_){
_start:
{
size_t v_i_boxed_1708_; size_t v_res_1709_; lean_object* v_r_1710_; 
v_i_boxed_1708_ = lean_unbox_usize(v_i_1707_);
lean_dec(v_i_1707_);
v_res_1709_ = l_Nat_Big_trailingZerosLoop___redArg(v_a_1706_, v_i_boxed_1708_);
lean_dec_ref(v_a_1706_);
v_r_1710_ = lean_box_usize(v_res_1709_);
return v_r_1710_;
}
}
LEAN_EXPORT size_t l_Nat_Big_trailingZerosLoop(lean_object* v_a_1711_, size_t v_i_1712_, lean_object* v___hi_1713_){
_start:
{
size_t v___x_1714_; 
v___x_1714_ = l_Nat_Big_trailingZerosLoop___redArg(v_a_1711_, v_i_1712_);
return v___x_1714_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_trailingZerosLoop___boxed(lean_object* v_a_1715_, lean_object* v_i_1716_, lean_object* v___hi_1717_){
_start:
{
size_t v_i_boxed_1718_; size_t v_res_1719_; lean_object* v_r_1720_; 
v_i_boxed_1718_ = lean_unbox_usize(v_i_1716_);
lean_dec(v_i_1716_);
v_res_1719_ = l_Nat_Big_trailingZerosLoop(v_a_1715_, v_i_boxed_1718_, v___hi_1717_);
lean_dec_ref(v_a_1715_);
v_r_1720_ = lean_box_usize(v_res_1719_);
return v_r_1720_;
}
}
LEAN_EXPORT size_t l_Nat_Big_trailingZeros(lean_object* v_a_1721_){
_start:
{
size_t v___x_1722_; size_t v___x_1723_; 
v___x_1722_ = ((size_t)0ULL);
v___x_1723_ = l_Nat_Big_trailingZerosLoop___redArg(v_a_1721_, v___x_1722_);
return v___x_1723_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_trailingZeros___boxed(lean_object* v_a_1724_){
_start:
{
size_t v_res_1725_; lean_object* v_r_1726_; 
v_res_1725_ = l_Nat_Big_trailingZeros(v_a_1724_);
lean_dec_ref(v_a_1724_);
v_r_1726_ = lean_box_usize(v_res_1725_);
return v_r_1726_;
}
}
LEAN_EXPORT uint64_t l_Nat_Big_low64(lean_object* v_a_1727_){
_start:
{
size_t v___x_1728_; size_t v___x_1729_; size_t v___x_1730_; size_t v___x_1731_; uint8_t v___x_1732_; 
v___x_1728_ = ((size_t)0ULL);
v___x_1729_ = lean_sarray_size(v_a_1727_);
v___x_1730_ = ((size_t)3ULL);
v___x_1731_ = lean_usize_shift_right(v___x_1729_, v___x_1730_);
v___x_1732_ = lean_usize_dec_lt(v___x_1728_, v___x_1731_);
if (v___x_1732_ == 0)
{
uint64_t v___x_1733_; 
v___x_1733_ = 0ULL;
return v___x_1733_;
}
else
{
uint64_t v___x_1734_; 
v___x_1734_ = lean_byte_array_uget_uint64_le(v_a_1727_, v___x_1728_);
return v___x_1734_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_low64___boxed(lean_object* v_a_1735_){
_start:
{
uint64_t v_res_1736_; lean_object* v_r_1737_; 
v_res_1736_ = l_Nat_Big_low64(v_a_1735_);
lean_dec_ref(v_a_1735_);
v_r_1737_ = lean_box_uint64(v_res_1736_);
return v_r_1737_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofDecimalStep(lean_object* v_st_1738_, uint8_t v_c_1739_){
_start:
{
uint8_t v___x_1740_; uint8_t v___x_1741_; 
v___x_1740_ = 48;
v___x_1741_ = lean_uint8_dec_le(v___x_1740_, v_c_1739_);
if (v___x_1741_ == 0)
{
return v_st_1738_;
}
else
{
uint8_t v___x_1742_; uint8_t v___x_1743_; 
v___x_1742_ = 57;
v___x_1743_ = lean_uint8_dec_le(v_c_1739_, v___x_1742_);
if (v___x_1743_ == 0)
{
return v_st_1738_;
}
else
{
lean_object* v_acc_1744_; uint32_t v_chunk_1745_; uint32_t v_ndig_1746_; lean_object* v___x_1748_; uint8_t v_isShared_1749_; uint8_t v_isSharedCheck_1769_; 
v_acc_1744_ = lean_ctor_get(v_st_1738_, 0);
v_chunk_1745_ = lean_ctor_get_uint32(v_st_1738_, sizeof(void*)*1);
v_ndig_1746_ = lean_ctor_get_uint32(v_st_1738_, sizeof(void*)*1 + 4);
v_isSharedCheck_1769_ = !lean_is_exclusive(v_st_1738_);
if (v_isSharedCheck_1769_ == 0)
{
v___x_1748_ = v_st_1738_;
v_isShared_1749_ = v_isSharedCheck_1769_;
goto v_resetjp_1747_;
}
else
{
lean_inc(v_acc_1744_);
lean_dec(v_st_1738_);
v___x_1748_ = lean_box(0);
v_isShared_1749_ = v_isSharedCheck_1769_;
goto v_resetjp_1747_;
}
v_resetjp_1747_:
{
uint32_t v___x_1750_; uint32_t v___x_1751_; uint8_t v___x_1752_; uint32_t v___x_1753_; uint32_t v_chunk_1754_; uint32_t v___x_1755_; uint32_t v___x_1756_; uint32_t v___x_1757_; uint8_t v___x_1758_; 
v___x_1750_ = 10;
v___x_1751_ = lean_uint32_mul(v_chunk_1745_, v___x_1750_);
v___x_1752_ = lean_uint8_sub(v_c_1739_, v___x_1740_);
v___x_1753_ = lean_uint8_to_uint32(v___x_1752_);
v_chunk_1754_ = lean_uint32_add(v___x_1751_, v___x_1753_);
v___x_1755_ = 1;
v___x_1756_ = lean_uint32_add(v_ndig_1746_, v___x_1755_);
v___x_1757_ = 9;
v___x_1758_ = lean_uint32_dec_eq(v___x_1756_, v___x_1757_);
if (v___x_1758_ == 0)
{
lean_object* v___x_1760_; 
if (v_isShared_1749_ == 0)
{
v___x_1760_ = v___x_1748_;
goto v_reusejp_1759_;
}
else
{
lean_object* v_reuseFailAlloc_1761_; 
v_reuseFailAlloc_1761_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1761_, 0, v_acc_1744_);
v___x_1760_ = v_reuseFailAlloc_1761_;
goto v_reusejp_1759_;
}
v_reusejp_1759_:
{
lean_ctor_set_uint32(v___x_1760_, sizeof(void*)*1, v_chunk_1754_);
lean_ctor_set_uint32(v___x_1760_, sizeof(void*)*1 + 4, v___x_1756_);
return v___x_1760_;
}
}
else
{
uint64_t v___x_1762_; uint64_t v___x_1763_; lean_object* v___x_1764_; uint32_t v___x_1765_; lean_object* v___x_1767_; 
v___x_1762_ = 1000000000ULL;
v___x_1763_ = lean_uint32_to_uint64(v_chunk_1754_);
v___x_1764_ = l_Nat_Big_mulAddSmall(v_acc_1744_, v___x_1762_, v___x_1763_);
lean_dec_ref(v_acc_1744_);
v___x_1765_ = 0;
if (v_isShared_1749_ == 0)
{
lean_ctor_set(v___x_1748_, 0, v___x_1764_);
v___x_1767_ = v___x_1748_;
goto v_reusejp_1766_;
}
else
{
lean_object* v_reuseFailAlloc_1768_; 
v_reuseFailAlloc_1768_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1768_, 0, v___x_1764_);
v___x_1767_ = v_reuseFailAlloc_1768_;
goto v_reusejp_1766_;
}
v_reusejp_1766_:
{
lean_ctor_set_uint32(v___x_1767_, sizeof(void*)*1, v___x_1765_);
lean_ctor_set_uint32(v___x_1767_, sizeof(void*)*1 + 4, v___x_1765_);
return v___x_1767_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofDecimalStep___boxed(lean_object* v_st_1770_, lean_object* v_c_1771_){
_start:
{
uint8_t v_c_boxed_1772_; lean_object* v_res_1773_; 
v_c_boxed_1772_ = lean_unbox(v_c_1771_);
v_res_1773_ = l_Nat_Big_ofDecimalStep(v_st_1770_, v_c_boxed_1772_);
return v_res_1773_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofDecimalLoop(lean_object* v_b_1774_, lean_object* v_stop_1775_, lean_object* v_i_1776_, lean_object* v_st_1777_){
_start:
{
uint8_t v___x_1778_; 
v___x_1778_ = lean_nat_dec_lt(v_i_1776_, v_stop_1775_);
if (v___x_1778_ == 0)
{
lean_dec(v_i_1776_);
return v_st_1777_;
}
else
{
lean_object* v___x_1779_; uint8_t v___x_1780_; 
v___x_1779_ = lean_byte_array_size(v_b_1774_);
v___x_1780_ = lean_nat_dec_lt(v_i_1776_, v___x_1779_);
if (v___x_1780_ == 0)
{
lean_dec(v_i_1776_);
return v_st_1777_;
}
else
{
lean_object* v___x_1781_; lean_object* v___x_1782_; uint8_t v___x_1783_; lean_object* v___x_1784_; 
v___x_1781_ = lean_unsigned_to_nat(1u);
v___x_1782_ = lean_nat_add(v_i_1776_, v___x_1781_);
v___x_1783_ = lean_byte_array_fget(v_b_1774_, v_i_1776_);
lean_dec(v_i_1776_);
v___x_1784_ = l_Nat_Big_ofDecimalStep(v_st_1777_, v___x_1783_);
v_i_1776_ = v___x_1782_;
v_st_1777_ = v___x_1784_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofDecimalLoop___boxed(lean_object* v_b_1786_, lean_object* v_stop_1787_, lean_object* v_i_1788_, lean_object* v_st_1789_){
_start:
{
lean_object* v_res_1790_; 
v_res_1790_ = l_Nat_Big_ofDecimalLoop(v_b_1786_, v_stop_1787_, v_i_1788_, v_st_1789_);
lean_dec(v_stop_1787_);
lean_dec_ref(v_b_1786_);
return v_res_1790_;
}
}
LEAN_EXPORT uint32_t l_Nat_Big_pow10(uint32_t v_n_1791_, uint32_t v_acc_1792_){
_start:
{
uint32_t v___x_1793_; uint8_t v___x_1794_; 
v___x_1793_ = 0;
v___x_1794_ = lean_uint32_dec_eq(v_n_1791_, v___x_1793_);
if (v___x_1794_ == 0)
{
uint32_t v___x_1795_; uint32_t v___x_1796_; uint32_t v___x_1797_; uint32_t v___x_1798_; 
v___x_1795_ = 1;
v___x_1796_ = lean_uint32_sub(v_n_1791_, v___x_1795_);
v___x_1797_ = 10;
v___x_1798_ = lean_uint32_mul(v_acc_1792_, v___x_1797_);
v_n_1791_ = v___x_1796_;
v_acc_1792_ = v___x_1798_;
goto _start;
}
else
{
return v_acc_1792_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_pow10___boxed(lean_object* v_n_1800_, lean_object* v_acc_1801_){
_start:
{
uint32_t v_n_boxed_1802_; uint32_t v_acc_boxed_1803_; uint32_t v_res_1804_; lean_object* v_r_1805_; 
v_n_boxed_1802_ = lean_unbox_uint32(v_n_1800_);
lean_dec(v_n_1800_);
v_acc_boxed_1803_ = lean_unbox_uint32(v_acc_1801_);
lean_dec(v_acc_1801_);
v_res_1804_ = l_Nat_Big_pow10(v_n_boxed_1802_, v_acc_boxed_1803_);
v_r_1805_ = lean_box_uint32(v_res_1804_);
return v_r_1805_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofDigits(lean_object* v_b_1806_, lean_object* v_lo_1807_, lean_object* v_len_1808_){
_start:
{
lean_object* v___x_1809_; lean_object* v___x_1810_; uint8_t v___x_1811_; lean_object* v___x_1812_; uint32_t v___x_1813_; lean_object* v___x_1814_; lean_object* v_st_1815_; lean_object* v_acc_1816_; uint32_t v_chunk_1817_; uint32_t v_ndig_1818_; uint32_t v___x_1819_; uint32_t v___x_1820_; uint64_t v___x_1821_; uint64_t v___x_1822_; lean_object* v___x_1823_; 
v___x_1809_ = lean_nat_add(v_lo_1807_, v_len_1808_);
v___x_1810_ = lean_unsigned_to_nat(0u);
v___x_1811_ = 0;
v___x_1812_ = lean_byte_array_replicate(v___x_1810_, v___x_1811_);
v___x_1813_ = 0;
v___x_1814_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1814_, 0, v___x_1812_);
lean_ctor_set_uint32(v___x_1814_, sizeof(void*)*1, v___x_1813_);
lean_ctor_set_uint32(v___x_1814_, sizeof(void*)*1 + 4, v___x_1813_);
v_st_1815_ = l_Nat_Big_ofDecimalLoop(v_b_1806_, v___x_1809_, v_lo_1807_, v___x_1814_);
lean_dec(v___x_1809_);
v_acc_1816_ = lean_ctor_get(v_st_1815_, 0);
lean_inc_ref(v_acc_1816_);
v_chunk_1817_ = lean_ctor_get_uint32(v_st_1815_, sizeof(void*)*1);
v_ndig_1818_ = lean_ctor_get_uint32(v_st_1815_, sizeof(void*)*1 + 4);
lean_dec_ref(v_st_1815_);
v___x_1819_ = 1;
v___x_1820_ = l_Nat_Big_pow10(v_ndig_1818_, v___x_1819_);
v___x_1821_ = lean_uint32_to_uint64(v___x_1820_);
v___x_1822_ = lean_uint32_to_uint64(v_chunk_1817_);
v___x_1823_ = l_Nat_Big_mulAddSmall(v_acc_1816_, v___x_1821_, v___x_1822_);
lean_dec_ref(v_acc_1816_);
return v___x_1823_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofDigits___boxed(lean_object* v_b_1824_, lean_object* v_lo_1825_, lean_object* v_len_1826_){
_start:
{
lean_object* v_res_1827_; 
v_res_1827_ = l_Nat_Big_ofDigits(v_b_1824_, v_lo_1825_, v_len_1826_);
lean_dec(v_len_1826_);
lean_dec_ref(v_b_1824_);
return v_res_1827_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_chunksLoop(lean_object* v_x_1828_, lean_object* v_x_1829_, lean_object* v_x_1830_){
_start:
{
lean_object* v_zero_1831_; uint8_t v_isZero_1832_; 
v_zero_1831_ = lean_unsigned_to_nat(0u);
v_isZero_1832_ = lean_nat_dec_eq(v_x_1828_, v_zero_1831_);
if (v_isZero_1832_ == 1)
{
lean_dec_ref(v_x_1829_);
lean_dec(v_x_1828_);
return v_x_1830_;
}
else
{
size_t v___x_1833_; size_t v___x_1834_; size_t v___x_1835_; size_t v___x_1836_; uint8_t v___x_1837_; 
v___x_1833_ = lean_sarray_size(v_x_1829_);
v___x_1834_ = ((size_t)3ULL);
v___x_1835_ = lean_usize_shift_right(v___x_1833_, v___x_1834_);
v___x_1836_ = ((size_t)0ULL);
v___x_1837_ = lean_usize_dec_eq(v___x_1835_, v___x_1836_);
if (v___x_1837_ == 0)
{
uint64_t v___x_1838_; lean_object* v_p_1839_; lean_object* v_fst_1840_; lean_object* v_snd_1841_; lean_object* v_one_1842_; lean_object* v_n_1843_; uint64_t v___x_1844_; uint64_t v___x_1845_; uint64_t v___x_1846_; uint32_t v___x_1847_; lean_object* v___x_1848_; lean_object* v_acc_1849_; size_t v___x_1857_; size_t v___x_1858_; uint8_t v___x_1859_; 
v___x_1838_ = 1000000000000000000ULL;
v_p_1839_ = l_Nat_Big_divModSmall(v_x_1829_, v___x_1838_);
lean_dec_ref(v_x_1829_);
v_fst_1840_ = lean_ctor_get(v_p_1839_, 0);
lean_inc(v_fst_1840_);
v_snd_1841_ = lean_ctor_get(v_p_1839_, 1);
lean_inc(v_snd_1841_);
lean_dec_ref(v_p_1839_);
v_one_1842_ = lean_unsigned_to_nat(1u);
v_n_1843_ = lean_nat_sub(v_x_1828_, v_one_1842_);
lean_dec(v_x_1828_);
v___x_1844_ = 1000000000ULL;
v___x_1845_ = lean_unbox_uint64(v_snd_1841_);
v___x_1846_ = lean_uint64_mod(v___x_1845_, v___x_1844_);
v___x_1847_ = lean_uint64_to_uint32(v___x_1846_);
v___x_1848_ = lean_box_uint32(v___x_1847_);
v_acc_1849_ = lean_array_push(v_x_1830_, v___x_1848_);
v___x_1857_ = lean_sarray_size(v_fst_1840_);
v___x_1858_ = lean_usize_shift_right(v___x_1857_, v___x_1834_);
v___x_1859_ = lean_usize_dec_eq(v___x_1858_, v___x_1836_);
if (v___x_1859_ == 0)
{
goto v___jp_1850_;
}
else
{
uint64_t v___x_1860_; uint8_t v___x_1861_; 
v___x_1860_ = lean_unbox_uint64(v_snd_1841_);
v___x_1861_ = lean_uint64_dec_lt(v___x_1860_, v___x_1844_);
if (v___x_1861_ == 0)
{
goto v___jp_1850_;
}
else
{
lean_dec(v_n_1843_);
lean_dec(v_snd_1841_);
lean_dec(v_fst_1840_);
return v_acc_1849_;
}
}
v___jp_1850_:
{
uint64_t v___x_1851_; uint64_t v___x_1852_; uint32_t v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; 
v___x_1851_ = lean_unbox_uint64(v_snd_1841_);
lean_dec(v_snd_1841_);
v___x_1852_ = lean_uint64_div(v___x_1851_, v___x_1844_);
v___x_1853_ = lean_uint64_to_uint32(v___x_1852_);
v___x_1854_ = lean_box_uint32(v___x_1853_);
v___x_1855_ = lean_array_push(v_acc_1849_, v___x_1854_);
v_x_1828_ = v_n_1843_;
v_x_1829_ = v_fst_1840_;
v_x_1830_ = v___x_1855_;
goto _start;
}
}
else
{
lean_dec_ref(v_x_1829_);
lean_dec(v_x_1828_);
return v_x_1830_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Nat_Big_renderDecimal_spec__0(lean_object* v_x_1862_, lean_object* v_x_1863_){
_start:
{
lean_object* v_zero_1864_; uint8_t v_isZero_1865_; 
v_zero_1864_ = lean_unsigned_to_nat(0u);
v_isZero_1865_ = lean_nat_dec_eq(v_x_1862_, v_zero_1864_);
if (v_isZero_1865_ == 1)
{
lean_dec(v_x_1862_);
return v_x_1863_;
}
else
{
uint32_t v___x_1866_; lean_object* v_one_1867_; lean_object* v_n_1868_; lean_object* v___x_1869_; 
v___x_1866_ = 48;
v_one_1867_ = lean_unsigned_to_nat(1u);
v_n_1868_ = lean_nat_sub(v_x_1862_, v_one_1867_);
lean_dec(v_x_1862_);
v___x_1869_ = lean_string_push(v_x_1863_, v___x_1866_);
v_x_1862_ = v_n_1868_;
v_x_1863_ = v___x_1869_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Nat_Big_renderDecimal_spec__1(lean_object* v_as_1871_, size_t v_i_1872_, size_t v_stop_1873_, lean_object* v_b_1874_){
_start:
{
uint8_t v___x_1875_; 
v___x_1875_ = lean_usize_dec_eq(v_i_1872_, v_stop_1873_);
if (v___x_1875_ == 0)
{
size_t v___x_1876_; size_t v___x_1877_; lean_object* v___x_1878_; uint32_t v___x_1879_; lean_object* v___x_1880_; lean_object* v_d_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; 
v___x_1876_ = ((size_t)1ULL);
v___x_1877_ = lean_usize_sub(v_i_1872_, v___x_1876_);
v___x_1878_ = lean_array_uget_borrowed(v_as_1871_, v___x_1877_);
v___x_1879_ = lean_unbox_uint32(v___x_1878_);
v___x_1880_ = lean_uint32_to_nat(v___x_1879_);
v_d_1881_ = l_Nat_reprFast(v___x_1880_);
lean_dec(v___x_1880_);
v___x_1882_ = lean_mk_string_unchecked("", 0, 0);
v___x_1883_ = lean_unsigned_to_nat(9u);
v___x_1884_ = lean_string_length(v_d_1881_);
v___x_1885_ = lean_nat_sub(v___x_1883_, v___x_1884_);
v___x_1886_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Nat_Big_renderDecimal_spec__0(v___x_1885_, v___x_1882_);
v___x_1887_ = lean_string_append(v_b_1874_, v___x_1886_);
lean_dec_ref(v___x_1886_);
v___x_1888_ = lean_string_append(v___x_1887_, v_d_1881_);
lean_dec_ref(v_d_1881_);
v_i_1872_ = v___x_1877_;
v_b_1874_ = v___x_1888_;
goto _start;
}
else
{
return v_b_1874_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Nat_Big_renderDecimal_spec__1___boxed(lean_object* v_as_1890_, lean_object* v_i_1891_, lean_object* v_stop_1892_, lean_object* v_b_1893_){
_start:
{
size_t v_i_boxed_1894_; size_t v_stop_boxed_1895_; lean_object* v_res_1896_; 
v_i_boxed_1894_ = lean_unbox_usize(v_i_1891_);
lean_dec(v_i_1891_);
v_stop_boxed_1895_ = lean_unbox_usize(v_stop_1892_);
lean_dec(v_stop_1892_);
v_res_1896_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Nat_Big_renderDecimal_spec__1(v_as_1890_, v_i_boxed_1894_, v_stop_boxed_1895_, v_b_1893_);
lean_dec_ref(v_as_1890_);
return v_res_1896_;
}
}
static lean_object* _init_l_Nat_Big_renderDecimal___boxed__const__1(void){
_start:
{
uint32_t v___x_1897_; lean_object* v___x_1898_; 
v___x_1897_ = 0;
v___x_1898_ = lean_box_uint32(v___x_1897_);
return v___x_1898_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_renderDecimal(lean_object* v_chunks_1899_){
_start:
{
lean_object* v___x_1900_; lean_object* v___x_1901_; uint8_t v___x_1902_; 
v___x_1900_ = lean_array_get_size(v_chunks_1899_);
v___x_1901_ = lean_unsigned_to_nat(0u);
v___x_1902_ = lean_nat_dec_eq(v___x_1900_, v___x_1901_);
if (v___x_1902_ == 0)
{
lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; uint32_t v___x_1907_; lean_object* v___x_1908_; lean_object* v_top_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; uint8_t v___x_1912_; 
v___x_1903_ = lean_unsigned_to_nat(1u);
v___x_1904_ = lean_nat_sub(v___x_1900_, v___x_1903_);
v___x_1905_ = l_Nat_Big_renderDecimal___boxed__const__1;
v___x_1906_ = lean_array_get_borrowed(v___x_1905_, v_chunks_1899_, v___x_1904_);
lean_dec(v___x_1904_);
v___x_1907_ = lean_unbox_uint32(v___x_1906_);
v___x_1908_ = lean_uint32_to_nat(v___x_1907_);
v_top_1909_ = l_Nat_reprFast(v___x_1908_);
lean_dec(v___x_1908_);
v___x_1910_ = lean_array_pop(v_chunks_1899_);
v___x_1911_ = lean_array_get_size(v___x_1910_);
v___x_1912_ = lean_nat_dec_lt(v___x_1901_, v___x_1911_);
if (v___x_1912_ == 0)
{
lean_dec_ref(v___x_1910_);
return v_top_1909_;
}
else
{
size_t v___x_1913_; size_t v___x_1914_; lean_object* v___x_1915_; 
v___x_1913_ = lean_usize_of_nat(v___x_1911_);
v___x_1914_ = ((size_t)0ULL);
v___x_1915_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Nat_Big_renderDecimal_spec__1(v___x_1910_, v___x_1913_, v___x_1914_, v_top_1909_);
lean_dec_ref(v___x_1910_);
return v___x_1915_;
}
}
else
{
lean_object* v___x_1916_; 
lean_dec_ref(v_chunks_1899_);
v___x_1916_ = lean_mk_string_unchecked("0", 1, 1);
return v___x_1916_;
}
}
}
lean_object* runtime_initialize_Init_Data_ByteArray_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Extra(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Log2(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Wide(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Repr(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Extra(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Extract(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Bitwise(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Bitwise_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Length(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Nat_Big_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_ByteArray_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ByteArray_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_UInt_Log2(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_UInt_Wide(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_UInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Repr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ByteArray_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Extract(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_UInt_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_UInt_Bitwise(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Bitwise_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Nat_Big_maxBytes = _init_l_Nat_Big_maxBytes();
lean_mark_persistent(l_Nat_Big_maxBytes);
l_Nat_Big_BigNat_empty = _init_l_Nat_Big_BigNat_empty();
lean_mark_persistent(l_Nat_Big_BigNat_empty);
l_Nat_Big_BigNat_instInhabited = _init_l_Nat_Big_BigNat_instInhabited();
lean_mark_persistent(l_Nat_Big_BigNat_instInhabited);
l_Nat_Big_renderDecimal___boxed__const__1 = _init_l_Nat_Big_renderDecimal___boxed__const__1();
lean_mark_persistent(l_Nat_Big_renderDecimal___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Nat_Big_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_ByteArray_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_ByteArray_Extra(uint8_t builtin);
lean_object* initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Log2(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Wide(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Repr(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_ByteArray_Extra(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Extract(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Bitwise(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Bitwise_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_String_Length(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Nat_Big_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_ByteArray_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ByteArray_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_UInt_Log2(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_UInt_Wide(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_UInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Repr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ByteArray_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Extract(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_UInt_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_UInt_Bitwise(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Bitwise_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Big_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Nat_Big_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Nat_Big_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
