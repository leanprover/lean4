// Lean compiler output
// Module: Init.Data.Nat.Big.Basic
// Imports: public import Init.Data.ByteArray.Lemmas public import Init.Data.ByteArray.Extra public import Init.Data.String.Defs public import Init.Data.Ord.Basic public import Init.Data.UInt.Log2 public import Init.Data.UInt.Basic public import Init.Data.Repr public import Init.Data.Array.Basic import all Init.Data.ByteArray.Extra import Init.Data.Array.Extract public import Init.Omega public import Init.ByCases public import Init.Data.UInt.Lemmas public import Init.Data.UInt.Bitwise public import Init.Data.Nat.Lemmas public import Init.Data.Nat.Bitwise.Lemmas public import Init.Data.Array.Lemmas public import Init.Data.String.Length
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
uint8_t lean_usize_dec_lt(size_t, size_t);
uint32_t lean_uint32_land(uint32_t, uint32_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint32_t lean_uint32_shift_right(uint32_t, uint32_t);
size_t lean_usize_add(size_t, size_t);
uint64_t lean_uint64_shift_left(uint64_t, uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_left(size_t, size_t);
uint32_t lean_byte_array_uget_uint32_le(lean_object*, size_t);
uint64_t lean_uint32_to_uint64(uint32_t);
uint64_t lean_uint64_lor(uint64_t, uint64_t);
uint64_t lean_uint64_mod(uint64_t, uint64_t);
uint64_t lean_uint64_div(uint64_t, uint64_t);
uint32_t lean_uint64_to_uint32(uint64_t);
lean_object* lean_byte_array_uset_uint32_le(lean_object*, size_t, uint32_t);
size_t lean_sarray_size(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint32_t lean_uint32_xor(uint32_t, uint32_t);
uint64_t lean_uint64_add(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_byte_array_shrink(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_byte_array_replicate(lean_object*, uint8_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_string_append(lean_object*, lean_object*);
uint64_t lean_uint64_mul(uint64_t, uint64_t);
uint32_t lean_uint32_lor(uint32_t, uint32_t);
extern lean_object* l_System_Platform_numBits;
uint8_t lean_uint32_dec_lt(uint32_t, uint32_t);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_byte_array_size(lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint64_t lean_uint64_sub(uint64_t, uint64_t);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
uint32_t lean_uint32_mul(uint32_t, uint32_t);
uint8_t lean_uint8_sub(uint8_t, uint8_t);
uint32_t lean_uint8_to_uint32(uint8_t);
uint32_t lean_uint32_add(uint32_t, uint32_t);
lean_object* lean_byte_array_data(lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
uint32_t lean_uint32_sub(uint32_t, uint32_t);
uint32_t lean_uint32_shift_left(uint32_t, uint32_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint32_t lean_uint32_log2(uint32_t);
size_t lean_uint32_to_usize(uint32_t);
size_t lean_usize_land(size_t, size_t);
uint32_t lean_usize_to_uint32(size_t);
lean_object* lean_string_to_utf8(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_maxBytes;
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_n(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_n___boxed(lean_object*);
LEAN_EXPORT size_t l_Nat_Big_BigNat_usize(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_usize___boxed(lean_object*);
LEAN_EXPORT uint32_t l_Nat_Big_BigNat_get___redArg(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_get___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Nat_Big_BigNat_get(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_get___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_set___redArg(lean_object*, size_t, uint32_t);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_set___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_set(lean_object*, size_t, lean_object*, uint32_t);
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
LEAN_EXPORT lean_object* l_Nat_Big_shlLoop___redArg(lean_object*, size_t, size_t, uint32_t, size_t, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shlLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shlLoop(lean_object*, size_t, size_t, uint32_t, size_t, lean_object*, uint32_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shlLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shiftLeft(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_shiftLeft___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_copyDown___redArg(lean_object*, size_t, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_copyDown___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_copyDown(lean_object*, size_t, size_t, lean_object*, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_copyDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shrLoop___redArg(lean_object*, size_t, size_t, uint32_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shrLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shrLoop(lean_object*, size_t, size_t, uint32_t, lean_object*, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shrLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shiftRight(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_shiftRight___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Nat_Big_getOr0(lean_object*, size_t);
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
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmall(lean_object*, uint32_t, uint32_t);
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmall___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_div1Loop___redArg(lean_object*, uint64_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_div1Loop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_div1Loop(lean_object*, uint64_t, size_t, lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_div1Loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_divModSmall(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Nat_Big_divModSmall___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_ofUInt64(uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_ofUInt64___boxed(lean_object*);
LEAN_EXPORT size_t l_Nat_Big_log2(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_log2___boxed(lean_object*);
LEAN_EXPORT size_t l_Nat_Big_ctz32___redArg(uint32_t, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_ctz32___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Nat_Big_ctz32(uint32_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_ctz32___boxed(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Nat_Big_ofDecimalLoop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_ofDecimalLoop___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Nat_Big_pow10(uint32_t, uint32_t);
LEAN_EXPORT lean_object* l_Nat_Big_pow10___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_ofDecimal(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_chunksLoop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Nat_Big_toDecimal_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Nat_Big_toDecimal_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Nat_Big_toDecimal_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_toDecimal___boxed__const__1;
LEAN_EXPORT lean_object* l_Nat_Big_toDecimal(lean_object*);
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
v___x_8_ = lean_unsigned_to_nat(2u);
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
v___x_14_ = ((size_t)2ULL);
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
LEAN_EXPORT uint32_t l_Nat_Big_BigNat_get___redArg(lean_object* v_a_19_, size_t v_i_20_){
_start:
{
size_t v___x_21_; size_t v___x_22_; uint32_t v___x_23_; 
v___x_21_ = ((size_t)2ULL);
v___x_22_ = lean_usize_shift_left(v_i_20_, v___x_21_);
v___x_23_ = lean_byte_array_uget_uint32_le(v_a_19_, v___x_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_get___redArg___boxed(lean_object* v_a_24_, lean_object* v_i_25_){
_start:
{
size_t v_i_boxed_26_; uint32_t v_res_27_; lean_object* v_r_28_; 
v_i_boxed_26_ = lean_unbox_usize(v_i_25_);
lean_dec(v_i_25_);
v_res_27_ = l_Nat_Big_BigNat_get___redArg(v_a_24_, v_i_boxed_26_);
lean_dec_ref(v_a_24_);
v_r_28_ = lean_box_uint32(v_res_27_);
return v_r_28_;
}
}
LEAN_EXPORT uint32_t l_Nat_Big_BigNat_get(lean_object* v_a_29_, size_t v_i_30_, lean_object* v_h_31_){
_start:
{
size_t v___x_32_; size_t v___x_33_; uint32_t v___x_34_; 
v___x_32_ = ((size_t)2ULL);
v___x_33_ = lean_usize_shift_left(v_i_30_, v___x_32_);
v___x_34_ = lean_byte_array_uget_uint32_le(v_a_29_, v___x_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_get___boxed(lean_object* v_a_35_, lean_object* v_i_36_, lean_object* v_h_37_){
_start:
{
size_t v_i_boxed_38_; uint32_t v_res_39_; lean_object* v_r_40_; 
v_i_boxed_38_ = lean_unbox_usize(v_i_36_);
lean_dec(v_i_36_);
v_res_39_ = l_Nat_Big_BigNat_get(v_a_35_, v_i_boxed_38_, v_h_37_);
lean_dec_ref(v_a_35_);
v_r_40_ = lean_box_uint32(v_res_39_);
return v_r_40_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_set___redArg(lean_object* v_a_41_, size_t v_i_42_, uint32_t v_v_43_){
_start:
{
size_t v___x_44_; size_t v___x_45_; lean_object* v___x_46_; 
v___x_44_ = ((size_t)2ULL);
v___x_45_ = lean_usize_shift_left(v_i_42_, v___x_44_);
v___x_46_ = lean_byte_array_uset_uint32_le(v_a_41_, v___x_45_, v_v_43_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_set___redArg___boxed(lean_object* v_a_47_, lean_object* v_i_48_, lean_object* v_v_49_){
_start:
{
size_t v_i_boxed_50_; uint32_t v_v_boxed_51_; lean_object* v_res_52_; 
v_i_boxed_50_ = lean_unbox_usize(v_i_48_);
lean_dec(v_i_48_);
v_v_boxed_51_ = lean_unbox_uint32(v_v_49_);
lean_dec(v_v_49_);
v_res_52_ = l_Nat_Big_BigNat_set___redArg(v_a_47_, v_i_boxed_50_, v_v_boxed_51_);
return v_res_52_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_set(lean_object* v_a_53_, size_t v_i_54_, lean_object* v_h_55_, uint32_t v_v_56_){
_start:
{
size_t v___x_57_; size_t v___x_58_; lean_object* v___x_59_; 
v___x_57_ = ((size_t)2ULL);
v___x_58_ = lean_usize_shift_left(v_i_54_, v___x_57_);
v___x_59_ = lean_byte_array_uset_uint32_le(v_a_53_, v___x_58_, v_v_56_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigNat_set___boxed(lean_object* v_a_60_, lean_object* v_i_61_, lean_object* v_h_62_, lean_object* v_v_63_){
_start:
{
size_t v_i_boxed_64_; uint32_t v_v_boxed_65_; lean_object* v_res_66_; 
v_i_boxed_64_ = lean_unbox_usize(v_i_61_);
lean_dec(v_i_61_);
v_v_boxed_65_ = lean_unbox_uint32(v_v_63_);
lean_dec(v_v_63_);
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
v___x_78_ = lean_unsigned_to_nat(4u);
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
v___x_91_ = lean_unsigned_to_nat(4u);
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
v___x_114_ = lean_unsigned_to_nat(4u);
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
v___x_125_ = lean_unsigned_to_nat(4u);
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
size_t v___x_138_; size_t v___x_139_; size_t v___x_140_; size_t v___x_141_; uint32_t v___x_142_; uint32_t v___x_143_; uint8_t v___x_144_; 
v___x_138_ = ((size_t)1ULL);
v___x_139_ = lean_usize_sub(v_k_134_, v___x_138_);
v___x_140_ = ((size_t)2ULL);
v___x_141_ = lean_usize_shift_left(v___x_139_, v___x_140_);
v___x_142_ = lean_byte_array_uget_uint32_le(v_a_133_, v___x_141_);
v___x_143_ = 0;
v___x_144_ = lean_uint32_dec_eq(v___x_142_, v___x_143_);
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
v___x_163_ = ((size_t)2ULL);
v___x_164_ = lean_usize_shift_right(v___x_162_, v___x_163_);
v___x_165_ = l_Nat_Big_BigNat_topNonzero___redArg(v_a_161_, v___x_164_);
v___x_166_ = lean_usize_to_nat(v___x_165_);
v___x_167_ = lean_unsigned_to_nat(4u);
v___x_168_ = lean_nat_mul(v___x_166_, v___x_167_);
lean_dec(v___x_166_);
v___x_169_ = lean_byte_array_shrink(v_a_161_, v___x_168_);
lean_dec(v___x_168_);
return v___x_169_;
}
}
LEAN_EXPORT uint8_t l_Nat_Big_cmpLoop___redArg(lean_object* v_a_170_, lean_object* v_b_171_, size_t v_i_172_){
_start:
{
lean_object* v___x_173_; lean_object* v___x_174_; uint8_t v___x_175_; 
v___x_173_ = lean_unsigned_to_nat(0u);
v___x_174_ = lean_usize_to_nat(v_i_172_);
v___x_175_ = lean_nat_dec_lt(v___x_173_, v___x_174_);
lean_dec(v___x_174_);
if (v___x_175_ == 0)
{
uint8_t v___x_176_; 
v___x_176_ = 1;
return v___x_176_;
}
else
{
size_t v___x_177_; size_t v___x_178_; size_t v___x_179_; size_t v___x_180_; uint32_t v_x_181_; uint32_t v_y_182_; uint8_t v___x_183_; 
v___x_177_ = ((size_t)1ULL);
v___x_178_ = lean_usize_sub(v_i_172_, v___x_177_);
v___x_179_ = ((size_t)2ULL);
v___x_180_ = lean_usize_shift_left(v___x_178_, v___x_179_);
v_x_181_ = lean_byte_array_uget_uint32_le(v_a_170_, v___x_180_);
v_y_182_ = lean_byte_array_uget_uint32_le(v_b_171_, v___x_180_);
v___x_183_ = lean_uint32_dec_eq(v_x_181_, v_y_182_);
if (v___x_183_ == 0)
{
uint8_t v___x_184_; 
v___x_184_ = lean_uint32_dec_lt(v_x_181_, v_y_182_);
if (v___x_184_ == 0)
{
uint8_t v___x_185_; 
v___x_185_ = 2;
return v___x_185_;
}
else
{
uint8_t v___x_186_; 
v___x_186_ = 0;
return v___x_186_;
}
}
else
{
v_i_172_ = v___x_178_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_cmpLoop___redArg___boxed(lean_object* v_a_188_, lean_object* v_b_189_, lean_object* v_i_190_){
_start:
{
size_t v_i_boxed_191_; uint8_t v_res_192_; lean_object* v_r_193_; 
v_i_boxed_191_ = lean_unbox_usize(v_i_190_);
lean_dec(v_i_190_);
v_res_192_ = l_Nat_Big_cmpLoop___redArg(v_a_188_, v_b_189_, v_i_boxed_191_);
lean_dec_ref(v_b_189_);
lean_dec_ref(v_a_188_);
v_r_193_ = lean_box(v_res_192_);
return v_r_193_;
}
}
LEAN_EXPORT uint8_t l_Nat_Big_cmpLoop(lean_object* v_a_194_, lean_object* v_b_195_, size_t v_i_196_, lean_object* v_ha_197_, lean_object* v_hb_198_){
_start:
{
uint8_t v___x_199_; 
v___x_199_ = l_Nat_Big_cmpLoop___redArg(v_a_194_, v_b_195_, v_i_196_);
return v___x_199_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_cmpLoop___boxed(lean_object* v_a_200_, lean_object* v_b_201_, lean_object* v_i_202_, lean_object* v_ha_203_, lean_object* v_hb_204_){
_start:
{
size_t v_i_boxed_205_; uint8_t v_res_206_; lean_object* v_r_207_; 
v_i_boxed_205_ = lean_unbox_usize(v_i_202_);
lean_dec(v_i_202_);
v_res_206_ = l_Nat_Big_cmpLoop(v_a_200_, v_b_201_, v_i_boxed_205_, v_ha_203_, v_hb_204_);
lean_dec_ref(v_b_201_);
lean_dec_ref(v_a_200_);
v_r_207_ = lean_box(v_res_206_);
return v_r_207_;
}
}
LEAN_EXPORT uint8_t l_Nat_Big_cmp(lean_object* v_a_208_, lean_object* v_b_209_){
_start:
{
size_t v___x_210_; size_t v___x_211_; size_t v_la_212_; size_t v___x_213_; size_t v_lb_214_; uint8_t v___x_215_; 
v___x_210_ = lean_sarray_size(v_a_208_);
v___x_211_ = ((size_t)2ULL);
v_la_212_ = lean_usize_shift_right(v___x_210_, v___x_211_);
v___x_213_ = lean_sarray_size(v_b_209_);
v_lb_214_ = lean_usize_shift_right(v___x_213_, v___x_211_);
v___x_215_ = lean_usize_dec_eq(v_la_212_, v_lb_214_);
if (v___x_215_ == 0)
{
uint8_t v___x_216_; 
v___x_216_ = lean_usize_dec_lt(v_la_212_, v_lb_214_);
if (v___x_216_ == 0)
{
uint8_t v___x_217_; 
v___x_217_ = 2;
return v___x_217_;
}
else
{
uint8_t v___x_218_; 
v___x_218_ = 0;
return v___x_218_;
}
}
else
{
uint8_t v___x_219_; 
v___x_219_ = l_Nat_Big_cmpLoop___redArg(v_a_208_, v_b_209_, v_la_212_);
return v___x_219_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_cmp___boxed(lean_object* v_a_220_, lean_object* v_b_221_){
_start:
{
uint8_t v_res_222_; lean_object* v_r_223_; 
v_res_222_ = l_Nat_Big_cmp(v_a_220_, v_b_221_);
lean_dec_ref(v_b_221_);
lean_dec_ref(v_a_220_);
v_r_223_ = lean_box(v_res_222_);
return v_r_223_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addTail___redArg(lean_object* v_a_224_, size_t v_la_225_, size_t v_i_226_, uint64_t v_k_227_, lean_object* v_c_228_){
_start:
{
uint8_t v___x_229_; 
v___x_229_ = lean_usize_dec_lt(v_i_226_, v_la_225_);
if (v___x_229_ == 0)
{
uint32_t v___x_230_; size_t v___x_231_; size_t v___x_232_; lean_object* v___x_233_; 
v___x_230_ = lean_uint64_to_uint32(v_k_227_);
v___x_231_ = ((size_t)2ULL);
v___x_232_ = lean_usize_shift_left(v_i_226_, v___x_231_);
v___x_233_ = lean_byte_array_uset_uint32_le(v_c_228_, v___x_232_, v___x_230_);
return v___x_233_;
}
else
{
size_t v___x_234_; size_t v___x_235_; uint32_t v___x_236_; uint64_t v___x_237_; uint64_t v_t_238_; size_t v___x_239_; size_t v___x_240_; uint64_t v___x_241_; uint64_t v___x_242_; uint32_t v___x_243_; lean_object* v___x_244_; 
v___x_234_ = ((size_t)2ULL);
v___x_235_ = lean_usize_shift_left(v_i_226_, v___x_234_);
v___x_236_ = lean_byte_array_uget_uint32_le(v_a_224_, v___x_235_);
v___x_237_ = lean_uint32_to_uint64(v___x_236_);
v_t_238_ = lean_uint64_add(v___x_237_, v_k_227_);
v___x_239_ = ((size_t)1ULL);
v___x_240_ = lean_usize_add(v_i_226_, v___x_239_);
v___x_241_ = 32ULL;
v___x_242_ = lean_uint64_shift_right(v_t_238_, v___x_241_);
v___x_243_ = lean_uint64_to_uint32(v_t_238_);
v___x_244_ = lean_byte_array_uset_uint32_le(v_c_228_, v___x_235_, v___x_243_);
v_i_226_ = v___x_240_;
v_k_227_ = v___x_242_;
v_c_228_ = v___x_244_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addTail___redArg___boxed(lean_object* v_a_246_, lean_object* v_la_247_, lean_object* v_i_248_, lean_object* v_k_249_, lean_object* v_c_250_){
_start:
{
size_t v_la_boxed_251_; size_t v_i_boxed_252_; uint64_t v_k_boxed_253_; lean_object* v_res_254_; 
v_la_boxed_251_ = lean_unbox_usize(v_la_247_);
lean_dec(v_la_247_);
v_i_boxed_252_ = lean_unbox_usize(v_i_248_);
lean_dec(v_i_248_);
v_k_boxed_253_ = lean_unbox_uint64(v_k_249_);
lean_dec_ref(v_k_249_);
v_res_254_ = l_Nat_Big_addTail___redArg(v_a_246_, v_la_boxed_251_, v_i_boxed_252_, v_k_boxed_253_, v_c_250_);
lean_dec_ref(v_a_246_);
return v_res_254_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addTail(lean_object* v_a_255_, size_t v_la_256_, size_t v_i_257_, lean_object* v_hla_258_, uint64_t v_k_259_, lean_object* v_c_260_, lean_object* v_hc_261_, lean_object* v_hi_262_){
_start:
{
lean_object* v___x_263_; 
v___x_263_ = l_Nat_Big_addTail___redArg(v_a_255_, v_la_256_, v_i_257_, v_k_259_, v_c_260_);
return v___x_263_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addTail___boxed(lean_object* v_a_264_, lean_object* v_la_265_, lean_object* v_i_266_, lean_object* v_hla_267_, lean_object* v_k_268_, lean_object* v_c_269_, lean_object* v_hc_270_, lean_object* v_hi_271_){
_start:
{
size_t v_la_boxed_272_; size_t v_i_boxed_273_; uint64_t v_k_boxed_274_; lean_object* v_res_275_; 
v_la_boxed_272_ = lean_unbox_usize(v_la_265_);
lean_dec(v_la_265_);
v_i_boxed_273_ = lean_unbox_usize(v_i_266_);
lean_dec(v_i_266_);
v_k_boxed_274_ = lean_unbox_uint64(v_k_268_);
lean_dec_ref(v_k_268_);
v_res_275_ = l_Nat_Big_addTail(v_a_264_, v_la_boxed_272_, v_i_boxed_273_, v_hla_267_, v_k_boxed_274_, v_c_269_, v_hc_270_, v_hi_271_);
lean_dec_ref(v_a_264_);
return v_res_275_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addLoop___redArg(lean_object* v_a_276_, lean_object* v_b_277_, size_t v_la_278_, size_t v_lb_279_, size_t v_i_280_, uint64_t v_k_281_, lean_object* v_c_282_){
_start:
{
uint8_t v___x_283_; 
v___x_283_ = lean_usize_dec_lt(v_i_280_, v_lb_279_);
if (v___x_283_ == 0)
{
lean_object* v___x_284_; 
v___x_284_ = l_Nat_Big_addTail___redArg(v_a_276_, v_la_278_, v_i_280_, v_k_281_, v_c_282_);
return v___x_284_;
}
else
{
size_t v___x_285_; size_t v___x_286_; uint32_t v___x_287_; uint64_t v___x_288_; uint32_t v___x_289_; uint64_t v___x_290_; uint64_t v___x_291_; uint64_t v_t_292_; size_t v___x_293_; size_t v___x_294_; uint64_t v___x_295_; uint64_t v___x_296_; uint32_t v___x_297_; lean_object* v___x_298_; 
v___x_285_ = ((size_t)2ULL);
v___x_286_ = lean_usize_shift_left(v_i_280_, v___x_285_);
v___x_287_ = lean_byte_array_uget_uint32_le(v_a_276_, v___x_286_);
v___x_288_ = lean_uint32_to_uint64(v___x_287_);
v___x_289_ = lean_byte_array_uget_uint32_le(v_b_277_, v___x_286_);
v___x_290_ = lean_uint32_to_uint64(v___x_289_);
v___x_291_ = lean_uint64_add(v___x_288_, v___x_290_);
v_t_292_ = lean_uint64_add(v___x_291_, v_k_281_);
v___x_293_ = ((size_t)1ULL);
v___x_294_ = lean_usize_add(v_i_280_, v___x_293_);
v___x_295_ = 32ULL;
v___x_296_ = lean_uint64_shift_right(v_t_292_, v___x_295_);
v___x_297_ = lean_uint64_to_uint32(v_t_292_);
v___x_298_ = lean_byte_array_uset_uint32_le(v_c_282_, v___x_286_, v___x_297_);
v_i_280_ = v___x_294_;
v_k_281_ = v___x_296_;
v_c_282_ = v___x_298_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addLoop___redArg___boxed(lean_object* v_a_300_, lean_object* v_b_301_, lean_object* v_la_302_, lean_object* v_lb_303_, lean_object* v_i_304_, lean_object* v_k_305_, lean_object* v_c_306_){
_start:
{
size_t v_la_boxed_307_; size_t v_lb_boxed_308_; size_t v_i_boxed_309_; uint64_t v_k_boxed_310_; lean_object* v_res_311_; 
v_la_boxed_307_ = lean_unbox_usize(v_la_302_);
lean_dec(v_la_302_);
v_lb_boxed_308_ = lean_unbox_usize(v_lb_303_);
lean_dec(v_lb_303_);
v_i_boxed_309_ = lean_unbox_usize(v_i_304_);
lean_dec(v_i_304_);
v_k_boxed_310_ = lean_unbox_uint64(v_k_305_);
lean_dec_ref(v_k_305_);
v_res_311_ = l_Nat_Big_addLoop___redArg(v_a_300_, v_b_301_, v_la_boxed_307_, v_lb_boxed_308_, v_i_boxed_309_, v_k_boxed_310_, v_c_306_);
lean_dec_ref(v_b_301_);
lean_dec_ref(v_a_300_);
return v_res_311_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addLoop(lean_object* v_a_312_, lean_object* v_b_313_, size_t v_la_314_, size_t v_lb_315_, size_t v_i_316_, lean_object* v_hla_317_, lean_object* v_hlb_318_, lean_object* v_hab_319_, uint64_t v_k_320_, lean_object* v_c_321_, lean_object* v_hc_322_, lean_object* v_hi_323_){
_start:
{
lean_object* v___x_324_; 
v___x_324_ = l_Nat_Big_addLoop___redArg(v_a_312_, v_b_313_, v_la_314_, v_lb_315_, v_i_316_, v_k_320_, v_c_321_);
return v___x_324_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addLoop___boxed(lean_object* v_a_325_, lean_object* v_b_326_, lean_object* v_la_327_, lean_object* v_lb_328_, lean_object* v_i_329_, lean_object* v_hla_330_, lean_object* v_hlb_331_, lean_object* v_hab_332_, lean_object* v_k_333_, lean_object* v_c_334_, lean_object* v_hc_335_, lean_object* v_hi_336_){
_start:
{
size_t v_la_boxed_337_; size_t v_lb_boxed_338_; size_t v_i_boxed_339_; uint64_t v_k_boxed_340_; lean_object* v_res_341_; 
v_la_boxed_337_ = lean_unbox_usize(v_la_327_);
lean_dec(v_la_327_);
v_lb_boxed_338_ = lean_unbox_usize(v_lb_328_);
lean_dec(v_lb_328_);
v_i_boxed_339_ = lean_unbox_usize(v_i_329_);
lean_dec(v_i_329_);
v_k_boxed_340_ = lean_unbox_uint64(v_k_333_);
lean_dec_ref(v_k_333_);
v_res_341_ = l_Nat_Big_addLoop(v_a_325_, v_b_326_, v_la_boxed_337_, v_lb_boxed_338_, v_i_boxed_339_, v_hla_330_, v_hlb_331_, v_hab_332_, v_k_boxed_340_, v_c_334_, v_hc_335_, v_hi_336_);
lean_dec_ref(v_b_326_);
lean_dec_ref(v_a_325_);
return v_res_341_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addCore___redArg(lean_object* v_a_342_, lean_object* v_b_343_){
_start:
{
size_t v___x_344_; size_t v___x_345_; size_t v___x_346_; size_t v___x_347_; size_t v___x_348_; size_t v___x_349_; uint64_t v___x_350_; size_t v___x_351_; size_t v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; uint8_t v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; 
v___x_344_ = lean_sarray_size(v_a_342_);
v___x_345_ = ((size_t)2ULL);
v___x_346_ = lean_usize_shift_right(v___x_344_, v___x_345_);
v___x_347_ = lean_sarray_size(v_b_343_);
v___x_348_ = lean_usize_shift_right(v___x_347_, v___x_345_);
v___x_349_ = ((size_t)0ULL);
v___x_350_ = 0ULL;
v___x_351_ = ((size_t)1ULL);
v___x_352_ = lean_usize_add(v___x_346_, v___x_351_);
v___x_353_ = lean_usize_to_nat(v___x_352_);
v___x_354_ = lean_unsigned_to_nat(4u);
v___x_355_ = lean_nat_mul(v___x_353_, v___x_354_);
lean_dec(v___x_353_);
v___x_356_ = lean_unsigned_to_nat(1u);
v___x_357_ = lean_nat_add(v___x_355_, v___x_356_);
v___x_358_ = 0;
v___x_359_ = lean_byte_array_replicate(v___x_357_, v___x_358_);
lean_dec(v___x_357_);
v___x_360_ = lean_byte_array_shrink(v___x_359_, v___x_355_);
lean_dec(v___x_355_);
v___x_361_ = l_Nat_Big_addLoop___redArg(v_a_342_, v_b_343_, v___x_346_, v___x_348_, v___x_349_, v___x_350_, v___x_360_);
return v___x_361_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addCore___redArg___boxed(lean_object* v_a_362_, lean_object* v_b_363_){
_start:
{
lean_object* v_res_364_; 
v_res_364_ = l_Nat_Big_addCore___redArg(v_a_362_, v_b_363_);
lean_dec_ref(v_b_363_);
lean_dec_ref(v_a_362_);
return v_res_364_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addCore(lean_object* v_a_365_, lean_object* v_b_366_, lean_object* v_hab_367_, lean_object* v_h_368_){
_start:
{
lean_object* v___x_369_; 
v___x_369_ = l_Nat_Big_addCore___redArg(v_a_365_, v_b_366_);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addCore___boxed(lean_object* v_a_370_, lean_object* v_b_371_, lean_object* v_hab_372_, lean_object* v_h_373_){
_start:
{
lean_object* v_res_374_; 
v_res_374_ = l_Nat_Big_addCore(v_a_370_, v_b_371_, v_hab_372_, v_h_373_);
lean_dec_ref(v_b_371_);
lean_dec_ref(v_a_370_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_add(lean_object* v_a_375_, lean_object* v_b_376_){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; uint8_t v___x_379_; 
v___x_377_ = l_Nat_Big_BigNat_n(v_b_376_);
v___x_378_ = l_Nat_Big_BigNat_n(v_a_375_);
v___x_379_ = lean_nat_dec_le(v___x_377_, v___x_378_);
if (v___x_379_ == 0)
{
lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___y_385_; lean_object* v___x_397_; lean_object* v___x_398_; uint8_t v___x_399_; 
lean_dec(v___x_378_);
v___x_380_ = lean_unsigned_to_nat(1u);
v___x_381_ = lean_nat_add(v___x_377_, v___x_380_);
lean_dec(v___x_377_);
v___x_382_ = lean_unsigned_to_nat(4u);
v___x_383_ = lean_nat_mul(v___x_381_, v___x_382_);
lean_dec(v___x_381_);
v___x_397_ = l_System_Platform_numBits;
v___x_398_ = lean_unsigned_to_nat(64u);
v___x_399_ = lean_nat_dec_eq(v___x_397_, v___x_398_);
if (v___x_399_ == 0)
{
lean_object* v___x_400_; 
v___x_400_ = lean_unsigned_to_nat(268435456u);
v___y_385_ = v___x_400_;
goto v___jp_384_;
}
else
{
lean_object* v___x_401_; 
v___x_401_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_385_ = v___x_401_;
goto v___jp_384_;
}
v___jp_384_:
{
uint8_t v___x_386_; 
v___x_386_ = lean_nat_dec_le(v___x_383_, v___y_385_);
lean_dec(v___y_385_);
lean_dec(v___x_383_);
if (v___x_386_ == 0)
{
lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_387_ = lean_box(0);
v___x_388_ = lean_bignum_panic_out_of_memory(v___x_387_);
return v___x_388_;
}
else
{
lean_object* v___x_389_; size_t v___x_390_; size_t v___x_391_; size_t v___x_392_; size_t v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_389_ = l_Nat_Big_addCore___redArg(v_b_376_, v_a_375_);
v___x_390_ = lean_sarray_size(v___x_389_);
v___x_391_ = ((size_t)2ULL);
v___x_392_ = lean_usize_shift_right(v___x_390_, v___x_391_);
v___x_393_ = l_Nat_Big_BigNat_topNonzero___redArg(v___x_389_, v___x_392_);
v___x_394_ = lean_usize_to_nat(v___x_393_);
v___x_395_ = lean_nat_mul(v___x_394_, v___x_382_);
lean_dec(v___x_394_);
v___x_396_ = lean_byte_array_shrink(v___x_389_, v___x_395_);
lean_dec(v___x_395_);
return v___x_396_;
}
}
}
else
{
lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___y_407_; lean_object* v___x_419_; lean_object* v___x_420_; uint8_t v___x_421_; 
lean_dec(v___x_377_);
v___x_402_ = lean_unsigned_to_nat(1u);
v___x_403_ = lean_nat_add(v___x_378_, v___x_402_);
lean_dec(v___x_378_);
v___x_404_ = lean_unsigned_to_nat(4u);
v___x_405_ = lean_nat_mul(v___x_403_, v___x_404_);
lean_dec(v___x_403_);
v___x_419_ = l_System_Platform_numBits;
v___x_420_ = lean_unsigned_to_nat(64u);
v___x_421_ = lean_nat_dec_eq(v___x_419_, v___x_420_);
if (v___x_421_ == 0)
{
lean_object* v___x_422_; 
v___x_422_ = lean_unsigned_to_nat(268435456u);
v___y_407_ = v___x_422_;
goto v___jp_406_;
}
else
{
lean_object* v___x_423_; 
v___x_423_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_407_ = v___x_423_;
goto v___jp_406_;
}
v___jp_406_:
{
uint8_t v___x_408_; 
v___x_408_ = lean_nat_dec_le(v___x_405_, v___y_407_);
lean_dec(v___y_407_);
lean_dec(v___x_405_);
if (v___x_408_ == 0)
{
lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_409_ = lean_box(0);
v___x_410_ = lean_bignum_panic_out_of_memory(v___x_409_);
return v___x_410_;
}
else
{
lean_object* v___x_411_; size_t v___x_412_; size_t v___x_413_; size_t v___x_414_; size_t v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; 
v___x_411_ = l_Nat_Big_addCore___redArg(v_a_375_, v_b_376_);
v___x_412_ = lean_sarray_size(v___x_411_);
v___x_413_ = ((size_t)2ULL);
v___x_414_ = lean_usize_shift_right(v___x_412_, v___x_413_);
v___x_415_ = l_Nat_Big_BigNat_topNonzero___redArg(v___x_411_, v___x_414_);
v___x_416_ = lean_usize_to_nat(v___x_415_);
v___x_417_ = lean_nat_mul(v___x_416_, v___x_404_);
lean_dec(v___x_416_);
v___x_418_ = lean_byte_array_shrink(v___x_411_, v___x_417_);
lean_dec(v___x_417_);
return v___x_418_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_add___boxed(lean_object* v_a_424_, lean_object* v_b_425_){
_start:
{
lean_object* v_res_426_; 
v_res_426_ = l_Nat_Big_add(v_a_424_, v_b_425_);
lean_dec_ref(v_b_425_);
lean_dec_ref(v_a_424_);
return v_res_426_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subTail___redArg(lean_object* v_a_427_, size_t v_la_428_, size_t v_i_429_, uint64_t v_k_430_, lean_object* v_c_431_){
_start:
{
uint8_t v___x_432_; 
v___x_432_ = lean_usize_dec_lt(v_i_429_, v_la_428_);
if (v___x_432_ == 0)
{
return v_c_431_;
}
else
{
size_t v___x_433_; size_t v___x_434_; uint32_t v___x_435_; uint64_t v___x_436_; uint64_t v_t_437_; size_t v___x_438_; size_t v___x_439_; uint64_t v___x_440_; uint64_t v___x_441_; uint32_t v___x_442_; lean_object* v___x_443_; 
v___x_433_ = ((size_t)2ULL);
v___x_434_ = lean_usize_shift_left(v_i_429_, v___x_433_);
v___x_435_ = lean_byte_array_uget_uint32_le(v_a_427_, v___x_434_);
v___x_436_ = lean_uint32_to_uint64(v___x_435_);
v_t_437_ = lean_uint64_sub(v___x_436_, v_k_430_);
v___x_438_ = ((size_t)1ULL);
v___x_439_ = lean_usize_add(v_i_429_, v___x_438_);
v___x_440_ = 63ULL;
v___x_441_ = lean_uint64_shift_right(v_t_437_, v___x_440_);
v___x_442_ = lean_uint64_to_uint32(v_t_437_);
v___x_443_ = lean_byte_array_uset_uint32_le(v_c_431_, v___x_434_, v___x_442_);
v_i_429_ = v___x_439_;
v_k_430_ = v___x_441_;
v_c_431_ = v___x_443_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subTail___redArg___boxed(lean_object* v_a_445_, lean_object* v_la_446_, lean_object* v_i_447_, lean_object* v_k_448_, lean_object* v_c_449_){
_start:
{
size_t v_la_boxed_450_; size_t v_i_boxed_451_; uint64_t v_k_boxed_452_; lean_object* v_res_453_; 
v_la_boxed_450_ = lean_unbox_usize(v_la_446_);
lean_dec(v_la_446_);
v_i_boxed_451_ = lean_unbox_usize(v_i_447_);
lean_dec(v_i_447_);
v_k_boxed_452_ = lean_unbox_uint64(v_k_448_);
lean_dec_ref(v_k_448_);
v_res_453_ = l_Nat_Big_subTail___redArg(v_a_445_, v_la_boxed_450_, v_i_boxed_451_, v_k_boxed_452_, v_c_449_);
lean_dec_ref(v_a_445_);
return v_res_453_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subTail(lean_object* v_a_454_, size_t v_la_455_, size_t v_i_456_, lean_object* v_hla_457_, uint64_t v_k_458_, lean_object* v_c_459_, lean_object* v_hc_460_, lean_object* v___hi_461_){
_start:
{
lean_object* v___x_462_; 
v___x_462_ = l_Nat_Big_subTail___redArg(v_a_454_, v_la_455_, v_i_456_, v_k_458_, v_c_459_);
return v___x_462_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subTail___boxed(lean_object* v_a_463_, lean_object* v_la_464_, lean_object* v_i_465_, lean_object* v_hla_466_, lean_object* v_k_467_, lean_object* v_c_468_, lean_object* v_hc_469_, lean_object* v___hi_470_){
_start:
{
size_t v_la_boxed_471_; size_t v_i_boxed_472_; uint64_t v_k_boxed_473_; lean_object* v_res_474_; 
v_la_boxed_471_ = lean_unbox_usize(v_la_464_);
lean_dec(v_la_464_);
v_i_boxed_472_ = lean_unbox_usize(v_i_465_);
lean_dec(v_i_465_);
v_k_boxed_473_ = lean_unbox_uint64(v_k_467_);
lean_dec_ref(v_k_467_);
v_res_474_ = l_Nat_Big_subTail(v_a_463_, v_la_boxed_471_, v_i_boxed_472_, v_hla_466_, v_k_boxed_473_, v_c_468_, v_hc_469_, v___hi_470_);
lean_dec_ref(v_a_463_);
return v_res_474_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subLoop___redArg(lean_object* v_a_475_, lean_object* v_b_476_, size_t v_la_477_, size_t v_lb_478_, size_t v_i_479_, uint64_t v_k_480_, lean_object* v_c_481_){
_start:
{
uint8_t v___x_482_; 
v___x_482_ = lean_usize_dec_lt(v_i_479_, v_lb_478_);
if (v___x_482_ == 0)
{
lean_object* v___x_483_; 
v___x_483_ = l_Nat_Big_subTail___redArg(v_a_475_, v_la_477_, v_i_479_, v_k_480_, v_c_481_);
return v___x_483_;
}
else
{
size_t v___x_484_; size_t v___x_485_; uint32_t v___x_486_; uint64_t v___x_487_; uint32_t v___x_488_; uint64_t v___x_489_; uint64_t v___x_490_; uint64_t v_t_491_; size_t v___x_492_; size_t v___x_493_; uint64_t v___x_494_; uint64_t v___x_495_; uint32_t v___x_496_; lean_object* v___x_497_; 
v___x_484_ = ((size_t)2ULL);
v___x_485_ = lean_usize_shift_left(v_i_479_, v___x_484_);
v___x_486_ = lean_byte_array_uget_uint32_le(v_a_475_, v___x_485_);
v___x_487_ = lean_uint32_to_uint64(v___x_486_);
v___x_488_ = lean_byte_array_uget_uint32_le(v_b_476_, v___x_485_);
v___x_489_ = lean_uint32_to_uint64(v___x_488_);
v___x_490_ = lean_uint64_sub(v___x_487_, v___x_489_);
v_t_491_ = lean_uint64_sub(v___x_490_, v_k_480_);
v___x_492_ = ((size_t)1ULL);
v___x_493_ = lean_usize_add(v_i_479_, v___x_492_);
v___x_494_ = 63ULL;
v___x_495_ = lean_uint64_shift_right(v_t_491_, v___x_494_);
v___x_496_ = lean_uint64_to_uint32(v_t_491_);
v___x_497_ = lean_byte_array_uset_uint32_le(v_c_481_, v___x_485_, v___x_496_);
v_i_479_ = v___x_493_;
v_k_480_ = v___x_495_;
v_c_481_ = v___x_497_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subLoop___redArg___boxed(lean_object* v_a_499_, lean_object* v_b_500_, lean_object* v_la_501_, lean_object* v_lb_502_, lean_object* v_i_503_, lean_object* v_k_504_, lean_object* v_c_505_){
_start:
{
size_t v_la_boxed_506_; size_t v_lb_boxed_507_; size_t v_i_boxed_508_; uint64_t v_k_boxed_509_; lean_object* v_res_510_; 
v_la_boxed_506_ = lean_unbox_usize(v_la_501_);
lean_dec(v_la_501_);
v_lb_boxed_507_ = lean_unbox_usize(v_lb_502_);
lean_dec(v_lb_502_);
v_i_boxed_508_ = lean_unbox_usize(v_i_503_);
lean_dec(v_i_503_);
v_k_boxed_509_ = lean_unbox_uint64(v_k_504_);
lean_dec_ref(v_k_504_);
v_res_510_ = l_Nat_Big_subLoop___redArg(v_a_499_, v_b_500_, v_la_boxed_506_, v_lb_boxed_507_, v_i_boxed_508_, v_k_boxed_509_, v_c_505_);
lean_dec_ref(v_b_500_);
lean_dec_ref(v_a_499_);
return v_res_510_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subLoop(lean_object* v_a_511_, lean_object* v_b_512_, size_t v_la_513_, size_t v_lb_514_, size_t v_i_515_, lean_object* v_hla_516_, lean_object* v_hlb_517_, lean_object* v_hab_518_, uint64_t v_k_519_, lean_object* v_c_520_, lean_object* v_hc_521_, lean_object* v_hi_522_){
_start:
{
lean_object* v___x_523_; 
v___x_523_ = l_Nat_Big_subLoop___redArg(v_a_511_, v_b_512_, v_la_513_, v_lb_514_, v_i_515_, v_k_519_, v_c_520_);
return v___x_523_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subLoop___boxed(lean_object* v_a_524_, lean_object* v_b_525_, lean_object* v_la_526_, lean_object* v_lb_527_, lean_object* v_i_528_, lean_object* v_hla_529_, lean_object* v_hlb_530_, lean_object* v_hab_531_, lean_object* v_k_532_, lean_object* v_c_533_, lean_object* v_hc_534_, lean_object* v_hi_535_){
_start:
{
size_t v_la_boxed_536_; size_t v_lb_boxed_537_; size_t v_i_boxed_538_; uint64_t v_k_boxed_539_; lean_object* v_res_540_; 
v_la_boxed_536_ = lean_unbox_usize(v_la_526_);
lean_dec(v_la_526_);
v_lb_boxed_537_ = lean_unbox_usize(v_lb_527_);
lean_dec(v_lb_527_);
v_i_boxed_538_ = lean_unbox_usize(v_i_528_);
lean_dec(v_i_528_);
v_k_boxed_539_ = lean_unbox_uint64(v_k_532_);
lean_dec_ref(v_k_532_);
v_res_540_ = l_Nat_Big_subLoop(v_a_524_, v_b_525_, v_la_boxed_536_, v_lb_boxed_537_, v_i_boxed_538_, v_hla_529_, v_hlb_530_, v_hab_531_, v_k_boxed_539_, v_c_533_, v_hc_534_, v_hi_535_);
lean_dec_ref(v_b_525_);
lean_dec_ref(v_a_524_);
return v_res_540_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subCore___redArg(lean_object* v_a_541_, lean_object* v_b_542_){
_start:
{
size_t v___x_543_; size_t v___x_544_; size_t v___x_545_; size_t v___x_546_; size_t v___x_547_; size_t v___x_548_; uint64_t v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; uint8_t v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; 
v___x_543_ = lean_sarray_size(v_a_541_);
v___x_544_ = ((size_t)2ULL);
v___x_545_ = lean_usize_shift_right(v___x_543_, v___x_544_);
v___x_546_ = lean_sarray_size(v_b_542_);
v___x_547_ = lean_usize_shift_right(v___x_546_, v___x_544_);
v___x_548_ = ((size_t)0ULL);
v___x_549_ = 0ULL;
v___x_550_ = lean_usize_to_nat(v___x_545_);
v___x_551_ = lean_unsigned_to_nat(4u);
v___x_552_ = lean_nat_mul(v___x_550_, v___x_551_);
lean_dec(v___x_550_);
v___x_553_ = lean_unsigned_to_nat(1u);
v___x_554_ = lean_nat_add(v___x_552_, v___x_553_);
v___x_555_ = 0;
v___x_556_ = lean_byte_array_replicate(v___x_554_, v___x_555_);
lean_dec(v___x_554_);
v___x_557_ = lean_byte_array_shrink(v___x_556_, v___x_552_);
lean_dec(v___x_552_);
v___x_558_ = l_Nat_Big_subLoop___redArg(v_a_541_, v_b_542_, v___x_545_, v___x_547_, v___x_548_, v___x_549_, v___x_557_);
return v___x_558_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subCore___redArg___boxed(lean_object* v_a_559_, lean_object* v_b_560_){
_start:
{
lean_object* v_res_561_; 
v_res_561_ = l_Nat_Big_subCore___redArg(v_a_559_, v_b_560_);
lean_dec_ref(v_b_560_);
lean_dec_ref(v_a_559_);
return v_res_561_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subCore(lean_object* v_a_562_, lean_object* v_b_563_, lean_object* v_hab_564_){
_start:
{
lean_object* v___x_565_; 
v___x_565_ = l_Nat_Big_subCore___redArg(v_a_562_, v_b_563_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subCore___boxed(lean_object* v_a_566_, lean_object* v_b_567_, lean_object* v_hab_568_){
_start:
{
lean_object* v_res_569_; 
v_res_569_ = l_Nat_Big_subCore(v_a_566_, v_b_567_, v_hab_568_);
lean_dec_ref(v_b_567_);
lean_dec_ref(v_a_566_);
return v_res_569_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_sub(lean_object* v_a_570_, lean_object* v_b_571_){
_start:
{
uint8_t v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; uint8_t v___x_576_; 
v___x_572_ = l_Nat_Big_cmp(v_a_570_, v_b_571_);
v___x_573_ = lean_box(v___x_572_);
v___x_574_ = lean_obj_tag_nat(v___x_573_);
lean_dec(v___x_573_);
v___x_575_ = lean_unsigned_to_nat(0u);
v___x_576_ = lean_nat_dec_eq(v___x_574_, v___x_575_);
if (v___x_576_ == 0)
{
lean_object* v___x_577_; lean_object* v___x_578_; uint8_t v___x_579_; 
v___x_577_ = l_Nat_Big_BigNat_n(v_b_571_);
v___x_578_ = l_Nat_Big_BigNat_n(v_a_570_);
v___x_579_ = lean_nat_dec_le(v___x_577_, v___x_578_);
lean_dec(v___x_578_);
lean_dec(v___x_577_);
if (v___x_579_ == 0)
{
uint8_t v___x_580_; lean_object* v___x_581_; 
v___x_580_ = 0;
v___x_581_ = lean_byte_array_replicate(v___x_575_, v___x_580_);
return v___x_581_;
}
else
{
lean_object* v___x_582_; size_t v___x_583_; size_t v___x_584_; size_t v___x_585_; size_t v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; 
v___x_582_ = l_Nat_Big_subCore___redArg(v_a_570_, v_b_571_);
v___x_583_ = lean_sarray_size(v___x_582_);
v___x_584_ = ((size_t)2ULL);
v___x_585_ = lean_usize_shift_right(v___x_583_, v___x_584_);
v___x_586_ = l_Nat_Big_BigNat_topNonzero___redArg(v___x_582_, v___x_585_);
v___x_587_ = lean_usize_to_nat(v___x_586_);
v___x_588_ = lean_unsigned_to_nat(4u);
v___x_589_ = lean_nat_mul(v___x_587_, v___x_588_);
lean_dec(v___x_587_);
v___x_590_ = lean_byte_array_shrink(v___x_582_, v___x_589_);
lean_dec(v___x_589_);
return v___x_590_;
}
}
else
{
uint8_t v___x_591_; lean_object* v___x_592_; 
v___x_591_ = 0;
v___x_592_ = lean_byte_array_replicate(v___x_575_, v___x_591_);
return v___x_592_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_sub___boxed(lean_object* v_a_593_, lean_object* v_b_594_){
_start:
{
lean_object* v_res_595_; 
v_res_595_ = l_Nat_Big_sub(v_a_593_, v_b_594_);
lean_dec_ref(v_b_594_);
lean_dec_ref(v_a_593_);
return v_res_595_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_copyLoop___redArg(lean_object* v_a_596_, size_t v_la_597_, size_t v_q_598_, size_t v_i_599_, lean_object* v_c_600_){
_start:
{
uint8_t v___x_601_; 
v___x_601_ = lean_usize_dec_lt(v_i_599_, v_la_597_);
if (v___x_601_ == 0)
{
return v_c_600_;
}
else
{
size_t v___x_602_; size_t v___x_603_; size_t v___x_604_; size_t v___x_605_; size_t v___x_606_; uint32_t v___x_607_; size_t v___x_608_; lean_object* v___x_609_; 
v___x_602_ = ((size_t)1ULL);
v___x_603_ = lean_usize_add(v_i_599_, v___x_602_);
v___x_604_ = lean_usize_add(v_q_598_, v_i_599_);
v___x_605_ = ((size_t)2ULL);
v___x_606_ = lean_usize_shift_left(v_i_599_, v___x_605_);
v___x_607_ = lean_byte_array_uget_uint32_le(v_a_596_, v___x_606_);
v___x_608_ = lean_usize_shift_left(v___x_604_, v___x_605_);
v___x_609_ = lean_byte_array_uset_uint32_le(v_c_600_, v___x_608_, v___x_607_);
v_i_599_ = v___x_603_;
v_c_600_ = v___x_609_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_copyLoop___redArg___boxed(lean_object* v_a_611_, lean_object* v_la_612_, lean_object* v_q_613_, lean_object* v_i_614_, lean_object* v_c_615_){
_start:
{
size_t v_la_boxed_616_; size_t v_q_boxed_617_; size_t v_i_boxed_618_; lean_object* v_res_619_; 
v_la_boxed_616_ = lean_unbox_usize(v_la_612_);
lean_dec(v_la_612_);
v_q_boxed_617_ = lean_unbox_usize(v_q_613_);
lean_dec(v_q_613_);
v_i_boxed_618_ = lean_unbox_usize(v_i_614_);
lean_dec(v_i_614_);
v_res_619_ = l_Nat_Big_copyLoop___redArg(v_a_611_, v_la_boxed_616_, v_q_boxed_617_, v_i_boxed_618_, v_c_615_);
lean_dec_ref(v_a_611_);
return v_res_619_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_copyLoop(lean_object* v_a_620_, size_t v_la_621_, size_t v_q_622_, size_t v_i_623_, lean_object* v_hla_624_, lean_object* v_c_625_, lean_object* v_hc_626_, lean_object* v___hi_627_){
_start:
{
lean_object* v___x_628_; 
v___x_628_ = l_Nat_Big_copyLoop___redArg(v_a_620_, v_la_621_, v_q_622_, v_i_623_, v_c_625_);
return v___x_628_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_copyLoop___boxed(lean_object* v_a_629_, lean_object* v_la_630_, lean_object* v_q_631_, lean_object* v_i_632_, lean_object* v_hla_633_, lean_object* v_c_634_, lean_object* v_hc_635_, lean_object* v___hi_636_){
_start:
{
size_t v_la_boxed_637_; size_t v_q_boxed_638_; size_t v_i_boxed_639_; lean_object* v_res_640_; 
v_la_boxed_637_ = lean_unbox_usize(v_la_630_);
lean_dec(v_la_630_);
v_q_boxed_638_ = lean_unbox_usize(v_q_631_);
lean_dec(v_q_631_);
v_i_boxed_639_ = lean_unbox_usize(v_i_632_);
lean_dec(v_i_632_);
v_res_640_ = l_Nat_Big_copyLoop(v_a_629_, v_la_boxed_637_, v_q_boxed_638_, v_i_boxed_639_, v_hla_633_, v_c_634_, v_hc_635_, v___hi_636_);
lean_dec_ref(v_a_629_);
return v_res_640_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shlLoop___redArg(lean_object* v_a_641_, size_t v_la_642_, size_t v_q_643_, uint32_t v_s_644_, size_t v_i_645_, uint32_t v_prev_646_, lean_object* v_c_647_){
_start:
{
uint8_t v___x_648_; 
v___x_648_ = lean_usize_dec_lt(v_i_645_, v_la_642_);
if (v___x_648_ == 0)
{
size_t v___x_649_; uint32_t v___x_650_; uint32_t v___x_651_; uint32_t v___x_652_; size_t v___x_653_; size_t v___x_654_; lean_object* v___x_655_; 
v___x_649_ = lean_usize_add(v_q_643_, v_la_642_);
v___x_650_ = 32;
v___x_651_ = lean_uint32_sub(v___x_650_, v_s_644_);
v___x_652_ = lean_uint32_shift_right(v_prev_646_, v___x_651_);
v___x_653_ = ((size_t)2ULL);
v___x_654_ = lean_usize_shift_left(v___x_649_, v___x_653_);
v___x_655_ = lean_byte_array_uset_uint32_le(v_c_647_, v___x_654_, v___x_652_);
return v___x_655_;
}
else
{
size_t v___x_656_; size_t v___x_657_; uint32_t v_x_658_; size_t v___x_659_; size_t v___x_660_; size_t v___x_661_; uint32_t v___x_662_; uint32_t v___x_663_; uint32_t v___x_664_; uint32_t v___x_665_; uint32_t v___x_666_; size_t v___x_667_; lean_object* v___x_668_; 
v___x_656_ = ((size_t)2ULL);
v___x_657_ = lean_usize_shift_left(v_i_645_, v___x_656_);
v_x_658_ = lean_byte_array_uget_uint32_le(v_a_641_, v___x_657_);
v___x_659_ = ((size_t)1ULL);
v___x_660_ = lean_usize_add(v_i_645_, v___x_659_);
v___x_661_ = lean_usize_add(v_q_643_, v_i_645_);
v___x_662_ = lean_uint32_shift_left(v_x_658_, v_s_644_);
v___x_663_ = 32;
v___x_664_ = lean_uint32_sub(v___x_663_, v_s_644_);
v___x_665_ = lean_uint32_shift_right(v_prev_646_, v___x_664_);
v___x_666_ = lean_uint32_lor(v___x_662_, v___x_665_);
v___x_667_ = lean_usize_shift_left(v___x_661_, v___x_656_);
v___x_668_ = lean_byte_array_uset_uint32_le(v_c_647_, v___x_667_, v___x_666_);
v_i_645_ = v___x_660_;
v_prev_646_ = v_x_658_;
v_c_647_ = v___x_668_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shlLoop___redArg___boxed(lean_object* v_a_670_, lean_object* v_la_671_, lean_object* v_q_672_, lean_object* v_s_673_, lean_object* v_i_674_, lean_object* v_prev_675_, lean_object* v_c_676_){
_start:
{
size_t v_la_boxed_677_; size_t v_q_boxed_678_; uint32_t v_s_boxed_679_; size_t v_i_boxed_680_; uint32_t v_prev_boxed_681_; lean_object* v_res_682_; 
v_la_boxed_677_ = lean_unbox_usize(v_la_671_);
lean_dec(v_la_671_);
v_q_boxed_678_ = lean_unbox_usize(v_q_672_);
lean_dec(v_q_672_);
v_s_boxed_679_ = lean_unbox_uint32(v_s_673_);
lean_dec(v_s_673_);
v_i_boxed_680_ = lean_unbox_usize(v_i_674_);
lean_dec(v_i_674_);
v_prev_boxed_681_ = lean_unbox_uint32(v_prev_675_);
lean_dec(v_prev_675_);
v_res_682_ = l_Nat_Big_shlLoop___redArg(v_a_670_, v_la_boxed_677_, v_q_boxed_678_, v_s_boxed_679_, v_i_boxed_680_, v_prev_boxed_681_, v_c_676_);
lean_dec_ref(v_a_670_);
return v_res_682_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shlLoop(lean_object* v_a_683_, size_t v_la_684_, size_t v_q_685_, uint32_t v_s_686_, size_t v_i_687_, lean_object* v_hla_688_, uint32_t v_prev_689_, lean_object* v_c_690_, lean_object* v_hc_691_, lean_object* v___hi_692_){
_start:
{
lean_object* v___x_693_; 
v___x_693_ = l_Nat_Big_shlLoop___redArg(v_a_683_, v_la_684_, v_q_685_, v_s_686_, v_i_687_, v_prev_689_, v_c_690_);
return v___x_693_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shlLoop___boxed(lean_object* v_a_694_, lean_object* v_la_695_, lean_object* v_q_696_, lean_object* v_s_697_, lean_object* v_i_698_, lean_object* v_hla_699_, lean_object* v_prev_700_, lean_object* v_c_701_, lean_object* v_hc_702_, lean_object* v___hi_703_){
_start:
{
size_t v_la_boxed_704_; size_t v_q_boxed_705_; uint32_t v_s_boxed_706_; size_t v_i_boxed_707_; uint32_t v_prev_boxed_708_; lean_object* v_res_709_; 
v_la_boxed_704_ = lean_unbox_usize(v_la_695_);
lean_dec(v_la_695_);
v_q_boxed_705_ = lean_unbox_usize(v_q_696_);
lean_dec(v_q_696_);
v_s_boxed_706_ = lean_unbox_uint32(v_s_697_);
lean_dec(v_s_697_);
v_i_boxed_707_ = lean_unbox_usize(v_i_698_);
lean_dec(v_i_698_);
v_prev_boxed_708_ = lean_unbox_uint32(v_prev_700_);
lean_dec(v_prev_700_);
v_res_709_ = l_Nat_Big_shlLoop(v_a_694_, v_la_boxed_704_, v_q_boxed_705_, v_s_boxed_706_, v_i_boxed_707_, v_hla_699_, v_prev_boxed_708_, v_c_701_, v_hc_702_, v___hi_703_);
lean_dec_ref(v_a_694_);
return v_res_709_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftLeft(lean_object* v_a_710_, size_t v_sh_711_){
_start:
{
lean_object* v___y_713_; size_t v___x_722_; size_t v_q_723_; size_t v___x_724_; size_t v___x_725_; uint32_t v_s_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___y_735_; lean_object* v___x_757_; lean_object* v___x_758_; uint8_t v___x_759_; 
v___x_722_ = ((size_t)5ULL);
v_q_723_ = lean_usize_shift_right(v_sh_711_, v___x_722_);
v___x_724_ = ((size_t)31ULL);
v___x_725_ = lean_usize_land(v_sh_711_, v___x_724_);
v_s_726_ = lean_usize_to_uint32(v___x_725_);
v___x_727_ = l_Nat_Big_BigNat_n(v_a_710_);
v___x_728_ = lean_usize_to_nat(v_q_723_);
v___x_729_ = lean_nat_add(v___x_727_, v___x_728_);
lean_dec(v___x_728_);
lean_dec(v___x_727_);
v___x_730_ = lean_unsigned_to_nat(1u);
v___x_731_ = lean_nat_add(v___x_729_, v___x_730_);
lean_dec(v___x_729_);
v___x_732_ = lean_unsigned_to_nat(4u);
v___x_733_ = lean_nat_mul(v___x_731_, v___x_732_);
lean_dec(v___x_731_);
v___x_757_ = l_System_Platform_numBits;
v___x_758_ = lean_unsigned_to_nat(64u);
v___x_759_ = lean_nat_dec_eq(v___x_757_, v___x_758_);
if (v___x_759_ == 0)
{
lean_object* v___x_760_; 
v___x_760_ = lean_unsigned_to_nat(268435456u);
v___y_735_ = v___x_760_;
goto v___jp_734_;
}
else
{
lean_object* v___x_761_; 
v___x_761_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_735_ = v___x_761_;
goto v___jp_734_;
}
v___jp_712_:
{
size_t v___x_714_; size_t v___x_715_; size_t v___x_716_; size_t v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; 
v___x_714_ = lean_sarray_size(v___y_713_);
v___x_715_ = ((size_t)2ULL);
v___x_716_ = lean_usize_shift_right(v___x_714_, v___x_715_);
v___x_717_ = l_Nat_Big_BigNat_topNonzero___redArg(v___y_713_, v___x_716_);
v___x_718_ = lean_usize_to_nat(v___x_717_);
v___x_719_ = lean_unsigned_to_nat(4u);
v___x_720_ = lean_nat_mul(v___x_718_, v___x_719_);
lean_dec(v___x_718_);
v___x_721_ = lean_byte_array_shrink(v___y_713_, v___x_720_);
lean_dec(v___x_720_);
return v___x_721_;
}
v___jp_734_:
{
uint8_t v___x_736_; 
v___x_736_ = lean_nat_dec_le(v___x_733_, v___y_735_);
lean_dec(v___y_735_);
lean_dec(v___x_733_);
if (v___x_736_ == 0)
{
lean_object* v___x_737_; lean_object* v___x_738_; 
v___x_737_ = lean_box(0);
v___x_738_ = lean_bignum_panic_out_of_memory(v___x_737_);
return v___x_738_;
}
else
{
size_t v___x_739_; size_t v___x_740_; size_t v___x_741_; size_t v___x_742_; size_t v___x_743_; size_t v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; uint8_t v___x_748_; lean_object* v___x_749_; lean_object* v_c_750_; uint32_t v___x_751_; uint8_t v___x_752_; 
v___x_739_ = lean_sarray_size(v_a_710_);
v___x_740_ = ((size_t)2ULL);
v___x_741_ = lean_usize_shift_right(v___x_739_, v___x_740_);
v___x_742_ = lean_usize_add(v___x_741_, v_q_723_);
v___x_743_ = ((size_t)1ULL);
v___x_744_ = lean_usize_add(v___x_742_, v___x_743_);
v___x_745_ = lean_usize_to_nat(v___x_744_);
v___x_746_ = lean_nat_mul(v___x_745_, v___x_732_);
lean_dec(v___x_745_);
v___x_747_ = lean_nat_add(v___x_746_, v___x_730_);
v___x_748_ = 0;
v___x_749_ = lean_byte_array_replicate(v___x_747_, v___x_748_);
lean_dec(v___x_747_);
v_c_750_ = lean_byte_array_shrink(v___x_749_, v___x_746_);
lean_dec(v___x_746_);
v___x_751_ = 0;
v___x_752_ = lean_uint32_dec_eq(v_s_726_, v___x_751_);
if (v___x_752_ == 0)
{
size_t v___x_753_; lean_object* v___x_754_; 
v___x_753_ = ((size_t)0ULL);
v___x_754_ = l_Nat_Big_shlLoop___redArg(v_a_710_, v___x_741_, v_q_723_, v_s_726_, v___x_753_, v___x_751_, v_c_750_);
v___y_713_ = v___x_754_;
goto v___jp_712_;
}
else
{
size_t v___x_755_; lean_object* v___x_756_; 
v___x_755_ = ((size_t)0ULL);
v___x_756_ = l_Nat_Big_copyLoop___redArg(v_a_710_, v___x_741_, v_q_723_, v___x_755_, v_c_750_);
v___y_713_ = v___x_756_;
goto v___jp_712_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftLeft___boxed(lean_object* v_a_762_, lean_object* v_sh_763_){
_start:
{
size_t v_sh_boxed_764_; lean_object* v_res_765_; 
v_sh_boxed_764_ = lean_unbox_usize(v_sh_763_);
lean_dec(v_sh_763_);
v_res_765_ = l_Nat_Big_shiftLeft(v_a_762_, v_sh_boxed_764_);
lean_dec_ref(v_a_762_);
return v_res_765_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_copyDown___redArg(lean_object* v_a_766_, size_t v_q_767_, size_t v_n_768_, size_t v_i_769_, lean_object* v_c_770_){
_start:
{
uint8_t v___x_771_; 
v___x_771_ = lean_usize_dec_lt(v_i_769_, v_n_768_);
if (v___x_771_ == 0)
{
return v_c_770_;
}
else
{
size_t v___x_772_; size_t v___x_773_; size_t v___x_774_; size_t v___x_775_; size_t v___x_776_; uint32_t v___x_777_; size_t v___x_778_; lean_object* v___x_779_; 
v___x_772_ = ((size_t)1ULL);
v___x_773_ = lean_usize_add(v_i_769_, v___x_772_);
v___x_774_ = lean_usize_add(v_q_767_, v_i_769_);
v___x_775_ = ((size_t)2ULL);
v___x_776_ = lean_usize_shift_left(v___x_774_, v___x_775_);
v___x_777_ = lean_byte_array_uget_uint32_le(v_a_766_, v___x_776_);
v___x_778_ = lean_usize_shift_left(v_i_769_, v___x_775_);
v___x_779_ = lean_byte_array_uset_uint32_le(v_c_770_, v___x_778_, v___x_777_);
v_i_769_ = v___x_773_;
v_c_770_ = v___x_779_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_copyDown___redArg___boxed(lean_object* v_a_781_, lean_object* v_q_782_, lean_object* v_n_783_, lean_object* v_i_784_, lean_object* v_c_785_){
_start:
{
size_t v_q_boxed_786_; size_t v_n_boxed_787_; size_t v_i_boxed_788_; lean_object* v_res_789_; 
v_q_boxed_786_ = lean_unbox_usize(v_q_782_);
lean_dec(v_q_782_);
v_n_boxed_787_ = lean_unbox_usize(v_n_783_);
lean_dec(v_n_783_);
v_i_boxed_788_ = lean_unbox_usize(v_i_784_);
lean_dec(v_i_784_);
v_res_789_ = l_Nat_Big_copyDown___redArg(v_a_781_, v_q_boxed_786_, v_n_boxed_787_, v_i_boxed_788_, v_c_785_);
lean_dec_ref(v_a_781_);
return v_res_789_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_copyDown(lean_object* v_a_790_, size_t v_q_791_, size_t v_n_792_, lean_object* v_hqn_793_, size_t v_i_794_, lean_object* v_c_795_, lean_object* v_hc_796_, lean_object* v___hi_797_){
_start:
{
lean_object* v___x_798_; 
v___x_798_ = l_Nat_Big_copyDown___redArg(v_a_790_, v_q_791_, v_n_792_, v_i_794_, v_c_795_);
return v___x_798_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_copyDown___boxed(lean_object* v_a_799_, lean_object* v_q_800_, lean_object* v_n_801_, lean_object* v_hqn_802_, lean_object* v_i_803_, lean_object* v_c_804_, lean_object* v_hc_805_, lean_object* v___hi_806_){
_start:
{
size_t v_q_boxed_807_; size_t v_n_boxed_808_; size_t v_i_boxed_809_; lean_object* v_res_810_; 
v_q_boxed_807_ = lean_unbox_usize(v_q_800_);
lean_dec(v_q_800_);
v_n_boxed_808_ = lean_unbox_usize(v_n_801_);
lean_dec(v_n_801_);
v_i_boxed_809_ = lean_unbox_usize(v_i_803_);
lean_dec(v_i_803_);
v_res_810_ = l_Nat_Big_copyDown(v_a_799_, v_q_boxed_807_, v_n_boxed_808_, v_hqn_802_, v_i_boxed_809_, v_c_804_, v_hc_805_, v___hi_806_);
lean_dec_ref(v_a_799_);
return v_res_810_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shrLoop___redArg(lean_object* v_a_811_, size_t v_q_812_, size_t v_n_813_, uint32_t v_s_814_, size_t v_i_815_, lean_object* v_c_816_){
_start:
{
uint8_t v___x_817_; 
v___x_817_ = lean_usize_dec_lt(v_i_815_, v_n_813_);
if (v___x_817_ == 0)
{
return v_c_816_;
}
else
{
size_t v___x_818_; size_t v___x_819_; size_t v___x_820_; uint32_t v_x_821_; size_t v___x_822_; size_t v___x_823_; uint32_t v___y_825_; uint8_t v___x_834_; 
v___x_818_ = lean_usize_add(v_q_812_, v_i_815_);
v___x_819_ = ((size_t)2ULL);
v___x_820_ = lean_usize_shift_left(v___x_818_, v___x_819_);
v_x_821_ = lean_byte_array_uget_uint32_le(v_a_811_, v___x_820_);
v___x_822_ = ((size_t)1ULL);
v___x_823_ = lean_usize_add(v_i_815_, v___x_822_);
v___x_834_ = lean_usize_dec_lt(v___x_823_, v_n_813_);
if (v___x_834_ == 0)
{
uint32_t v___x_835_; 
v___x_835_ = 0;
v___y_825_ = v___x_835_;
goto v___jp_824_;
}
else
{
size_t v___x_836_; size_t v___x_837_; uint32_t v___x_838_; 
v___x_836_ = lean_usize_add(v___x_818_, v___x_822_);
v___x_837_ = lean_usize_shift_left(v___x_836_, v___x_819_);
v___x_838_ = lean_byte_array_uget_uint32_le(v_a_811_, v___x_837_);
v___y_825_ = v___x_838_;
goto v___jp_824_;
}
v___jp_824_:
{
uint32_t v___x_826_; uint32_t v___x_827_; uint32_t v___x_828_; uint32_t v___x_829_; uint32_t v___x_830_; size_t v___x_831_; lean_object* v___x_832_; 
v___x_826_ = lean_uint32_shift_right(v_x_821_, v_s_814_);
v___x_827_ = 32;
v___x_828_ = lean_uint32_sub(v___x_827_, v_s_814_);
v___x_829_ = lean_uint32_shift_left(v___y_825_, v___x_828_);
v___x_830_ = lean_uint32_lor(v___x_826_, v___x_829_);
v___x_831_ = lean_usize_shift_left(v_i_815_, v___x_819_);
v___x_832_ = lean_byte_array_uset_uint32_le(v_c_816_, v___x_831_, v___x_830_);
v_i_815_ = v___x_823_;
v_c_816_ = v___x_832_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shrLoop___redArg___boxed(lean_object* v_a_839_, lean_object* v_q_840_, lean_object* v_n_841_, lean_object* v_s_842_, lean_object* v_i_843_, lean_object* v_c_844_){
_start:
{
size_t v_q_boxed_845_; size_t v_n_boxed_846_; uint32_t v_s_boxed_847_; size_t v_i_boxed_848_; lean_object* v_res_849_; 
v_q_boxed_845_ = lean_unbox_usize(v_q_840_);
lean_dec(v_q_840_);
v_n_boxed_846_ = lean_unbox_usize(v_n_841_);
lean_dec(v_n_841_);
v_s_boxed_847_ = lean_unbox_uint32(v_s_842_);
lean_dec(v_s_842_);
v_i_boxed_848_ = lean_unbox_usize(v_i_843_);
lean_dec(v_i_843_);
v_res_849_ = l_Nat_Big_shrLoop___redArg(v_a_839_, v_q_boxed_845_, v_n_boxed_846_, v_s_boxed_847_, v_i_boxed_848_, v_c_844_);
lean_dec_ref(v_a_839_);
return v_res_849_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shrLoop(lean_object* v_a_850_, size_t v_q_851_, size_t v_n_852_, uint32_t v_s_853_, lean_object* v_hqn_854_, size_t v_i_855_, lean_object* v_c_856_, lean_object* v_hc_857_, lean_object* v___hi_858_){
_start:
{
lean_object* v___x_859_; 
v___x_859_ = l_Nat_Big_shrLoop___redArg(v_a_850_, v_q_851_, v_n_852_, v_s_853_, v_i_855_, v_c_856_);
return v___x_859_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shrLoop___boxed(lean_object* v_a_860_, lean_object* v_q_861_, lean_object* v_n_862_, lean_object* v_s_863_, lean_object* v_hqn_864_, lean_object* v_i_865_, lean_object* v_c_866_, lean_object* v_hc_867_, lean_object* v___hi_868_){
_start:
{
size_t v_q_boxed_869_; size_t v_n_boxed_870_; uint32_t v_s_boxed_871_; size_t v_i_boxed_872_; lean_object* v_res_873_; 
v_q_boxed_869_ = lean_unbox_usize(v_q_861_);
lean_dec(v_q_861_);
v_n_boxed_870_ = lean_unbox_usize(v_n_862_);
lean_dec(v_n_862_);
v_s_boxed_871_ = lean_unbox_uint32(v_s_863_);
lean_dec(v_s_863_);
v_i_boxed_872_ = lean_unbox_usize(v_i_865_);
lean_dec(v_i_865_);
v_res_873_ = l_Nat_Big_shrLoop(v_a_860_, v_q_boxed_869_, v_n_boxed_870_, v_s_boxed_871_, v_hqn_864_, v_i_boxed_872_, v_c_866_, v_hc_867_, v___hi_868_);
lean_dec_ref(v_a_860_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftRight(lean_object* v_a_874_, size_t v_sh_875_){
_start:
{
lean_object* v___y_877_; size_t v___x_886_; size_t v_q_887_; lean_object* v___x_888_; lean_object* v___x_889_; uint8_t v___x_890_; 
v___x_886_ = ((size_t)5ULL);
v_q_887_ = lean_usize_shift_right(v_sh_875_, v___x_886_);
v___x_888_ = lean_usize_to_nat(v_q_887_);
v___x_889_ = l_Nat_Big_BigNat_n(v_a_874_);
v___x_890_ = lean_nat_dec_lt(v___x_888_, v___x_889_);
lean_dec(v___x_889_);
lean_dec(v___x_888_);
if (v___x_890_ == 0)
{
lean_object* v___x_891_; uint8_t v___x_892_; lean_object* v___x_893_; 
v___x_891_ = lean_unsigned_to_nat(0u);
v___x_892_ = 0;
v___x_893_ = lean_byte_array_replicate(v___x_891_, v___x_892_);
return v___x_893_;
}
else
{
size_t v___x_894_; size_t v___x_895_; uint32_t v_s_896_; size_t v___x_897_; size_t v___x_898_; size_t v___x_899_; size_t v_n_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; uint8_t v___x_906_; lean_object* v___x_907_; lean_object* v_c_908_; uint32_t v___x_909_; uint8_t v___x_910_; 
v___x_894_ = ((size_t)31ULL);
v___x_895_ = lean_usize_land(v_sh_875_, v___x_894_);
v_s_896_ = lean_usize_to_uint32(v___x_895_);
v___x_897_ = lean_sarray_size(v_a_874_);
v___x_898_ = ((size_t)2ULL);
v___x_899_ = lean_usize_shift_right(v___x_897_, v___x_898_);
v_n_900_ = lean_usize_sub(v___x_899_, v_q_887_);
v___x_901_ = lean_usize_to_nat(v_n_900_);
v___x_902_ = lean_unsigned_to_nat(4u);
v___x_903_ = lean_nat_mul(v___x_901_, v___x_902_);
lean_dec(v___x_901_);
v___x_904_ = lean_unsigned_to_nat(1u);
v___x_905_ = lean_nat_add(v___x_903_, v___x_904_);
v___x_906_ = 0;
v___x_907_ = lean_byte_array_replicate(v___x_905_, v___x_906_);
lean_dec(v___x_905_);
v_c_908_ = lean_byte_array_shrink(v___x_907_, v___x_903_);
lean_dec(v___x_903_);
v___x_909_ = 0;
v___x_910_ = lean_uint32_dec_eq(v_s_896_, v___x_909_);
if (v___x_910_ == 0)
{
size_t v___x_911_; lean_object* v___x_912_; 
v___x_911_ = ((size_t)0ULL);
v___x_912_ = l_Nat_Big_shrLoop___redArg(v_a_874_, v_q_887_, v_n_900_, v_s_896_, v___x_911_, v_c_908_);
v___y_877_ = v___x_912_;
goto v___jp_876_;
}
else
{
size_t v___x_913_; lean_object* v___x_914_; 
v___x_913_ = ((size_t)0ULL);
v___x_914_ = l_Nat_Big_copyDown___redArg(v_a_874_, v_q_887_, v_n_900_, v___x_913_, v_c_908_);
v___y_877_ = v___x_914_;
goto v___jp_876_;
}
}
v___jp_876_:
{
size_t v___x_878_; size_t v___x_879_; size_t v___x_880_; size_t v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; 
v___x_878_ = lean_sarray_size(v___y_877_);
v___x_879_ = ((size_t)2ULL);
v___x_880_ = lean_usize_shift_right(v___x_878_, v___x_879_);
v___x_881_ = l_Nat_Big_BigNat_topNonzero___redArg(v___y_877_, v___x_880_);
v___x_882_ = lean_usize_to_nat(v___x_881_);
v___x_883_ = lean_unsigned_to_nat(4u);
v___x_884_ = lean_nat_mul(v___x_882_, v___x_883_);
lean_dec(v___x_882_);
v___x_885_ = lean_byte_array_shrink(v___y_877_, v___x_884_);
lean_dec(v___x_884_);
return v___x_885_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftRight___boxed(lean_object* v_a_915_, lean_object* v_sh_916_){
_start:
{
size_t v_sh_boxed_917_; lean_object* v_res_918_; 
v_sh_boxed_917_ = lean_unbox_usize(v_sh_916_);
lean_dec(v_sh_916_);
v_res_918_ = l_Nat_Big_shiftRight(v_a_915_, v_sh_boxed_917_);
lean_dec_ref(v_a_915_);
return v_res_918_;
}
}
LEAN_EXPORT uint32_t l_Nat_Big_getOr0(lean_object* v_a_919_, size_t v_i_920_){
_start:
{
size_t v___x_921_; size_t v___x_922_; size_t v___x_923_; uint8_t v___x_924_; 
v___x_921_ = lean_sarray_size(v_a_919_);
v___x_922_ = ((size_t)2ULL);
v___x_923_ = lean_usize_shift_right(v___x_921_, v___x_922_);
v___x_924_ = lean_usize_dec_lt(v_i_920_, v___x_923_);
if (v___x_924_ == 0)
{
uint32_t v___x_925_; 
v___x_925_ = 0;
return v___x_925_;
}
else
{
size_t v___x_926_; uint32_t v___x_927_; 
v___x_926_ = lean_usize_shift_left(v_i_920_, v___x_922_);
v___x_927_ = lean_byte_array_uget_uint32_le(v_a_919_, v___x_926_);
return v___x_927_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_getOr0___boxed(lean_object* v_a_928_, lean_object* v_i_929_){
_start:
{
size_t v_i_boxed_930_; uint32_t v_res_931_; lean_object* v_r_932_; 
v_i_boxed_930_ = lean_unbox_usize(v_i_929_);
lean_dec(v_i_929_);
v_res_931_ = l_Nat_Big_getOr0(v_a_928_, v_i_boxed_930_);
lean_dec_ref(v_a_928_);
v_r_932_ = lean_box_uint32(v_res_931_);
return v_r_932_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___redArg(lean_object* v_f_933_, lean_object* v_a_934_, lean_object* v_b_935_, size_t v_n_936_, size_t v_i_937_, lean_object* v_c_938_){
_start:
{
uint8_t v___x_939_; 
v___x_939_ = lean_usize_dec_lt(v_i_937_, v_n_936_);
if (v___x_939_ == 0)
{
lean_dec_ref(v_f_933_);
return v_c_938_;
}
else
{
size_t v___x_940_; size_t v___x_941_; uint32_t v___y_943_; uint32_t v___y_944_; uint32_t v___y_954_; size_t v___x_962_; size_t v___x_963_; size_t v___x_964_; uint8_t v___x_965_; 
v___x_940_ = ((size_t)1ULL);
v___x_941_ = lean_usize_add(v_i_937_, v___x_940_);
v___x_962_ = lean_sarray_size(v_a_934_);
v___x_963_ = ((size_t)2ULL);
v___x_964_ = lean_usize_shift_right(v___x_962_, v___x_963_);
v___x_965_ = lean_usize_dec_lt(v_i_937_, v___x_964_);
if (v___x_965_ == 0)
{
uint32_t v___x_966_; 
v___x_966_ = 0;
v___y_954_ = v___x_966_;
goto v___jp_953_;
}
else
{
size_t v___x_967_; uint32_t v___x_968_; 
v___x_967_ = lean_usize_shift_left(v_i_937_, v___x_963_);
v___x_968_ = lean_byte_array_uget_uint32_le(v_a_934_, v___x_967_);
v___y_954_ = v___x_968_;
goto v___jp_953_;
}
v___jp_942_:
{
lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; size_t v___x_948_; size_t v___x_949_; uint32_t v___x_950_; lean_object* v___x_951_; 
v___x_945_ = lean_box_uint32(v___y_943_);
v___x_946_ = lean_box_uint32(v___y_944_);
lean_inc_ref(v_f_933_);
v___x_947_ = lean_apply_2(v_f_933_, v___x_945_, v___x_946_);
v___x_948_ = ((size_t)2ULL);
v___x_949_ = lean_usize_shift_left(v_i_937_, v___x_948_);
v___x_950_ = lean_unbox_uint32(v___x_947_);
lean_dec(v___x_947_);
v___x_951_ = lean_byte_array_uset_uint32_le(v_c_938_, v___x_949_, v___x_950_);
v_i_937_ = v___x_941_;
v_c_938_ = v___x_951_;
goto _start;
}
v___jp_953_:
{
size_t v___x_955_; size_t v___x_956_; size_t v___x_957_; uint8_t v___x_958_; 
v___x_955_ = lean_sarray_size(v_b_935_);
v___x_956_ = ((size_t)2ULL);
v___x_957_ = lean_usize_shift_right(v___x_955_, v___x_956_);
v___x_958_ = lean_usize_dec_lt(v_i_937_, v___x_957_);
if (v___x_958_ == 0)
{
uint32_t v___x_959_; 
v___x_959_ = 0;
v___y_943_ = v___y_954_;
v___y_944_ = v___x_959_;
goto v___jp_942_;
}
else
{
size_t v___x_960_; uint32_t v___x_961_; 
v___x_960_ = lean_usize_shift_left(v_i_937_, v___x_956_);
v___x_961_ = lean_byte_array_uget_uint32_le(v_b_935_, v___x_960_);
v___y_943_ = v___y_954_;
v___y_944_ = v___x_961_;
goto v___jp_942_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___redArg___boxed(lean_object* v_f_969_, lean_object* v_a_970_, lean_object* v_b_971_, lean_object* v_n_972_, lean_object* v_i_973_, lean_object* v_c_974_){
_start:
{
size_t v_n_boxed_975_; size_t v_i_boxed_976_; lean_object* v_res_977_; 
v_n_boxed_975_ = lean_unbox_usize(v_n_972_);
lean_dec(v_n_972_);
v_i_boxed_976_ = lean_unbox_usize(v_i_973_);
lean_dec(v_i_973_);
v_res_977_ = l_Nat_Big_zipLoop___redArg(v_f_969_, v_a_970_, v_b_971_, v_n_boxed_975_, v_i_boxed_976_, v_c_974_);
lean_dec_ref(v_b_971_);
lean_dec_ref(v_a_970_);
return v_res_977_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop(lean_object* v_f_978_, lean_object* v_a_979_, lean_object* v_b_980_, size_t v_n_981_, size_t v_i_982_, lean_object* v_c_983_, lean_object* v_hc_984_, lean_object* v___hi_985_){
_start:
{
lean_object* v___x_986_; 
v___x_986_ = l_Nat_Big_zipLoop___redArg(v_f_978_, v_a_979_, v_b_980_, v_n_981_, v_i_982_, v_c_983_);
return v___x_986_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___boxed(lean_object* v_f_987_, lean_object* v_a_988_, lean_object* v_b_989_, lean_object* v_n_990_, lean_object* v_i_991_, lean_object* v_c_992_, lean_object* v_hc_993_, lean_object* v___hi_994_){
_start:
{
size_t v_n_boxed_995_; size_t v_i_boxed_996_; lean_object* v_res_997_; 
v_n_boxed_995_ = lean_unbox_usize(v_n_990_);
lean_dec(v_n_990_);
v_i_boxed_996_ = lean_unbox_usize(v_i_991_);
lean_dec(v_i_991_);
v_res_997_ = l_Nat_Big_zipLoop(v_f_987_, v_a_988_, v_b_989_, v_n_boxed_995_, v_i_boxed_996_, v_c_992_, v_hc_993_, v___hi_994_);
lean_dec_ref(v_b_989_);
lean_dec_ref(v_a_988_);
return v_res_997_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipWith___redArg(lean_object* v_f_998_, lean_object* v_a_999_, lean_object* v_b_1000_, size_t v_n_1001_){
_start:
{
size_t v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; uint8_t v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; 
v___x_1002_ = ((size_t)0ULL);
v___x_1003_ = lean_usize_to_nat(v_n_1001_);
v___x_1004_ = lean_unsigned_to_nat(4u);
v___x_1005_ = lean_nat_mul(v___x_1003_, v___x_1004_);
lean_dec(v___x_1003_);
v___x_1006_ = lean_unsigned_to_nat(1u);
v___x_1007_ = lean_nat_add(v___x_1005_, v___x_1006_);
v___x_1008_ = 0;
v___x_1009_ = lean_byte_array_replicate(v___x_1007_, v___x_1008_);
lean_dec(v___x_1007_);
v___x_1010_ = lean_byte_array_shrink(v___x_1009_, v___x_1005_);
lean_dec(v___x_1005_);
v___x_1011_ = l_Nat_Big_zipLoop___redArg(v_f_998_, v_a_999_, v_b_1000_, v_n_1001_, v___x_1002_, v___x_1010_);
return v___x_1011_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipWith___redArg___boxed(lean_object* v_f_1012_, lean_object* v_a_1013_, lean_object* v_b_1014_, lean_object* v_n_1015_){
_start:
{
size_t v_n_boxed_1016_; lean_object* v_res_1017_; 
v_n_boxed_1016_ = lean_unbox_usize(v_n_1015_);
lean_dec(v_n_1015_);
v_res_1017_ = l_Nat_Big_zipWith___redArg(v_f_1012_, v_a_1013_, v_b_1014_, v_n_boxed_1016_);
lean_dec_ref(v_b_1014_);
lean_dec_ref(v_a_1013_);
return v_res_1017_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipWith(lean_object* v_f_1018_, lean_object* v_a_1019_, lean_object* v_b_1020_, size_t v_n_1021_, lean_object* v_hn_1022_){
_start:
{
size_t v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; uint8_t v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; 
v___x_1023_ = ((size_t)0ULL);
v___x_1024_ = lean_usize_to_nat(v_n_1021_);
v___x_1025_ = lean_unsigned_to_nat(4u);
v___x_1026_ = lean_nat_mul(v___x_1024_, v___x_1025_);
lean_dec(v___x_1024_);
v___x_1027_ = lean_unsigned_to_nat(1u);
v___x_1028_ = lean_nat_add(v___x_1026_, v___x_1027_);
v___x_1029_ = 0;
v___x_1030_ = lean_byte_array_replicate(v___x_1028_, v___x_1029_);
lean_dec(v___x_1028_);
v___x_1031_ = lean_byte_array_shrink(v___x_1030_, v___x_1026_);
lean_dec(v___x_1026_);
v___x_1032_ = l_Nat_Big_zipLoop___redArg(v_f_1018_, v_a_1019_, v_b_1020_, v_n_1021_, v___x_1023_, v___x_1031_);
return v___x_1032_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipWith___boxed(lean_object* v_f_1033_, lean_object* v_a_1034_, lean_object* v_b_1035_, lean_object* v_n_1036_, lean_object* v_hn_1037_){
_start:
{
size_t v_n_boxed_1038_; lean_object* v_res_1039_; 
v_n_boxed_1038_ = lean_unbox_usize(v_n_1036_);
lean_dec(v_n_1036_);
v_res_1039_ = l_Nat_Big_zipWith(v_f_1033_, v_a_1034_, v_b_1035_, v_n_boxed_1038_, v_hn_1037_);
lean_dec_ref(v_b_1035_);
lean_dec_ref(v_a_1034_);
return v_res_1039_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0___redArg(lean_object* v_a_1040_, lean_object* v_b_1041_, size_t v_n_1042_, size_t v_i_1043_, lean_object* v_c_1044_){
_start:
{
uint8_t v___x_1045_; 
v___x_1045_ = lean_usize_dec_lt(v_i_1043_, v_n_1042_);
if (v___x_1045_ == 0)
{
return v_c_1044_;
}
else
{
size_t v___x_1046_; size_t v___x_1047_; uint32_t v___y_1049_; uint32_t v___y_1050_; uint32_t v___y_1057_; size_t v___x_1065_; size_t v___x_1066_; size_t v___x_1067_; uint8_t v___x_1068_; 
v___x_1046_ = ((size_t)1ULL);
v___x_1047_ = lean_usize_add(v_i_1043_, v___x_1046_);
v___x_1065_ = lean_sarray_size(v_a_1040_);
v___x_1066_ = ((size_t)2ULL);
v___x_1067_ = lean_usize_shift_right(v___x_1065_, v___x_1066_);
v___x_1068_ = lean_usize_dec_lt(v_i_1043_, v___x_1067_);
if (v___x_1068_ == 0)
{
uint32_t v___x_1069_; 
v___x_1069_ = 0;
v___y_1057_ = v___x_1069_;
goto v___jp_1056_;
}
else
{
size_t v___x_1070_; uint32_t v___x_1071_; 
v___x_1070_ = lean_usize_shift_left(v_i_1043_, v___x_1066_);
v___x_1071_ = lean_byte_array_uget_uint32_le(v_a_1040_, v___x_1070_);
v___y_1057_ = v___x_1071_;
goto v___jp_1056_;
}
v___jp_1048_:
{
uint32_t v___x_1051_; size_t v___x_1052_; size_t v___x_1053_; lean_object* v___x_1054_; 
v___x_1051_ = lean_uint32_land(v___y_1049_, v___y_1050_);
v___x_1052_ = ((size_t)2ULL);
v___x_1053_ = lean_usize_shift_left(v_i_1043_, v___x_1052_);
v___x_1054_ = lean_byte_array_uset_uint32_le(v_c_1044_, v___x_1053_, v___x_1051_);
v_i_1043_ = v___x_1047_;
v_c_1044_ = v___x_1054_;
goto _start;
}
v___jp_1056_:
{
size_t v___x_1058_; size_t v___x_1059_; size_t v___x_1060_; uint8_t v___x_1061_; 
v___x_1058_ = lean_sarray_size(v_b_1041_);
v___x_1059_ = ((size_t)2ULL);
v___x_1060_ = lean_usize_shift_right(v___x_1058_, v___x_1059_);
v___x_1061_ = lean_usize_dec_lt(v_i_1043_, v___x_1060_);
if (v___x_1061_ == 0)
{
uint32_t v___x_1062_; 
v___x_1062_ = 0;
v___y_1049_ = v___y_1057_;
v___y_1050_ = v___x_1062_;
goto v___jp_1048_;
}
else
{
size_t v___x_1063_; uint32_t v___x_1064_; 
v___x_1063_ = lean_usize_shift_left(v_i_1043_, v___x_1059_);
v___x_1064_ = lean_byte_array_uget_uint32_le(v_b_1041_, v___x_1063_);
v___y_1049_ = v___y_1057_;
v___y_1050_ = v___x_1064_;
goto v___jp_1048_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0___redArg___boxed(lean_object* v_a_1072_, lean_object* v_b_1073_, lean_object* v_n_1074_, lean_object* v_i_1075_, lean_object* v_c_1076_){
_start:
{
size_t v_n_boxed_1077_; size_t v_i_boxed_1078_; lean_object* v_res_1079_; 
v_n_boxed_1077_ = lean_unbox_usize(v_n_1074_);
lean_dec(v_n_1074_);
v_i_boxed_1078_ = lean_unbox_usize(v_i_1075_);
lean_dec(v_i_1075_);
v_res_1079_ = l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0___redArg(v_a_1072_, v_b_1073_, v_n_boxed_1077_, v_i_boxed_1078_, v_c_1076_);
lean_dec_ref(v_b_1073_);
lean_dec_ref(v_a_1072_);
return v_res_1079_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_land(lean_object* v_a_1080_, lean_object* v_b_1081_){
_start:
{
size_t v___y_1083_; size_t v___x_1101_; size_t v___x_1102_; size_t v___x_1103_; size_t v___x_1104_; size_t v___x_1105_; uint8_t v___x_1106_; 
v___x_1101_ = lean_sarray_size(v_a_1080_);
v___x_1102_ = ((size_t)2ULL);
v___x_1103_ = lean_usize_shift_right(v___x_1101_, v___x_1102_);
v___x_1104_ = lean_sarray_size(v_b_1081_);
v___x_1105_ = lean_usize_shift_right(v___x_1104_, v___x_1102_);
v___x_1106_ = lean_usize_dec_le(v___x_1103_, v___x_1105_);
if (v___x_1106_ == 0)
{
v___y_1083_ = v___x_1105_;
goto v___jp_1082_;
}
else
{
v___y_1083_ = v___x_1103_;
goto v___jp_1082_;
}
v___jp_1082_:
{
size_t v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; uint8_t v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; size_t v___x_1094_; size_t v___x_1095_; size_t v___x_1096_; size_t v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; 
v___x_1084_ = ((size_t)0ULL);
v___x_1085_ = lean_usize_to_nat(v___y_1083_);
v___x_1086_ = lean_unsigned_to_nat(4u);
v___x_1087_ = lean_nat_mul(v___x_1085_, v___x_1086_);
lean_dec(v___x_1085_);
v___x_1088_ = lean_unsigned_to_nat(1u);
v___x_1089_ = lean_nat_add(v___x_1087_, v___x_1088_);
v___x_1090_ = 0;
v___x_1091_ = lean_byte_array_replicate(v___x_1089_, v___x_1090_);
lean_dec(v___x_1089_);
v___x_1092_ = lean_byte_array_shrink(v___x_1091_, v___x_1087_);
lean_dec(v___x_1087_);
v___x_1093_ = l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0___redArg(v_a_1080_, v_b_1081_, v___y_1083_, v___x_1084_, v___x_1092_);
v___x_1094_ = lean_sarray_size(v___x_1093_);
v___x_1095_ = ((size_t)2ULL);
v___x_1096_ = lean_usize_shift_right(v___x_1094_, v___x_1095_);
v___x_1097_ = l_Nat_Big_BigNat_topNonzero___redArg(v___x_1093_, v___x_1096_);
v___x_1098_ = lean_usize_to_nat(v___x_1097_);
v___x_1099_ = lean_nat_mul(v___x_1098_, v___x_1086_);
lean_dec(v___x_1098_);
v___x_1100_ = lean_byte_array_shrink(v___x_1093_, v___x_1099_);
lean_dec(v___x_1099_);
return v___x_1100_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_land___boxed(lean_object* v_a_1107_, lean_object* v_b_1108_){
_start:
{
lean_object* v_res_1109_; 
v_res_1109_ = l_Nat_Big_land(v_a_1107_, v_b_1108_);
lean_dec_ref(v_b_1108_);
lean_dec_ref(v_a_1107_);
return v_res_1109_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0(lean_object* v_a_1110_, lean_object* v_b_1111_, size_t v_n_1112_, size_t v_i_1113_, lean_object* v_c_1114_, lean_object* v_hc_1115_, lean_object* v___hi_1116_){
_start:
{
lean_object* v___x_1117_; 
v___x_1117_ = l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0___redArg(v_a_1110_, v_b_1111_, v_n_1112_, v_i_1113_, v_c_1114_);
return v___x_1117_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0___boxed(lean_object* v_a_1118_, lean_object* v_b_1119_, lean_object* v_n_1120_, lean_object* v_i_1121_, lean_object* v_c_1122_, lean_object* v_hc_1123_, lean_object* v___hi_1124_){
_start:
{
size_t v_n_boxed_1125_; size_t v_i_boxed_1126_; lean_object* v_res_1127_; 
v_n_boxed_1125_ = lean_unbox_usize(v_n_1120_);
lean_dec(v_n_1120_);
v_i_boxed_1126_ = lean_unbox_usize(v_i_1121_);
lean_dec(v_i_1121_);
v_res_1127_ = l_Nat_Big_zipLoop___at___00Nat_Big_land_spec__0(v_a_1118_, v_b_1119_, v_n_boxed_1125_, v_i_boxed_1126_, v_c_1122_, v_hc_1123_, v___hi_1124_);
lean_dec_ref(v_b_1119_);
lean_dec_ref(v_a_1118_);
return v_res_1127_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0___redArg(lean_object* v_a_1128_, lean_object* v_b_1129_, size_t v_n_1130_, size_t v_i_1131_, lean_object* v_c_1132_){
_start:
{
uint8_t v___x_1133_; 
v___x_1133_ = lean_usize_dec_lt(v_i_1131_, v_n_1130_);
if (v___x_1133_ == 0)
{
return v_c_1132_;
}
else
{
size_t v___x_1134_; size_t v___x_1135_; uint32_t v___y_1137_; uint32_t v___y_1138_; uint32_t v___y_1145_; size_t v___x_1153_; size_t v___x_1154_; size_t v___x_1155_; uint8_t v___x_1156_; 
v___x_1134_ = ((size_t)1ULL);
v___x_1135_ = lean_usize_add(v_i_1131_, v___x_1134_);
v___x_1153_ = lean_sarray_size(v_a_1128_);
v___x_1154_ = ((size_t)2ULL);
v___x_1155_ = lean_usize_shift_right(v___x_1153_, v___x_1154_);
v___x_1156_ = lean_usize_dec_lt(v_i_1131_, v___x_1155_);
if (v___x_1156_ == 0)
{
uint32_t v___x_1157_; 
v___x_1157_ = 0;
v___y_1145_ = v___x_1157_;
goto v___jp_1144_;
}
else
{
size_t v___x_1158_; uint32_t v___x_1159_; 
v___x_1158_ = lean_usize_shift_left(v_i_1131_, v___x_1154_);
v___x_1159_ = lean_byte_array_uget_uint32_le(v_a_1128_, v___x_1158_);
v___y_1145_ = v___x_1159_;
goto v___jp_1144_;
}
v___jp_1136_:
{
uint32_t v___x_1139_; size_t v___x_1140_; size_t v___x_1141_; lean_object* v___x_1142_; 
v___x_1139_ = lean_uint32_lor(v___y_1137_, v___y_1138_);
v___x_1140_ = ((size_t)2ULL);
v___x_1141_ = lean_usize_shift_left(v_i_1131_, v___x_1140_);
v___x_1142_ = lean_byte_array_uset_uint32_le(v_c_1132_, v___x_1141_, v___x_1139_);
v_i_1131_ = v___x_1135_;
v_c_1132_ = v___x_1142_;
goto _start;
}
v___jp_1144_:
{
size_t v___x_1146_; size_t v___x_1147_; size_t v___x_1148_; uint8_t v___x_1149_; 
v___x_1146_ = lean_sarray_size(v_b_1129_);
v___x_1147_ = ((size_t)2ULL);
v___x_1148_ = lean_usize_shift_right(v___x_1146_, v___x_1147_);
v___x_1149_ = lean_usize_dec_lt(v_i_1131_, v___x_1148_);
if (v___x_1149_ == 0)
{
uint32_t v___x_1150_; 
v___x_1150_ = 0;
v___y_1137_ = v___y_1145_;
v___y_1138_ = v___x_1150_;
goto v___jp_1136_;
}
else
{
size_t v___x_1151_; uint32_t v___x_1152_; 
v___x_1151_ = lean_usize_shift_left(v_i_1131_, v___x_1147_);
v___x_1152_ = lean_byte_array_uget_uint32_le(v_b_1129_, v___x_1151_);
v___y_1137_ = v___y_1145_;
v___y_1138_ = v___x_1152_;
goto v___jp_1136_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0___redArg___boxed(lean_object* v_a_1160_, lean_object* v_b_1161_, lean_object* v_n_1162_, lean_object* v_i_1163_, lean_object* v_c_1164_){
_start:
{
size_t v_n_boxed_1165_; size_t v_i_boxed_1166_; lean_object* v_res_1167_; 
v_n_boxed_1165_ = lean_unbox_usize(v_n_1162_);
lean_dec(v_n_1162_);
v_i_boxed_1166_ = lean_unbox_usize(v_i_1163_);
lean_dec(v_i_1163_);
v_res_1167_ = l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0___redArg(v_a_1160_, v_b_1161_, v_n_boxed_1165_, v_i_boxed_1166_, v_c_1164_);
lean_dec_ref(v_b_1161_);
lean_dec_ref(v_a_1160_);
return v_res_1167_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_lor(lean_object* v_a_1168_, lean_object* v_b_1169_){
_start:
{
size_t v___y_1171_; size_t v___x_1182_; size_t v___x_1183_; size_t v___x_1184_; size_t v___x_1185_; size_t v___x_1186_; uint8_t v___x_1187_; 
v___x_1182_ = lean_sarray_size(v_a_1168_);
v___x_1183_ = ((size_t)2ULL);
v___x_1184_ = lean_usize_shift_right(v___x_1182_, v___x_1183_);
v___x_1185_ = lean_sarray_size(v_b_1169_);
v___x_1186_ = lean_usize_shift_right(v___x_1185_, v___x_1183_);
v___x_1187_ = lean_usize_dec_le(v___x_1184_, v___x_1186_);
if (v___x_1187_ == 0)
{
v___y_1171_ = v___x_1184_;
goto v___jp_1170_;
}
else
{
v___y_1171_ = v___x_1186_;
goto v___jp_1170_;
}
v___jp_1170_:
{
size_t v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; uint8_t v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; 
v___x_1172_ = ((size_t)0ULL);
v___x_1173_ = lean_usize_to_nat(v___y_1171_);
v___x_1174_ = lean_unsigned_to_nat(4u);
v___x_1175_ = lean_nat_mul(v___x_1173_, v___x_1174_);
lean_dec(v___x_1173_);
v___x_1176_ = lean_unsigned_to_nat(1u);
v___x_1177_ = lean_nat_add(v___x_1175_, v___x_1176_);
v___x_1178_ = 0;
v___x_1179_ = lean_byte_array_replicate(v___x_1177_, v___x_1178_);
lean_dec(v___x_1177_);
v___x_1180_ = lean_byte_array_shrink(v___x_1179_, v___x_1175_);
lean_dec(v___x_1175_);
v___x_1181_ = l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0___redArg(v_a_1168_, v_b_1169_, v___y_1171_, v___x_1172_, v___x_1180_);
return v___x_1181_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_lor___boxed(lean_object* v_a_1188_, lean_object* v_b_1189_){
_start:
{
lean_object* v_res_1190_; 
v_res_1190_ = l_Nat_Big_lor(v_a_1188_, v_b_1189_);
lean_dec_ref(v_b_1189_);
lean_dec_ref(v_a_1188_);
return v_res_1190_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0(lean_object* v_a_1191_, lean_object* v_b_1192_, size_t v_n_1193_, size_t v_i_1194_, lean_object* v_c_1195_, lean_object* v_hc_1196_, lean_object* v___hi_1197_){
_start:
{
lean_object* v___x_1198_; 
v___x_1198_ = l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0___redArg(v_a_1191_, v_b_1192_, v_n_1193_, v_i_1194_, v_c_1195_);
return v___x_1198_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0___boxed(lean_object* v_a_1199_, lean_object* v_b_1200_, lean_object* v_n_1201_, lean_object* v_i_1202_, lean_object* v_c_1203_, lean_object* v_hc_1204_, lean_object* v___hi_1205_){
_start:
{
size_t v_n_boxed_1206_; size_t v_i_boxed_1207_; lean_object* v_res_1208_; 
v_n_boxed_1206_ = lean_unbox_usize(v_n_1201_);
lean_dec(v_n_1201_);
v_i_boxed_1207_ = lean_unbox_usize(v_i_1202_);
lean_dec(v_i_1202_);
v_res_1208_ = l_Nat_Big_zipLoop___at___00Nat_Big_lor_spec__0(v_a_1199_, v_b_1200_, v_n_boxed_1206_, v_i_boxed_1207_, v_c_1203_, v_hc_1204_, v___hi_1205_);
lean_dec_ref(v_b_1200_);
lean_dec_ref(v_a_1199_);
return v_res_1208_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0___redArg(lean_object* v_a_1209_, lean_object* v_b_1210_, size_t v_n_1211_, size_t v_i_1212_, lean_object* v_c_1213_){
_start:
{
uint8_t v___x_1214_; 
v___x_1214_ = lean_usize_dec_lt(v_i_1212_, v_n_1211_);
if (v___x_1214_ == 0)
{
return v_c_1213_;
}
else
{
size_t v___x_1215_; size_t v___x_1216_; uint32_t v___y_1218_; uint32_t v___y_1219_; uint32_t v___y_1226_; size_t v___x_1234_; size_t v___x_1235_; size_t v___x_1236_; uint8_t v___x_1237_; 
v___x_1215_ = ((size_t)1ULL);
v___x_1216_ = lean_usize_add(v_i_1212_, v___x_1215_);
v___x_1234_ = lean_sarray_size(v_a_1209_);
v___x_1235_ = ((size_t)2ULL);
v___x_1236_ = lean_usize_shift_right(v___x_1234_, v___x_1235_);
v___x_1237_ = lean_usize_dec_lt(v_i_1212_, v___x_1236_);
if (v___x_1237_ == 0)
{
uint32_t v___x_1238_; 
v___x_1238_ = 0;
v___y_1226_ = v___x_1238_;
goto v___jp_1225_;
}
else
{
size_t v___x_1239_; uint32_t v___x_1240_; 
v___x_1239_ = lean_usize_shift_left(v_i_1212_, v___x_1235_);
v___x_1240_ = lean_byte_array_uget_uint32_le(v_a_1209_, v___x_1239_);
v___y_1226_ = v___x_1240_;
goto v___jp_1225_;
}
v___jp_1217_:
{
uint32_t v___x_1220_; size_t v___x_1221_; size_t v___x_1222_; lean_object* v___x_1223_; 
v___x_1220_ = lean_uint32_xor(v___y_1218_, v___y_1219_);
v___x_1221_ = ((size_t)2ULL);
v___x_1222_ = lean_usize_shift_left(v_i_1212_, v___x_1221_);
v___x_1223_ = lean_byte_array_uset_uint32_le(v_c_1213_, v___x_1222_, v___x_1220_);
v_i_1212_ = v___x_1216_;
v_c_1213_ = v___x_1223_;
goto _start;
}
v___jp_1225_:
{
size_t v___x_1227_; size_t v___x_1228_; size_t v___x_1229_; uint8_t v___x_1230_; 
v___x_1227_ = lean_sarray_size(v_b_1210_);
v___x_1228_ = ((size_t)2ULL);
v___x_1229_ = lean_usize_shift_right(v___x_1227_, v___x_1228_);
v___x_1230_ = lean_usize_dec_lt(v_i_1212_, v___x_1229_);
if (v___x_1230_ == 0)
{
uint32_t v___x_1231_; 
v___x_1231_ = 0;
v___y_1218_ = v___y_1226_;
v___y_1219_ = v___x_1231_;
goto v___jp_1217_;
}
else
{
size_t v___x_1232_; uint32_t v___x_1233_; 
v___x_1232_ = lean_usize_shift_left(v_i_1212_, v___x_1228_);
v___x_1233_ = lean_byte_array_uget_uint32_le(v_b_1210_, v___x_1232_);
v___y_1218_ = v___y_1226_;
v___y_1219_ = v___x_1233_;
goto v___jp_1217_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0___redArg___boxed(lean_object* v_a_1241_, lean_object* v_b_1242_, lean_object* v_n_1243_, lean_object* v_i_1244_, lean_object* v_c_1245_){
_start:
{
size_t v_n_boxed_1246_; size_t v_i_boxed_1247_; lean_object* v_res_1248_; 
v_n_boxed_1246_ = lean_unbox_usize(v_n_1243_);
lean_dec(v_n_1243_);
v_i_boxed_1247_ = lean_unbox_usize(v_i_1244_);
lean_dec(v_i_1244_);
v_res_1248_ = l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0___redArg(v_a_1241_, v_b_1242_, v_n_boxed_1246_, v_i_boxed_1247_, v_c_1245_);
lean_dec_ref(v_b_1242_);
lean_dec_ref(v_a_1241_);
return v_res_1248_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_xor(lean_object* v_a_1249_, lean_object* v_b_1250_){
_start:
{
size_t v___y_1252_; size_t v___x_1270_; size_t v___x_1271_; size_t v___x_1272_; size_t v___x_1273_; size_t v___x_1274_; uint8_t v___x_1275_; 
v___x_1270_ = lean_sarray_size(v_a_1249_);
v___x_1271_ = ((size_t)2ULL);
v___x_1272_ = lean_usize_shift_right(v___x_1270_, v___x_1271_);
v___x_1273_ = lean_sarray_size(v_b_1250_);
v___x_1274_ = lean_usize_shift_right(v___x_1273_, v___x_1271_);
v___x_1275_ = lean_usize_dec_le(v___x_1272_, v___x_1274_);
if (v___x_1275_ == 0)
{
v___y_1252_ = v___x_1272_;
goto v___jp_1251_;
}
else
{
v___y_1252_ = v___x_1274_;
goto v___jp_1251_;
}
v___jp_1251_:
{
size_t v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; uint8_t v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; size_t v___x_1263_; size_t v___x_1264_; size_t v___x_1265_; size_t v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; 
v___x_1253_ = ((size_t)0ULL);
v___x_1254_ = lean_usize_to_nat(v___y_1252_);
v___x_1255_ = lean_unsigned_to_nat(4u);
v___x_1256_ = lean_nat_mul(v___x_1254_, v___x_1255_);
lean_dec(v___x_1254_);
v___x_1257_ = lean_unsigned_to_nat(1u);
v___x_1258_ = lean_nat_add(v___x_1256_, v___x_1257_);
v___x_1259_ = 0;
v___x_1260_ = lean_byte_array_replicate(v___x_1258_, v___x_1259_);
lean_dec(v___x_1258_);
v___x_1261_ = lean_byte_array_shrink(v___x_1260_, v___x_1256_);
lean_dec(v___x_1256_);
v___x_1262_ = l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0___redArg(v_a_1249_, v_b_1250_, v___y_1252_, v___x_1253_, v___x_1261_);
v___x_1263_ = lean_sarray_size(v___x_1262_);
v___x_1264_ = ((size_t)2ULL);
v___x_1265_ = lean_usize_shift_right(v___x_1263_, v___x_1264_);
v___x_1266_ = l_Nat_Big_BigNat_topNonzero___redArg(v___x_1262_, v___x_1265_);
v___x_1267_ = lean_usize_to_nat(v___x_1266_);
v___x_1268_ = lean_nat_mul(v___x_1267_, v___x_1255_);
lean_dec(v___x_1267_);
v___x_1269_ = lean_byte_array_shrink(v___x_1262_, v___x_1268_);
lean_dec(v___x_1268_);
return v___x_1269_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_xor___boxed(lean_object* v_a_1276_, lean_object* v_b_1277_){
_start:
{
lean_object* v_res_1278_; 
v_res_1278_ = l_Nat_Big_xor(v_a_1276_, v_b_1277_);
lean_dec_ref(v_b_1277_);
lean_dec_ref(v_a_1276_);
return v_res_1278_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0(lean_object* v_a_1279_, lean_object* v_b_1280_, size_t v_n_1281_, size_t v_i_1282_, lean_object* v_c_1283_, lean_object* v_hc_1284_, lean_object* v___hi_1285_){
_start:
{
lean_object* v___x_1286_; 
v___x_1286_ = l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0___redArg(v_a_1279_, v_b_1280_, v_n_1281_, v_i_1282_, v_c_1283_);
return v___x_1286_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0___boxed(lean_object* v_a_1287_, lean_object* v_b_1288_, lean_object* v_n_1289_, lean_object* v_i_1290_, lean_object* v_c_1291_, lean_object* v_hc_1292_, lean_object* v___hi_1293_){
_start:
{
size_t v_n_boxed_1294_; size_t v_i_boxed_1295_; lean_object* v_res_1296_; 
v_n_boxed_1294_ = lean_unbox_usize(v_n_1289_);
lean_dec(v_n_1289_);
v_i_boxed_1295_ = lean_unbox_usize(v_i_1290_);
lean_dec(v_i_1290_);
v_res_1296_ = l_Nat_Big_zipLoop___at___00Nat_Big_xor_spec__0(v_a_1287_, v_b_1288_, v_n_boxed_1294_, v_i_boxed_1295_, v_c_1291_, v_hc_1292_, v___hi_1293_);
lean_dec_ref(v_b_1288_);
lean_dec_ref(v_a_1287_);
return v_res_1296_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmallLoop___redArg(lean_object* v_a_1297_, size_t v_la_1298_, uint64_t v_m_1299_, size_t v_i_1300_, uint64_t v_k_1301_, lean_object* v_c_1302_){
_start:
{
uint8_t v___x_1303_; 
v___x_1303_ = lean_usize_dec_lt(v_i_1300_, v_la_1298_);
if (v___x_1303_ == 0)
{
uint32_t v___x_1304_; size_t v___x_1305_; size_t v___x_1306_; lean_object* v___x_1307_; 
v___x_1304_ = lean_uint64_to_uint32(v_k_1301_);
v___x_1305_ = ((size_t)2ULL);
v___x_1306_ = lean_usize_shift_left(v_la_1298_, v___x_1305_);
v___x_1307_ = lean_byte_array_uset_uint32_le(v_c_1302_, v___x_1306_, v___x_1304_);
return v___x_1307_;
}
else
{
size_t v___x_1308_; size_t v___x_1309_; uint32_t v___x_1310_; uint64_t v___x_1311_; uint64_t v___x_1312_; uint64_t v_t_1313_; size_t v___x_1314_; size_t v___x_1315_; uint64_t v___x_1316_; uint64_t v___x_1317_; uint32_t v___x_1318_; lean_object* v___x_1319_; 
v___x_1308_ = ((size_t)2ULL);
v___x_1309_ = lean_usize_shift_left(v_i_1300_, v___x_1308_);
v___x_1310_ = lean_byte_array_uget_uint32_le(v_a_1297_, v___x_1309_);
v___x_1311_ = lean_uint32_to_uint64(v___x_1310_);
v___x_1312_ = lean_uint64_mul(v___x_1311_, v_m_1299_);
v_t_1313_ = lean_uint64_add(v___x_1312_, v_k_1301_);
v___x_1314_ = ((size_t)1ULL);
v___x_1315_ = lean_usize_add(v_i_1300_, v___x_1314_);
v___x_1316_ = 32ULL;
v___x_1317_ = lean_uint64_shift_right(v_t_1313_, v___x_1316_);
v___x_1318_ = lean_uint64_to_uint32(v_t_1313_);
v___x_1319_ = lean_byte_array_uset_uint32_le(v_c_1302_, v___x_1309_, v___x_1318_);
v_i_1300_ = v___x_1315_;
v_k_1301_ = v___x_1317_;
v_c_1302_ = v___x_1319_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmallLoop___redArg___boxed(lean_object* v_a_1321_, lean_object* v_la_1322_, lean_object* v_m_1323_, lean_object* v_i_1324_, lean_object* v_k_1325_, lean_object* v_c_1326_){
_start:
{
size_t v_la_boxed_1327_; uint64_t v_m_boxed_1328_; size_t v_i_boxed_1329_; uint64_t v_k_boxed_1330_; lean_object* v_res_1331_; 
v_la_boxed_1327_ = lean_unbox_usize(v_la_1322_);
lean_dec(v_la_1322_);
v_m_boxed_1328_ = lean_unbox_uint64(v_m_1323_);
lean_dec_ref(v_m_1323_);
v_i_boxed_1329_ = lean_unbox_usize(v_i_1324_);
lean_dec(v_i_1324_);
v_k_boxed_1330_ = lean_unbox_uint64(v_k_1325_);
lean_dec_ref(v_k_1325_);
v_res_1331_ = l_Nat_Big_mulAddSmallLoop___redArg(v_a_1321_, v_la_boxed_1327_, v_m_boxed_1328_, v_i_boxed_1329_, v_k_boxed_1330_, v_c_1326_);
lean_dec_ref(v_a_1321_);
return v_res_1331_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmallLoop(lean_object* v_a_1332_, size_t v_la_1333_, lean_object* v_hla_1334_, uint64_t v_m_1335_, size_t v_i_1336_, uint64_t v_k_1337_, lean_object* v_c_1338_, lean_object* v_hc_1339_, lean_object* v___hi_1340_){
_start:
{
lean_object* v___x_1341_; 
v___x_1341_ = l_Nat_Big_mulAddSmallLoop___redArg(v_a_1332_, v_la_1333_, v_m_1335_, v_i_1336_, v_k_1337_, v_c_1338_);
return v___x_1341_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmallLoop___boxed(lean_object* v_a_1342_, lean_object* v_la_1343_, lean_object* v_hla_1344_, lean_object* v_m_1345_, lean_object* v_i_1346_, lean_object* v_k_1347_, lean_object* v_c_1348_, lean_object* v_hc_1349_, lean_object* v___hi_1350_){
_start:
{
size_t v_la_boxed_1351_; uint64_t v_m_boxed_1352_; size_t v_i_boxed_1353_; uint64_t v_k_boxed_1354_; lean_object* v_res_1355_; 
v_la_boxed_1351_ = lean_unbox_usize(v_la_1343_);
lean_dec(v_la_1343_);
v_m_boxed_1352_ = lean_unbox_uint64(v_m_1345_);
lean_dec_ref(v_m_1345_);
v_i_boxed_1353_ = lean_unbox_usize(v_i_1346_);
lean_dec(v_i_1346_);
v_k_boxed_1354_ = lean_unbox_uint64(v_k_1347_);
lean_dec_ref(v_k_1347_);
v_res_1355_ = l_Nat_Big_mulAddSmallLoop(v_a_1342_, v_la_boxed_1351_, v_hla_1344_, v_m_boxed_1352_, v_i_boxed_1353_, v_k_boxed_1354_, v_c_1348_, v_hc_1349_, v___hi_1350_);
lean_dec_ref(v_a_1342_);
return v_res_1355_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmall(lean_object* v_a_1356_, uint32_t v_m_1357_, uint32_t v_k_1358_){
_start:
{
lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___y_1365_; lean_object* v___x_1390_; lean_object* v___x_1391_; uint8_t v___x_1392_; 
v___x_1359_ = l_Nat_Big_BigNat_n(v_a_1356_);
v___x_1360_ = lean_unsigned_to_nat(1u);
v___x_1361_ = lean_nat_add(v___x_1359_, v___x_1360_);
lean_dec(v___x_1359_);
v___x_1362_ = lean_unsigned_to_nat(4u);
v___x_1363_ = lean_nat_mul(v___x_1361_, v___x_1362_);
lean_dec(v___x_1361_);
v___x_1390_ = l_System_Platform_numBits;
v___x_1391_ = lean_unsigned_to_nat(64u);
v___x_1392_ = lean_nat_dec_eq(v___x_1390_, v___x_1391_);
if (v___x_1392_ == 0)
{
lean_object* v___x_1393_; 
v___x_1393_ = lean_unsigned_to_nat(268435456u);
v___y_1365_ = v___x_1393_;
goto v___jp_1364_;
}
else
{
lean_object* v___x_1394_; 
v___x_1394_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_1365_ = v___x_1394_;
goto v___jp_1364_;
}
v___jp_1364_:
{
uint8_t v___x_1366_; 
v___x_1366_ = lean_nat_dec_le(v___x_1363_, v___y_1365_);
lean_dec(v___y_1365_);
lean_dec(v___x_1363_);
if (v___x_1366_ == 0)
{
lean_object* v___x_1367_; lean_object* v___x_1368_; 
v___x_1367_ = lean_box(0);
v___x_1368_ = lean_bignum_panic_out_of_memory(v___x_1367_);
return v___x_1368_;
}
else
{
size_t v___x_1369_; size_t v___x_1370_; size_t v___x_1371_; uint64_t v___x_1372_; size_t v___x_1373_; uint64_t v___x_1374_; size_t v___x_1375_; size_t v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; uint8_t v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; size_t v___x_1384_; size_t v___x_1385_; size_t v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; 
v___x_1369_ = lean_sarray_size(v_a_1356_);
v___x_1370_ = ((size_t)2ULL);
v___x_1371_ = lean_usize_shift_right(v___x_1369_, v___x_1370_);
v___x_1372_ = lean_uint32_to_uint64(v_m_1357_);
v___x_1373_ = ((size_t)0ULL);
v___x_1374_ = lean_uint32_to_uint64(v_k_1358_);
v___x_1375_ = ((size_t)1ULL);
v___x_1376_ = lean_usize_add(v___x_1371_, v___x_1375_);
v___x_1377_ = lean_usize_to_nat(v___x_1376_);
v___x_1378_ = lean_nat_mul(v___x_1377_, v___x_1362_);
lean_dec(v___x_1377_);
v___x_1379_ = lean_nat_add(v___x_1378_, v___x_1360_);
v___x_1380_ = 0;
v___x_1381_ = lean_byte_array_replicate(v___x_1379_, v___x_1380_);
lean_dec(v___x_1379_);
v___x_1382_ = lean_byte_array_shrink(v___x_1381_, v___x_1378_);
lean_dec(v___x_1378_);
v___x_1383_ = l_Nat_Big_mulAddSmallLoop___redArg(v_a_1356_, v___x_1371_, v___x_1372_, v___x_1373_, v___x_1374_, v___x_1382_);
v___x_1384_ = lean_sarray_size(v___x_1383_);
v___x_1385_ = lean_usize_shift_right(v___x_1384_, v___x_1370_);
v___x_1386_ = l_Nat_Big_BigNat_topNonzero___redArg(v___x_1383_, v___x_1385_);
v___x_1387_ = lean_usize_to_nat(v___x_1386_);
v___x_1388_ = lean_nat_mul(v___x_1387_, v___x_1362_);
lean_dec(v___x_1387_);
v___x_1389_ = lean_byte_array_shrink(v___x_1383_, v___x_1388_);
lean_dec(v___x_1388_);
return v___x_1389_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulAddSmall___boxed(lean_object* v_a_1395_, lean_object* v_m_1396_, lean_object* v_k_1397_){
_start:
{
uint32_t v_m_boxed_1398_; uint32_t v_k_boxed_1399_; lean_object* v_res_1400_; 
v_m_boxed_1398_ = lean_unbox_uint32(v_m_1396_);
lean_dec(v_m_1396_);
v_k_boxed_1399_ = lean_unbox_uint32(v_k_1397_);
lean_dec(v_k_1397_);
v_res_1400_ = l_Nat_Big_mulAddSmall(v_a_1395_, v_m_boxed_1398_, v_k_boxed_1399_);
lean_dec_ref(v_a_1395_);
return v_res_1400_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_div1Loop___redArg(lean_object* v_a_1401_, uint64_t v_d_1402_, size_t v_j_1403_, uint64_t v_r_1404_, lean_object* v_q_1405_){
_start:
{
size_t v___x_1406_; uint8_t v___x_1407_; 
v___x_1406_ = ((size_t)0ULL);
v___x_1407_ = lean_usize_dec_lt(v___x_1406_, v_j_1403_);
if (v___x_1407_ == 0)
{
lean_object* v___x_1408_; lean_object* v___x_1409_; 
v___x_1408_ = lean_box_uint64(v_r_1404_);
v___x_1409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1409_, 0, v_q_1405_);
lean_ctor_set(v___x_1409_, 1, v___x_1408_);
return v___x_1409_;
}
else
{
uint64_t v___x_1410_; uint64_t v___x_1411_; size_t v___x_1412_; size_t v___x_1413_; size_t v___x_1414_; size_t v___x_1415_; uint32_t v___x_1416_; uint64_t v___x_1417_; uint64_t v_t_1418_; uint64_t v___x_1419_; uint64_t v___x_1420_; uint32_t v___x_1421_; lean_object* v___x_1422_; 
v___x_1410_ = 32ULL;
v___x_1411_ = lean_uint64_shift_left(v_r_1404_, v___x_1410_);
v___x_1412_ = ((size_t)1ULL);
v___x_1413_ = lean_usize_sub(v_j_1403_, v___x_1412_);
v___x_1414_ = ((size_t)2ULL);
v___x_1415_ = lean_usize_shift_left(v___x_1413_, v___x_1414_);
v___x_1416_ = lean_byte_array_uget_uint32_le(v_a_1401_, v___x_1415_);
v___x_1417_ = lean_uint32_to_uint64(v___x_1416_);
v_t_1418_ = lean_uint64_lor(v___x_1411_, v___x_1417_);
v___x_1419_ = lean_uint64_mod(v_t_1418_, v_d_1402_);
v___x_1420_ = lean_uint64_div(v_t_1418_, v_d_1402_);
v___x_1421_ = lean_uint64_to_uint32(v___x_1420_);
v___x_1422_ = lean_byte_array_uset_uint32_le(v_q_1405_, v___x_1415_, v___x_1421_);
v_j_1403_ = v___x_1413_;
v_r_1404_ = v___x_1419_;
v_q_1405_ = v___x_1422_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_div1Loop___redArg___boxed(lean_object* v_a_1424_, lean_object* v_d_1425_, lean_object* v_j_1426_, lean_object* v_r_1427_, lean_object* v_q_1428_){
_start:
{
uint64_t v_d_boxed_1429_; size_t v_j_boxed_1430_; uint64_t v_r_boxed_1431_; lean_object* v_res_1432_; 
v_d_boxed_1429_ = lean_unbox_uint64(v_d_1425_);
lean_dec_ref(v_d_1425_);
v_j_boxed_1430_ = lean_unbox_usize(v_j_1426_);
lean_dec(v_j_1426_);
v_r_boxed_1431_ = lean_unbox_uint64(v_r_1427_);
lean_dec_ref(v_r_1427_);
v_res_1432_ = l_Nat_Big_div1Loop___redArg(v_a_1424_, v_d_boxed_1429_, v_j_boxed_1430_, v_r_boxed_1431_, v_q_1428_);
lean_dec_ref(v_a_1424_);
return v_res_1432_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_div1Loop(lean_object* v_a_1433_, uint64_t v_d_1434_, size_t v_j_1435_, lean_object* v_hj_1436_, uint64_t v_r_1437_, lean_object* v_q_1438_, lean_object* v_hq_1439_){
_start:
{
lean_object* v___x_1440_; 
v___x_1440_ = l_Nat_Big_div1Loop___redArg(v_a_1433_, v_d_1434_, v_j_1435_, v_r_1437_, v_q_1438_);
return v___x_1440_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_div1Loop___boxed(lean_object* v_a_1441_, lean_object* v_d_1442_, lean_object* v_j_1443_, lean_object* v_hj_1444_, lean_object* v_r_1445_, lean_object* v_q_1446_, lean_object* v_hq_1447_){
_start:
{
uint64_t v_d_boxed_1448_; size_t v_j_boxed_1449_; uint64_t v_r_boxed_1450_; lean_object* v_res_1451_; 
v_d_boxed_1448_ = lean_unbox_uint64(v_d_1442_);
lean_dec_ref(v_d_1442_);
v_j_boxed_1449_ = lean_unbox_usize(v_j_1443_);
lean_dec(v_j_1443_);
v_r_boxed_1450_ = lean_unbox_uint64(v_r_1445_);
lean_dec_ref(v_r_1445_);
v_res_1451_ = l_Nat_Big_div1Loop(v_a_1441_, v_d_boxed_1448_, v_j_boxed_1449_, v_hj_1444_, v_r_boxed_1450_, v_q_1446_, v_hq_1447_);
lean_dec_ref(v_a_1441_);
return v_res_1451_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divModSmall(lean_object* v_a_1452_, uint32_t v_d_1453_){
_start:
{
uint64_t v___x_1454_; size_t v___x_1455_; size_t v___x_1456_; size_t v___x_1457_; uint64_t v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; uint8_t v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v_p_1467_; lean_object* v_fst_1468_; lean_object* v_snd_1469_; lean_object* v___x_1471_; uint8_t v_isShared_1472_; uint8_t v_isSharedCheck_1485_; 
v___x_1454_ = lean_uint32_to_uint64(v_d_1453_);
v___x_1455_ = lean_sarray_size(v_a_1452_);
v___x_1456_ = ((size_t)2ULL);
v___x_1457_ = lean_usize_shift_right(v___x_1455_, v___x_1456_);
v___x_1458_ = 0ULL;
v___x_1459_ = lean_usize_to_nat(v___x_1457_);
v___x_1460_ = lean_unsigned_to_nat(4u);
v___x_1461_ = lean_nat_mul(v___x_1459_, v___x_1460_);
lean_dec(v___x_1459_);
v___x_1462_ = lean_unsigned_to_nat(1u);
v___x_1463_ = lean_nat_add(v___x_1461_, v___x_1462_);
v___x_1464_ = 0;
v___x_1465_ = lean_byte_array_replicate(v___x_1463_, v___x_1464_);
lean_dec(v___x_1463_);
v___x_1466_ = lean_byte_array_shrink(v___x_1465_, v___x_1461_);
lean_dec(v___x_1461_);
v_p_1467_ = l_Nat_Big_div1Loop___redArg(v_a_1452_, v___x_1454_, v___x_1457_, v___x_1458_, v___x_1466_);
v_fst_1468_ = lean_ctor_get(v_p_1467_, 0);
v_snd_1469_ = lean_ctor_get(v_p_1467_, 1);
v_isSharedCheck_1485_ = !lean_is_exclusive(v_p_1467_);
if (v_isSharedCheck_1485_ == 0)
{
v___x_1471_ = v_p_1467_;
v_isShared_1472_ = v_isSharedCheck_1485_;
goto v_resetjp_1470_;
}
else
{
lean_inc(v_snd_1469_);
lean_inc(v_fst_1468_);
lean_dec(v_p_1467_);
v___x_1471_ = lean_box(0);
v_isShared_1472_ = v_isSharedCheck_1485_;
goto v_resetjp_1470_;
}
v_resetjp_1470_:
{
size_t v___x_1473_; size_t v___x_1474_; size_t v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; uint64_t v___x_1479_; uint32_t v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1483_; 
v___x_1473_ = lean_sarray_size(v_fst_1468_);
v___x_1474_ = lean_usize_shift_right(v___x_1473_, v___x_1456_);
v___x_1475_ = l_Nat_Big_BigNat_topNonzero___redArg(v_fst_1468_, v___x_1474_);
v___x_1476_ = lean_usize_to_nat(v___x_1475_);
v___x_1477_ = lean_nat_mul(v___x_1476_, v___x_1460_);
lean_dec(v___x_1476_);
v___x_1478_ = lean_byte_array_shrink(v_fst_1468_, v___x_1477_);
lean_dec(v___x_1477_);
v___x_1479_ = lean_unbox_uint64(v_snd_1469_);
lean_dec(v_snd_1469_);
v___x_1480_ = lean_uint64_to_uint32(v___x_1479_);
v___x_1481_ = lean_box_uint32(v___x_1480_);
if (v_isShared_1472_ == 0)
{
lean_ctor_set(v___x_1471_, 1, v___x_1481_);
lean_ctor_set(v___x_1471_, 0, v___x_1478_);
v___x_1483_ = v___x_1471_;
goto v_reusejp_1482_;
}
else
{
lean_object* v_reuseFailAlloc_1484_; 
v_reuseFailAlloc_1484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1484_, 0, v___x_1478_);
lean_ctor_set(v_reuseFailAlloc_1484_, 1, v___x_1481_);
v___x_1483_ = v_reuseFailAlloc_1484_;
goto v_reusejp_1482_;
}
v_reusejp_1482_:
{
return v___x_1483_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divModSmall___boxed(lean_object* v_a_1486_, lean_object* v_d_1487_){
_start:
{
uint32_t v_d_boxed_1488_; lean_object* v_res_1489_; 
v_d_boxed_1488_ = lean_unbox_uint32(v_d_1487_);
lean_dec(v_d_1487_);
v_res_1489_ = l_Nat_Big_divModSmall(v_a_1486_, v_d_boxed_1488_);
lean_dec_ref(v_a_1486_);
return v_res_1489_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofUInt64(uint64_t v_x_1490_){
_start:
{
lean_object* v___x_1491_; lean_object* v___x_1492_; uint8_t v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; uint32_t v___x_1496_; size_t v___x_1497_; lean_object* v___x_1498_; uint64_t v___x_1499_; uint64_t v___x_1500_; uint32_t v___x_1501_; size_t v___x_1502_; lean_object* v___x_1503_; size_t v___x_1504_; size_t v___x_1505_; size_t v___x_1506_; size_t v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; 
v___x_1491_ = lean_unsigned_to_nat(8u);
v___x_1492_ = lean_unsigned_to_nat(9u);
v___x_1493_ = 0;
v___x_1494_ = lean_byte_array_replicate(v___x_1492_, v___x_1493_);
v___x_1495_ = lean_byte_array_shrink(v___x_1494_, v___x_1491_);
v___x_1496_ = lean_uint64_to_uint32(v_x_1490_);
v___x_1497_ = ((size_t)0ULL);
v___x_1498_ = lean_byte_array_uset_uint32_le(v___x_1495_, v___x_1497_, v___x_1496_);
v___x_1499_ = 32ULL;
v___x_1500_ = lean_uint64_shift_right(v_x_1490_, v___x_1499_);
v___x_1501_ = lean_uint64_to_uint32(v___x_1500_);
v___x_1502_ = ((size_t)4ULL);
v___x_1503_ = lean_byte_array_uset_uint32_le(v___x_1498_, v___x_1502_, v___x_1501_);
v___x_1504_ = lean_sarray_size(v___x_1503_);
v___x_1505_ = ((size_t)2ULL);
v___x_1506_ = lean_usize_shift_right(v___x_1504_, v___x_1505_);
v___x_1507_ = l_Nat_Big_BigNat_topNonzero___redArg(v___x_1503_, v___x_1506_);
v___x_1508_ = lean_usize_to_nat(v___x_1507_);
v___x_1509_ = lean_unsigned_to_nat(4u);
v___x_1510_ = lean_nat_mul(v___x_1508_, v___x_1509_);
lean_dec(v___x_1508_);
v___x_1511_ = lean_byte_array_shrink(v___x_1503_, v___x_1510_);
lean_dec(v___x_1510_);
return v___x_1511_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofUInt64___boxed(lean_object* v_x_1512_){
_start:
{
uint64_t v_x_boxed_1513_; lean_object* v_res_1514_; 
v_x_boxed_1513_ = lean_unbox_uint64(v_x_1512_);
lean_dec_ref(v_x_1512_);
v_res_1514_ = l_Nat_Big_ofUInt64(v_x_boxed_1513_);
return v_res_1514_;
}
}
LEAN_EXPORT size_t l_Nat_Big_log2(lean_object* v_a_1515_){
_start:
{
size_t v___x_1516_; size_t v___x_1517_; size_t v_n_1518_; size_t v___x_1519_; uint8_t v___x_1520_; 
v___x_1516_ = lean_sarray_size(v_a_1515_);
v___x_1517_ = ((size_t)2ULL);
v_n_1518_ = lean_usize_shift_right(v___x_1516_, v___x_1517_);
v___x_1519_ = ((size_t)0ULL);
v___x_1520_ = lean_usize_dec_eq(v_n_1518_, v___x_1519_);
if (v___x_1520_ == 0)
{
size_t v___x_1521_; size_t v___x_1522_; size_t v___x_1523_; size_t v___x_1524_; size_t v___x_1525_; uint32_t v___x_1526_; uint32_t v___x_1527_; size_t v___x_1528_; size_t v___x_1529_; 
v___x_1521_ = ((size_t)1ULL);
v___x_1522_ = lean_usize_sub(v_n_1518_, v___x_1521_);
v___x_1523_ = ((size_t)5ULL);
v___x_1524_ = lean_usize_shift_left(v___x_1522_, v___x_1523_);
v___x_1525_ = lean_usize_shift_left(v___x_1522_, v___x_1517_);
v___x_1526_ = lean_byte_array_uget_uint32_le(v_a_1515_, v___x_1525_);
v___x_1527_ = lean_uint32_log2(v___x_1526_);
v___x_1528_ = lean_uint32_to_usize(v___x_1527_);
v___x_1529_ = lean_usize_add(v___x_1524_, v___x_1528_);
return v___x_1529_;
}
else
{
return v___x_1519_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_log2___boxed(lean_object* v_a_1530_){
_start:
{
size_t v_res_1531_; lean_object* v_r_1532_; 
v_res_1531_ = l_Nat_Big_log2(v_a_1530_);
lean_dec_ref(v_a_1530_);
v_r_1532_ = lean_box_usize(v_res_1531_);
return v_r_1532_;
}
}
LEAN_EXPORT size_t l_Nat_Big_ctz32___redArg(uint32_t v_x_1533_, size_t v_i_1534_){
_start:
{
size_t v___x_1535_; uint8_t v___x_1536_; 
v___x_1535_ = ((size_t)32ULL);
v___x_1536_ = lean_usize_dec_lt(v_i_1534_, v___x_1535_);
if (v___x_1536_ == 0)
{
return v_i_1534_;
}
else
{
uint32_t v___x_1537_; uint32_t v___x_1538_; uint32_t v___x_1539_; uint8_t v___x_1540_; 
v___x_1537_ = 1;
v___x_1538_ = lean_uint32_land(v_x_1533_, v___x_1537_);
v___x_1539_ = 0;
v___x_1540_ = lean_uint32_dec_eq(v___x_1538_, v___x_1539_);
if (v___x_1540_ == 0)
{
return v_i_1534_;
}
else
{
uint32_t v___x_1541_; size_t v___x_1542_; size_t v___x_1543_; 
v___x_1541_ = lean_uint32_shift_right(v_x_1533_, v___x_1537_);
v___x_1542_ = ((size_t)1ULL);
v___x_1543_ = lean_usize_add(v_i_1534_, v___x_1542_);
v_x_1533_ = v___x_1541_;
v_i_1534_ = v___x_1543_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ctz32___redArg___boxed(lean_object* v_x_1545_, lean_object* v_i_1546_){
_start:
{
uint32_t v_x_boxed_1547_; size_t v_i_boxed_1548_; size_t v_res_1549_; lean_object* v_r_1550_; 
v_x_boxed_1547_ = lean_unbox_uint32(v_x_1545_);
lean_dec(v_x_1545_);
v_i_boxed_1548_ = lean_unbox_usize(v_i_1546_);
lean_dec(v_i_1546_);
v_res_1549_ = l_Nat_Big_ctz32___redArg(v_x_boxed_1547_, v_i_boxed_1548_);
v_r_1550_ = lean_box_usize(v_res_1549_);
return v_r_1550_;
}
}
LEAN_EXPORT size_t l_Nat_Big_ctz32(uint32_t v_x_1551_, size_t v_i_1552_, lean_object* v_hi_1553_){
_start:
{
size_t v___x_1554_; 
v___x_1554_ = l_Nat_Big_ctz32___redArg(v_x_1551_, v_i_1552_);
return v___x_1554_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ctz32___boxed(lean_object* v_x_1555_, lean_object* v_i_1556_, lean_object* v_hi_1557_){
_start:
{
uint32_t v_x_boxed_1558_; size_t v_i_boxed_1559_; size_t v_res_1560_; lean_object* v_r_1561_; 
v_x_boxed_1558_ = lean_unbox_uint32(v_x_1555_);
lean_dec(v_x_1555_);
v_i_boxed_1559_ = lean_unbox_usize(v_i_1556_);
lean_dec(v_i_1556_);
v_res_1560_ = l_Nat_Big_ctz32(v_x_boxed_1558_, v_i_boxed_1559_, v_hi_1557_);
v_r_1561_ = lean_box_usize(v_res_1560_);
return v_r_1561_;
}
}
LEAN_EXPORT size_t l_Nat_Big_trailingZerosLoop___redArg(lean_object* v_a_1562_, size_t v_i_1563_){
_start:
{
size_t v___x_1564_; size_t v___x_1565_; size_t v___x_1566_; uint8_t v___x_1567_; 
v___x_1564_ = lean_sarray_size(v_a_1562_);
v___x_1565_ = ((size_t)2ULL);
v___x_1566_ = lean_usize_shift_right(v___x_1564_, v___x_1565_);
v___x_1567_ = lean_usize_dec_lt(v_i_1563_, v___x_1566_);
if (v___x_1567_ == 0)
{
size_t v___x_1568_; 
v___x_1568_ = ((size_t)0ULL);
return v___x_1568_;
}
else
{
size_t v___x_1569_; uint32_t v_x_1570_; uint32_t v___x_1571_; uint8_t v___x_1572_; 
v___x_1569_ = lean_usize_shift_left(v_i_1563_, v___x_1565_);
v_x_1570_ = lean_byte_array_uget_uint32_le(v_a_1562_, v___x_1569_);
v___x_1571_ = 0;
v___x_1572_ = lean_uint32_dec_eq(v_x_1570_, v___x_1571_);
if (v___x_1572_ == 0)
{
size_t v___x_1573_; size_t v___x_1574_; size_t v___x_1575_; size_t v___x_1576_; size_t v___x_1577_; 
v___x_1573_ = ((size_t)5ULL);
v___x_1574_ = lean_usize_shift_left(v_i_1563_, v___x_1573_);
v___x_1575_ = ((size_t)0ULL);
v___x_1576_ = l_Nat_Big_ctz32___redArg(v_x_1570_, v___x_1575_);
v___x_1577_ = lean_usize_add(v___x_1574_, v___x_1576_);
return v___x_1577_;
}
else
{
size_t v___x_1578_; size_t v___x_1579_; 
v___x_1578_ = ((size_t)1ULL);
v___x_1579_ = lean_usize_add(v_i_1563_, v___x_1578_);
v_i_1563_ = v___x_1579_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_trailingZerosLoop___redArg___boxed(lean_object* v_a_1581_, lean_object* v_i_1582_){
_start:
{
size_t v_i_boxed_1583_; size_t v_res_1584_; lean_object* v_r_1585_; 
v_i_boxed_1583_ = lean_unbox_usize(v_i_1582_);
lean_dec(v_i_1582_);
v_res_1584_ = l_Nat_Big_trailingZerosLoop___redArg(v_a_1581_, v_i_boxed_1583_);
lean_dec_ref(v_a_1581_);
v_r_1585_ = lean_box_usize(v_res_1584_);
return v_r_1585_;
}
}
LEAN_EXPORT size_t l_Nat_Big_trailingZerosLoop(lean_object* v_a_1586_, size_t v_i_1587_, lean_object* v___hi_1588_){
_start:
{
size_t v___x_1589_; 
v___x_1589_ = l_Nat_Big_trailingZerosLoop___redArg(v_a_1586_, v_i_1587_);
return v___x_1589_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_trailingZerosLoop___boxed(lean_object* v_a_1590_, lean_object* v_i_1591_, lean_object* v___hi_1592_){
_start:
{
size_t v_i_boxed_1593_; size_t v_res_1594_; lean_object* v_r_1595_; 
v_i_boxed_1593_ = lean_unbox_usize(v_i_1591_);
lean_dec(v_i_1591_);
v_res_1594_ = l_Nat_Big_trailingZerosLoop(v_a_1590_, v_i_boxed_1593_, v___hi_1592_);
lean_dec_ref(v_a_1590_);
v_r_1595_ = lean_box_usize(v_res_1594_);
return v_r_1595_;
}
}
LEAN_EXPORT size_t l_Nat_Big_trailingZeros(lean_object* v_a_1596_){
_start:
{
size_t v___x_1597_; size_t v___x_1598_; 
v___x_1597_ = ((size_t)0ULL);
v___x_1598_ = l_Nat_Big_trailingZerosLoop___redArg(v_a_1596_, v___x_1597_);
return v___x_1598_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_trailingZeros___boxed(lean_object* v_a_1599_){
_start:
{
size_t v_res_1600_; lean_object* v_r_1601_; 
v_res_1600_ = l_Nat_Big_trailingZeros(v_a_1599_);
lean_dec_ref(v_a_1599_);
v_r_1601_ = lean_box_usize(v_res_1600_);
return v_r_1601_;
}
}
LEAN_EXPORT uint64_t l_Nat_Big_low64(lean_object* v_a_1602_){
_start:
{
uint64_t v___y_1604_; uint32_t v___y_1605_; uint32_t v___y_1611_; size_t v___x_1621_; size_t v___x_1622_; size_t v___x_1623_; size_t v___x_1624_; uint8_t v___x_1625_; 
v___x_1621_ = ((size_t)0ULL);
v___x_1622_ = lean_sarray_size(v_a_1602_);
v___x_1623_ = ((size_t)2ULL);
v___x_1624_ = lean_usize_shift_right(v___x_1622_, v___x_1623_);
v___x_1625_ = lean_usize_dec_lt(v___x_1621_, v___x_1624_);
if (v___x_1625_ == 0)
{
uint32_t v___x_1626_; 
v___x_1626_ = 0;
v___y_1611_ = v___x_1626_;
goto v___jp_1610_;
}
else
{
uint32_t v___x_1627_; 
v___x_1627_ = lean_byte_array_uget_uint32_le(v_a_1602_, v___x_1621_);
v___y_1611_ = v___x_1627_;
goto v___jp_1610_;
}
v___jp_1603_:
{
uint64_t v___x_1606_; uint64_t v___x_1607_; uint64_t v___x_1608_; uint64_t v___x_1609_; 
v___x_1606_ = lean_uint32_to_uint64(v___y_1605_);
v___x_1607_ = 32ULL;
v___x_1608_ = lean_uint64_shift_left(v___x_1606_, v___x_1607_);
v___x_1609_ = lean_uint64_lor(v___y_1604_, v___x_1608_);
return v___x_1609_;
}
v___jp_1610_:
{
uint64_t v___x_1612_; size_t v___x_1613_; size_t v___x_1614_; size_t v___x_1615_; size_t v___x_1616_; uint8_t v___x_1617_; 
v___x_1612_ = lean_uint32_to_uint64(v___y_1611_);
v___x_1613_ = ((size_t)1ULL);
v___x_1614_ = lean_sarray_size(v_a_1602_);
v___x_1615_ = ((size_t)2ULL);
v___x_1616_ = lean_usize_shift_right(v___x_1614_, v___x_1615_);
v___x_1617_ = lean_usize_dec_lt(v___x_1613_, v___x_1616_);
if (v___x_1617_ == 0)
{
uint32_t v___x_1618_; 
v___x_1618_ = 0;
v___y_1604_ = v___x_1612_;
v___y_1605_ = v___x_1618_;
goto v___jp_1603_;
}
else
{
size_t v___x_1619_; uint32_t v___x_1620_; 
v___x_1619_ = ((size_t)4ULL);
v___x_1620_ = lean_byte_array_uget_uint32_le(v_a_1602_, v___x_1619_);
v___y_1604_ = v___x_1612_;
v___y_1605_ = v___x_1620_;
goto v___jp_1603_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_low64___boxed(lean_object* v_a_1628_){
_start:
{
uint64_t v_res_1629_; lean_object* v_r_1630_; 
v_res_1629_ = l_Nat_Big_low64(v_a_1628_);
lean_dec_ref(v_a_1628_);
v_r_1630_ = lean_box_uint64(v_res_1629_);
return v_r_1630_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofDecimalStep(lean_object* v_st_1631_, uint8_t v_c_1632_){
_start:
{
uint8_t v___x_1633_; uint8_t v___x_1634_; 
v___x_1633_ = 48;
v___x_1634_ = lean_uint8_dec_le(v___x_1633_, v_c_1632_);
if (v___x_1634_ == 0)
{
return v_st_1631_;
}
else
{
uint8_t v___x_1635_; uint8_t v___x_1636_; 
v___x_1635_ = 57;
v___x_1636_ = lean_uint8_dec_le(v_c_1632_, v___x_1635_);
if (v___x_1636_ == 0)
{
return v_st_1631_;
}
else
{
lean_object* v_acc_1637_; uint32_t v_chunk_1638_; uint32_t v_ndig_1639_; lean_object* v___x_1641_; uint8_t v_isShared_1642_; uint8_t v_isSharedCheck_1661_; 
v_acc_1637_ = lean_ctor_get(v_st_1631_, 0);
v_chunk_1638_ = lean_ctor_get_uint32(v_st_1631_, sizeof(void*)*1);
v_ndig_1639_ = lean_ctor_get_uint32(v_st_1631_, sizeof(void*)*1 + 4);
v_isSharedCheck_1661_ = !lean_is_exclusive(v_st_1631_);
if (v_isSharedCheck_1661_ == 0)
{
v___x_1641_ = v_st_1631_;
v_isShared_1642_ = v_isSharedCheck_1661_;
goto v_resetjp_1640_;
}
else
{
lean_inc(v_acc_1637_);
lean_dec(v_st_1631_);
v___x_1641_ = lean_box(0);
v_isShared_1642_ = v_isSharedCheck_1661_;
goto v_resetjp_1640_;
}
v_resetjp_1640_:
{
uint32_t v___x_1643_; uint32_t v___x_1644_; uint8_t v___x_1645_; uint32_t v___x_1646_; uint32_t v_chunk_1647_; uint32_t v___x_1648_; uint32_t v___x_1649_; uint32_t v___x_1650_; uint8_t v___x_1651_; 
v___x_1643_ = 10;
v___x_1644_ = lean_uint32_mul(v_chunk_1638_, v___x_1643_);
v___x_1645_ = lean_uint8_sub(v_c_1632_, v___x_1633_);
v___x_1646_ = lean_uint8_to_uint32(v___x_1645_);
v_chunk_1647_ = lean_uint32_add(v___x_1644_, v___x_1646_);
v___x_1648_ = 1;
v___x_1649_ = lean_uint32_add(v_ndig_1639_, v___x_1648_);
v___x_1650_ = 9;
v___x_1651_ = lean_uint32_dec_eq(v___x_1649_, v___x_1650_);
if (v___x_1651_ == 0)
{
lean_object* v___x_1653_; 
if (v_isShared_1642_ == 0)
{
v___x_1653_ = v___x_1641_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1654_; 
v_reuseFailAlloc_1654_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1654_, 0, v_acc_1637_);
v___x_1653_ = v_reuseFailAlloc_1654_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
lean_ctor_set_uint32(v___x_1653_, sizeof(void*)*1, v_chunk_1647_);
lean_ctor_set_uint32(v___x_1653_, sizeof(void*)*1 + 4, v___x_1649_);
return v___x_1653_;
}
}
else
{
uint32_t v___x_1655_; lean_object* v___x_1656_; uint32_t v___x_1657_; lean_object* v___x_1659_; 
v___x_1655_ = 1000000000;
v___x_1656_ = l_Nat_Big_mulAddSmall(v_acc_1637_, v___x_1655_, v_chunk_1647_);
lean_dec_ref(v_acc_1637_);
v___x_1657_ = 0;
if (v_isShared_1642_ == 0)
{
lean_ctor_set(v___x_1641_, 0, v___x_1656_);
v___x_1659_ = v___x_1641_;
goto v_reusejp_1658_;
}
else
{
lean_object* v_reuseFailAlloc_1660_; 
v_reuseFailAlloc_1660_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1660_, 0, v___x_1656_);
v___x_1659_ = v_reuseFailAlloc_1660_;
goto v_reusejp_1658_;
}
v_reusejp_1658_:
{
lean_ctor_set_uint32(v___x_1659_, sizeof(void*)*1, v___x_1657_);
lean_ctor_set_uint32(v___x_1659_, sizeof(void*)*1 + 4, v___x_1657_);
return v___x_1659_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofDecimalStep___boxed(lean_object* v_st_1662_, lean_object* v_c_1663_){
_start:
{
uint8_t v_c_boxed_1664_; lean_object* v_res_1665_; 
v_c_boxed_1664_ = lean_unbox(v_c_1663_);
v_res_1665_ = l_Nat_Big_ofDecimalStep(v_st_1662_, v_c_boxed_1664_);
return v_res_1665_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofDecimalLoop(lean_object* v_b_1666_, lean_object* v_i_1667_, lean_object* v_st_1668_){
_start:
{
lean_object* v___x_1669_; uint8_t v___x_1670_; 
v___x_1669_ = lean_byte_array_size(v_b_1666_);
v___x_1670_ = lean_nat_dec_lt(v_i_1667_, v___x_1669_);
if (v___x_1670_ == 0)
{
lean_dec(v_i_1667_);
return v_st_1668_;
}
else
{
lean_object* v___x_1671_; lean_object* v___x_1672_; uint8_t v___x_1673_; lean_object* v___x_1674_; 
v___x_1671_ = lean_unsigned_to_nat(1u);
v___x_1672_ = lean_nat_add(v_i_1667_, v___x_1671_);
v___x_1673_ = lean_byte_array_fget(v_b_1666_, v_i_1667_);
lean_dec(v_i_1667_);
v___x_1674_ = l_Nat_Big_ofDecimalStep(v_st_1668_, v___x_1673_);
v_i_1667_ = v___x_1672_;
v_st_1668_ = v___x_1674_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofDecimalLoop___boxed(lean_object* v_b_1676_, lean_object* v_i_1677_, lean_object* v_st_1678_){
_start:
{
lean_object* v_res_1679_; 
v_res_1679_ = l_Nat_Big_ofDecimalLoop(v_b_1676_, v_i_1677_, v_st_1678_);
lean_dec_ref(v_b_1676_);
return v_res_1679_;
}
}
LEAN_EXPORT uint32_t l_Nat_Big_pow10(uint32_t v_n_1680_, uint32_t v_acc_1681_){
_start:
{
uint32_t v___x_1682_; uint8_t v___x_1683_; 
v___x_1682_ = 0;
v___x_1683_ = lean_uint32_dec_eq(v_n_1680_, v___x_1682_);
if (v___x_1683_ == 0)
{
uint32_t v___x_1684_; uint32_t v___x_1685_; uint32_t v___x_1686_; uint32_t v___x_1687_; 
v___x_1684_ = 1;
v___x_1685_ = lean_uint32_sub(v_n_1680_, v___x_1684_);
v___x_1686_ = 10;
v___x_1687_ = lean_uint32_mul(v_acc_1681_, v___x_1686_);
v_n_1680_ = v___x_1685_;
v_acc_1681_ = v___x_1687_;
goto _start;
}
else
{
return v_acc_1681_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_pow10___boxed(lean_object* v_n_1689_, lean_object* v_acc_1690_){
_start:
{
uint32_t v_n_boxed_1691_; uint32_t v_acc_boxed_1692_; uint32_t v_res_1693_; lean_object* v_r_1694_; 
v_n_boxed_1691_ = lean_unbox_uint32(v_n_1689_);
lean_dec(v_n_1689_);
v_acc_boxed_1692_ = lean_unbox_uint32(v_acc_1690_);
lean_dec(v_acc_1690_);
v_res_1693_ = l_Nat_Big_pow10(v_n_boxed_1691_, v_acc_boxed_1692_);
v_r_1694_ = lean_box_uint32(v_res_1693_);
return v_r_1694_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofDecimal(lean_object* v_s_1695_){
_start:
{
lean_object* v___x_1696_; lean_object* v___x_1697_; uint8_t v___x_1698_; lean_object* v___x_1699_; uint32_t v___x_1700_; lean_object* v___x_1701_; lean_object* v_st_1702_; lean_object* v_acc_1703_; uint32_t v_chunk_1704_; uint32_t v_ndig_1705_; uint32_t v___x_1706_; uint32_t v___x_1707_; lean_object* v___x_1708_; 
v___x_1696_ = lean_string_to_utf8(v_s_1695_);
v___x_1697_ = lean_unsigned_to_nat(0u);
v___x_1698_ = 0;
v___x_1699_ = lean_byte_array_replicate(v___x_1697_, v___x_1698_);
v___x_1700_ = 0;
v___x_1701_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1701_, 0, v___x_1699_);
lean_ctor_set_uint32(v___x_1701_, sizeof(void*)*1, v___x_1700_);
lean_ctor_set_uint32(v___x_1701_, sizeof(void*)*1 + 4, v___x_1700_);
v_st_1702_ = l_Nat_Big_ofDecimalLoop(v___x_1696_, v___x_1697_, v___x_1701_);
lean_dec_ref(v___x_1696_);
v_acc_1703_ = lean_ctor_get(v_st_1702_, 0);
lean_inc_ref(v_acc_1703_);
v_chunk_1704_ = lean_ctor_get_uint32(v_st_1702_, sizeof(void*)*1);
v_ndig_1705_ = lean_ctor_get_uint32(v_st_1702_, sizeof(void*)*1 + 4);
lean_dec_ref(v_st_1702_);
v___x_1706_ = 1;
v___x_1707_ = l_Nat_Big_pow10(v_ndig_1705_, v___x_1706_);
v___x_1708_ = l_Nat_Big_mulAddSmall(v_acc_1703_, v___x_1707_, v_chunk_1704_);
lean_dec_ref(v_acc_1703_);
return v___x_1708_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_chunksLoop(lean_object* v_x_1709_, lean_object* v_x_1710_, lean_object* v_x_1711_){
_start:
{
lean_object* v_zero_1712_; uint8_t v_isZero_1713_; 
v_zero_1712_ = lean_unsigned_to_nat(0u);
v_isZero_1713_ = lean_nat_dec_eq(v_x_1709_, v_zero_1712_);
if (v_isZero_1713_ == 1)
{
lean_dec_ref(v_x_1710_);
lean_dec(v_x_1709_);
return v_x_1711_;
}
else
{
size_t v___x_1714_; size_t v___x_1715_; size_t v___x_1716_; size_t v___x_1717_; uint8_t v___x_1718_; 
v___x_1714_ = lean_sarray_size(v_x_1710_);
v___x_1715_ = ((size_t)2ULL);
v___x_1716_ = lean_usize_shift_right(v___x_1714_, v___x_1715_);
v___x_1717_ = ((size_t)0ULL);
v___x_1718_ = lean_usize_dec_eq(v___x_1716_, v___x_1717_);
if (v___x_1718_ == 0)
{
uint32_t v___x_1719_; lean_object* v_p_1720_; lean_object* v_fst_1721_; lean_object* v_snd_1722_; lean_object* v_one_1723_; lean_object* v_n_1724_; lean_object* v___x_1725_; 
v___x_1719_ = 1000000000;
v_p_1720_ = l_Nat_Big_divModSmall(v_x_1710_, v___x_1719_);
lean_dec_ref(v_x_1710_);
v_fst_1721_ = lean_ctor_get(v_p_1720_, 0);
lean_inc(v_fst_1721_);
v_snd_1722_ = lean_ctor_get(v_p_1720_, 1);
lean_inc(v_snd_1722_);
lean_dec_ref(v_p_1720_);
v_one_1723_ = lean_unsigned_to_nat(1u);
v_n_1724_ = lean_nat_sub(v_x_1709_, v_one_1723_);
lean_dec(v_x_1709_);
v___x_1725_ = lean_array_push(v_x_1711_, v_snd_1722_);
v_x_1709_ = v_n_1724_;
v_x_1710_ = v_fst_1721_;
v_x_1711_ = v___x_1725_;
goto _start;
}
else
{
lean_dec_ref(v_x_1710_);
lean_dec(v_x_1709_);
return v_x_1711_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Nat_Big_toDecimal_spec__0(lean_object* v_x_1727_, lean_object* v_x_1728_){
_start:
{
lean_object* v_zero_1729_; uint8_t v_isZero_1730_; 
v_zero_1729_ = lean_unsigned_to_nat(0u);
v_isZero_1730_ = lean_nat_dec_eq(v_x_1727_, v_zero_1729_);
if (v_isZero_1730_ == 1)
{
lean_dec(v_x_1727_);
return v_x_1728_;
}
else
{
uint32_t v___x_1731_; lean_object* v_one_1732_; lean_object* v_n_1733_; lean_object* v___x_1734_; 
v___x_1731_ = 48;
v_one_1732_ = lean_unsigned_to_nat(1u);
v_n_1733_ = lean_nat_sub(v_x_1727_, v_one_1732_);
lean_dec(v_x_1727_);
v___x_1734_ = lean_string_push(v_x_1728_, v___x_1731_);
v_x_1727_ = v_n_1733_;
v_x_1728_ = v___x_1734_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Nat_Big_toDecimal_spec__1(lean_object* v_as_1736_, size_t v_i_1737_, size_t v_stop_1738_, lean_object* v_b_1739_){
_start:
{
uint8_t v___x_1740_; 
v___x_1740_ = lean_usize_dec_eq(v_i_1737_, v_stop_1738_);
if (v___x_1740_ == 0)
{
size_t v___x_1741_; size_t v___x_1742_; lean_object* v___x_1743_; uint32_t v___x_1744_; lean_object* v___x_1745_; lean_object* v_d_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; 
v___x_1741_ = ((size_t)1ULL);
v___x_1742_ = lean_usize_sub(v_i_1737_, v___x_1741_);
v___x_1743_ = lean_array_uget_borrowed(v_as_1736_, v___x_1742_);
v___x_1744_ = lean_unbox_uint32(v___x_1743_);
v___x_1745_ = lean_uint32_to_nat(v___x_1744_);
v_d_1746_ = l_Nat_reprFast(v___x_1745_);
lean_dec(v___x_1745_);
v___x_1747_ = lean_mk_string_unchecked("", 0, 0);
v___x_1748_ = lean_unsigned_to_nat(9u);
v___x_1749_ = lean_string_length(v_d_1746_);
v___x_1750_ = lean_nat_sub(v___x_1748_, v___x_1749_);
v___x_1751_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Nat_Big_toDecimal_spec__0(v___x_1750_, v___x_1747_);
v___x_1752_ = lean_string_append(v_b_1739_, v___x_1751_);
lean_dec_ref(v___x_1751_);
v___x_1753_ = lean_string_append(v___x_1752_, v_d_1746_);
lean_dec_ref(v_d_1746_);
v_i_1737_ = v___x_1742_;
v_b_1739_ = v___x_1753_;
goto _start;
}
else
{
return v_b_1739_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Nat_Big_toDecimal_spec__1___boxed(lean_object* v_as_1755_, lean_object* v_i_1756_, lean_object* v_stop_1757_, lean_object* v_b_1758_){
_start:
{
size_t v_i_boxed_1759_; size_t v_stop_boxed_1760_; lean_object* v_res_1761_; 
v_i_boxed_1759_ = lean_unbox_usize(v_i_1756_);
lean_dec(v_i_1756_);
v_stop_boxed_1760_ = lean_unbox_usize(v_stop_1757_);
lean_dec(v_stop_1757_);
v_res_1761_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Nat_Big_toDecimal_spec__1(v_as_1755_, v_i_boxed_1759_, v_stop_boxed_1760_, v_b_1758_);
lean_dec_ref(v_as_1755_);
return v_res_1761_;
}
}
static lean_object* _init_l_Nat_Big_toDecimal___boxed__const__1(void){
_start:
{
uint32_t v___x_1762_; lean_object* v___x_1763_; 
v___x_1762_ = 0;
v___x_1763_ = lean_box_uint32(v___x_1762_);
return v___x_1763_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_toDecimal(lean_object* v_a_1764_){
_start:
{
lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v_chunks_1770_; lean_object* v___x_1771_; uint8_t v___x_1772_; 
v___x_1765_ = lean_unsigned_to_nat(2u);
v___x_1766_ = l_Nat_Big_BigNat_n(v_a_1764_);
v___x_1767_ = lean_nat_mul(v___x_1765_, v___x_1766_);
lean_dec(v___x_1766_);
v___x_1768_ = lean_unsigned_to_nat(0u);
v___x_1769_ = lean_mk_empty_array_with_capacity(v___x_1768_);
v_chunks_1770_ = l_Nat_Big_chunksLoop(v___x_1767_, v_a_1764_, v___x_1769_);
v___x_1771_ = lean_array_get_size(v_chunks_1770_);
v___x_1772_ = lean_nat_dec_eq(v___x_1771_, v___x_1768_);
if (v___x_1772_ == 0)
{
lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; uint32_t v___x_1777_; lean_object* v___x_1778_; lean_object* v_top_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; uint8_t v___x_1782_; 
v___x_1773_ = lean_unsigned_to_nat(1u);
v___x_1774_ = lean_nat_sub(v___x_1771_, v___x_1773_);
v___x_1775_ = l_Nat_Big_toDecimal___boxed__const__1;
v___x_1776_ = lean_array_get_borrowed(v___x_1775_, v_chunks_1770_, v___x_1774_);
lean_dec(v___x_1774_);
v___x_1777_ = lean_unbox_uint32(v___x_1776_);
v___x_1778_ = lean_uint32_to_nat(v___x_1777_);
v_top_1779_ = l_Nat_reprFast(v___x_1778_);
lean_dec(v___x_1778_);
v___x_1780_ = lean_array_pop(v_chunks_1770_);
v___x_1781_ = lean_array_get_size(v___x_1780_);
v___x_1782_ = lean_nat_dec_lt(v___x_1768_, v___x_1781_);
if (v___x_1782_ == 0)
{
lean_dec_ref(v___x_1780_);
return v_top_1779_;
}
else
{
size_t v___x_1783_; size_t v___x_1784_; lean_object* v___x_1785_; 
v___x_1783_ = lean_usize_of_nat(v___x_1781_);
v___x_1784_ = ((size_t)0ULL);
v___x_1785_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Nat_Big_toDecimal_spec__1(v___x_1780_, v___x_1783_, v___x_1784_, v_top_1779_);
lean_dec_ref(v___x_1780_);
return v___x_1785_;
}
}
else
{
lean_object* v___x_1786_; 
lean_dec_ref(v_chunks_1770_);
v___x_1786_ = lean_mk_string_unchecked("0", 1, 1);
return v___x_1786_;
}
}
}
lean_object* runtime_initialize_Init_Data_ByteArray_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Extra(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Log2(uint8_t builtin);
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
l_Nat_Big_toDecimal___boxed__const__1 = _init_l_Nat_Big_toDecimal___boxed__const__1();
lean_mark_persistent(l_Nat_Big_toDecimal___boxed__const__1);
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
