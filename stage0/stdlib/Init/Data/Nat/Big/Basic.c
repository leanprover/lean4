// Lean compiler output
// Module: Init.Data.Nat.Big.Basic
// Imports: public import Init.Data.ByteArray.Lemmas public import Init.Data.ByteArray.Extra public import Init.Data.String.Defs public import Init.Data.Ord.Basic public import Init.Data.UInt.Log2 public import Init.Data.UInt.Wide public import Init.Data.UInt.Basic public import Init.Data.Repr public import Init.Data.Array.Basic import all Init.Data.ByteArray.Extra import Init.Data.Array.Extract public import Init.Omega public import Init.ByCases public import Init.Data.UInt.Lemmas public import Init.Data.UInt.Bitwise public import Init.Data.Nat.Lemmas public import Init.Data.Nat.Bitwise.Lemmas public import Init.Data.Array.Lemmas public import Init.Data.String.Length public import Init.While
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
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_byte_array_shrink(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_byte_array_replicate(lean_object*, uint8_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
uint64_t lean_uint64_lor(uint64_t, uint64_t);
size_t lean_usize_shift_left(size_t, size_t);
lean_object* lean_byte_array_uset_uint64_le(lean_object*, size_t, uint64_t);
size_t lean_sarray_size(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_byte_array_uget_uint64_le(lean_object*, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
uint64_t lean_uint64_sub(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_shift_left(uint64_t, uint64_t);
uint64_t lean_uint64_add(uint64_t, uint64_t);
uint8_t lean_uint64_dec_lt(uint64_t, uint64_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_sub(size_t, size_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
uint64_t lean_uint64_mul(uint64_t, uint64_t);
uint64_t lean_uint64_mul_hi(uint64_t, uint64_t);
lean_object* lean_byte_array_size(lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_land(uint64_t, uint64_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint32_t lean_uint32_sub(uint32_t, uint32_t);
uint32_t lean_uint32_mul(uint32_t, uint32_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
extern lean_object* l_System_Platform_numBits;
uint64_t lean_uint64_xor(uint64_t, uint64_t);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
uint8_t lean_uint8_sub(uint8_t, uint8_t);
uint32_t lean_uint8_to_uint32(uint8_t);
uint32_t lean_uint32_add(uint32_t, uint32_t);
uint64_t lean_uint32_to_uint64(uint32_t);
lean_object* lean_byte_array_data(lean_object*);
uint64_t lean_uint64_div_wide(uint64_t, uint64_t, uint64_t);
uint64_t lean_uint64_log2(uint64_t);
size_t lean_uint64_to_usize(uint64_t);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint64_t lean_uint64_mod(uint64_t, uint64_t);
uint32_t lean_uint64_to_uint32(uint64_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint64_t lean_uint64_div(uint64_t, uint64_t);
uint8_t lean_uint64_dec_le(uint64_t, uint64_t);
lean_object* lean_obj_tag_nat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_maxBytes;
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_n(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_n___boxed(lean_object*);
LEAN_EXPORT size_t l_Lean_Runtime_Big_BigNat_usize(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_usize___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Lean_Runtime_Big_BigNat_get___redArg(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_get___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Runtime_Big_BigNat_get(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_get___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_set___redArg(lean_object*, size_t, uint64_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_set___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_set(lean_object*, size_t, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_set___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Big_Basic_0__ByteArray_size_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Big_Basic_0__ByteArray_size_match__1_splitter(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_zeros___redArg(size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_zeros___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_zeros(size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_zeros___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_empty;
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_instInhabited;
lean_object* lean_bignum_panic_out_of_memory(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_outOfMemory___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_take___redArg(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_take___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_take(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_take___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_Runtime_Big_BigNat_topNonzero___redArg(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_topNonzero___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_Runtime_Big_BigNat_topNonzero(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_topNonzero___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_normalize(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_pure___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_pure___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_pure(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_pure___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_bind___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_bind(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_map___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_map(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes;
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_oom___redArg();
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_oom___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_oom(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_attach___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_attach___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_attach(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_attach___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addc(uint64_t, uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addc___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subb(uint64_t, uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subb___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAdd(uint64_t, uint64_t, uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAdd___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_divStep(uint64_t, uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_divStep___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Runtime_Big_cmpLoop___redArg(lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_cmpLoop___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Runtime_Big_cmpLoop(lean_object*, lean_object*, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_cmpLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Runtime_Big_cmp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_cmp___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addTail___redArg(lean_object*, size_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addTail___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addTail(lean_object*, size_t, size_t, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addTail___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addLoop___redArg(lean_object*, lean_object*, size_t, size_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addLoop(lean_object*, lean_object*, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addCore___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addCore___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addCore(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_add___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subTail___redArg(lean_object*, size_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subTail___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subTail(lean_object*, size_t, size_t, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subTail___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subLoop___redArg(lean_object*, lean_object*, size_t, size_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subLoop(lean_object*, lean_object*, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subCore___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subCore___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subCore(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subCore___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_sub___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyLoop___redArg(lean_object*, size_t, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyLoop(lean_object*, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shlLoop___redArg(lean_object*, size_t, size_t, uint64_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shlLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shlLoop(lean_object*, size_t, size_t, uint64_t, size_t, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shlLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shiftLeft(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shiftLeft___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyDown___redArg(lean_object*, size_t, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyDown___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyDown(lean_object*, size_t, size_t, lean_object*, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shrLoop___redArg(lean_object*, size_t, size_t, uint64_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shrLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shrLoop(lean_object*, size_t, size_t, uint64_t, lean_object*, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shrLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shiftRight(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shiftRight___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Runtime_Big_getOr0(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_getOr0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipWith___redArg(lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipWith___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipWith(lean_object*, lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_land(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_land___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_lor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_lor___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_xor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_xor___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAddSmallLoop___redArg(lean_object*, size_t, uint64_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAddSmallLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAddSmallLoop(lean_object*, size_t, lean_object*, uint64_t, size_t, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAddSmallLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAddSmall(lean_object*, uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAddSmall___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_div1Loop___redArg(lean_object*, uint64_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_div1Loop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_div1Loop(lean_object*, uint64_t, size_t, lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_div1Loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_divModSmall(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_divModSmall___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofUInt64(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofUInt64___boxed(lean_object*);
LEAN_EXPORT size_t l_Lean_Runtime_Big_log2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_log2___boxed(lean_object*);
LEAN_EXPORT size_t l_Lean_Runtime_Big_ctz64___redArg(uint64_t, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ctz64___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_Runtime_Big_ctz64(uint64_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ctz64___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_Runtime_Big_trailingZerosLoop___redArg(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_trailingZerosLoop___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_Runtime_Big_trailingZerosLoop(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_trailingZerosLoop___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_Runtime_Big_trailingZeros(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_trailingZeros___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Lean_Runtime_Big_low64(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_low64___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofDecimalStep(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofDecimalStep___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofDecimalLoop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofDecimalLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Lean_Runtime_Big_pow10(uint32_t, uint32_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_pow10___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofDigits(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofDigits___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_chunksLoop_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_chunksLoop_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_chunksLoop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_chunksLoop_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Runtime_Big_renderDecimal_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Runtime_Big_renderDecimal_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Runtime_Big_renderDecimal_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_renderDecimal___boxed__const__1;
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_renderDecimal(lean_object*);
static lean_object* _init_l_Lean_Runtime_Big_maxBytes(void){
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
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_n(lean_object* v_a_6_){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_7_ = lean_byte_array_size(v_a_6_);
v___x_8_ = lean_unsigned_to_nat(3u);
v___x_9_ = lean_nat_shiftr(v___x_7_, v___x_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_n___boxed(lean_object* v_a_10_){
_start:
{
lean_object* v_res_11_; 
v_res_11_ = l_Lean_Runtime_Big_BigNat_n(v_a_10_);
lean_dec_ref(v_a_10_);
return v_res_11_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_Big_BigNat_usize(lean_object* v_a_12_){
_start:
{
size_t v___x_13_; size_t v___x_14_; size_t v___x_15_; 
v___x_13_ = lean_sarray_size(v_a_12_);
v___x_14_ = ((size_t)3ULL);
v___x_15_ = lean_usize_shift_right(v___x_13_, v___x_14_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_usize___boxed(lean_object* v_a_16_){
_start:
{
size_t v_res_17_; lean_object* v_r_18_; 
v_res_17_ = l_Lean_Runtime_Big_BigNat_usize(v_a_16_);
lean_dec_ref(v_a_16_);
v_r_18_ = lean_box_usize(v_res_17_);
return v_r_18_;
}
}
LEAN_EXPORT uint64_t l_Lean_Runtime_Big_BigNat_get___redArg(lean_object* v_a_19_, size_t v_i_20_){
_start:
{
size_t v___x_21_; size_t v___x_22_; uint64_t v___x_23_; 
v___x_21_ = ((size_t)3ULL);
v___x_22_ = lean_usize_shift_left(v_i_20_, v___x_21_);
v___x_23_ = lean_byte_array_uget_uint64_le(v_a_19_, v___x_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_get___redArg___boxed(lean_object* v_a_24_, lean_object* v_i_25_){
_start:
{
size_t v_i_boxed_26_; uint64_t v_res_27_; lean_object* v_r_28_; 
v_i_boxed_26_ = lean_unbox_usize(v_i_25_);
lean_dec(v_i_25_);
v_res_27_ = l_Lean_Runtime_Big_BigNat_get___redArg(v_a_24_, v_i_boxed_26_);
lean_dec_ref(v_a_24_);
v_r_28_ = lean_box_uint64(v_res_27_);
return v_r_28_;
}
}
LEAN_EXPORT uint64_t l_Lean_Runtime_Big_BigNat_get(lean_object* v_a_29_, size_t v_i_30_, lean_object* v_h_31_){
_start:
{
size_t v___x_32_; size_t v___x_33_; uint64_t v___x_34_; 
v___x_32_ = ((size_t)3ULL);
v___x_33_ = lean_usize_shift_left(v_i_30_, v___x_32_);
v___x_34_ = lean_byte_array_uget_uint64_le(v_a_29_, v___x_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_get___boxed(lean_object* v_a_35_, lean_object* v_i_36_, lean_object* v_h_37_){
_start:
{
size_t v_i_boxed_38_; uint64_t v_res_39_; lean_object* v_r_40_; 
v_i_boxed_38_ = lean_unbox_usize(v_i_36_);
lean_dec(v_i_36_);
v_res_39_ = l_Lean_Runtime_Big_BigNat_get(v_a_35_, v_i_boxed_38_, v_h_37_);
lean_dec_ref(v_a_35_);
v_r_40_ = lean_box_uint64(v_res_39_);
return v_r_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_set___redArg(lean_object* v_a_41_, size_t v_i_42_, uint64_t v_v_43_){
_start:
{
size_t v___x_44_; size_t v___x_45_; lean_object* v___x_46_; 
v___x_44_ = ((size_t)3ULL);
v___x_45_ = lean_usize_shift_left(v_i_42_, v___x_44_);
v___x_46_ = lean_byte_array_uset_uint64_le(v_a_41_, v___x_45_, v_v_43_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_set___redArg___boxed(lean_object* v_a_47_, lean_object* v_i_48_, lean_object* v_v_49_){
_start:
{
size_t v_i_boxed_50_; uint64_t v_v_boxed_51_; lean_object* v_res_52_; 
v_i_boxed_50_ = lean_unbox_usize(v_i_48_);
lean_dec(v_i_48_);
v_v_boxed_51_ = lean_unbox_uint64(v_v_49_);
lean_dec_ref(v_v_49_);
v_res_52_ = l_Lean_Runtime_Big_BigNat_set___redArg(v_a_47_, v_i_boxed_50_, v_v_boxed_51_);
return v_res_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_set(lean_object* v_a_53_, size_t v_i_54_, lean_object* v_h_55_, uint64_t v_v_56_){
_start:
{
size_t v___x_57_; size_t v___x_58_; lean_object* v___x_59_; 
v___x_57_ = ((size_t)3ULL);
v___x_58_ = lean_usize_shift_left(v_i_54_, v___x_57_);
v___x_59_ = lean_byte_array_uset_uint64_le(v_a_53_, v___x_58_, v_v_56_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_set___boxed(lean_object* v_a_60_, lean_object* v_i_61_, lean_object* v_h_62_, lean_object* v_v_63_){
_start:
{
size_t v_i_boxed_64_; uint64_t v_v_boxed_65_; lean_object* v_res_66_; 
v_i_boxed_64_ = lean_unbox_usize(v_i_61_);
lean_dec(v_i_61_);
v_v_boxed_65_ = lean_unbox_uint64(v_v_63_);
lean_dec_ref(v_v_63_);
v_res_66_ = l_Lean_Runtime_Big_BigNat_set(v_a_60_, v_i_boxed_64_, v_h_62_, v_v_boxed_65_);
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
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_zeros___redArg(size_t v_k_76_){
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
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_zeros___redArg___boxed(lean_object* v_k_85_){
_start:
{
size_t v_k_boxed_86_; lean_object* v_res_87_; 
v_k_boxed_86_ = lean_unbox_usize(v_k_85_);
lean_dec(v_k_85_);
v_res_87_ = l_Lean_Runtime_Big_BigNat_zeros___redArg(v_k_boxed_86_);
return v_res_87_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_zeros(size_t v_k_88_, lean_object* v_h_89_){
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
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_zeros___boxed(lean_object* v_k_98_, lean_object* v_h_99_){
_start:
{
size_t v_k_boxed_100_; lean_object* v_res_101_; 
v_k_boxed_100_ = lean_unbox_usize(v_k_98_);
lean_dec(v_k_98_);
v_res_101_ = l_Lean_Runtime_Big_BigNat_zeros(v_k_boxed_100_, v_h_99_);
return v_res_101_;
}
}
static lean_object* _init_l_Lean_Runtime_Big_BigNat_empty(void){
_start:
{
lean_object* v___x_102_; uint8_t v___x_103_; lean_object* v___x_104_; 
v___x_102_ = lean_unsigned_to_nat(0u);
v___x_103_ = 0;
v___x_104_ = lean_byte_array_replicate(v___x_102_, v___x_103_);
return v___x_104_;
}
}
static lean_object* _init_l_Lean_Runtime_Big_BigNat_instInhabited(void){
_start:
{
lean_object* v___x_105_; uint8_t v___x_106_; lean_object* v___x_107_; 
v___x_105_ = lean_unsigned_to_nat(0u);
v___x_106_ = 0;
v___x_107_ = lean_byte_array_replicate(v___x_105_, v___x_106_);
return v___x_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_outOfMemory___boxed(lean_object* v_x_00___x40_Init_Data_Nat_Big_Basic_3677976964____hygCtx___hyg_109_){
_start:
{
lean_object* v_res_110_; 
v_res_110_ = lean_bignum_panic_out_of_memory(v_x_00___x40_Init_Data_Nat_Big_Basic_3677976964____hygCtx___hyg_109_);
return v_res_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_take___redArg(lean_object* v_a_111_, size_t v_k_112_){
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
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_take___redArg___boxed(lean_object* v_a_117_, lean_object* v_k_118_){
_start:
{
size_t v_k_boxed_119_; lean_object* v_res_120_; 
v_k_boxed_119_ = lean_unbox_usize(v_k_118_);
lean_dec(v_k_118_);
v_res_120_ = l_Lean_Runtime_Big_BigNat_take___redArg(v_a_117_, v_k_boxed_119_);
return v_res_120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_take(lean_object* v_a_121_, size_t v_k_122_, lean_object* v_hk_123_){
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
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_take___boxed(lean_object* v_a_128_, lean_object* v_k_129_, lean_object* v_hk_130_){
_start:
{
size_t v_k_boxed_131_; lean_object* v_res_132_; 
v_k_boxed_131_ = lean_unbox_usize(v_k_129_);
lean_dec(v_k_129_);
v_res_132_ = l_Lean_Runtime_Big_BigNat_take(v_a_128_, v_k_boxed_131_, v_hk_130_);
return v_res_132_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_Big_BigNat_topNonzero___redArg(lean_object* v_a_133_, size_t v_k_134_){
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
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_topNonzero___redArg___boxed(lean_object* v_a_146_, lean_object* v_k_147_){
_start:
{
size_t v_k_boxed_148_; size_t v_res_149_; lean_object* v_r_150_; 
v_k_boxed_148_ = lean_unbox_usize(v_k_147_);
lean_dec(v_k_147_);
v_res_149_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v_a_146_, v_k_boxed_148_);
lean_dec_ref(v_a_146_);
v_r_150_ = lean_box_usize(v_res_149_);
return v_r_150_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_Big_BigNat_topNonzero(lean_object* v_a_151_, size_t v_k_152_, lean_object* v_hk_153_){
_start:
{
size_t v___x_154_; 
v___x_154_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v_a_151_, v_k_152_);
return v___x_154_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_topNonzero___boxed(lean_object* v_a_155_, lean_object* v_k_156_, lean_object* v_hk_157_){
_start:
{
size_t v_k_boxed_158_; size_t v_res_159_; lean_object* v_r_160_; 
v_k_boxed_158_ = lean_unbox_usize(v_k_156_);
lean_dec(v_k_156_);
v_res_159_ = l_Lean_Runtime_Big_BigNat_topNonzero(v_a_155_, v_k_boxed_158_, v_hk_157_);
lean_dec_ref(v_a_155_);
v_r_160_ = lean_box_usize(v_res_159_);
return v_r_160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_normalize(lean_object* v_a_161_){
_start:
{
size_t v___x_162_; size_t v___x_163_; size_t v___x_164_; size_t v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_162_ = lean_sarray_size(v_a_161_);
v___x_163_ = ((size_t)3ULL);
v___x_164_ = lean_usize_shift_right(v___x_162_, v___x_163_);
v___x_165_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v_a_161_, v___x_164_);
v___x_166_ = lean_usize_to_nat(v___x_165_);
v___x_167_ = lean_unsigned_to_nat(8u);
v___x_168_ = lean_nat_mul(v___x_166_, v___x_167_);
lean_dec(v___x_166_);
v___x_169_ = lean_byte_array_shrink(v_a_161_, v___x_168_);
lean_dec(v___x_168_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_pure___redArg(lean_object* v_a_170_){
_start:
{
lean_inc(v_a_170_);
return v_a_170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_pure___redArg___boxed(lean_object* v_a_171_){
_start:
{
lean_object* v_res_172_; 
v_res_172_ = l_Lean_Runtime_Big_Res_pure___redArg(v_a_171_);
lean_dec(v_a_171_);
return v_res_172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_pure(lean_object* v_00_u03b1_173_, lean_object* v_a_174_){
_start:
{
lean_inc(v_a_174_);
return v_a_174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_pure___boxed(lean_object* v_00_u03b1_175_, lean_object* v_a_176_){
_start:
{
lean_object* v_res_177_; 
v_res_177_ = l_Lean_Runtime_Big_Res_pure(v_00_u03b1_175_, v_a_176_);
lean_dec(v_a_176_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_bind___redArg(lean_object* v_x_178_, lean_object* v_f_179_){
_start:
{
lean_object* v___x_180_; 
v___x_180_ = lean_apply_1(v_f_179_, v_x_178_);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_bind(lean_object* v_00_u03b1_181_, lean_object* v_00_u03b2_182_, lean_object* v_x_183_, lean_object* v_f_184_){
_start:
{
lean_object* v___x_185_; 
v___x_185_ = lean_apply_1(v_f_184_, v_x_183_);
return v___x_185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_map___redArg(lean_object* v_f_186_, lean_object* v_x_187_){
_start:
{
lean_object* v___x_188_; 
v___x_188_ = lean_apply_1(v_f_186_, v_x_187_);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_map(lean_object* v_00_u03b1_189_, lean_object* v_00_u03b2_190_, lean_object* v_f_191_, lean_object* v_x_192_){
_start:
{
lean_object* v___x_193_; 
v___x_193_ = lean_apply_1(v_f_191_, v_x_192_);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__0(lean_object* v_00_u03b1_194_, lean_object* v_00_u03b2_195_, lean_object* v___y_196_, lean_object* v___y_197_){
_start:
{
lean_inc(v___y_196_);
return v___y_196_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__0___boxed(lean_object* v_00_u03b1_198_, lean_object* v_00_u03b2_199_, lean_object* v___y_200_, lean_object* v___y_201_){
_start:
{
lean_object* v_res_202_; 
v_res_202_ = l_Lean_Runtime_Big_instMonadRes___lam__0(v_00_u03b1_198_, v_00_u03b2_199_, v___y_200_, v___y_201_);
lean_dec(v___y_201_);
lean_dec(v___y_200_);
return v_res_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__1(lean_object* v_00_u03b1_203_, lean_object* v_00_u03b2_204_, lean_object* v_f_205_, lean_object* v_x_206_){
_start:
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_207_ = lean_box(0);
v___x_208_ = lean_apply_1(v_x_206_, v___x_207_);
v___x_209_ = lean_apply_1(v_f_205_, v___x_208_);
return v___x_209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__2(lean_object* v_00_u03b1_210_, lean_object* v_00_u03b2_211_, lean_object* v_x_212_, lean_object* v_y_213_){
_start:
{
lean_inc(v_x_212_);
return v_x_212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__2___boxed(lean_object* v_00_u03b1_214_, lean_object* v_00_u03b2_215_, lean_object* v_x_216_, lean_object* v_y_217_){
_start:
{
lean_object* v_res_218_; 
v_res_218_ = l_Lean_Runtime_Big_instMonadRes___lam__2(v_00_u03b1_214_, v_00_u03b2_215_, v_x_216_, v_y_217_);
lean_dec(v_y_217_);
lean_dec(v_x_216_);
return v_res_218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__3(lean_object* v_00_u03b1_219_, lean_object* v_00_u03b2_220_, lean_object* v_x_221_, lean_object* v_y_222_){
_start:
{
lean_object* v___x_223_; lean_object* v___x_224_; 
v___x_223_ = lean_box(0);
v___x_224_ = lean_apply_1(v_y_222_, v___x_223_);
return v___x_224_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__3___boxed(lean_object* v_00_u03b1_225_, lean_object* v_00_u03b2_226_, lean_object* v_x_227_, lean_object* v_y_228_){
_start:
{
lean_object* v_res_229_; 
v_res_229_ = l_Lean_Runtime_Big_instMonadRes___lam__3(v_00_u03b1_225_, v_00_u03b2_226_, v_x_227_, v_y_228_);
lean_dec(v_x_227_);
return v_res_229_;
}
}
static lean_object* _init_l_Lean_Runtime_Big_instMonadRes(void){
_start:
{
lean_object* v___f_230_; lean_object* v___f_231_; lean_object* v___f_232_; lean_object* v___f_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; 
v___f_230_ = lean_alloc_closure((void*)(l_Lean_Runtime_Big_instMonadRes___lam__0___boxed), 4, 0);
v___f_231_ = lean_alloc_closure((void*)(l_Lean_Runtime_Big_instMonadRes___lam__1), 4, 0);
v___f_232_ = lean_alloc_closure((void*)(l_Lean_Runtime_Big_instMonadRes___lam__2___boxed), 4, 0);
v___f_233_ = lean_alloc_closure((void*)(l_Lean_Runtime_Big_instMonadRes___lam__3___boxed), 4, 0);
v___x_234_ = lean_alloc_closure((void*)(l_Lean_Runtime_Big_Res_map), 4, 0);
v___x_235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_235_, 0, v___x_234_);
lean_ctor_set(v___x_235_, 1, v___f_230_);
v___x_236_ = lean_alloc_closure((void*)(l_Lean_Runtime_Big_Res_pure___boxed), 2, 0);
v___x_237_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_237_, 0, v___x_235_);
lean_ctor_set(v___x_237_, 1, v___x_236_);
lean_ctor_set(v___x_237_, 2, v___f_231_);
lean_ctor_set(v___x_237_, 3, v___f_232_);
lean_ctor_set(v___x_237_, 4, v___f_233_);
v___x_238_ = lean_alloc_closure((void*)(l_Lean_Runtime_Big_Res_bind), 4, 0);
v___x_239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_239_, 0, v___x_237_);
lean_ctor_set(v___x_239_, 1, v___x_238_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_oom___redArg(){
_start:
{
lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_241_ = lean_box(0);
v___x_242_ = lean_bignum_panic_out_of_memory(v___x_241_);
return v___x_242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_oom___redArg___boxed(lean_object* v___dummy_243_){
_start:
{
lean_object* v_res_244_; 
v_res_244_ = l_Lean_Runtime_Big_Res_oom___redArg();
return v_res_244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_oom(lean_object* v_x_245_){
_start:
{
lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_246_ = lean_box(0);
v___x_247_ = lean_bignum_panic_out_of_memory(v___x_246_);
return v___x_247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_attach___redArg(lean_object* v_x_248_){
_start:
{
lean_inc(v_x_248_);
return v_x_248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_attach___redArg___boxed(lean_object* v_x_249_){
_start:
{
lean_object* v_res_250_; 
v_res_250_ = l_Lean_Runtime_Big_Res_attach___redArg(v_x_249_);
lean_dec(v_x_249_);
return v_res_250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_attach(lean_object* v_00_u03b1_251_, lean_object* v_x_252_){
_start:
{
lean_inc(v_x_252_);
return v_x_252_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_attach___boxed(lean_object* v_00_u03b1_253_, lean_object* v_x_254_){
_start:
{
lean_object* v_res_255_; 
v_res_255_ = l_Lean_Runtime_Big_Res_attach(v_00_u03b1_253_, v_x_254_);
lean_dec(v_x_254_);
return v_res_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addc(uint64_t v_a_256_, uint64_t v_b_257_, uint64_t v_k_258_){
_start:
{
uint64_t v_s_259_; uint64_t v_t_260_; uint64_t v___y_262_; uint64_t v___y_263_; uint64_t v___y_269_; uint8_t v___x_273_; 
v_s_259_ = lean_uint64_add(v_a_256_, v_b_257_);
v_t_260_ = lean_uint64_add(v_s_259_, v_k_258_);
v___x_273_ = lean_uint64_dec_lt(v_s_259_, v_a_256_);
if (v___x_273_ == 0)
{
uint64_t v___x_274_; 
v___x_274_ = 0ULL;
v___y_269_ = v___x_274_;
goto v___jp_268_;
}
else
{
uint64_t v___x_275_; 
v___x_275_ = 1ULL;
v___y_269_ = v___x_275_;
goto v___jp_268_;
}
v___jp_261_:
{
uint64_t v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; 
v___x_264_ = lean_uint64_add(v___y_262_, v___y_263_);
v___x_265_ = lean_box_uint64(v_t_260_);
v___x_266_ = lean_box_uint64(v___x_264_);
v___x_267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_267_, 0, v___x_265_);
lean_ctor_set(v___x_267_, 1, v___x_266_);
return v___x_267_;
}
v___jp_268_:
{
uint8_t v___x_270_; 
v___x_270_ = lean_uint64_dec_lt(v_t_260_, v_s_259_);
if (v___x_270_ == 0)
{
uint64_t v___x_271_; 
v___x_271_ = 0ULL;
v___y_262_ = v___y_269_;
v___y_263_ = v___x_271_;
goto v___jp_261_;
}
else
{
uint64_t v___x_272_; 
v___x_272_ = 1ULL;
v___y_262_ = v___y_269_;
v___y_263_ = v___x_272_;
goto v___jp_261_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addc___boxed(lean_object* v_a_276_, lean_object* v_b_277_, lean_object* v_k_278_){
_start:
{
uint64_t v_a_boxed_279_; uint64_t v_b_boxed_280_; uint64_t v_k_boxed_281_; lean_object* v_res_282_; 
v_a_boxed_279_ = lean_unbox_uint64(v_a_276_);
lean_dec_ref(v_a_276_);
v_b_boxed_280_ = lean_unbox_uint64(v_b_277_);
lean_dec_ref(v_b_277_);
v_k_boxed_281_ = lean_unbox_uint64(v_k_278_);
lean_dec_ref(v_k_278_);
v_res_282_ = l_Lean_Runtime_Big_addc(v_a_boxed_279_, v_b_boxed_280_, v_k_boxed_281_);
return v_res_282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subb(uint64_t v_a_283_, uint64_t v_b_284_, uint64_t v_k_285_){
_start:
{
uint64_t v_d_286_; uint64_t v___x_287_; uint64_t v___y_289_; uint64_t v___y_290_; uint64_t v___y_296_; uint8_t v___x_300_; 
v_d_286_ = lean_uint64_sub(v_a_283_, v_b_284_);
v___x_287_ = lean_uint64_sub(v_d_286_, v_k_285_);
v___x_300_ = lean_uint64_dec_lt(v_a_283_, v_b_284_);
if (v___x_300_ == 0)
{
uint64_t v___x_301_; 
v___x_301_ = 0ULL;
v___y_296_ = v___x_301_;
goto v___jp_295_;
}
else
{
uint64_t v___x_302_; 
v___x_302_ = 1ULL;
v___y_296_ = v___x_302_;
goto v___jp_295_;
}
v___jp_288_:
{
uint64_t v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_291_ = lean_uint64_add(v___y_289_, v___y_290_);
v___x_292_ = lean_box_uint64(v___x_287_);
v___x_293_ = lean_box_uint64(v___x_291_);
v___x_294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_294_, 0, v___x_292_);
lean_ctor_set(v___x_294_, 1, v___x_293_);
return v___x_294_;
}
v___jp_295_:
{
uint8_t v___x_297_; 
v___x_297_ = lean_uint64_dec_lt(v_d_286_, v_k_285_);
if (v___x_297_ == 0)
{
uint64_t v___x_298_; 
v___x_298_ = 0ULL;
v___y_289_ = v___y_296_;
v___y_290_ = v___x_298_;
goto v___jp_288_;
}
else
{
uint64_t v___x_299_; 
v___x_299_ = 1ULL;
v___y_289_ = v___y_296_;
v___y_290_ = v___x_299_;
goto v___jp_288_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subb___boxed(lean_object* v_a_303_, lean_object* v_b_304_, lean_object* v_k_305_){
_start:
{
uint64_t v_a_boxed_306_; uint64_t v_b_boxed_307_; uint64_t v_k_boxed_308_; lean_object* v_res_309_; 
v_a_boxed_306_ = lean_unbox_uint64(v_a_303_);
lean_dec_ref(v_a_303_);
v_b_boxed_307_ = lean_unbox_uint64(v_b_304_);
lean_dec_ref(v_b_304_);
v_k_boxed_308_ = lean_unbox_uint64(v_k_305_);
lean_dec_ref(v_k_305_);
v_res_309_ = l_Lean_Runtime_Big_subb(v_a_boxed_306_, v_b_boxed_307_, v_k_boxed_308_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAdd(uint64_t v_a_310_, uint64_t v_b_311_, uint64_t v_c_312_, uint64_t v_k_313_){
_start:
{
uint64_t v___y_315_; uint64_t v___y_316_; uint64_t v___y_317_; uint64_t v_lo_322_; uint64_t v_hi_323_; uint64_t v_l1_324_; uint64_t v___y_326_; uint8_t v___x_332_; 
v_lo_322_ = lean_uint64_mul(v_a_310_, v_b_311_);
v_hi_323_ = lean_uint64_mul_hi(v_a_310_, v_b_311_);
v_l1_324_ = lean_uint64_add(v_lo_322_, v_c_312_);
v___x_332_ = lean_uint64_dec_lt(v_l1_324_, v_lo_322_);
if (v___x_332_ == 0)
{
uint64_t v___x_333_; 
v___x_333_ = 0ULL;
v___y_326_ = v___x_333_;
goto v___jp_325_;
}
else
{
uint64_t v___x_334_; 
v___x_334_ = 1ULL;
v___y_326_ = v___x_334_;
goto v___jp_325_;
}
v___jp_314_:
{
uint64_t v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_318_ = lean_uint64_add(v___y_316_, v___y_317_);
v___x_319_ = lean_box_uint64(v___y_315_);
v___x_320_ = lean_box_uint64(v___x_318_);
v___x_321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_321_, 0, v___x_319_);
lean_ctor_set(v___x_321_, 1, v___x_320_);
return v___x_321_;
}
v___jp_325_:
{
uint64_t v_h1_327_; uint64_t v_l2_328_; uint8_t v___x_329_; 
v_h1_327_ = lean_uint64_add(v_hi_323_, v___y_326_);
v_l2_328_ = lean_uint64_add(v_l1_324_, v_k_313_);
v___x_329_ = lean_uint64_dec_lt(v_l2_328_, v_l1_324_);
if (v___x_329_ == 0)
{
uint64_t v___x_330_; 
v___x_330_ = 0ULL;
v___y_315_ = v_l2_328_;
v___y_316_ = v_h1_327_;
v___y_317_ = v___x_330_;
goto v___jp_314_;
}
else
{
uint64_t v___x_331_; 
v___x_331_ = 1ULL;
v___y_315_ = v_l2_328_;
v___y_316_ = v_h1_327_;
v___y_317_ = v___x_331_;
goto v___jp_314_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAdd___boxed(lean_object* v_a_335_, lean_object* v_b_336_, lean_object* v_c_337_, lean_object* v_k_338_){
_start:
{
uint64_t v_a_boxed_339_; uint64_t v_b_boxed_340_; uint64_t v_c_boxed_341_; uint64_t v_k_boxed_342_; lean_object* v_res_343_; 
v_a_boxed_339_ = lean_unbox_uint64(v_a_335_);
lean_dec_ref(v_a_335_);
v_b_boxed_340_ = lean_unbox_uint64(v_b_336_);
lean_dec_ref(v_b_336_);
v_c_boxed_341_ = lean_unbox_uint64(v_c_337_);
lean_dec_ref(v_c_337_);
v_k_boxed_342_ = lean_unbox_uint64(v_k_338_);
lean_dec_ref(v_k_338_);
v_res_343_ = l_Lean_Runtime_Big_mulAdd(v_a_boxed_339_, v_b_boxed_340_, v_c_boxed_341_, v_k_boxed_342_);
return v_res_343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_divStep(uint64_t v_r_344_, uint64_t v_a_345_, uint64_t v_d_346_){
_start:
{
uint64_t v_q_347_; uint64_t v___x_348_; uint64_t v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
v_q_347_ = lean_uint64_div_wide(v_r_344_, v_a_345_, v_d_346_);
v___x_348_ = lean_uint64_mul(v_q_347_, v_d_346_);
v___x_349_ = lean_uint64_sub(v_a_345_, v___x_348_);
v___x_350_ = lean_box_uint64(v_q_347_);
v___x_351_ = lean_box_uint64(v___x_349_);
v___x_352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_352_, 0, v___x_350_);
lean_ctor_set(v___x_352_, 1, v___x_351_);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_divStep___boxed(lean_object* v_r_353_, lean_object* v_a_354_, lean_object* v_d_355_){
_start:
{
uint64_t v_r_boxed_356_; uint64_t v_a_boxed_357_; uint64_t v_d_boxed_358_; lean_object* v_res_359_; 
v_r_boxed_356_ = lean_unbox_uint64(v_r_353_);
lean_dec_ref(v_r_353_);
v_a_boxed_357_ = lean_unbox_uint64(v_a_354_);
lean_dec_ref(v_a_354_);
v_d_boxed_358_ = lean_unbox_uint64(v_d_355_);
lean_dec_ref(v_d_355_);
v_res_359_ = l_Lean_Runtime_Big_divStep(v_r_boxed_356_, v_a_boxed_357_, v_d_boxed_358_);
return v_res_359_;
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_Big_cmpLoop___redArg(lean_object* v_a_360_, lean_object* v_b_361_, size_t v_i_362_){
_start:
{
lean_object* v___x_363_; lean_object* v___x_364_; uint8_t v___x_365_; 
v___x_363_ = lean_unsigned_to_nat(0u);
v___x_364_ = lean_usize_to_nat(v_i_362_);
v___x_365_ = lean_nat_dec_lt(v___x_363_, v___x_364_);
lean_dec(v___x_364_);
if (v___x_365_ == 0)
{
uint8_t v___x_366_; 
v___x_366_ = 1;
return v___x_366_;
}
else
{
size_t v___x_367_; size_t v___x_368_; size_t v___x_369_; size_t v___x_370_; uint64_t v_x_371_; uint64_t v_y_372_; uint8_t v___x_373_; 
v___x_367_ = ((size_t)1ULL);
v___x_368_ = lean_usize_sub(v_i_362_, v___x_367_);
v___x_369_ = ((size_t)3ULL);
v___x_370_ = lean_usize_shift_left(v___x_368_, v___x_369_);
v_x_371_ = lean_byte_array_uget_uint64_le(v_a_360_, v___x_370_);
v_y_372_ = lean_byte_array_uget_uint64_le(v_b_361_, v___x_370_);
v___x_373_ = lean_uint64_dec_eq(v_x_371_, v_y_372_);
if (v___x_373_ == 0)
{
uint8_t v___x_374_; 
v___x_374_ = lean_uint64_dec_lt(v_x_371_, v_y_372_);
if (v___x_374_ == 0)
{
uint8_t v___x_375_; 
v___x_375_ = 2;
return v___x_375_;
}
else
{
uint8_t v___x_376_; 
v___x_376_ = 0;
return v___x_376_;
}
}
else
{
v_i_362_ = v___x_368_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_cmpLoop___redArg___boxed(lean_object* v_a_378_, lean_object* v_b_379_, lean_object* v_i_380_){
_start:
{
size_t v_i_boxed_381_; uint8_t v_res_382_; lean_object* v_r_383_; 
v_i_boxed_381_ = lean_unbox_usize(v_i_380_);
lean_dec(v_i_380_);
v_res_382_ = l_Lean_Runtime_Big_cmpLoop___redArg(v_a_378_, v_b_379_, v_i_boxed_381_);
lean_dec_ref(v_b_379_);
lean_dec_ref(v_a_378_);
v_r_383_ = lean_box(v_res_382_);
return v_r_383_;
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_Big_cmpLoop(lean_object* v_a_384_, lean_object* v_b_385_, size_t v_i_386_, lean_object* v_ha_387_, lean_object* v_hb_388_){
_start:
{
uint8_t v___x_389_; 
v___x_389_ = l_Lean_Runtime_Big_cmpLoop___redArg(v_a_384_, v_b_385_, v_i_386_);
return v___x_389_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_cmpLoop___boxed(lean_object* v_a_390_, lean_object* v_b_391_, lean_object* v_i_392_, lean_object* v_ha_393_, lean_object* v_hb_394_){
_start:
{
size_t v_i_boxed_395_; uint8_t v_res_396_; lean_object* v_r_397_; 
v_i_boxed_395_ = lean_unbox_usize(v_i_392_);
lean_dec(v_i_392_);
v_res_396_ = l_Lean_Runtime_Big_cmpLoop(v_a_390_, v_b_391_, v_i_boxed_395_, v_ha_393_, v_hb_394_);
lean_dec_ref(v_b_391_);
lean_dec_ref(v_a_390_);
v_r_397_ = lean_box(v_res_396_);
return v_r_397_;
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_Big_cmp(lean_object* v_a_398_, lean_object* v_b_399_){
_start:
{
size_t v___x_400_; size_t v___x_401_; size_t v_la_402_; size_t v___x_403_; size_t v_lb_404_; uint8_t v___x_405_; 
v___x_400_ = lean_sarray_size(v_a_398_);
v___x_401_ = ((size_t)3ULL);
v_la_402_ = lean_usize_shift_right(v___x_400_, v___x_401_);
v___x_403_ = lean_sarray_size(v_b_399_);
v_lb_404_ = lean_usize_shift_right(v___x_403_, v___x_401_);
v___x_405_ = lean_usize_dec_eq(v_la_402_, v_lb_404_);
if (v___x_405_ == 0)
{
uint8_t v___x_406_; 
v___x_406_ = lean_usize_dec_lt(v_la_402_, v_lb_404_);
if (v___x_406_ == 0)
{
uint8_t v___x_407_; 
v___x_407_ = 2;
return v___x_407_;
}
else
{
uint8_t v___x_408_; 
v___x_408_ = 0;
return v___x_408_;
}
}
else
{
uint8_t v___x_409_; 
v___x_409_ = l_Lean_Runtime_Big_cmpLoop___redArg(v_a_398_, v_b_399_, v_la_402_);
return v___x_409_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_cmp___boxed(lean_object* v_a_410_, lean_object* v_b_411_){
_start:
{
uint8_t v_res_412_; lean_object* v_r_413_; 
v_res_412_ = l_Lean_Runtime_Big_cmp(v_a_410_, v_b_411_);
lean_dec_ref(v_b_411_);
lean_dec_ref(v_a_410_);
v_r_413_ = lean_box(v_res_412_);
return v_r_413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addTail___redArg(lean_object* v_a_414_, size_t v_la_415_, size_t v_i_416_, uint64_t v_k_417_, lean_object* v_c_418_){
_start:
{
uint8_t v___x_419_; 
v___x_419_ = lean_usize_dec_lt(v_i_416_, v_la_415_);
if (v___x_419_ == 0)
{
size_t v___x_420_; size_t v___x_421_; lean_object* v___x_422_; 
v___x_420_ = ((size_t)3ULL);
v___x_421_ = lean_usize_shift_left(v_i_416_, v___x_420_);
v___x_422_ = lean_byte_array_uset_uint64_le(v_c_418_, v___x_421_, v_k_417_);
return v___x_422_;
}
else
{
size_t v___x_423_; size_t v___x_424_; uint64_t v_s_425_; uint64_t v_t_426_; uint64_t v___y_428_; uint64_t v___y_429_; uint64_t v___y_436_; uint8_t v___x_440_; 
v___x_423_ = ((size_t)3ULL);
v___x_424_ = lean_usize_shift_left(v_i_416_, v___x_423_);
v_s_425_ = lean_byte_array_uget_uint64_le(v_a_414_, v___x_424_);
v_t_426_ = lean_uint64_add(v_s_425_, v_k_417_);
v___x_440_ = lean_uint64_dec_lt(v_s_425_, v_s_425_);
if (v___x_440_ == 0)
{
uint64_t v___x_441_; 
v___x_441_ = 0ULL;
v___y_436_ = v___x_441_;
goto v___jp_435_;
}
else
{
uint64_t v___x_442_; 
v___x_442_ = 1ULL;
v___y_436_ = v___x_442_;
goto v___jp_435_;
}
v___jp_427_:
{
uint64_t v___x_430_; size_t v___x_431_; size_t v___x_432_; lean_object* v___x_433_; 
v___x_430_ = lean_uint64_add(v___y_428_, v___y_429_);
v___x_431_ = ((size_t)1ULL);
v___x_432_ = lean_usize_add(v_i_416_, v___x_431_);
v___x_433_ = lean_byte_array_uset_uint64_le(v_c_418_, v___x_424_, v_t_426_);
v_i_416_ = v___x_432_;
v_k_417_ = v___x_430_;
v_c_418_ = v___x_433_;
goto _start;
}
v___jp_435_:
{
uint8_t v___x_437_; 
v___x_437_ = lean_uint64_dec_lt(v_t_426_, v_s_425_);
if (v___x_437_ == 0)
{
uint64_t v___x_438_; 
v___x_438_ = 0ULL;
v___y_428_ = v___y_436_;
v___y_429_ = v___x_438_;
goto v___jp_427_;
}
else
{
uint64_t v___x_439_; 
v___x_439_ = 1ULL;
v___y_428_ = v___y_436_;
v___y_429_ = v___x_439_;
goto v___jp_427_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addTail___redArg___boxed(lean_object* v_a_443_, lean_object* v_la_444_, lean_object* v_i_445_, lean_object* v_k_446_, lean_object* v_c_447_){
_start:
{
size_t v_la_boxed_448_; size_t v_i_boxed_449_; uint64_t v_k_boxed_450_; lean_object* v_res_451_; 
v_la_boxed_448_ = lean_unbox_usize(v_la_444_);
lean_dec(v_la_444_);
v_i_boxed_449_ = lean_unbox_usize(v_i_445_);
lean_dec(v_i_445_);
v_k_boxed_450_ = lean_unbox_uint64(v_k_446_);
lean_dec_ref(v_k_446_);
v_res_451_ = l_Lean_Runtime_Big_addTail___redArg(v_a_443_, v_la_boxed_448_, v_i_boxed_449_, v_k_boxed_450_, v_c_447_);
lean_dec_ref(v_a_443_);
return v_res_451_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addTail(lean_object* v_a_452_, size_t v_la_453_, size_t v_i_454_, lean_object* v_hla_455_, uint64_t v_k_456_, lean_object* v_c_457_, lean_object* v_hc_458_, lean_object* v_hi_459_){
_start:
{
lean_object* v___x_460_; 
v___x_460_ = l_Lean_Runtime_Big_addTail___redArg(v_a_452_, v_la_453_, v_i_454_, v_k_456_, v_c_457_);
return v___x_460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addTail___boxed(lean_object* v_a_461_, lean_object* v_la_462_, lean_object* v_i_463_, lean_object* v_hla_464_, lean_object* v_k_465_, lean_object* v_c_466_, lean_object* v_hc_467_, lean_object* v_hi_468_){
_start:
{
size_t v_la_boxed_469_; size_t v_i_boxed_470_; uint64_t v_k_boxed_471_; lean_object* v_res_472_; 
v_la_boxed_469_ = lean_unbox_usize(v_la_462_);
lean_dec(v_la_462_);
v_i_boxed_470_ = lean_unbox_usize(v_i_463_);
lean_dec(v_i_463_);
v_k_boxed_471_ = lean_unbox_uint64(v_k_465_);
lean_dec_ref(v_k_465_);
v_res_472_ = l_Lean_Runtime_Big_addTail(v_a_461_, v_la_boxed_469_, v_i_boxed_470_, v_hla_464_, v_k_boxed_471_, v_c_466_, v_hc_467_, v_hi_468_);
lean_dec_ref(v_a_461_);
return v_res_472_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addLoop___redArg(lean_object* v_a_473_, lean_object* v_b_474_, size_t v_la_475_, size_t v_lb_476_, size_t v_i_477_, uint64_t v_k_478_, lean_object* v_c_479_){
_start:
{
uint8_t v___x_480_; 
v___x_480_ = lean_usize_dec_lt(v_i_477_, v_lb_476_);
if (v___x_480_ == 0)
{
lean_object* v___x_481_; 
v___x_481_ = l_Lean_Runtime_Big_addTail___redArg(v_a_473_, v_la_475_, v_i_477_, v_k_478_, v_c_479_);
return v___x_481_;
}
else
{
size_t v___x_482_; size_t v___x_483_; uint64_t v___x_484_; uint64_t v___x_485_; uint64_t v_s_486_; uint64_t v_t_487_; uint64_t v___y_489_; uint64_t v___y_490_; uint64_t v___y_497_; uint8_t v___x_501_; 
v___x_482_ = ((size_t)3ULL);
v___x_483_ = lean_usize_shift_left(v_i_477_, v___x_482_);
v___x_484_ = lean_byte_array_uget_uint64_le(v_a_473_, v___x_483_);
v___x_485_ = lean_byte_array_uget_uint64_le(v_b_474_, v___x_483_);
v_s_486_ = lean_uint64_add(v___x_484_, v___x_485_);
v_t_487_ = lean_uint64_add(v_s_486_, v_k_478_);
v___x_501_ = lean_uint64_dec_lt(v_s_486_, v___x_484_);
if (v___x_501_ == 0)
{
uint64_t v___x_502_; 
v___x_502_ = 0ULL;
v___y_497_ = v___x_502_;
goto v___jp_496_;
}
else
{
uint64_t v___x_503_; 
v___x_503_ = 1ULL;
v___y_497_ = v___x_503_;
goto v___jp_496_;
}
v___jp_488_:
{
uint64_t v___x_491_; size_t v___x_492_; size_t v___x_493_; lean_object* v___x_494_; 
v___x_491_ = lean_uint64_add(v___y_489_, v___y_490_);
v___x_492_ = ((size_t)1ULL);
v___x_493_ = lean_usize_add(v_i_477_, v___x_492_);
v___x_494_ = lean_byte_array_uset_uint64_le(v_c_479_, v___x_483_, v_t_487_);
v_i_477_ = v___x_493_;
v_k_478_ = v___x_491_;
v_c_479_ = v___x_494_;
goto _start;
}
v___jp_496_:
{
uint8_t v___x_498_; 
v___x_498_ = lean_uint64_dec_lt(v_t_487_, v_s_486_);
if (v___x_498_ == 0)
{
uint64_t v___x_499_; 
v___x_499_ = 0ULL;
v___y_489_ = v___y_497_;
v___y_490_ = v___x_499_;
goto v___jp_488_;
}
else
{
uint64_t v___x_500_; 
v___x_500_ = 1ULL;
v___y_489_ = v___y_497_;
v___y_490_ = v___x_500_;
goto v___jp_488_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addLoop___redArg___boxed(lean_object* v_a_504_, lean_object* v_b_505_, lean_object* v_la_506_, lean_object* v_lb_507_, lean_object* v_i_508_, lean_object* v_k_509_, lean_object* v_c_510_){
_start:
{
size_t v_la_boxed_511_; size_t v_lb_boxed_512_; size_t v_i_boxed_513_; uint64_t v_k_boxed_514_; lean_object* v_res_515_; 
v_la_boxed_511_ = lean_unbox_usize(v_la_506_);
lean_dec(v_la_506_);
v_lb_boxed_512_ = lean_unbox_usize(v_lb_507_);
lean_dec(v_lb_507_);
v_i_boxed_513_ = lean_unbox_usize(v_i_508_);
lean_dec(v_i_508_);
v_k_boxed_514_ = lean_unbox_uint64(v_k_509_);
lean_dec_ref(v_k_509_);
v_res_515_ = l_Lean_Runtime_Big_addLoop___redArg(v_a_504_, v_b_505_, v_la_boxed_511_, v_lb_boxed_512_, v_i_boxed_513_, v_k_boxed_514_, v_c_510_);
lean_dec_ref(v_b_505_);
lean_dec_ref(v_a_504_);
return v_res_515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addLoop(lean_object* v_a_516_, lean_object* v_b_517_, size_t v_la_518_, size_t v_lb_519_, size_t v_i_520_, lean_object* v_hla_521_, lean_object* v_hlb_522_, lean_object* v_hab_523_, uint64_t v_k_524_, lean_object* v_c_525_, lean_object* v_hc_526_, lean_object* v_hi_527_){
_start:
{
lean_object* v___x_528_; 
v___x_528_ = l_Lean_Runtime_Big_addLoop___redArg(v_a_516_, v_b_517_, v_la_518_, v_lb_519_, v_i_520_, v_k_524_, v_c_525_);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addLoop___boxed(lean_object* v_a_529_, lean_object* v_b_530_, lean_object* v_la_531_, lean_object* v_lb_532_, lean_object* v_i_533_, lean_object* v_hla_534_, lean_object* v_hlb_535_, lean_object* v_hab_536_, lean_object* v_k_537_, lean_object* v_c_538_, lean_object* v_hc_539_, lean_object* v_hi_540_){
_start:
{
size_t v_la_boxed_541_; size_t v_lb_boxed_542_; size_t v_i_boxed_543_; uint64_t v_k_boxed_544_; lean_object* v_res_545_; 
v_la_boxed_541_ = lean_unbox_usize(v_la_531_);
lean_dec(v_la_531_);
v_lb_boxed_542_ = lean_unbox_usize(v_lb_532_);
lean_dec(v_lb_532_);
v_i_boxed_543_ = lean_unbox_usize(v_i_533_);
lean_dec(v_i_533_);
v_k_boxed_544_ = lean_unbox_uint64(v_k_537_);
lean_dec_ref(v_k_537_);
v_res_545_ = l_Lean_Runtime_Big_addLoop(v_a_529_, v_b_530_, v_la_boxed_541_, v_lb_boxed_542_, v_i_boxed_543_, v_hla_534_, v_hlb_535_, v_hab_536_, v_k_boxed_544_, v_c_538_, v_hc_539_, v_hi_540_);
lean_dec_ref(v_b_530_);
lean_dec_ref(v_a_529_);
return v_res_545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addCore___redArg(lean_object* v_a_546_, lean_object* v_b_547_){
_start:
{
size_t v___x_548_; size_t v___x_549_; size_t v___x_550_; size_t v___x_551_; size_t v___x_552_; size_t v___x_553_; uint64_t v___x_554_; size_t v___x_555_; size_t v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; uint8_t v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; 
v___x_548_ = lean_sarray_size(v_a_546_);
v___x_549_ = ((size_t)3ULL);
v___x_550_ = lean_usize_shift_right(v___x_548_, v___x_549_);
v___x_551_ = lean_sarray_size(v_b_547_);
v___x_552_ = lean_usize_shift_right(v___x_551_, v___x_549_);
v___x_553_ = ((size_t)0ULL);
v___x_554_ = 0ULL;
v___x_555_ = ((size_t)1ULL);
v___x_556_ = lean_usize_add(v___x_550_, v___x_555_);
v___x_557_ = lean_usize_to_nat(v___x_556_);
v___x_558_ = lean_unsigned_to_nat(8u);
v___x_559_ = lean_nat_mul(v___x_557_, v___x_558_);
lean_dec(v___x_557_);
v___x_560_ = lean_unsigned_to_nat(1u);
v___x_561_ = lean_nat_add(v___x_559_, v___x_560_);
v___x_562_ = 0;
v___x_563_ = lean_byte_array_replicate(v___x_561_, v___x_562_);
lean_dec(v___x_561_);
v___x_564_ = lean_byte_array_shrink(v___x_563_, v___x_559_);
lean_dec(v___x_559_);
v___x_565_ = l_Lean_Runtime_Big_addLoop___redArg(v_a_546_, v_b_547_, v___x_550_, v___x_552_, v___x_553_, v___x_554_, v___x_564_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addCore___redArg___boxed(lean_object* v_a_566_, lean_object* v_b_567_){
_start:
{
lean_object* v_res_568_; 
v_res_568_ = l_Lean_Runtime_Big_addCore___redArg(v_a_566_, v_b_567_);
lean_dec_ref(v_b_567_);
lean_dec_ref(v_a_566_);
return v_res_568_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addCore(lean_object* v_a_569_, lean_object* v_b_570_, lean_object* v_hab_571_, lean_object* v_h_572_){
_start:
{
lean_object* v___x_573_; 
v___x_573_ = l_Lean_Runtime_Big_addCore___redArg(v_a_569_, v_b_570_);
return v___x_573_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addCore___boxed(lean_object* v_a_574_, lean_object* v_b_575_, lean_object* v_hab_576_, lean_object* v_h_577_){
_start:
{
lean_object* v_res_578_; 
v_res_578_ = l_Lean_Runtime_Big_addCore(v_a_574_, v_b_575_, v_hab_576_, v_h_577_);
lean_dec_ref(v_b_575_);
lean_dec_ref(v_a_574_);
return v_res_578_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_add(lean_object* v_a_579_, lean_object* v_b_580_){
_start:
{
lean_object* v___x_581_; lean_object* v___x_582_; uint8_t v___x_583_; 
v___x_581_ = l_Lean_Runtime_Big_BigNat_n(v_b_580_);
v___x_582_ = l_Lean_Runtime_Big_BigNat_n(v_a_579_);
v___x_583_ = lean_nat_dec_le(v___x_581_, v___x_582_);
if (v___x_583_ == 0)
{
lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___y_589_; lean_object* v___x_601_; lean_object* v___x_602_; uint8_t v___x_603_; 
lean_dec(v___x_582_);
v___x_584_ = lean_unsigned_to_nat(1u);
v___x_585_ = lean_nat_add(v___x_581_, v___x_584_);
lean_dec(v___x_581_);
v___x_586_ = lean_unsigned_to_nat(8u);
v___x_587_ = lean_nat_mul(v___x_585_, v___x_586_);
lean_dec(v___x_585_);
v___x_601_ = l_System_Platform_numBits;
v___x_602_ = lean_unsigned_to_nat(64u);
v___x_603_ = lean_nat_dec_eq(v___x_601_, v___x_602_);
if (v___x_603_ == 0)
{
lean_object* v___x_604_; 
v___x_604_ = lean_unsigned_to_nat(268435456u);
v___y_589_ = v___x_604_;
goto v___jp_588_;
}
else
{
lean_object* v___x_605_; 
v___x_605_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_589_ = v___x_605_;
goto v___jp_588_;
}
v___jp_588_:
{
uint8_t v___x_590_; 
v___x_590_ = lean_nat_dec_le(v___x_587_, v___y_589_);
lean_dec(v___y_589_);
lean_dec(v___x_587_);
if (v___x_590_ == 0)
{
lean_object* v___x_591_; lean_object* v___x_592_; 
v___x_591_ = lean_box(0);
v___x_592_ = lean_bignum_panic_out_of_memory(v___x_591_);
return v___x_592_;
}
else
{
lean_object* v___x_593_; size_t v___x_594_; size_t v___x_595_; size_t v___x_596_; size_t v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; 
v___x_593_ = l_Lean_Runtime_Big_addCore___redArg(v_b_580_, v_a_579_);
v___x_594_ = lean_sarray_size(v___x_593_);
v___x_595_ = ((size_t)3ULL);
v___x_596_ = lean_usize_shift_right(v___x_594_, v___x_595_);
v___x_597_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___x_593_, v___x_596_);
v___x_598_ = lean_usize_to_nat(v___x_597_);
v___x_599_ = lean_nat_mul(v___x_598_, v___x_586_);
lean_dec(v___x_598_);
v___x_600_ = lean_byte_array_shrink(v___x_593_, v___x_599_);
lean_dec(v___x_599_);
return v___x_600_;
}
}
}
else
{
lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___y_611_; lean_object* v___x_623_; lean_object* v___x_624_; uint8_t v___x_625_; 
lean_dec(v___x_581_);
v___x_606_ = lean_unsigned_to_nat(1u);
v___x_607_ = lean_nat_add(v___x_582_, v___x_606_);
lean_dec(v___x_582_);
v___x_608_ = lean_unsigned_to_nat(8u);
v___x_609_ = lean_nat_mul(v___x_607_, v___x_608_);
lean_dec(v___x_607_);
v___x_623_ = l_System_Platform_numBits;
v___x_624_ = lean_unsigned_to_nat(64u);
v___x_625_ = lean_nat_dec_eq(v___x_623_, v___x_624_);
if (v___x_625_ == 0)
{
lean_object* v___x_626_; 
v___x_626_ = lean_unsigned_to_nat(268435456u);
v___y_611_ = v___x_626_;
goto v___jp_610_;
}
else
{
lean_object* v___x_627_; 
v___x_627_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_611_ = v___x_627_;
goto v___jp_610_;
}
v___jp_610_:
{
uint8_t v___x_612_; 
v___x_612_ = lean_nat_dec_le(v___x_609_, v___y_611_);
lean_dec(v___y_611_);
lean_dec(v___x_609_);
if (v___x_612_ == 0)
{
lean_object* v___x_613_; lean_object* v___x_614_; 
v___x_613_ = lean_box(0);
v___x_614_ = lean_bignum_panic_out_of_memory(v___x_613_);
return v___x_614_;
}
else
{
lean_object* v___x_615_; size_t v___x_616_; size_t v___x_617_; size_t v___x_618_; size_t v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; 
v___x_615_ = l_Lean_Runtime_Big_addCore___redArg(v_a_579_, v_b_580_);
v___x_616_ = lean_sarray_size(v___x_615_);
v___x_617_ = ((size_t)3ULL);
v___x_618_ = lean_usize_shift_right(v___x_616_, v___x_617_);
v___x_619_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___x_615_, v___x_618_);
v___x_620_ = lean_usize_to_nat(v___x_619_);
v___x_621_ = lean_nat_mul(v___x_620_, v___x_608_);
lean_dec(v___x_620_);
v___x_622_ = lean_byte_array_shrink(v___x_615_, v___x_621_);
lean_dec(v___x_621_);
return v___x_622_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_add___boxed(lean_object* v_a_628_, lean_object* v_b_629_){
_start:
{
lean_object* v_res_630_; 
v_res_630_ = l_Lean_Runtime_Big_add(v_a_628_, v_b_629_);
lean_dec_ref(v_b_629_);
lean_dec_ref(v_a_628_);
return v_res_630_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subTail___redArg(lean_object* v_a_631_, size_t v_la_632_, size_t v_i_633_, uint64_t v_k_634_, lean_object* v_c_635_){
_start:
{
uint8_t v___x_636_; 
v___x_636_ = lean_usize_dec_lt(v_i_633_, v_la_632_);
if (v___x_636_ == 0)
{
return v_c_635_;
}
else
{
size_t v___x_637_; size_t v___x_638_; uint64_t v_d_639_; uint64_t v___x_640_; uint64_t v___x_641_; uint64_t v___y_643_; uint64_t v___y_644_; uint64_t v___y_651_; uint8_t v___x_654_; 
v___x_637_ = ((size_t)3ULL);
v___x_638_ = lean_usize_shift_left(v_i_633_, v___x_637_);
v_d_639_ = lean_byte_array_uget_uint64_le(v_a_631_, v___x_638_);
v___x_640_ = 0ULL;
v___x_641_ = lean_uint64_sub(v_d_639_, v_k_634_);
v___x_654_ = lean_uint64_dec_lt(v_d_639_, v___x_640_);
if (v___x_654_ == 0)
{
v___y_651_ = v___x_640_;
goto v___jp_650_;
}
else
{
uint64_t v___x_655_; 
v___x_655_ = 1ULL;
v___y_651_ = v___x_655_;
goto v___jp_650_;
}
v___jp_642_:
{
uint64_t v___x_645_; size_t v___x_646_; size_t v___x_647_; lean_object* v___x_648_; 
v___x_645_ = lean_uint64_add(v___y_643_, v___y_644_);
v___x_646_ = ((size_t)1ULL);
v___x_647_ = lean_usize_add(v_i_633_, v___x_646_);
v___x_648_ = lean_byte_array_uset_uint64_le(v_c_635_, v___x_638_, v___x_641_);
v_i_633_ = v___x_647_;
v_k_634_ = v___x_645_;
v_c_635_ = v___x_648_;
goto _start;
}
v___jp_650_:
{
uint8_t v___x_652_; 
v___x_652_ = lean_uint64_dec_lt(v_d_639_, v_k_634_);
if (v___x_652_ == 0)
{
v___y_643_ = v___y_651_;
v___y_644_ = v___x_640_;
goto v___jp_642_;
}
else
{
uint64_t v___x_653_; 
v___x_653_ = 1ULL;
v___y_643_ = v___y_651_;
v___y_644_ = v___x_653_;
goto v___jp_642_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subTail___redArg___boxed(lean_object* v_a_656_, lean_object* v_la_657_, lean_object* v_i_658_, lean_object* v_k_659_, lean_object* v_c_660_){
_start:
{
size_t v_la_boxed_661_; size_t v_i_boxed_662_; uint64_t v_k_boxed_663_; lean_object* v_res_664_; 
v_la_boxed_661_ = lean_unbox_usize(v_la_657_);
lean_dec(v_la_657_);
v_i_boxed_662_ = lean_unbox_usize(v_i_658_);
lean_dec(v_i_658_);
v_k_boxed_663_ = lean_unbox_uint64(v_k_659_);
lean_dec_ref(v_k_659_);
v_res_664_ = l_Lean_Runtime_Big_subTail___redArg(v_a_656_, v_la_boxed_661_, v_i_boxed_662_, v_k_boxed_663_, v_c_660_);
lean_dec_ref(v_a_656_);
return v_res_664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subTail(lean_object* v_a_665_, size_t v_la_666_, size_t v_i_667_, lean_object* v_hla_668_, uint64_t v_k_669_, lean_object* v_c_670_, lean_object* v_hc_671_, lean_object* v___hi_672_){
_start:
{
lean_object* v___x_673_; 
v___x_673_ = l_Lean_Runtime_Big_subTail___redArg(v_a_665_, v_la_666_, v_i_667_, v_k_669_, v_c_670_);
return v___x_673_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subTail___boxed(lean_object* v_a_674_, lean_object* v_la_675_, lean_object* v_i_676_, lean_object* v_hla_677_, lean_object* v_k_678_, lean_object* v_c_679_, lean_object* v_hc_680_, lean_object* v___hi_681_){
_start:
{
size_t v_la_boxed_682_; size_t v_i_boxed_683_; uint64_t v_k_boxed_684_; lean_object* v_res_685_; 
v_la_boxed_682_ = lean_unbox_usize(v_la_675_);
lean_dec(v_la_675_);
v_i_boxed_683_ = lean_unbox_usize(v_i_676_);
lean_dec(v_i_676_);
v_k_boxed_684_ = lean_unbox_uint64(v_k_678_);
lean_dec_ref(v_k_678_);
v_res_685_ = l_Lean_Runtime_Big_subTail(v_a_674_, v_la_boxed_682_, v_i_boxed_683_, v_hla_677_, v_k_boxed_684_, v_c_679_, v_hc_680_, v___hi_681_);
lean_dec_ref(v_a_674_);
return v_res_685_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subLoop___redArg(lean_object* v_a_686_, lean_object* v_b_687_, size_t v_la_688_, size_t v_lb_689_, size_t v_i_690_, uint64_t v_k_691_, lean_object* v_c_692_){
_start:
{
uint8_t v___x_693_; 
v___x_693_ = lean_usize_dec_lt(v_i_690_, v_lb_689_);
if (v___x_693_ == 0)
{
lean_object* v___x_694_; 
v___x_694_ = l_Lean_Runtime_Big_subTail___redArg(v_a_686_, v_la_688_, v_i_690_, v_k_691_, v_c_692_);
return v___x_694_;
}
else
{
size_t v___x_695_; size_t v___x_696_; uint64_t v___x_697_; uint64_t v___x_698_; uint64_t v_d_699_; uint64_t v___x_700_; uint64_t v___y_702_; uint64_t v___y_703_; uint64_t v___y_710_; uint8_t v___x_714_; 
v___x_695_ = ((size_t)3ULL);
v___x_696_ = lean_usize_shift_left(v_i_690_, v___x_695_);
v___x_697_ = lean_byte_array_uget_uint64_le(v_a_686_, v___x_696_);
v___x_698_ = lean_byte_array_uget_uint64_le(v_b_687_, v___x_696_);
v_d_699_ = lean_uint64_sub(v___x_697_, v___x_698_);
v___x_700_ = lean_uint64_sub(v_d_699_, v_k_691_);
v___x_714_ = lean_uint64_dec_lt(v___x_697_, v___x_698_);
if (v___x_714_ == 0)
{
uint64_t v___x_715_; 
v___x_715_ = 0ULL;
v___y_710_ = v___x_715_;
goto v___jp_709_;
}
else
{
uint64_t v___x_716_; 
v___x_716_ = 1ULL;
v___y_710_ = v___x_716_;
goto v___jp_709_;
}
v___jp_701_:
{
uint64_t v___x_704_; size_t v___x_705_; size_t v___x_706_; lean_object* v___x_707_; 
v___x_704_ = lean_uint64_add(v___y_702_, v___y_703_);
v___x_705_ = ((size_t)1ULL);
v___x_706_ = lean_usize_add(v_i_690_, v___x_705_);
v___x_707_ = lean_byte_array_uset_uint64_le(v_c_692_, v___x_696_, v___x_700_);
v_i_690_ = v___x_706_;
v_k_691_ = v___x_704_;
v_c_692_ = v___x_707_;
goto _start;
}
v___jp_709_:
{
uint8_t v___x_711_; 
v___x_711_ = lean_uint64_dec_lt(v_d_699_, v_k_691_);
if (v___x_711_ == 0)
{
uint64_t v___x_712_; 
v___x_712_ = 0ULL;
v___y_702_ = v___y_710_;
v___y_703_ = v___x_712_;
goto v___jp_701_;
}
else
{
uint64_t v___x_713_; 
v___x_713_ = 1ULL;
v___y_702_ = v___y_710_;
v___y_703_ = v___x_713_;
goto v___jp_701_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subLoop___redArg___boxed(lean_object* v_a_717_, lean_object* v_b_718_, lean_object* v_la_719_, lean_object* v_lb_720_, lean_object* v_i_721_, lean_object* v_k_722_, lean_object* v_c_723_){
_start:
{
size_t v_la_boxed_724_; size_t v_lb_boxed_725_; size_t v_i_boxed_726_; uint64_t v_k_boxed_727_; lean_object* v_res_728_; 
v_la_boxed_724_ = lean_unbox_usize(v_la_719_);
lean_dec(v_la_719_);
v_lb_boxed_725_ = lean_unbox_usize(v_lb_720_);
lean_dec(v_lb_720_);
v_i_boxed_726_ = lean_unbox_usize(v_i_721_);
lean_dec(v_i_721_);
v_k_boxed_727_ = lean_unbox_uint64(v_k_722_);
lean_dec_ref(v_k_722_);
v_res_728_ = l_Lean_Runtime_Big_subLoop___redArg(v_a_717_, v_b_718_, v_la_boxed_724_, v_lb_boxed_725_, v_i_boxed_726_, v_k_boxed_727_, v_c_723_);
lean_dec_ref(v_b_718_);
lean_dec_ref(v_a_717_);
return v_res_728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subLoop(lean_object* v_a_729_, lean_object* v_b_730_, size_t v_la_731_, size_t v_lb_732_, size_t v_i_733_, lean_object* v_hla_734_, lean_object* v_hlb_735_, lean_object* v_hab_736_, uint64_t v_k_737_, lean_object* v_c_738_, lean_object* v_hc_739_, lean_object* v_hi_740_){
_start:
{
lean_object* v___x_741_; 
v___x_741_ = l_Lean_Runtime_Big_subLoop___redArg(v_a_729_, v_b_730_, v_la_731_, v_lb_732_, v_i_733_, v_k_737_, v_c_738_);
return v___x_741_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subLoop___boxed(lean_object* v_a_742_, lean_object* v_b_743_, lean_object* v_la_744_, lean_object* v_lb_745_, lean_object* v_i_746_, lean_object* v_hla_747_, lean_object* v_hlb_748_, lean_object* v_hab_749_, lean_object* v_k_750_, lean_object* v_c_751_, lean_object* v_hc_752_, lean_object* v_hi_753_){
_start:
{
size_t v_la_boxed_754_; size_t v_lb_boxed_755_; size_t v_i_boxed_756_; uint64_t v_k_boxed_757_; lean_object* v_res_758_; 
v_la_boxed_754_ = lean_unbox_usize(v_la_744_);
lean_dec(v_la_744_);
v_lb_boxed_755_ = lean_unbox_usize(v_lb_745_);
lean_dec(v_lb_745_);
v_i_boxed_756_ = lean_unbox_usize(v_i_746_);
lean_dec(v_i_746_);
v_k_boxed_757_ = lean_unbox_uint64(v_k_750_);
lean_dec_ref(v_k_750_);
v_res_758_ = l_Lean_Runtime_Big_subLoop(v_a_742_, v_b_743_, v_la_boxed_754_, v_lb_boxed_755_, v_i_boxed_756_, v_hla_747_, v_hlb_748_, v_hab_749_, v_k_boxed_757_, v_c_751_, v_hc_752_, v_hi_753_);
lean_dec_ref(v_b_743_);
lean_dec_ref(v_a_742_);
return v_res_758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subCore___redArg(lean_object* v_a_759_, lean_object* v_b_760_){
_start:
{
size_t v___x_761_; size_t v___x_762_; size_t v___x_763_; size_t v___x_764_; size_t v___x_765_; size_t v___x_766_; uint64_t v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; uint8_t v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; 
v___x_761_ = lean_sarray_size(v_a_759_);
v___x_762_ = ((size_t)3ULL);
v___x_763_ = lean_usize_shift_right(v___x_761_, v___x_762_);
v___x_764_ = lean_sarray_size(v_b_760_);
v___x_765_ = lean_usize_shift_right(v___x_764_, v___x_762_);
v___x_766_ = ((size_t)0ULL);
v___x_767_ = 0ULL;
v___x_768_ = lean_usize_to_nat(v___x_763_);
v___x_769_ = lean_unsigned_to_nat(8u);
v___x_770_ = lean_nat_mul(v___x_768_, v___x_769_);
lean_dec(v___x_768_);
v___x_771_ = lean_unsigned_to_nat(1u);
v___x_772_ = lean_nat_add(v___x_770_, v___x_771_);
v___x_773_ = 0;
v___x_774_ = lean_byte_array_replicate(v___x_772_, v___x_773_);
lean_dec(v___x_772_);
v___x_775_ = lean_byte_array_shrink(v___x_774_, v___x_770_);
lean_dec(v___x_770_);
v___x_776_ = l_Lean_Runtime_Big_subLoop___redArg(v_a_759_, v_b_760_, v___x_763_, v___x_765_, v___x_766_, v___x_767_, v___x_775_);
return v___x_776_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subCore___redArg___boxed(lean_object* v_a_777_, lean_object* v_b_778_){
_start:
{
lean_object* v_res_779_; 
v_res_779_ = l_Lean_Runtime_Big_subCore___redArg(v_a_777_, v_b_778_);
lean_dec_ref(v_b_778_);
lean_dec_ref(v_a_777_);
return v_res_779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subCore(lean_object* v_a_780_, lean_object* v_b_781_, lean_object* v_hab_782_){
_start:
{
lean_object* v___x_783_; 
v___x_783_ = l_Lean_Runtime_Big_subCore___redArg(v_a_780_, v_b_781_);
return v___x_783_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subCore___boxed(lean_object* v_a_784_, lean_object* v_b_785_, lean_object* v_hab_786_){
_start:
{
lean_object* v_res_787_; 
v_res_787_ = l_Lean_Runtime_Big_subCore(v_a_784_, v_b_785_, v_hab_786_);
lean_dec_ref(v_b_785_);
lean_dec_ref(v_a_784_);
return v_res_787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_sub(lean_object* v_a_788_, lean_object* v_b_789_){
_start:
{
uint8_t v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; uint8_t v___x_794_; 
v___x_790_ = l_Lean_Runtime_Big_cmp(v_a_788_, v_b_789_);
v___x_791_ = lean_box(v___x_790_);
v___x_792_ = lean_obj_tag_nat(v___x_791_);
lean_dec(v___x_791_);
v___x_793_ = lean_unsigned_to_nat(0u);
v___x_794_ = lean_nat_dec_eq(v___x_792_, v___x_793_);
if (v___x_794_ == 0)
{
lean_object* v___x_795_; lean_object* v___x_796_; uint8_t v___x_797_; 
v___x_795_ = l_Lean_Runtime_Big_BigNat_n(v_b_789_);
v___x_796_ = l_Lean_Runtime_Big_BigNat_n(v_a_788_);
v___x_797_ = lean_nat_dec_le(v___x_795_, v___x_796_);
lean_dec(v___x_796_);
lean_dec(v___x_795_);
if (v___x_797_ == 0)
{
uint8_t v___x_798_; lean_object* v___x_799_; 
v___x_798_ = 0;
v___x_799_ = lean_byte_array_replicate(v___x_793_, v___x_798_);
return v___x_799_;
}
else
{
lean_object* v___x_800_; size_t v___x_801_; size_t v___x_802_; size_t v___x_803_; size_t v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; 
v___x_800_ = l_Lean_Runtime_Big_subCore___redArg(v_a_788_, v_b_789_);
v___x_801_ = lean_sarray_size(v___x_800_);
v___x_802_ = ((size_t)3ULL);
v___x_803_ = lean_usize_shift_right(v___x_801_, v___x_802_);
v___x_804_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___x_800_, v___x_803_);
v___x_805_ = lean_usize_to_nat(v___x_804_);
v___x_806_ = lean_unsigned_to_nat(8u);
v___x_807_ = lean_nat_mul(v___x_805_, v___x_806_);
lean_dec(v___x_805_);
v___x_808_ = lean_byte_array_shrink(v___x_800_, v___x_807_);
lean_dec(v___x_807_);
return v___x_808_;
}
}
else
{
uint8_t v___x_809_; lean_object* v___x_810_; 
v___x_809_ = 0;
v___x_810_ = lean_byte_array_replicate(v___x_793_, v___x_809_);
return v___x_810_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_sub___boxed(lean_object* v_a_811_, lean_object* v_b_812_){
_start:
{
lean_object* v_res_813_; 
v_res_813_ = l_Lean_Runtime_Big_sub(v_a_811_, v_b_812_);
lean_dec_ref(v_b_812_);
lean_dec_ref(v_a_811_);
return v_res_813_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyLoop___redArg(lean_object* v_a_814_, size_t v_la_815_, size_t v_q_816_, size_t v_i_817_, lean_object* v_c_818_){
_start:
{
uint8_t v___x_819_; 
v___x_819_ = lean_usize_dec_lt(v_i_817_, v_la_815_);
if (v___x_819_ == 0)
{
return v_c_818_;
}
else
{
size_t v___x_820_; size_t v___x_821_; size_t v___x_822_; size_t v___x_823_; size_t v___x_824_; uint64_t v___x_825_; size_t v___x_826_; lean_object* v___x_827_; 
v___x_820_ = ((size_t)1ULL);
v___x_821_ = lean_usize_add(v_i_817_, v___x_820_);
v___x_822_ = lean_usize_add(v_q_816_, v_i_817_);
v___x_823_ = ((size_t)3ULL);
v___x_824_ = lean_usize_shift_left(v_i_817_, v___x_823_);
v___x_825_ = lean_byte_array_uget_uint64_le(v_a_814_, v___x_824_);
v___x_826_ = lean_usize_shift_left(v___x_822_, v___x_823_);
v___x_827_ = lean_byte_array_uset_uint64_le(v_c_818_, v___x_826_, v___x_825_);
v_i_817_ = v___x_821_;
v_c_818_ = v___x_827_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyLoop___redArg___boxed(lean_object* v_a_829_, lean_object* v_la_830_, lean_object* v_q_831_, lean_object* v_i_832_, lean_object* v_c_833_){
_start:
{
size_t v_la_boxed_834_; size_t v_q_boxed_835_; size_t v_i_boxed_836_; lean_object* v_res_837_; 
v_la_boxed_834_ = lean_unbox_usize(v_la_830_);
lean_dec(v_la_830_);
v_q_boxed_835_ = lean_unbox_usize(v_q_831_);
lean_dec(v_q_831_);
v_i_boxed_836_ = lean_unbox_usize(v_i_832_);
lean_dec(v_i_832_);
v_res_837_ = l_Lean_Runtime_Big_copyLoop___redArg(v_a_829_, v_la_boxed_834_, v_q_boxed_835_, v_i_boxed_836_, v_c_833_);
lean_dec_ref(v_a_829_);
return v_res_837_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyLoop(lean_object* v_a_838_, size_t v_la_839_, size_t v_q_840_, size_t v_i_841_, lean_object* v_hla_842_, lean_object* v_c_843_, lean_object* v_hc_844_, lean_object* v___hi_845_){
_start:
{
lean_object* v___x_846_; 
v___x_846_ = l_Lean_Runtime_Big_copyLoop___redArg(v_a_838_, v_la_839_, v_q_840_, v_i_841_, v_c_843_);
return v___x_846_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyLoop___boxed(lean_object* v_a_847_, lean_object* v_la_848_, lean_object* v_q_849_, lean_object* v_i_850_, lean_object* v_hla_851_, lean_object* v_c_852_, lean_object* v_hc_853_, lean_object* v___hi_854_){
_start:
{
size_t v_la_boxed_855_; size_t v_q_boxed_856_; size_t v_i_boxed_857_; lean_object* v_res_858_; 
v_la_boxed_855_ = lean_unbox_usize(v_la_848_);
lean_dec(v_la_848_);
v_q_boxed_856_ = lean_unbox_usize(v_q_849_);
lean_dec(v_q_849_);
v_i_boxed_857_ = lean_unbox_usize(v_i_850_);
lean_dec(v_i_850_);
v_res_858_ = l_Lean_Runtime_Big_copyLoop(v_a_847_, v_la_boxed_855_, v_q_boxed_856_, v_i_boxed_857_, v_hla_851_, v_c_852_, v_hc_853_, v___hi_854_);
lean_dec_ref(v_a_847_);
return v_res_858_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shlLoop___redArg(lean_object* v_a_859_, size_t v_la_860_, size_t v_q_861_, uint64_t v_s_862_, size_t v_i_863_, uint64_t v_prev_864_, lean_object* v_c_865_){
_start:
{
uint8_t v___x_866_; 
v___x_866_ = lean_usize_dec_lt(v_i_863_, v_la_860_);
if (v___x_866_ == 0)
{
size_t v___x_867_; uint64_t v___x_868_; uint64_t v___x_869_; uint64_t v___x_870_; size_t v___x_871_; size_t v___x_872_; lean_object* v___x_873_; 
v___x_867_ = lean_usize_add(v_q_861_, v_la_860_);
v___x_868_ = 64ULL;
v___x_869_ = lean_uint64_sub(v___x_868_, v_s_862_);
v___x_870_ = lean_uint64_shift_right(v_prev_864_, v___x_869_);
v___x_871_ = ((size_t)3ULL);
v___x_872_ = lean_usize_shift_left(v___x_867_, v___x_871_);
v___x_873_ = lean_byte_array_uset_uint64_le(v_c_865_, v___x_872_, v___x_870_);
return v___x_873_;
}
else
{
size_t v___x_874_; size_t v___x_875_; uint64_t v_x_876_; size_t v___x_877_; size_t v___x_878_; size_t v___x_879_; uint64_t v___x_880_; uint64_t v___x_881_; uint64_t v___x_882_; uint64_t v___x_883_; uint64_t v___x_884_; size_t v___x_885_; lean_object* v___x_886_; 
v___x_874_ = ((size_t)3ULL);
v___x_875_ = lean_usize_shift_left(v_i_863_, v___x_874_);
v_x_876_ = lean_byte_array_uget_uint64_le(v_a_859_, v___x_875_);
v___x_877_ = ((size_t)1ULL);
v___x_878_ = lean_usize_add(v_i_863_, v___x_877_);
v___x_879_ = lean_usize_add(v_q_861_, v_i_863_);
v___x_880_ = lean_uint64_shift_left(v_x_876_, v_s_862_);
v___x_881_ = 64ULL;
v___x_882_ = lean_uint64_sub(v___x_881_, v_s_862_);
v___x_883_ = lean_uint64_shift_right(v_prev_864_, v___x_882_);
v___x_884_ = lean_uint64_lor(v___x_880_, v___x_883_);
v___x_885_ = lean_usize_shift_left(v___x_879_, v___x_874_);
v___x_886_ = lean_byte_array_uset_uint64_le(v_c_865_, v___x_885_, v___x_884_);
v_i_863_ = v___x_878_;
v_prev_864_ = v_x_876_;
v_c_865_ = v___x_886_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shlLoop___redArg___boxed(lean_object* v_a_888_, lean_object* v_la_889_, lean_object* v_q_890_, lean_object* v_s_891_, lean_object* v_i_892_, lean_object* v_prev_893_, lean_object* v_c_894_){
_start:
{
size_t v_la_boxed_895_; size_t v_q_boxed_896_; uint64_t v_s_boxed_897_; size_t v_i_boxed_898_; uint64_t v_prev_boxed_899_; lean_object* v_res_900_; 
v_la_boxed_895_ = lean_unbox_usize(v_la_889_);
lean_dec(v_la_889_);
v_q_boxed_896_ = lean_unbox_usize(v_q_890_);
lean_dec(v_q_890_);
v_s_boxed_897_ = lean_unbox_uint64(v_s_891_);
lean_dec_ref(v_s_891_);
v_i_boxed_898_ = lean_unbox_usize(v_i_892_);
lean_dec(v_i_892_);
v_prev_boxed_899_ = lean_unbox_uint64(v_prev_893_);
lean_dec_ref(v_prev_893_);
v_res_900_ = l_Lean_Runtime_Big_shlLoop___redArg(v_a_888_, v_la_boxed_895_, v_q_boxed_896_, v_s_boxed_897_, v_i_boxed_898_, v_prev_boxed_899_, v_c_894_);
lean_dec_ref(v_a_888_);
return v_res_900_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shlLoop(lean_object* v_a_901_, size_t v_la_902_, size_t v_q_903_, uint64_t v_s_904_, size_t v_i_905_, lean_object* v_hla_906_, uint64_t v_prev_907_, lean_object* v_c_908_, lean_object* v_hc_909_, lean_object* v___hi_910_){
_start:
{
lean_object* v___x_911_; 
v___x_911_ = l_Lean_Runtime_Big_shlLoop___redArg(v_a_901_, v_la_902_, v_q_903_, v_s_904_, v_i_905_, v_prev_907_, v_c_908_);
return v___x_911_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shlLoop___boxed(lean_object* v_a_912_, lean_object* v_la_913_, lean_object* v_q_914_, lean_object* v_s_915_, lean_object* v_i_916_, lean_object* v_hla_917_, lean_object* v_prev_918_, lean_object* v_c_919_, lean_object* v_hc_920_, lean_object* v___hi_921_){
_start:
{
size_t v_la_boxed_922_; size_t v_q_boxed_923_; uint64_t v_s_boxed_924_; size_t v_i_boxed_925_; uint64_t v_prev_boxed_926_; lean_object* v_res_927_; 
v_la_boxed_922_ = lean_unbox_usize(v_la_913_);
lean_dec(v_la_913_);
v_q_boxed_923_ = lean_unbox_usize(v_q_914_);
lean_dec(v_q_914_);
v_s_boxed_924_ = lean_unbox_uint64(v_s_915_);
lean_dec_ref(v_s_915_);
v_i_boxed_925_ = lean_unbox_usize(v_i_916_);
lean_dec(v_i_916_);
v_prev_boxed_926_ = lean_unbox_uint64(v_prev_918_);
lean_dec_ref(v_prev_918_);
v_res_927_ = l_Lean_Runtime_Big_shlLoop(v_a_912_, v_la_boxed_922_, v_q_boxed_923_, v_s_boxed_924_, v_i_boxed_925_, v_hla_917_, v_prev_boxed_926_, v_c_919_, v_hc_920_, v___hi_921_);
lean_dec_ref(v_a_912_);
return v_res_927_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shiftLeft(lean_object* v_a_928_, size_t v_sh_929_){
_start:
{
lean_object* v___y_931_; size_t v___x_940_; size_t v_q_941_; size_t v___x_942_; size_t v___x_943_; uint64_t v_s_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___y_953_; lean_object* v___x_975_; lean_object* v___x_976_; uint8_t v___x_977_; 
v___x_940_ = ((size_t)6ULL);
v_q_941_ = lean_usize_shift_right(v_sh_929_, v___x_940_);
v___x_942_ = ((size_t)63ULL);
v___x_943_ = lean_usize_land(v_sh_929_, v___x_942_);
v_s_944_ = lean_usize_to_uint64(v___x_943_);
v___x_945_ = l_Lean_Runtime_Big_BigNat_n(v_a_928_);
v___x_946_ = lean_usize_to_nat(v_q_941_);
v___x_947_ = lean_nat_add(v___x_945_, v___x_946_);
lean_dec(v___x_946_);
lean_dec(v___x_945_);
v___x_948_ = lean_unsigned_to_nat(1u);
v___x_949_ = lean_nat_add(v___x_947_, v___x_948_);
lean_dec(v___x_947_);
v___x_950_ = lean_unsigned_to_nat(8u);
v___x_951_ = lean_nat_mul(v___x_949_, v___x_950_);
lean_dec(v___x_949_);
v___x_975_ = l_System_Platform_numBits;
v___x_976_ = lean_unsigned_to_nat(64u);
v___x_977_ = lean_nat_dec_eq(v___x_975_, v___x_976_);
if (v___x_977_ == 0)
{
lean_object* v___x_978_; 
v___x_978_ = lean_unsigned_to_nat(268435456u);
v___y_953_ = v___x_978_;
goto v___jp_952_;
}
else
{
lean_object* v___x_979_; 
v___x_979_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_953_ = v___x_979_;
goto v___jp_952_;
}
v___jp_930_:
{
size_t v___x_932_; size_t v___x_933_; size_t v___x_934_; size_t v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; 
v___x_932_ = lean_sarray_size(v___y_931_);
v___x_933_ = ((size_t)3ULL);
v___x_934_ = lean_usize_shift_right(v___x_932_, v___x_933_);
v___x_935_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___y_931_, v___x_934_);
v___x_936_ = lean_usize_to_nat(v___x_935_);
v___x_937_ = lean_unsigned_to_nat(8u);
v___x_938_ = lean_nat_mul(v___x_936_, v___x_937_);
lean_dec(v___x_936_);
v___x_939_ = lean_byte_array_shrink(v___y_931_, v___x_938_);
lean_dec(v___x_938_);
return v___x_939_;
}
v___jp_952_:
{
uint8_t v___x_954_; 
v___x_954_ = lean_nat_dec_le(v___x_951_, v___y_953_);
lean_dec(v___y_953_);
lean_dec(v___x_951_);
if (v___x_954_ == 0)
{
lean_object* v___x_955_; lean_object* v___x_956_; 
v___x_955_ = lean_box(0);
v___x_956_ = lean_bignum_panic_out_of_memory(v___x_955_);
return v___x_956_;
}
else
{
size_t v___x_957_; size_t v___x_958_; size_t v___x_959_; size_t v___x_960_; size_t v___x_961_; size_t v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; uint8_t v___x_966_; lean_object* v___x_967_; lean_object* v_c_968_; uint64_t v___x_969_; uint8_t v___x_970_; 
v___x_957_ = lean_sarray_size(v_a_928_);
v___x_958_ = ((size_t)3ULL);
v___x_959_ = lean_usize_shift_right(v___x_957_, v___x_958_);
v___x_960_ = lean_usize_add(v___x_959_, v_q_941_);
v___x_961_ = ((size_t)1ULL);
v___x_962_ = lean_usize_add(v___x_960_, v___x_961_);
v___x_963_ = lean_usize_to_nat(v___x_962_);
v___x_964_ = lean_nat_mul(v___x_963_, v___x_950_);
lean_dec(v___x_963_);
v___x_965_ = lean_nat_add(v___x_964_, v___x_948_);
v___x_966_ = 0;
v___x_967_ = lean_byte_array_replicate(v___x_965_, v___x_966_);
lean_dec(v___x_965_);
v_c_968_ = lean_byte_array_shrink(v___x_967_, v___x_964_);
lean_dec(v___x_964_);
v___x_969_ = 0ULL;
v___x_970_ = lean_uint64_dec_eq(v_s_944_, v___x_969_);
if (v___x_970_ == 0)
{
size_t v___x_971_; lean_object* v___x_972_; 
v___x_971_ = ((size_t)0ULL);
v___x_972_ = l_Lean_Runtime_Big_shlLoop___redArg(v_a_928_, v___x_959_, v_q_941_, v_s_944_, v___x_971_, v___x_969_, v_c_968_);
v___y_931_ = v___x_972_;
goto v___jp_930_;
}
else
{
size_t v___x_973_; lean_object* v___x_974_; 
v___x_973_ = ((size_t)0ULL);
v___x_974_ = l_Lean_Runtime_Big_copyLoop___redArg(v_a_928_, v___x_959_, v_q_941_, v___x_973_, v_c_968_);
v___y_931_ = v___x_974_;
goto v___jp_930_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shiftLeft___boxed(lean_object* v_a_980_, lean_object* v_sh_981_){
_start:
{
size_t v_sh_boxed_982_; lean_object* v_res_983_; 
v_sh_boxed_982_ = lean_unbox_usize(v_sh_981_);
lean_dec(v_sh_981_);
v_res_983_ = l_Lean_Runtime_Big_shiftLeft(v_a_980_, v_sh_boxed_982_);
lean_dec_ref(v_a_980_);
return v_res_983_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyDown___redArg(lean_object* v_a_984_, size_t v_q_985_, size_t v_n_986_, size_t v_i_987_, lean_object* v_c_988_){
_start:
{
uint8_t v___x_989_; 
v___x_989_ = lean_usize_dec_lt(v_i_987_, v_n_986_);
if (v___x_989_ == 0)
{
return v_c_988_;
}
else
{
size_t v___x_990_; size_t v___x_991_; size_t v___x_992_; size_t v___x_993_; size_t v___x_994_; uint64_t v___x_995_; size_t v___x_996_; lean_object* v___x_997_; 
v___x_990_ = ((size_t)1ULL);
v___x_991_ = lean_usize_add(v_i_987_, v___x_990_);
v___x_992_ = lean_usize_add(v_q_985_, v_i_987_);
v___x_993_ = ((size_t)3ULL);
v___x_994_ = lean_usize_shift_left(v___x_992_, v___x_993_);
v___x_995_ = lean_byte_array_uget_uint64_le(v_a_984_, v___x_994_);
v___x_996_ = lean_usize_shift_left(v_i_987_, v___x_993_);
v___x_997_ = lean_byte_array_uset_uint64_le(v_c_988_, v___x_996_, v___x_995_);
v_i_987_ = v___x_991_;
v_c_988_ = v___x_997_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyDown___redArg___boxed(lean_object* v_a_999_, lean_object* v_q_1000_, lean_object* v_n_1001_, lean_object* v_i_1002_, lean_object* v_c_1003_){
_start:
{
size_t v_q_boxed_1004_; size_t v_n_boxed_1005_; size_t v_i_boxed_1006_; lean_object* v_res_1007_; 
v_q_boxed_1004_ = lean_unbox_usize(v_q_1000_);
lean_dec(v_q_1000_);
v_n_boxed_1005_ = lean_unbox_usize(v_n_1001_);
lean_dec(v_n_1001_);
v_i_boxed_1006_ = lean_unbox_usize(v_i_1002_);
lean_dec(v_i_1002_);
v_res_1007_ = l_Lean_Runtime_Big_copyDown___redArg(v_a_999_, v_q_boxed_1004_, v_n_boxed_1005_, v_i_boxed_1006_, v_c_1003_);
lean_dec_ref(v_a_999_);
return v_res_1007_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyDown(lean_object* v_a_1008_, size_t v_q_1009_, size_t v_n_1010_, lean_object* v_hqn_1011_, size_t v_i_1012_, lean_object* v_c_1013_, lean_object* v_hc_1014_, lean_object* v___hi_1015_){
_start:
{
lean_object* v___x_1016_; 
v___x_1016_ = l_Lean_Runtime_Big_copyDown___redArg(v_a_1008_, v_q_1009_, v_n_1010_, v_i_1012_, v_c_1013_);
return v___x_1016_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyDown___boxed(lean_object* v_a_1017_, lean_object* v_q_1018_, lean_object* v_n_1019_, lean_object* v_hqn_1020_, lean_object* v_i_1021_, lean_object* v_c_1022_, lean_object* v_hc_1023_, lean_object* v___hi_1024_){
_start:
{
size_t v_q_boxed_1025_; size_t v_n_boxed_1026_; size_t v_i_boxed_1027_; lean_object* v_res_1028_; 
v_q_boxed_1025_ = lean_unbox_usize(v_q_1018_);
lean_dec(v_q_1018_);
v_n_boxed_1026_ = lean_unbox_usize(v_n_1019_);
lean_dec(v_n_1019_);
v_i_boxed_1027_ = lean_unbox_usize(v_i_1021_);
lean_dec(v_i_1021_);
v_res_1028_ = l_Lean_Runtime_Big_copyDown(v_a_1017_, v_q_boxed_1025_, v_n_boxed_1026_, v_hqn_1020_, v_i_boxed_1027_, v_c_1022_, v_hc_1023_, v___hi_1024_);
lean_dec_ref(v_a_1017_);
return v_res_1028_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shrLoop___redArg(lean_object* v_a_1029_, size_t v_q_1030_, size_t v_n_1031_, uint64_t v_s_1032_, size_t v_i_1033_, lean_object* v_c_1034_){
_start:
{
uint8_t v___x_1035_; 
v___x_1035_ = lean_usize_dec_lt(v_i_1033_, v_n_1031_);
if (v___x_1035_ == 0)
{
return v_c_1034_;
}
else
{
size_t v___x_1036_; size_t v___x_1037_; size_t v___x_1038_; uint64_t v_x_1039_; size_t v___x_1040_; size_t v___x_1041_; uint64_t v___y_1043_; uint8_t v___x_1052_; 
v___x_1036_ = lean_usize_add(v_q_1030_, v_i_1033_);
v___x_1037_ = ((size_t)3ULL);
v___x_1038_ = lean_usize_shift_left(v___x_1036_, v___x_1037_);
v_x_1039_ = lean_byte_array_uget_uint64_le(v_a_1029_, v___x_1038_);
v___x_1040_ = ((size_t)1ULL);
v___x_1041_ = lean_usize_add(v_i_1033_, v___x_1040_);
v___x_1052_ = lean_usize_dec_lt(v___x_1041_, v_n_1031_);
if (v___x_1052_ == 0)
{
uint64_t v___x_1053_; 
v___x_1053_ = 0ULL;
v___y_1043_ = v___x_1053_;
goto v___jp_1042_;
}
else
{
size_t v___x_1054_; size_t v___x_1055_; uint64_t v___x_1056_; 
v___x_1054_ = lean_usize_add(v___x_1036_, v___x_1040_);
v___x_1055_ = lean_usize_shift_left(v___x_1054_, v___x_1037_);
v___x_1056_ = lean_byte_array_uget_uint64_le(v_a_1029_, v___x_1055_);
v___y_1043_ = v___x_1056_;
goto v___jp_1042_;
}
v___jp_1042_:
{
uint64_t v___x_1044_; uint64_t v___x_1045_; uint64_t v___x_1046_; uint64_t v___x_1047_; uint64_t v___x_1048_; size_t v___x_1049_; lean_object* v___x_1050_; 
v___x_1044_ = lean_uint64_shift_right(v_x_1039_, v_s_1032_);
v___x_1045_ = 64ULL;
v___x_1046_ = lean_uint64_sub(v___x_1045_, v_s_1032_);
v___x_1047_ = lean_uint64_shift_left(v___y_1043_, v___x_1046_);
v___x_1048_ = lean_uint64_lor(v___x_1044_, v___x_1047_);
v___x_1049_ = lean_usize_shift_left(v_i_1033_, v___x_1037_);
v___x_1050_ = lean_byte_array_uset_uint64_le(v_c_1034_, v___x_1049_, v___x_1048_);
v_i_1033_ = v___x_1041_;
v_c_1034_ = v___x_1050_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shrLoop___redArg___boxed(lean_object* v_a_1057_, lean_object* v_q_1058_, lean_object* v_n_1059_, lean_object* v_s_1060_, lean_object* v_i_1061_, lean_object* v_c_1062_){
_start:
{
size_t v_q_boxed_1063_; size_t v_n_boxed_1064_; uint64_t v_s_boxed_1065_; size_t v_i_boxed_1066_; lean_object* v_res_1067_; 
v_q_boxed_1063_ = lean_unbox_usize(v_q_1058_);
lean_dec(v_q_1058_);
v_n_boxed_1064_ = lean_unbox_usize(v_n_1059_);
lean_dec(v_n_1059_);
v_s_boxed_1065_ = lean_unbox_uint64(v_s_1060_);
lean_dec_ref(v_s_1060_);
v_i_boxed_1066_ = lean_unbox_usize(v_i_1061_);
lean_dec(v_i_1061_);
v_res_1067_ = l_Lean_Runtime_Big_shrLoop___redArg(v_a_1057_, v_q_boxed_1063_, v_n_boxed_1064_, v_s_boxed_1065_, v_i_boxed_1066_, v_c_1062_);
lean_dec_ref(v_a_1057_);
return v_res_1067_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shrLoop(lean_object* v_a_1068_, size_t v_q_1069_, size_t v_n_1070_, uint64_t v_s_1071_, lean_object* v_hqn_1072_, size_t v_i_1073_, lean_object* v_c_1074_, lean_object* v_hc_1075_, lean_object* v___hi_1076_){
_start:
{
lean_object* v___x_1077_; 
v___x_1077_ = l_Lean_Runtime_Big_shrLoop___redArg(v_a_1068_, v_q_1069_, v_n_1070_, v_s_1071_, v_i_1073_, v_c_1074_);
return v___x_1077_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shrLoop___boxed(lean_object* v_a_1078_, lean_object* v_q_1079_, lean_object* v_n_1080_, lean_object* v_s_1081_, lean_object* v_hqn_1082_, lean_object* v_i_1083_, lean_object* v_c_1084_, lean_object* v_hc_1085_, lean_object* v___hi_1086_){
_start:
{
size_t v_q_boxed_1087_; size_t v_n_boxed_1088_; uint64_t v_s_boxed_1089_; size_t v_i_boxed_1090_; lean_object* v_res_1091_; 
v_q_boxed_1087_ = lean_unbox_usize(v_q_1079_);
lean_dec(v_q_1079_);
v_n_boxed_1088_ = lean_unbox_usize(v_n_1080_);
lean_dec(v_n_1080_);
v_s_boxed_1089_ = lean_unbox_uint64(v_s_1081_);
lean_dec_ref(v_s_1081_);
v_i_boxed_1090_ = lean_unbox_usize(v_i_1083_);
lean_dec(v_i_1083_);
v_res_1091_ = l_Lean_Runtime_Big_shrLoop(v_a_1078_, v_q_boxed_1087_, v_n_boxed_1088_, v_s_boxed_1089_, v_hqn_1082_, v_i_boxed_1090_, v_c_1084_, v_hc_1085_, v___hi_1086_);
lean_dec_ref(v_a_1078_);
return v_res_1091_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shiftRight(lean_object* v_a_1092_, size_t v_sh_1093_){
_start:
{
lean_object* v___y_1095_; size_t v___x_1104_; size_t v_q_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; uint8_t v___x_1108_; 
v___x_1104_ = ((size_t)6ULL);
v_q_1105_ = lean_usize_shift_right(v_sh_1093_, v___x_1104_);
v___x_1106_ = lean_usize_to_nat(v_q_1105_);
v___x_1107_ = l_Lean_Runtime_Big_BigNat_n(v_a_1092_);
v___x_1108_ = lean_nat_dec_lt(v___x_1106_, v___x_1107_);
lean_dec(v___x_1107_);
lean_dec(v___x_1106_);
if (v___x_1108_ == 0)
{
lean_object* v___x_1109_; uint8_t v___x_1110_; lean_object* v___x_1111_; 
v___x_1109_ = lean_unsigned_to_nat(0u);
v___x_1110_ = 0;
v___x_1111_ = lean_byte_array_replicate(v___x_1109_, v___x_1110_);
return v___x_1111_;
}
else
{
size_t v___x_1112_; size_t v___x_1113_; uint64_t v_s_1114_; size_t v___x_1115_; size_t v___x_1116_; size_t v___x_1117_; size_t v_n_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; uint8_t v___x_1124_; lean_object* v___x_1125_; lean_object* v_c_1126_; uint64_t v___x_1127_; uint8_t v___x_1128_; 
v___x_1112_ = ((size_t)63ULL);
v___x_1113_ = lean_usize_land(v_sh_1093_, v___x_1112_);
v_s_1114_ = lean_usize_to_uint64(v___x_1113_);
v___x_1115_ = lean_sarray_size(v_a_1092_);
v___x_1116_ = ((size_t)3ULL);
v___x_1117_ = lean_usize_shift_right(v___x_1115_, v___x_1116_);
v_n_1118_ = lean_usize_sub(v___x_1117_, v_q_1105_);
v___x_1119_ = lean_usize_to_nat(v_n_1118_);
v___x_1120_ = lean_unsigned_to_nat(8u);
v___x_1121_ = lean_nat_mul(v___x_1119_, v___x_1120_);
lean_dec(v___x_1119_);
v___x_1122_ = lean_unsigned_to_nat(1u);
v___x_1123_ = lean_nat_add(v___x_1121_, v___x_1122_);
v___x_1124_ = 0;
v___x_1125_ = lean_byte_array_replicate(v___x_1123_, v___x_1124_);
lean_dec(v___x_1123_);
v_c_1126_ = lean_byte_array_shrink(v___x_1125_, v___x_1121_);
lean_dec(v___x_1121_);
v___x_1127_ = 0ULL;
v___x_1128_ = lean_uint64_dec_eq(v_s_1114_, v___x_1127_);
if (v___x_1128_ == 0)
{
size_t v___x_1129_; lean_object* v___x_1130_; 
v___x_1129_ = ((size_t)0ULL);
v___x_1130_ = l_Lean_Runtime_Big_shrLoop___redArg(v_a_1092_, v_q_1105_, v_n_1118_, v_s_1114_, v___x_1129_, v_c_1126_);
v___y_1095_ = v___x_1130_;
goto v___jp_1094_;
}
else
{
size_t v___x_1131_; lean_object* v___x_1132_; 
v___x_1131_ = ((size_t)0ULL);
v___x_1132_ = l_Lean_Runtime_Big_copyDown___redArg(v_a_1092_, v_q_1105_, v_n_1118_, v___x_1131_, v_c_1126_);
v___y_1095_ = v___x_1132_;
goto v___jp_1094_;
}
}
v___jp_1094_:
{
size_t v___x_1096_; size_t v___x_1097_; size_t v___x_1098_; size_t v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; 
v___x_1096_ = lean_sarray_size(v___y_1095_);
v___x_1097_ = ((size_t)3ULL);
v___x_1098_ = lean_usize_shift_right(v___x_1096_, v___x_1097_);
v___x_1099_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___y_1095_, v___x_1098_);
v___x_1100_ = lean_usize_to_nat(v___x_1099_);
v___x_1101_ = lean_unsigned_to_nat(8u);
v___x_1102_ = lean_nat_mul(v___x_1100_, v___x_1101_);
lean_dec(v___x_1100_);
v___x_1103_ = lean_byte_array_shrink(v___y_1095_, v___x_1102_);
lean_dec(v___x_1102_);
return v___x_1103_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shiftRight___boxed(lean_object* v_a_1133_, lean_object* v_sh_1134_){
_start:
{
size_t v_sh_boxed_1135_; lean_object* v_res_1136_; 
v_sh_boxed_1135_ = lean_unbox_usize(v_sh_1134_);
lean_dec(v_sh_1134_);
v_res_1136_ = l_Lean_Runtime_Big_shiftRight(v_a_1133_, v_sh_boxed_1135_);
lean_dec_ref(v_a_1133_);
return v_res_1136_;
}
}
LEAN_EXPORT uint64_t l_Lean_Runtime_Big_getOr0(lean_object* v_a_1137_, size_t v_i_1138_){
_start:
{
size_t v___x_1139_; size_t v___x_1140_; size_t v___x_1141_; uint8_t v___x_1142_; 
v___x_1139_ = lean_sarray_size(v_a_1137_);
v___x_1140_ = ((size_t)3ULL);
v___x_1141_ = lean_usize_shift_right(v___x_1139_, v___x_1140_);
v___x_1142_ = lean_usize_dec_lt(v_i_1138_, v___x_1141_);
if (v___x_1142_ == 0)
{
uint64_t v___x_1143_; 
v___x_1143_ = 0ULL;
return v___x_1143_;
}
else
{
size_t v___x_1144_; uint64_t v___x_1145_; 
v___x_1144_ = lean_usize_shift_left(v_i_1138_, v___x_1140_);
v___x_1145_ = lean_byte_array_uget_uint64_le(v_a_1137_, v___x_1144_);
return v___x_1145_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_getOr0___boxed(lean_object* v_a_1146_, lean_object* v_i_1147_){
_start:
{
size_t v_i_boxed_1148_; uint64_t v_res_1149_; lean_object* v_r_1150_; 
v_i_boxed_1148_ = lean_unbox_usize(v_i_1147_);
lean_dec(v_i_1147_);
v_res_1149_ = l_Lean_Runtime_Big_getOr0(v_a_1146_, v_i_boxed_1148_);
lean_dec_ref(v_a_1146_);
v_r_1150_ = lean_box_uint64(v_res_1149_);
return v_r_1150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___redArg(lean_object* v_f_1151_, lean_object* v_a_1152_, lean_object* v_b_1153_, size_t v_n_1154_, size_t v_i_1155_, lean_object* v_c_1156_){
_start:
{
uint8_t v___x_1157_; 
v___x_1157_ = lean_usize_dec_lt(v_i_1155_, v_n_1154_);
if (v___x_1157_ == 0)
{
lean_dec_ref(v_f_1151_);
return v_c_1156_;
}
else
{
size_t v___x_1158_; size_t v___x_1159_; uint64_t v___y_1161_; uint64_t v___y_1162_; uint64_t v___y_1172_; size_t v___x_1180_; size_t v___x_1181_; size_t v___x_1182_; uint8_t v___x_1183_; 
v___x_1158_ = ((size_t)1ULL);
v___x_1159_ = lean_usize_add(v_i_1155_, v___x_1158_);
v___x_1180_ = lean_sarray_size(v_a_1152_);
v___x_1181_ = ((size_t)3ULL);
v___x_1182_ = lean_usize_shift_right(v___x_1180_, v___x_1181_);
v___x_1183_ = lean_usize_dec_lt(v_i_1155_, v___x_1182_);
if (v___x_1183_ == 0)
{
uint64_t v___x_1184_; 
v___x_1184_ = 0ULL;
v___y_1172_ = v___x_1184_;
goto v___jp_1171_;
}
else
{
size_t v___x_1185_; uint64_t v___x_1186_; 
v___x_1185_ = lean_usize_shift_left(v_i_1155_, v___x_1181_);
v___x_1186_ = lean_byte_array_uget_uint64_le(v_a_1152_, v___x_1185_);
v___y_1172_ = v___x_1186_;
goto v___jp_1171_;
}
v___jp_1160_:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; size_t v___x_1166_; size_t v___x_1167_; uint64_t v___x_1168_; lean_object* v___x_1169_; 
v___x_1163_ = lean_box_uint64(v___y_1161_);
v___x_1164_ = lean_box_uint64(v___y_1162_);
lean_inc_ref(v_f_1151_);
v___x_1165_ = lean_apply_2(v_f_1151_, v___x_1163_, v___x_1164_);
v___x_1166_ = ((size_t)3ULL);
v___x_1167_ = lean_usize_shift_left(v_i_1155_, v___x_1166_);
v___x_1168_ = lean_unbox_uint64(v___x_1165_);
lean_dec_ref(v___x_1165_);
v___x_1169_ = lean_byte_array_uset_uint64_le(v_c_1156_, v___x_1167_, v___x_1168_);
v_i_1155_ = v___x_1159_;
v_c_1156_ = v___x_1169_;
goto _start;
}
v___jp_1171_:
{
size_t v___x_1173_; size_t v___x_1174_; size_t v___x_1175_; uint8_t v___x_1176_; 
v___x_1173_ = lean_sarray_size(v_b_1153_);
v___x_1174_ = ((size_t)3ULL);
v___x_1175_ = lean_usize_shift_right(v___x_1173_, v___x_1174_);
v___x_1176_ = lean_usize_dec_lt(v_i_1155_, v___x_1175_);
if (v___x_1176_ == 0)
{
uint64_t v___x_1177_; 
v___x_1177_ = 0ULL;
v___y_1161_ = v___y_1172_;
v___y_1162_ = v___x_1177_;
goto v___jp_1160_;
}
else
{
size_t v___x_1178_; uint64_t v___x_1179_; 
v___x_1178_ = lean_usize_shift_left(v_i_1155_, v___x_1174_);
v___x_1179_ = lean_byte_array_uget_uint64_le(v_b_1153_, v___x_1178_);
v___y_1161_ = v___y_1172_;
v___y_1162_ = v___x_1179_;
goto v___jp_1160_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___redArg___boxed(lean_object* v_f_1187_, lean_object* v_a_1188_, lean_object* v_b_1189_, lean_object* v_n_1190_, lean_object* v_i_1191_, lean_object* v_c_1192_){
_start:
{
size_t v_n_boxed_1193_; size_t v_i_boxed_1194_; lean_object* v_res_1195_; 
v_n_boxed_1193_ = lean_unbox_usize(v_n_1190_);
lean_dec(v_n_1190_);
v_i_boxed_1194_ = lean_unbox_usize(v_i_1191_);
lean_dec(v_i_1191_);
v_res_1195_ = l_Lean_Runtime_Big_zipLoop___redArg(v_f_1187_, v_a_1188_, v_b_1189_, v_n_boxed_1193_, v_i_boxed_1194_, v_c_1192_);
lean_dec_ref(v_b_1189_);
lean_dec_ref(v_a_1188_);
return v_res_1195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop(lean_object* v_f_1196_, lean_object* v_a_1197_, lean_object* v_b_1198_, size_t v_n_1199_, size_t v_i_1200_, lean_object* v_c_1201_, lean_object* v_hc_1202_, lean_object* v___hi_1203_){
_start:
{
lean_object* v___x_1204_; 
v___x_1204_ = l_Lean_Runtime_Big_zipLoop___redArg(v_f_1196_, v_a_1197_, v_b_1198_, v_n_1199_, v_i_1200_, v_c_1201_);
return v___x_1204_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___boxed(lean_object* v_f_1205_, lean_object* v_a_1206_, lean_object* v_b_1207_, lean_object* v_n_1208_, lean_object* v_i_1209_, lean_object* v_c_1210_, lean_object* v_hc_1211_, lean_object* v___hi_1212_){
_start:
{
size_t v_n_boxed_1213_; size_t v_i_boxed_1214_; lean_object* v_res_1215_; 
v_n_boxed_1213_ = lean_unbox_usize(v_n_1208_);
lean_dec(v_n_1208_);
v_i_boxed_1214_ = lean_unbox_usize(v_i_1209_);
lean_dec(v_i_1209_);
v_res_1215_ = l_Lean_Runtime_Big_zipLoop(v_f_1205_, v_a_1206_, v_b_1207_, v_n_boxed_1213_, v_i_boxed_1214_, v_c_1210_, v_hc_1211_, v___hi_1212_);
lean_dec_ref(v_b_1207_);
lean_dec_ref(v_a_1206_);
return v_res_1215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipWith___redArg(lean_object* v_f_1216_, lean_object* v_a_1217_, lean_object* v_b_1218_, size_t v_n_1219_){
_start:
{
size_t v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; uint8_t v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; 
v___x_1220_ = ((size_t)0ULL);
v___x_1221_ = lean_usize_to_nat(v_n_1219_);
v___x_1222_ = lean_unsigned_to_nat(8u);
v___x_1223_ = lean_nat_mul(v___x_1221_, v___x_1222_);
lean_dec(v___x_1221_);
v___x_1224_ = lean_unsigned_to_nat(1u);
v___x_1225_ = lean_nat_add(v___x_1223_, v___x_1224_);
v___x_1226_ = 0;
v___x_1227_ = lean_byte_array_replicate(v___x_1225_, v___x_1226_);
lean_dec(v___x_1225_);
v___x_1228_ = lean_byte_array_shrink(v___x_1227_, v___x_1223_);
lean_dec(v___x_1223_);
v___x_1229_ = l_Lean_Runtime_Big_zipLoop___redArg(v_f_1216_, v_a_1217_, v_b_1218_, v_n_1219_, v___x_1220_, v___x_1228_);
return v___x_1229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipWith___redArg___boxed(lean_object* v_f_1230_, lean_object* v_a_1231_, lean_object* v_b_1232_, lean_object* v_n_1233_){
_start:
{
size_t v_n_boxed_1234_; lean_object* v_res_1235_; 
v_n_boxed_1234_ = lean_unbox_usize(v_n_1233_);
lean_dec(v_n_1233_);
v_res_1235_ = l_Lean_Runtime_Big_zipWith___redArg(v_f_1230_, v_a_1231_, v_b_1232_, v_n_boxed_1234_);
lean_dec_ref(v_b_1232_);
lean_dec_ref(v_a_1231_);
return v_res_1235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipWith(lean_object* v_f_1236_, lean_object* v_a_1237_, lean_object* v_b_1238_, size_t v_n_1239_, lean_object* v_hn_1240_){
_start:
{
size_t v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; uint8_t v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; 
v___x_1241_ = ((size_t)0ULL);
v___x_1242_ = lean_usize_to_nat(v_n_1239_);
v___x_1243_ = lean_unsigned_to_nat(8u);
v___x_1244_ = lean_nat_mul(v___x_1242_, v___x_1243_);
lean_dec(v___x_1242_);
v___x_1245_ = lean_unsigned_to_nat(1u);
v___x_1246_ = lean_nat_add(v___x_1244_, v___x_1245_);
v___x_1247_ = 0;
v___x_1248_ = lean_byte_array_replicate(v___x_1246_, v___x_1247_);
lean_dec(v___x_1246_);
v___x_1249_ = lean_byte_array_shrink(v___x_1248_, v___x_1244_);
lean_dec(v___x_1244_);
v___x_1250_ = l_Lean_Runtime_Big_zipLoop___redArg(v_f_1236_, v_a_1237_, v_b_1238_, v_n_1239_, v___x_1241_, v___x_1249_);
return v___x_1250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipWith___boxed(lean_object* v_f_1251_, lean_object* v_a_1252_, lean_object* v_b_1253_, lean_object* v_n_1254_, lean_object* v_hn_1255_){
_start:
{
size_t v_n_boxed_1256_; lean_object* v_res_1257_; 
v_n_boxed_1256_ = lean_unbox_usize(v_n_1254_);
lean_dec(v_n_1254_);
v_res_1257_ = l_Lean_Runtime_Big_zipWith(v_f_1251_, v_a_1252_, v_b_1253_, v_n_boxed_1256_, v_hn_1255_);
lean_dec_ref(v_b_1253_);
lean_dec_ref(v_a_1252_);
return v_res_1257_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0___redArg(lean_object* v_a_1258_, lean_object* v_b_1259_, size_t v_n_1260_, size_t v_i_1261_, lean_object* v_c_1262_){
_start:
{
uint8_t v___x_1263_; 
v___x_1263_ = lean_usize_dec_lt(v_i_1261_, v_n_1260_);
if (v___x_1263_ == 0)
{
return v_c_1262_;
}
else
{
size_t v___x_1264_; size_t v___x_1265_; uint64_t v___y_1267_; uint64_t v___y_1268_; uint64_t v___y_1275_; size_t v___x_1283_; size_t v___x_1284_; size_t v___x_1285_; uint8_t v___x_1286_; 
v___x_1264_ = ((size_t)1ULL);
v___x_1265_ = lean_usize_add(v_i_1261_, v___x_1264_);
v___x_1283_ = lean_sarray_size(v_a_1258_);
v___x_1284_ = ((size_t)3ULL);
v___x_1285_ = lean_usize_shift_right(v___x_1283_, v___x_1284_);
v___x_1286_ = lean_usize_dec_lt(v_i_1261_, v___x_1285_);
if (v___x_1286_ == 0)
{
uint64_t v___x_1287_; 
v___x_1287_ = 0ULL;
v___y_1275_ = v___x_1287_;
goto v___jp_1274_;
}
else
{
size_t v___x_1288_; uint64_t v___x_1289_; 
v___x_1288_ = lean_usize_shift_left(v_i_1261_, v___x_1284_);
v___x_1289_ = lean_byte_array_uget_uint64_le(v_a_1258_, v___x_1288_);
v___y_1275_ = v___x_1289_;
goto v___jp_1274_;
}
v___jp_1266_:
{
uint64_t v___x_1269_; size_t v___x_1270_; size_t v___x_1271_; lean_object* v___x_1272_; 
v___x_1269_ = lean_uint64_land(v___y_1267_, v___y_1268_);
v___x_1270_ = ((size_t)3ULL);
v___x_1271_ = lean_usize_shift_left(v_i_1261_, v___x_1270_);
v___x_1272_ = lean_byte_array_uset_uint64_le(v_c_1262_, v___x_1271_, v___x_1269_);
v_i_1261_ = v___x_1265_;
v_c_1262_ = v___x_1272_;
goto _start;
}
v___jp_1274_:
{
size_t v___x_1276_; size_t v___x_1277_; size_t v___x_1278_; uint8_t v___x_1279_; 
v___x_1276_ = lean_sarray_size(v_b_1259_);
v___x_1277_ = ((size_t)3ULL);
v___x_1278_ = lean_usize_shift_right(v___x_1276_, v___x_1277_);
v___x_1279_ = lean_usize_dec_lt(v_i_1261_, v___x_1278_);
if (v___x_1279_ == 0)
{
uint64_t v___x_1280_; 
v___x_1280_ = 0ULL;
v___y_1267_ = v___y_1275_;
v___y_1268_ = v___x_1280_;
goto v___jp_1266_;
}
else
{
size_t v___x_1281_; uint64_t v___x_1282_; 
v___x_1281_ = lean_usize_shift_left(v_i_1261_, v___x_1277_);
v___x_1282_ = lean_byte_array_uget_uint64_le(v_b_1259_, v___x_1281_);
v___y_1267_ = v___y_1275_;
v___y_1268_ = v___x_1282_;
goto v___jp_1266_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0___redArg___boxed(lean_object* v_a_1290_, lean_object* v_b_1291_, lean_object* v_n_1292_, lean_object* v_i_1293_, lean_object* v_c_1294_){
_start:
{
size_t v_n_boxed_1295_; size_t v_i_boxed_1296_; lean_object* v_res_1297_; 
v_n_boxed_1295_ = lean_unbox_usize(v_n_1292_);
lean_dec(v_n_1292_);
v_i_boxed_1296_ = lean_unbox_usize(v_i_1293_);
lean_dec(v_i_1293_);
v_res_1297_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0___redArg(v_a_1290_, v_b_1291_, v_n_boxed_1295_, v_i_boxed_1296_, v_c_1294_);
lean_dec_ref(v_b_1291_);
lean_dec_ref(v_a_1290_);
return v_res_1297_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_land(lean_object* v_a_1298_, lean_object* v_b_1299_){
_start:
{
size_t v___y_1301_; size_t v___x_1319_; size_t v___x_1320_; size_t v___x_1321_; size_t v___x_1322_; size_t v___x_1323_; uint8_t v___x_1324_; 
v___x_1319_ = lean_sarray_size(v_a_1298_);
v___x_1320_ = ((size_t)3ULL);
v___x_1321_ = lean_usize_shift_right(v___x_1319_, v___x_1320_);
v___x_1322_ = lean_sarray_size(v_b_1299_);
v___x_1323_ = lean_usize_shift_right(v___x_1322_, v___x_1320_);
v___x_1324_ = lean_usize_dec_le(v___x_1321_, v___x_1323_);
if (v___x_1324_ == 0)
{
v___y_1301_ = v___x_1323_;
goto v___jp_1300_;
}
else
{
v___y_1301_ = v___x_1321_;
goto v___jp_1300_;
}
v___jp_1300_:
{
size_t v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; uint8_t v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; size_t v___x_1312_; size_t v___x_1313_; size_t v___x_1314_; size_t v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; 
v___x_1302_ = ((size_t)0ULL);
v___x_1303_ = lean_usize_to_nat(v___y_1301_);
v___x_1304_ = lean_unsigned_to_nat(8u);
v___x_1305_ = lean_nat_mul(v___x_1303_, v___x_1304_);
lean_dec(v___x_1303_);
v___x_1306_ = lean_unsigned_to_nat(1u);
v___x_1307_ = lean_nat_add(v___x_1305_, v___x_1306_);
v___x_1308_ = 0;
v___x_1309_ = lean_byte_array_replicate(v___x_1307_, v___x_1308_);
lean_dec(v___x_1307_);
v___x_1310_ = lean_byte_array_shrink(v___x_1309_, v___x_1305_);
lean_dec(v___x_1305_);
v___x_1311_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0___redArg(v_a_1298_, v_b_1299_, v___y_1301_, v___x_1302_, v___x_1310_);
v___x_1312_ = lean_sarray_size(v___x_1311_);
v___x_1313_ = ((size_t)3ULL);
v___x_1314_ = lean_usize_shift_right(v___x_1312_, v___x_1313_);
v___x_1315_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___x_1311_, v___x_1314_);
v___x_1316_ = lean_usize_to_nat(v___x_1315_);
v___x_1317_ = lean_nat_mul(v___x_1316_, v___x_1304_);
lean_dec(v___x_1316_);
v___x_1318_ = lean_byte_array_shrink(v___x_1311_, v___x_1317_);
lean_dec(v___x_1317_);
return v___x_1318_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_land___boxed(lean_object* v_a_1325_, lean_object* v_b_1326_){
_start:
{
lean_object* v_res_1327_; 
v_res_1327_ = l_Lean_Runtime_Big_land(v_a_1325_, v_b_1326_);
lean_dec_ref(v_b_1326_);
lean_dec_ref(v_a_1325_);
return v_res_1327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0(lean_object* v_a_1328_, lean_object* v_b_1329_, size_t v_n_1330_, size_t v_i_1331_, lean_object* v_c_1332_, lean_object* v_hc_1333_, lean_object* v___hi_1334_){
_start:
{
lean_object* v___x_1335_; 
v___x_1335_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0___redArg(v_a_1328_, v_b_1329_, v_n_1330_, v_i_1331_, v_c_1332_);
return v___x_1335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0___boxed(lean_object* v_a_1336_, lean_object* v_b_1337_, lean_object* v_n_1338_, lean_object* v_i_1339_, lean_object* v_c_1340_, lean_object* v_hc_1341_, lean_object* v___hi_1342_){
_start:
{
size_t v_n_boxed_1343_; size_t v_i_boxed_1344_; lean_object* v_res_1345_; 
v_n_boxed_1343_ = lean_unbox_usize(v_n_1338_);
lean_dec(v_n_1338_);
v_i_boxed_1344_ = lean_unbox_usize(v_i_1339_);
lean_dec(v_i_1339_);
v_res_1345_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0(v_a_1336_, v_b_1337_, v_n_boxed_1343_, v_i_boxed_1344_, v_c_1340_, v_hc_1341_, v___hi_1342_);
lean_dec_ref(v_b_1337_);
lean_dec_ref(v_a_1336_);
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0___redArg(lean_object* v_a_1346_, lean_object* v_b_1347_, size_t v_n_1348_, size_t v_i_1349_, lean_object* v_c_1350_){
_start:
{
uint8_t v___x_1351_; 
v___x_1351_ = lean_usize_dec_lt(v_i_1349_, v_n_1348_);
if (v___x_1351_ == 0)
{
return v_c_1350_;
}
else
{
size_t v___x_1352_; size_t v___x_1353_; uint64_t v___y_1355_; uint64_t v___y_1356_; uint64_t v___y_1363_; size_t v___x_1371_; size_t v___x_1372_; size_t v___x_1373_; uint8_t v___x_1374_; 
v___x_1352_ = ((size_t)1ULL);
v___x_1353_ = lean_usize_add(v_i_1349_, v___x_1352_);
v___x_1371_ = lean_sarray_size(v_a_1346_);
v___x_1372_ = ((size_t)3ULL);
v___x_1373_ = lean_usize_shift_right(v___x_1371_, v___x_1372_);
v___x_1374_ = lean_usize_dec_lt(v_i_1349_, v___x_1373_);
if (v___x_1374_ == 0)
{
uint64_t v___x_1375_; 
v___x_1375_ = 0ULL;
v___y_1363_ = v___x_1375_;
goto v___jp_1362_;
}
else
{
size_t v___x_1376_; uint64_t v___x_1377_; 
v___x_1376_ = lean_usize_shift_left(v_i_1349_, v___x_1372_);
v___x_1377_ = lean_byte_array_uget_uint64_le(v_a_1346_, v___x_1376_);
v___y_1363_ = v___x_1377_;
goto v___jp_1362_;
}
v___jp_1354_:
{
uint64_t v___x_1357_; size_t v___x_1358_; size_t v___x_1359_; lean_object* v___x_1360_; 
v___x_1357_ = lean_uint64_lor(v___y_1355_, v___y_1356_);
v___x_1358_ = ((size_t)3ULL);
v___x_1359_ = lean_usize_shift_left(v_i_1349_, v___x_1358_);
v___x_1360_ = lean_byte_array_uset_uint64_le(v_c_1350_, v___x_1359_, v___x_1357_);
v_i_1349_ = v___x_1353_;
v_c_1350_ = v___x_1360_;
goto _start;
}
v___jp_1362_:
{
size_t v___x_1364_; size_t v___x_1365_; size_t v___x_1366_; uint8_t v___x_1367_; 
v___x_1364_ = lean_sarray_size(v_b_1347_);
v___x_1365_ = ((size_t)3ULL);
v___x_1366_ = lean_usize_shift_right(v___x_1364_, v___x_1365_);
v___x_1367_ = lean_usize_dec_lt(v_i_1349_, v___x_1366_);
if (v___x_1367_ == 0)
{
uint64_t v___x_1368_; 
v___x_1368_ = 0ULL;
v___y_1355_ = v___y_1363_;
v___y_1356_ = v___x_1368_;
goto v___jp_1354_;
}
else
{
size_t v___x_1369_; uint64_t v___x_1370_; 
v___x_1369_ = lean_usize_shift_left(v_i_1349_, v___x_1365_);
v___x_1370_ = lean_byte_array_uget_uint64_le(v_b_1347_, v___x_1369_);
v___y_1355_ = v___y_1363_;
v___y_1356_ = v___x_1370_;
goto v___jp_1354_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0___redArg___boxed(lean_object* v_a_1378_, lean_object* v_b_1379_, lean_object* v_n_1380_, lean_object* v_i_1381_, lean_object* v_c_1382_){
_start:
{
size_t v_n_boxed_1383_; size_t v_i_boxed_1384_; lean_object* v_res_1385_; 
v_n_boxed_1383_ = lean_unbox_usize(v_n_1380_);
lean_dec(v_n_1380_);
v_i_boxed_1384_ = lean_unbox_usize(v_i_1381_);
lean_dec(v_i_1381_);
v_res_1385_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0___redArg(v_a_1378_, v_b_1379_, v_n_boxed_1383_, v_i_boxed_1384_, v_c_1382_);
lean_dec_ref(v_b_1379_);
lean_dec_ref(v_a_1378_);
return v_res_1385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_lor(lean_object* v_a_1386_, lean_object* v_b_1387_){
_start:
{
size_t v___y_1389_; size_t v___x_1400_; size_t v___x_1401_; size_t v___x_1402_; size_t v___x_1403_; size_t v___x_1404_; uint8_t v___x_1405_; 
v___x_1400_ = lean_sarray_size(v_a_1386_);
v___x_1401_ = ((size_t)3ULL);
v___x_1402_ = lean_usize_shift_right(v___x_1400_, v___x_1401_);
v___x_1403_ = lean_sarray_size(v_b_1387_);
v___x_1404_ = lean_usize_shift_right(v___x_1403_, v___x_1401_);
v___x_1405_ = lean_usize_dec_le(v___x_1402_, v___x_1404_);
if (v___x_1405_ == 0)
{
v___y_1389_ = v___x_1402_;
goto v___jp_1388_;
}
else
{
v___y_1389_ = v___x_1404_;
goto v___jp_1388_;
}
v___jp_1388_:
{
size_t v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; uint8_t v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; 
v___x_1390_ = ((size_t)0ULL);
v___x_1391_ = lean_usize_to_nat(v___y_1389_);
v___x_1392_ = lean_unsigned_to_nat(8u);
v___x_1393_ = lean_nat_mul(v___x_1391_, v___x_1392_);
lean_dec(v___x_1391_);
v___x_1394_ = lean_unsigned_to_nat(1u);
v___x_1395_ = lean_nat_add(v___x_1393_, v___x_1394_);
v___x_1396_ = 0;
v___x_1397_ = lean_byte_array_replicate(v___x_1395_, v___x_1396_);
lean_dec(v___x_1395_);
v___x_1398_ = lean_byte_array_shrink(v___x_1397_, v___x_1393_);
lean_dec(v___x_1393_);
v___x_1399_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0___redArg(v_a_1386_, v_b_1387_, v___y_1389_, v___x_1390_, v___x_1398_);
return v___x_1399_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_lor___boxed(lean_object* v_a_1406_, lean_object* v_b_1407_){
_start:
{
lean_object* v_res_1408_; 
v_res_1408_ = l_Lean_Runtime_Big_lor(v_a_1406_, v_b_1407_);
lean_dec_ref(v_b_1407_);
lean_dec_ref(v_a_1406_);
return v_res_1408_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0(lean_object* v_a_1409_, lean_object* v_b_1410_, size_t v_n_1411_, size_t v_i_1412_, lean_object* v_c_1413_, lean_object* v_hc_1414_, lean_object* v___hi_1415_){
_start:
{
lean_object* v___x_1416_; 
v___x_1416_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0___redArg(v_a_1409_, v_b_1410_, v_n_1411_, v_i_1412_, v_c_1413_);
return v___x_1416_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0___boxed(lean_object* v_a_1417_, lean_object* v_b_1418_, lean_object* v_n_1419_, lean_object* v_i_1420_, lean_object* v_c_1421_, lean_object* v_hc_1422_, lean_object* v___hi_1423_){
_start:
{
size_t v_n_boxed_1424_; size_t v_i_boxed_1425_; lean_object* v_res_1426_; 
v_n_boxed_1424_ = lean_unbox_usize(v_n_1419_);
lean_dec(v_n_1419_);
v_i_boxed_1425_ = lean_unbox_usize(v_i_1420_);
lean_dec(v_i_1420_);
v_res_1426_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0(v_a_1417_, v_b_1418_, v_n_boxed_1424_, v_i_boxed_1425_, v_c_1421_, v_hc_1422_, v___hi_1423_);
lean_dec_ref(v_b_1418_);
lean_dec_ref(v_a_1417_);
return v_res_1426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0___redArg(lean_object* v_a_1427_, lean_object* v_b_1428_, size_t v_n_1429_, size_t v_i_1430_, lean_object* v_c_1431_){
_start:
{
uint8_t v___x_1432_; 
v___x_1432_ = lean_usize_dec_lt(v_i_1430_, v_n_1429_);
if (v___x_1432_ == 0)
{
return v_c_1431_;
}
else
{
size_t v___x_1433_; size_t v___x_1434_; uint64_t v___y_1436_; uint64_t v___y_1437_; uint64_t v___y_1444_; size_t v___x_1452_; size_t v___x_1453_; size_t v___x_1454_; uint8_t v___x_1455_; 
v___x_1433_ = ((size_t)1ULL);
v___x_1434_ = lean_usize_add(v_i_1430_, v___x_1433_);
v___x_1452_ = lean_sarray_size(v_a_1427_);
v___x_1453_ = ((size_t)3ULL);
v___x_1454_ = lean_usize_shift_right(v___x_1452_, v___x_1453_);
v___x_1455_ = lean_usize_dec_lt(v_i_1430_, v___x_1454_);
if (v___x_1455_ == 0)
{
uint64_t v___x_1456_; 
v___x_1456_ = 0ULL;
v___y_1444_ = v___x_1456_;
goto v___jp_1443_;
}
else
{
size_t v___x_1457_; uint64_t v___x_1458_; 
v___x_1457_ = lean_usize_shift_left(v_i_1430_, v___x_1453_);
v___x_1458_ = lean_byte_array_uget_uint64_le(v_a_1427_, v___x_1457_);
v___y_1444_ = v___x_1458_;
goto v___jp_1443_;
}
v___jp_1435_:
{
uint64_t v___x_1438_; size_t v___x_1439_; size_t v___x_1440_; lean_object* v___x_1441_; 
v___x_1438_ = lean_uint64_xor(v___y_1436_, v___y_1437_);
v___x_1439_ = ((size_t)3ULL);
v___x_1440_ = lean_usize_shift_left(v_i_1430_, v___x_1439_);
v___x_1441_ = lean_byte_array_uset_uint64_le(v_c_1431_, v___x_1440_, v___x_1438_);
v_i_1430_ = v___x_1434_;
v_c_1431_ = v___x_1441_;
goto _start;
}
v___jp_1443_:
{
size_t v___x_1445_; size_t v___x_1446_; size_t v___x_1447_; uint8_t v___x_1448_; 
v___x_1445_ = lean_sarray_size(v_b_1428_);
v___x_1446_ = ((size_t)3ULL);
v___x_1447_ = lean_usize_shift_right(v___x_1445_, v___x_1446_);
v___x_1448_ = lean_usize_dec_lt(v_i_1430_, v___x_1447_);
if (v___x_1448_ == 0)
{
uint64_t v___x_1449_; 
v___x_1449_ = 0ULL;
v___y_1436_ = v___y_1444_;
v___y_1437_ = v___x_1449_;
goto v___jp_1435_;
}
else
{
size_t v___x_1450_; uint64_t v___x_1451_; 
v___x_1450_ = lean_usize_shift_left(v_i_1430_, v___x_1446_);
v___x_1451_ = lean_byte_array_uget_uint64_le(v_b_1428_, v___x_1450_);
v___y_1436_ = v___y_1444_;
v___y_1437_ = v___x_1451_;
goto v___jp_1435_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0___redArg___boxed(lean_object* v_a_1459_, lean_object* v_b_1460_, lean_object* v_n_1461_, lean_object* v_i_1462_, lean_object* v_c_1463_){
_start:
{
size_t v_n_boxed_1464_; size_t v_i_boxed_1465_; lean_object* v_res_1466_; 
v_n_boxed_1464_ = lean_unbox_usize(v_n_1461_);
lean_dec(v_n_1461_);
v_i_boxed_1465_ = lean_unbox_usize(v_i_1462_);
lean_dec(v_i_1462_);
v_res_1466_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0___redArg(v_a_1459_, v_b_1460_, v_n_boxed_1464_, v_i_boxed_1465_, v_c_1463_);
lean_dec_ref(v_b_1460_);
lean_dec_ref(v_a_1459_);
return v_res_1466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_xor(lean_object* v_a_1467_, lean_object* v_b_1468_){
_start:
{
size_t v___y_1470_; size_t v___x_1488_; size_t v___x_1489_; size_t v___x_1490_; size_t v___x_1491_; size_t v___x_1492_; uint8_t v___x_1493_; 
v___x_1488_ = lean_sarray_size(v_a_1467_);
v___x_1489_ = ((size_t)3ULL);
v___x_1490_ = lean_usize_shift_right(v___x_1488_, v___x_1489_);
v___x_1491_ = lean_sarray_size(v_b_1468_);
v___x_1492_ = lean_usize_shift_right(v___x_1491_, v___x_1489_);
v___x_1493_ = lean_usize_dec_le(v___x_1490_, v___x_1492_);
if (v___x_1493_ == 0)
{
v___y_1470_ = v___x_1490_;
goto v___jp_1469_;
}
else
{
v___y_1470_ = v___x_1492_;
goto v___jp_1469_;
}
v___jp_1469_:
{
size_t v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; uint8_t v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; size_t v___x_1481_; size_t v___x_1482_; size_t v___x_1483_; size_t v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; 
v___x_1471_ = ((size_t)0ULL);
v___x_1472_ = lean_usize_to_nat(v___y_1470_);
v___x_1473_ = lean_unsigned_to_nat(8u);
v___x_1474_ = lean_nat_mul(v___x_1472_, v___x_1473_);
lean_dec(v___x_1472_);
v___x_1475_ = lean_unsigned_to_nat(1u);
v___x_1476_ = lean_nat_add(v___x_1474_, v___x_1475_);
v___x_1477_ = 0;
v___x_1478_ = lean_byte_array_replicate(v___x_1476_, v___x_1477_);
lean_dec(v___x_1476_);
v___x_1479_ = lean_byte_array_shrink(v___x_1478_, v___x_1474_);
lean_dec(v___x_1474_);
v___x_1480_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0___redArg(v_a_1467_, v_b_1468_, v___y_1470_, v___x_1471_, v___x_1479_);
v___x_1481_ = lean_sarray_size(v___x_1480_);
v___x_1482_ = ((size_t)3ULL);
v___x_1483_ = lean_usize_shift_right(v___x_1481_, v___x_1482_);
v___x_1484_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___x_1480_, v___x_1483_);
v___x_1485_ = lean_usize_to_nat(v___x_1484_);
v___x_1486_ = lean_nat_mul(v___x_1485_, v___x_1473_);
lean_dec(v___x_1485_);
v___x_1487_ = lean_byte_array_shrink(v___x_1480_, v___x_1486_);
lean_dec(v___x_1486_);
return v___x_1487_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_xor___boxed(lean_object* v_a_1494_, lean_object* v_b_1495_){
_start:
{
lean_object* v_res_1496_; 
v_res_1496_ = l_Lean_Runtime_Big_xor(v_a_1494_, v_b_1495_);
lean_dec_ref(v_b_1495_);
lean_dec_ref(v_a_1494_);
return v_res_1496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0(lean_object* v_a_1497_, lean_object* v_b_1498_, size_t v_n_1499_, size_t v_i_1500_, lean_object* v_c_1501_, lean_object* v_hc_1502_, lean_object* v___hi_1503_){
_start:
{
lean_object* v___x_1504_; 
v___x_1504_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0___redArg(v_a_1497_, v_b_1498_, v_n_1499_, v_i_1500_, v_c_1501_);
return v___x_1504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0___boxed(lean_object* v_a_1505_, lean_object* v_b_1506_, lean_object* v_n_1507_, lean_object* v_i_1508_, lean_object* v_c_1509_, lean_object* v_hc_1510_, lean_object* v___hi_1511_){
_start:
{
size_t v_n_boxed_1512_; size_t v_i_boxed_1513_; lean_object* v_res_1514_; 
v_n_boxed_1512_ = lean_unbox_usize(v_n_1507_);
lean_dec(v_n_1507_);
v_i_boxed_1513_ = lean_unbox_usize(v_i_1508_);
lean_dec(v_i_1508_);
v_res_1514_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0(v_a_1505_, v_b_1506_, v_n_boxed_1512_, v_i_boxed_1513_, v_c_1509_, v_hc_1510_, v___hi_1511_);
lean_dec_ref(v_b_1506_);
lean_dec_ref(v_a_1505_);
return v_res_1514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAddSmallLoop___redArg(lean_object* v_a_1515_, size_t v_la_1516_, uint64_t v_m_1517_, size_t v_i_1518_, uint64_t v_k_1519_, lean_object* v_c_1520_){
_start:
{
uint8_t v___x_1521_; 
v___x_1521_ = lean_usize_dec_lt(v_i_1518_, v_la_1516_);
if (v___x_1521_ == 0)
{
size_t v___x_1522_; size_t v___x_1523_; lean_object* v___x_1524_; 
v___x_1522_ = ((size_t)3ULL);
v___x_1523_ = lean_usize_shift_left(v_la_1516_, v___x_1522_);
v___x_1524_ = lean_byte_array_uset_uint64_le(v_c_1520_, v___x_1523_, v_k_1519_);
return v___x_1524_;
}
else
{
size_t v___x_1525_; size_t v___x_1526_; uint64_t v___y_1528_; uint64_t v___y_1529_; uint64_t v___y_1530_; uint64_t v___x_1536_; uint64_t v_lo_1537_; uint64_t v_hi_1538_; uint64_t v___y_1540_; uint8_t v___x_1546_; 
v___x_1525_ = ((size_t)3ULL);
v___x_1526_ = lean_usize_shift_left(v_i_1518_, v___x_1525_);
v___x_1536_ = lean_byte_array_uget_uint64_le(v_a_1515_, v___x_1526_);
v_lo_1537_ = lean_uint64_mul(v___x_1536_, v_m_1517_);
v_hi_1538_ = lean_uint64_mul_hi(v___x_1536_, v_m_1517_);
v___x_1546_ = lean_uint64_dec_lt(v_lo_1537_, v_lo_1537_);
if (v___x_1546_ == 0)
{
uint64_t v___x_1547_; 
v___x_1547_ = 0ULL;
v___y_1540_ = v___x_1547_;
goto v___jp_1539_;
}
else
{
uint64_t v___x_1548_; 
v___x_1548_ = 1ULL;
v___y_1540_ = v___x_1548_;
goto v___jp_1539_;
}
v___jp_1527_:
{
uint64_t v___x_1531_; size_t v___x_1532_; size_t v___x_1533_; lean_object* v___x_1534_; 
v___x_1531_ = lean_uint64_add(v___y_1528_, v___y_1530_);
v___x_1532_ = ((size_t)1ULL);
v___x_1533_ = lean_usize_add(v_i_1518_, v___x_1532_);
v___x_1534_ = lean_byte_array_uset_uint64_le(v_c_1520_, v___x_1526_, v___y_1529_);
v_i_1518_ = v___x_1533_;
v_k_1519_ = v___x_1531_;
v_c_1520_ = v___x_1534_;
goto _start;
}
v___jp_1539_:
{
uint64_t v_h1_1541_; uint64_t v_l2_1542_; uint8_t v___x_1543_; 
v_h1_1541_ = lean_uint64_add(v_hi_1538_, v___y_1540_);
v_l2_1542_ = lean_uint64_add(v_lo_1537_, v_k_1519_);
v___x_1543_ = lean_uint64_dec_lt(v_l2_1542_, v_lo_1537_);
if (v___x_1543_ == 0)
{
uint64_t v___x_1544_; 
v___x_1544_ = 0ULL;
v___y_1528_ = v_h1_1541_;
v___y_1529_ = v_l2_1542_;
v___y_1530_ = v___x_1544_;
goto v___jp_1527_;
}
else
{
uint64_t v___x_1545_; 
v___x_1545_ = 1ULL;
v___y_1528_ = v_h1_1541_;
v___y_1529_ = v_l2_1542_;
v___y_1530_ = v___x_1545_;
goto v___jp_1527_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAddSmallLoop___redArg___boxed(lean_object* v_a_1549_, lean_object* v_la_1550_, lean_object* v_m_1551_, lean_object* v_i_1552_, lean_object* v_k_1553_, lean_object* v_c_1554_){
_start:
{
size_t v_la_boxed_1555_; uint64_t v_m_boxed_1556_; size_t v_i_boxed_1557_; uint64_t v_k_boxed_1558_; lean_object* v_res_1559_; 
v_la_boxed_1555_ = lean_unbox_usize(v_la_1550_);
lean_dec(v_la_1550_);
v_m_boxed_1556_ = lean_unbox_uint64(v_m_1551_);
lean_dec_ref(v_m_1551_);
v_i_boxed_1557_ = lean_unbox_usize(v_i_1552_);
lean_dec(v_i_1552_);
v_k_boxed_1558_ = lean_unbox_uint64(v_k_1553_);
lean_dec_ref(v_k_1553_);
v_res_1559_ = l_Lean_Runtime_Big_mulAddSmallLoop___redArg(v_a_1549_, v_la_boxed_1555_, v_m_boxed_1556_, v_i_boxed_1557_, v_k_boxed_1558_, v_c_1554_);
lean_dec_ref(v_a_1549_);
return v_res_1559_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAddSmallLoop(lean_object* v_a_1560_, size_t v_la_1561_, lean_object* v_hla_1562_, uint64_t v_m_1563_, size_t v_i_1564_, uint64_t v_k_1565_, lean_object* v_c_1566_, lean_object* v_hc_1567_, lean_object* v___hi_1568_){
_start:
{
lean_object* v___x_1569_; 
v___x_1569_ = l_Lean_Runtime_Big_mulAddSmallLoop___redArg(v_a_1560_, v_la_1561_, v_m_1563_, v_i_1564_, v_k_1565_, v_c_1566_);
return v___x_1569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAddSmallLoop___boxed(lean_object* v_a_1570_, lean_object* v_la_1571_, lean_object* v_hla_1572_, lean_object* v_m_1573_, lean_object* v_i_1574_, lean_object* v_k_1575_, lean_object* v_c_1576_, lean_object* v_hc_1577_, lean_object* v___hi_1578_){
_start:
{
size_t v_la_boxed_1579_; uint64_t v_m_boxed_1580_; size_t v_i_boxed_1581_; uint64_t v_k_boxed_1582_; lean_object* v_res_1583_; 
v_la_boxed_1579_ = lean_unbox_usize(v_la_1571_);
lean_dec(v_la_1571_);
v_m_boxed_1580_ = lean_unbox_uint64(v_m_1573_);
lean_dec_ref(v_m_1573_);
v_i_boxed_1581_ = lean_unbox_usize(v_i_1574_);
lean_dec(v_i_1574_);
v_k_boxed_1582_ = lean_unbox_uint64(v_k_1575_);
lean_dec_ref(v_k_1575_);
v_res_1583_ = l_Lean_Runtime_Big_mulAddSmallLoop(v_a_1570_, v_la_boxed_1579_, v_hla_1572_, v_m_boxed_1580_, v_i_boxed_1581_, v_k_boxed_1582_, v_c_1576_, v_hc_1577_, v___hi_1578_);
lean_dec_ref(v_a_1570_);
return v_res_1583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAddSmall(lean_object* v_a_1584_, uint64_t v_m_1585_, uint64_t v_k_1586_){
_start:
{
lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___y_1593_; lean_object* v___x_1616_; lean_object* v___x_1617_; uint8_t v___x_1618_; 
v___x_1587_ = l_Lean_Runtime_Big_BigNat_n(v_a_1584_);
v___x_1588_ = lean_unsigned_to_nat(1u);
v___x_1589_ = lean_nat_add(v___x_1587_, v___x_1588_);
lean_dec(v___x_1587_);
v___x_1590_ = lean_unsigned_to_nat(8u);
v___x_1591_ = lean_nat_mul(v___x_1589_, v___x_1590_);
lean_dec(v___x_1589_);
v___x_1616_ = l_System_Platform_numBits;
v___x_1617_ = lean_unsigned_to_nat(64u);
v___x_1618_ = lean_nat_dec_eq(v___x_1616_, v___x_1617_);
if (v___x_1618_ == 0)
{
lean_object* v___x_1619_; 
v___x_1619_ = lean_unsigned_to_nat(268435456u);
v___y_1593_ = v___x_1619_;
goto v___jp_1592_;
}
else
{
lean_object* v___x_1620_; 
v___x_1620_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_1593_ = v___x_1620_;
goto v___jp_1592_;
}
v___jp_1592_:
{
uint8_t v___x_1594_; 
v___x_1594_ = lean_nat_dec_le(v___x_1591_, v___y_1593_);
lean_dec(v___y_1593_);
lean_dec(v___x_1591_);
if (v___x_1594_ == 0)
{
lean_object* v___x_1595_; lean_object* v___x_1596_; 
v___x_1595_ = lean_box(0);
v___x_1596_ = lean_bignum_panic_out_of_memory(v___x_1595_);
return v___x_1596_;
}
else
{
size_t v___x_1597_; size_t v___x_1598_; size_t v___x_1599_; size_t v___x_1600_; size_t v___x_1601_; size_t v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; uint8_t v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; size_t v___x_1610_; size_t v___x_1611_; size_t v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; 
v___x_1597_ = lean_sarray_size(v_a_1584_);
v___x_1598_ = ((size_t)3ULL);
v___x_1599_ = lean_usize_shift_right(v___x_1597_, v___x_1598_);
v___x_1600_ = ((size_t)0ULL);
v___x_1601_ = ((size_t)1ULL);
v___x_1602_ = lean_usize_add(v___x_1599_, v___x_1601_);
v___x_1603_ = lean_usize_to_nat(v___x_1602_);
v___x_1604_ = lean_nat_mul(v___x_1603_, v___x_1590_);
lean_dec(v___x_1603_);
v___x_1605_ = lean_nat_add(v___x_1604_, v___x_1588_);
v___x_1606_ = 0;
v___x_1607_ = lean_byte_array_replicate(v___x_1605_, v___x_1606_);
lean_dec(v___x_1605_);
v___x_1608_ = lean_byte_array_shrink(v___x_1607_, v___x_1604_);
lean_dec(v___x_1604_);
v___x_1609_ = l_Lean_Runtime_Big_mulAddSmallLoop___redArg(v_a_1584_, v___x_1599_, v_m_1585_, v___x_1600_, v_k_1586_, v___x_1608_);
v___x_1610_ = lean_sarray_size(v___x_1609_);
v___x_1611_ = lean_usize_shift_right(v___x_1610_, v___x_1598_);
v___x_1612_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___x_1609_, v___x_1611_);
v___x_1613_ = lean_usize_to_nat(v___x_1612_);
v___x_1614_ = lean_nat_mul(v___x_1613_, v___x_1590_);
lean_dec(v___x_1613_);
v___x_1615_ = lean_byte_array_shrink(v___x_1609_, v___x_1614_);
lean_dec(v___x_1614_);
return v___x_1615_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAddSmall___boxed(lean_object* v_a_1621_, lean_object* v_m_1622_, lean_object* v_k_1623_){
_start:
{
uint64_t v_m_boxed_1624_; uint64_t v_k_boxed_1625_; lean_object* v_res_1626_; 
v_m_boxed_1624_ = lean_unbox_uint64(v_m_1622_);
lean_dec_ref(v_m_1622_);
v_k_boxed_1625_ = lean_unbox_uint64(v_k_1623_);
lean_dec_ref(v_k_1623_);
v_res_1626_ = l_Lean_Runtime_Big_mulAddSmall(v_a_1621_, v_m_boxed_1624_, v_k_boxed_1625_);
lean_dec_ref(v_a_1621_);
return v_res_1626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_div1Loop___redArg(lean_object* v_a_1627_, uint64_t v_d_1628_, size_t v_j_1629_, uint64_t v_r_1630_, lean_object* v_q_1631_){
_start:
{
size_t v___x_1632_; uint8_t v___x_1633_; 
v___x_1632_ = ((size_t)0ULL);
v___x_1633_ = lean_usize_dec_lt(v___x_1632_, v_j_1629_);
if (v___x_1633_ == 0)
{
lean_object* v___x_1634_; lean_object* v___x_1635_; 
v___x_1634_ = lean_box_uint64(v_r_1630_);
v___x_1635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1635_, 0, v_q_1631_);
lean_ctor_set(v___x_1635_, 1, v___x_1634_);
return v___x_1635_;
}
else
{
size_t v___x_1636_; size_t v___x_1637_; size_t v___x_1638_; size_t v___x_1639_; uint64_t v___x_1640_; uint64_t v_q_1641_; uint64_t v___x_1642_; uint64_t v___x_1643_; lean_object* v___x_1644_; 
v___x_1636_ = ((size_t)1ULL);
v___x_1637_ = lean_usize_sub(v_j_1629_, v___x_1636_);
v___x_1638_ = ((size_t)3ULL);
v___x_1639_ = lean_usize_shift_left(v___x_1637_, v___x_1638_);
v___x_1640_ = lean_byte_array_uget_uint64_le(v_a_1627_, v___x_1639_);
v_q_1641_ = lean_uint64_div_wide(v_r_1630_, v___x_1640_, v_d_1628_);
v___x_1642_ = lean_uint64_mul(v_q_1641_, v_d_1628_);
v___x_1643_ = lean_uint64_sub(v___x_1640_, v___x_1642_);
v___x_1644_ = lean_byte_array_uset_uint64_le(v_q_1631_, v___x_1639_, v_q_1641_);
v_j_1629_ = v___x_1637_;
v_r_1630_ = v___x_1643_;
v_q_1631_ = v___x_1644_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_div1Loop___redArg___boxed(lean_object* v_a_1646_, lean_object* v_d_1647_, lean_object* v_j_1648_, lean_object* v_r_1649_, lean_object* v_q_1650_){
_start:
{
uint64_t v_d_boxed_1651_; size_t v_j_boxed_1652_; uint64_t v_r_boxed_1653_; lean_object* v_res_1654_; 
v_d_boxed_1651_ = lean_unbox_uint64(v_d_1647_);
lean_dec_ref(v_d_1647_);
v_j_boxed_1652_ = lean_unbox_usize(v_j_1648_);
lean_dec(v_j_1648_);
v_r_boxed_1653_ = lean_unbox_uint64(v_r_1649_);
lean_dec_ref(v_r_1649_);
v_res_1654_ = l_Lean_Runtime_Big_div1Loop___redArg(v_a_1646_, v_d_boxed_1651_, v_j_boxed_1652_, v_r_boxed_1653_, v_q_1650_);
lean_dec_ref(v_a_1646_);
return v_res_1654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_div1Loop(lean_object* v_a_1655_, uint64_t v_d_1656_, size_t v_j_1657_, lean_object* v_hj_1658_, uint64_t v_r_1659_, lean_object* v_q_1660_, lean_object* v_hq_1661_){
_start:
{
lean_object* v___x_1662_; 
v___x_1662_ = l_Lean_Runtime_Big_div1Loop___redArg(v_a_1655_, v_d_1656_, v_j_1657_, v_r_1659_, v_q_1660_);
return v___x_1662_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_div1Loop___boxed(lean_object* v_a_1663_, lean_object* v_d_1664_, lean_object* v_j_1665_, lean_object* v_hj_1666_, lean_object* v_r_1667_, lean_object* v_q_1668_, lean_object* v_hq_1669_){
_start:
{
uint64_t v_d_boxed_1670_; size_t v_j_boxed_1671_; uint64_t v_r_boxed_1672_; lean_object* v_res_1673_; 
v_d_boxed_1670_ = lean_unbox_uint64(v_d_1664_);
lean_dec_ref(v_d_1664_);
v_j_boxed_1671_ = lean_unbox_usize(v_j_1665_);
lean_dec(v_j_1665_);
v_r_boxed_1672_ = lean_unbox_uint64(v_r_1667_);
lean_dec_ref(v_r_1667_);
v_res_1673_ = l_Lean_Runtime_Big_div1Loop(v_a_1663_, v_d_boxed_1670_, v_j_boxed_1671_, v_hj_1666_, v_r_boxed_1672_, v_q_1668_, v_hq_1669_);
lean_dec_ref(v_a_1663_);
return v_res_1673_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_divModSmall(lean_object* v_a_1674_, uint64_t v_d_1675_){
_start:
{
size_t v___x_1676_; size_t v___x_1677_; size_t v___x_1678_; uint64_t v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; uint8_t v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v_p_1688_; lean_object* v_fst_1689_; lean_object* v_snd_1690_; lean_object* v___x_1692_; uint8_t v_isShared_1693_; uint8_t v_isSharedCheck_1703_; 
v___x_1676_ = lean_sarray_size(v_a_1674_);
v___x_1677_ = ((size_t)3ULL);
v___x_1678_ = lean_usize_shift_right(v___x_1676_, v___x_1677_);
v___x_1679_ = 0ULL;
v___x_1680_ = lean_usize_to_nat(v___x_1678_);
v___x_1681_ = lean_unsigned_to_nat(8u);
v___x_1682_ = lean_nat_mul(v___x_1680_, v___x_1681_);
lean_dec(v___x_1680_);
v___x_1683_ = lean_unsigned_to_nat(1u);
v___x_1684_ = lean_nat_add(v___x_1682_, v___x_1683_);
v___x_1685_ = 0;
v___x_1686_ = lean_byte_array_replicate(v___x_1684_, v___x_1685_);
lean_dec(v___x_1684_);
v___x_1687_ = lean_byte_array_shrink(v___x_1686_, v___x_1682_);
lean_dec(v___x_1682_);
v_p_1688_ = l_Lean_Runtime_Big_div1Loop___redArg(v_a_1674_, v_d_1675_, v___x_1678_, v___x_1679_, v___x_1687_);
v_fst_1689_ = lean_ctor_get(v_p_1688_, 0);
v_snd_1690_ = lean_ctor_get(v_p_1688_, 1);
v_isSharedCheck_1703_ = !lean_is_exclusive(v_p_1688_);
if (v_isSharedCheck_1703_ == 0)
{
v___x_1692_ = v_p_1688_;
v_isShared_1693_ = v_isSharedCheck_1703_;
goto v_resetjp_1691_;
}
else
{
lean_inc(v_snd_1690_);
lean_inc(v_fst_1689_);
lean_dec(v_p_1688_);
v___x_1692_ = lean_box(0);
v_isShared_1693_ = v_isSharedCheck_1703_;
goto v_resetjp_1691_;
}
v_resetjp_1691_:
{
size_t v___x_1694_; size_t v___x_1695_; size_t v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1701_; 
v___x_1694_ = lean_sarray_size(v_fst_1689_);
v___x_1695_ = lean_usize_shift_right(v___x_1694_, v___x_1677_);
v___x_1696_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v_fst_1689_, v___x_1695_);
v___x_1697_ = lean_usize_to_nat(v___x_1696_);
v___x_1698_ = lean_nat_mul(v___x_1697_, v___x_1681_);
lean_dec(v___x_1697_);
v___x_1699_ = lean_byte_array_shrink(v_fst_1689_, v___x_1698_);
lean_dec(v___x_1698_);
if (v_isShared_1693_ == 0)
{
lean_ctor_set(v___x_1692_, 0, v___x_1699_);
v___x_1701_ = v___x_1692_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v___x_1699_);
lean_ctor_set(v_reuseFailAlloc_1702_, 1, v_snd_1690_);
v___x_1701_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
return v___x_1701_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_divModSmall___boxed(lean_object* v_a_1704_, lean_object* v_d_1705_){
_start:
{
uint64_t v_d_boxed_1706_; lean_object* v_res_1707_; 
v_d_boxed_1706_ = lean_unbox_uint64(v_d_1705_);
lean_dec_ref(v_d_1705_);
v_res_1707_ = l_Lean_Runtime_Big_divModSmall(v_a_1704_, v_d_boxed_1706_);
lean_dec_ref(v_a_1704_);
return v_res_1707_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofUInt64(uint64_t v_x_1708_){
_start:
{
lean_object* v___x_1709_; lean_object* v___x_1710_; uint8_t v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; size_t v___x_1714_; lean_object* v___x_1715_; size_t v___x_1716_; size_t v___x_1717_; size_t v___x_1718_; size_t v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; 
v___x_1709_ = lean_unsigned_to_nat(8u);
v___x_1710_ = lean_unsigned_to_nat(9u);
v___x_1711_ = 0;
v___x_1712_ = lean_byte_array_replicate(v___x_1710_, v___x_1711_);
v___x_1713_ = lean_byte_array_shrink(v___x_1712_, v___x_1709_);
v___x_1714_ = ((size_t)0ULL);
v___x_1715_ = lean_byte_array_uset_uint64_le(v___x_1713_, v___x_1714_, v_x_1708_);
v___x_1716_ = lean_sarray_size(v___x_1715_);
v___x_1717_ = ((size_t)3ULL);
v___x_1718_ = lean_usize_shift_right(v___x_1716_, v___x_1717_);
v___x_1719_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___x_1715_, v___x_1718_);
v___x_1720_ = lean_usize_to_nat(v___x_1719_);
v___x_1721_ = lean_nat_mul(v___x_1720_, v___x_1709_);
lean_dec(v___x_1720_);
v___x_1722_ = lean_byte_array_shrink(v___x_1715_, v___x_1721_);
lean_dec(v___x_1721_);
return v___x_1722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofUInt64___boxed(lean_object* v_x_1723_){
_start:
{
uint64_t v_x_boxed_1724_; lean_object* v_res_1725_; 
v_x_boxed_1724_ = lean_unbox_uint64(v_x_1723_);
lean_dec_ref(v_x_1723_);
v_res_1725_ = l_Lean_Runtime_Big_ofUInt64(v_x_boxed_1724_);
return v_res_1725_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_Big_log2(lean_object* v_a_1726_){
_start:
{
size_t v___x_1727_; size_t v___x_1728_; size_t v_n_1729_; size_t v___x_1730_; uint8_t v___x_1731_; 
v___x_1727_ = lean_sarray_size(v_a_1726_);
v___x_1728_ = ((size_t)3ULL);
v_n_1729_ = lean_usize_shift_right(v___x_1727_, v___x_1728_);
v___x_1730_ = ((size_t)0ULL);
v___x_1731_ = lean_usize_dec_eq(v_n_1729_, v___x_1730_);
if (v___x_1731_ == 0)
{
size_t v___x_1732_; size_t v___x_1733_; size_t v___x_1734_; size_t v___x_1735_; size_t v___x_1736_; uint64_t v___x_1737_; uint64_t v___x_1738_; size_t v___x_1739_; size_t v___x_1740_; 
v___x_1732_ = ((size_t)1ULL);
v___x_1733_ = lean_usize_sub(v_n_1729_, v___x_1732_);
v___x_1734_ = ((size_t)6ULL);
v___x_1735_ = lean_usize_shift_left(v___x_1733_, v___x_1734_);
v___x_1736_ = lean_usize_shift_left(v___x_1733_, v___x_1728_);
v___x_1737_ = lean_byte_array_uget_uint64_le(v_a_1726_, v___x_1736_);
v___x_1738_ = lean_uint64_log2(v___x_1737_);
v___x_1739_ = lean_uint64_to_usize(v___x_1738_);
v___x_1740_ = lean_usize_add(v___x_1735_, v___x_1739_);
return v___x_1740_;
}
else
{
return v___x_1730_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_log2___boxed(lean_object* v_a_1741_){
_start:
{
size_t v_res_1742_; lean_object* v_r_1743_; 
v_res_1742_ = l_Lean_Runtime_Big_log2(v_a_1741_);
lean_dec_ref(v_a_1741_);
v_r_1743_ = lean_box_usize(v_res_1742_);
return v_r_1743_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_Big_ctz64___redArg(uint64_t v_x_1744_, size_t v_i_1745_){
_start:
{
size_t v___x_1746_; uint8_t v___x_1747_; 
v___x_1746_ = ((size_t)64ULL);
v___x_1747_ = lean_usize_dec_lt(v_i_1745_, v___x_1746_);
if (v___x_1747_ == 0)
{
return v_i_1745_;
}
else
{
uint64_t v___x_1748_; uint64_t v___x_1749_; uint64_t v___x_1750_; uint8_t v___x_1751_; 
v___x_1748_ = 1ULL;
v___x_1749_ = lean_uint64_land(v_x_1744_, v___x_1748_);
v___x_1750_ = 0ULL;
v___x_1751_ = lean_uint64_dec_eq(v___x_1749_, v___x_1750_);
if (v___x_1751_ == 0)
{
return v_i_1745_;
}
else
{
uint64_t v___x_1752_; size_t v___x_1753_; size_t v___x_1754_; 
v___x_1752_ = lean_uint64_shift_right(v_x_1744_, v___x_1748_);
v___x_1753_ = ((size_t)1ULL);
v___x_1754_ = lean_usize_add(v_i_1745_, v___x_1753_);
v_x_1744_ = v___x_1752_;
v_i_1745_ = v___x_1754_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ctz64___redArg___boxed(lean_object* v_x_1756_, lean_object* v_i_1757_){
_start:
{
uint64_t v_x_boxed_1758_; size_t v_i_boxed_1759_; size_t v_res_1760_; lean_object* v_r_1761_; 
v_x_boxed_1758_ = lean_unbox_uint64(v_x_1756_);
lean_dec_ref(v_x_1756_);
v_i_boxed_1759_ = lean_unbox_usize(v_i_1757_);
lean_dec(v_i_1757_);
v_res_1760_ = l_Lean_Runtime_Big_ctz64___redArg(v_x_boxed_1758_, v_i_boxed_1759_);
v_r_1761_ = lean_box_usize(v_res_1760_);
return v_r_1761_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_Big_ctz64(uint64_t v_x_1762_, size_t v_i_1763_, lean_object* v_hi_1764_){
_start:
{
size_t v___x_1765_; 
v___x_1765_ = l_Lean_Runtime_Big_ctz64___redArg(v_x_1762_, v_i_1763_);
return v___x_1765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ctz64___boxed(lean_object* v_x_1766_, lean_object* v_i_1767_, lean_object* v_hi_1768_){
_start:
{
uint64_t v_x_boxed_1769_; size_t v_i_boxed_1770_; size_t v_res_1771_; lean_object* v_r_1772_; 
v_x_boxed_1769_ = lean_unbox_uint64(v_x_1766_);
lean_dec_ref(v_x_1766_);
v_i_boxed_1770_ = lean_unbox_usize(v_i_1767_);
lean_dec(v_i_1767_);
v_res_1771_ = l_Lean_Runtime_Big_ctz64(v_x_boxed_1769_, v_i_boxed_1770_, v_hi_1768_);
v_r_1772_ = lean_box_usize(v_res_1771_);
return v_r_1772_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_Big_trailingZerosLoop___redArg(lean_object* v_a_1773_, size_t v_i_1774_){
_start:
{
size_t v___x_1775_; size_t v___x_1776_; size_t v___x_1777_; uint8_t v___x_1778_; 
v___x_1775_ = lean_sarray_size(v_a_1773_);
v___x_1776_ = ((size_t)3ULL);
v___x_1777_ = lean_usize_shift_right(v___x_1775_, v___x_1776_);
v___x_1778_ = lean_usize_dec_lt(v_i_1774_, v___x_1777_);
if (v___x_1778_ == 0)
{
size_t v___x_1779_; 
v___x_1779_ = ((size_t)0ULL);
return v___x_1779_;
}
else
{
size_t v___x_1780_; uint64_t v_x_1781_; uint64_t v___x_1782_; uint8_t v___x_1783_; 
v___x_1780_ = lean_usize_shift_left(v_i_1774_, v___x_1776_);
v_x_1781_ = lean_byte_array_uget_uint64_le(v_a_1773_, v___x_1780_);
v___x_1782_ = 0ULL;
v___x_1783_ = lean_uint64_dec_eq(v_x_1781_, v___x_1782_);
if (v___x_1783_ == 0)
{
size_t v___x_1784_; size_t v___x_1785_; size_t v___x_1786_; size_t v___x_1787_; size_t v___x_1788_; 
v___x_1784_ = ((size_t)6ULL);
v___x_1785_ = lean_usize_shift_left(v_i_1774_, v___x_1784_);
v___x_1786_ = ((size_t)0ULL);
v___x_1787_ = l_Lean_Runtime_Big_ctz64___redArg(v_x_1781_, v___x_1786_);
v___x_1788_ = lean_usize_add(v___x_1785_, v___x_1787_);
return v___x_1788_;
}
else
{
size_t v___x_1789_; size_t v___x_1790_; 
v___x_1789_ = ((size_t)1ULL);
v___x_1790_ = lean_usize_add(v_i_1774_, v___x_1789_);
v_i_1774_ = v___x_1790_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_trailingZerosLoop___redArg___boxed(lean_object* v_a_1792_, lean_object* v_i_1793_){
_start:
{
size_t v_i_boxed_1794_; size_t v_res_1795_; lean_object* v_r_1796_; 
v_i_boxed_1794_ = lean_unbox_usize(v_i_1793_);
lean_dec(v_i_1793_);
v_res_1795_ = l_Lean_Runtime_Big_trailingZerosLoop___redArg(v_a_1792_, v_i_boxed_1794_);
lean_dec_ref(v_a_1792_);
v_r_1796_ = lean_box_usize(v_res_1795_);
return v_r_1796_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_Big_trailingZerosLoop(lean_object* v_a_1797_, size_t v_i_1798_, lean_object* v___hi_1799_){
_start:
{
size_t v___x_1800_; 
v___x_1800_ = l_Lean_Runtime_Big_trailingZerosLoop___redArg(v_a_1797_, v_i_1798_);
return v___x_1800_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_trailingZerosLoop___boxed(lean_object* v_a_1801_, lean_object* v_i_1802_, lean_object* v___hi_1803_){
_start:
{
size_t v_i_boxed_1804_; size_t v_res_1805_; lean_object* v_r_1806_; 
v_i_boxed_1804_ = lean_unbox_usize(v_i_1802_);
lean_dec(v_i_1802_);
v_res_1805_ = l_Lean_Runtime_Big_trailingZerosLoop(v_a_1801_, v_i_boxed_1804_, v___hi_1803_);
lean_dec_ref(v_a_1801_);
v_r_1806_ = lean_box_usize(v_res_1805_);
return v_r_1806_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_Big_trailingZeros(lean_object* v_a_1807_){
_start:
{
size_t v___x_1808_; size_t v___x_1809_; 
v___x_1808_ = ((size_t)0ULL);
v___x_1809_ = l_Lean_Runtime_Big_trailingZerosLoop___redArg(v_a_1807_, v___x_1808_);
return v___x_1809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_trailingZeros___boxed(lean_object* v_a_1810_){
_start:
{
size_t v_res_1811_; lean_object* v_r_1812_; 
v_res_1811_ = l_Lean_Runtime_Big_trailingZeros(v_a_1810_);
lean_dec_ref(v_a_1810_);
v_r_1812_ = lean_box_usize(v_res_1811_);
return v_r_1812_;
}
}
LEAN_EXPORT uint64_t l_Lean_Runtime_Big_low64(lean_object* v_a_1813_){
_start:
{
size_t v___x_1814_; size_t v___x_1815_; size_t v___x_1816_; size_t v___x_1817_; uint8_t v___x_1818_; 
v___x_1814_ = ((size_t)0ULL);
v___x_1815_ = lean_sarray_size(v_a_1813_);
v___x_1816_ = ((size_t)3ULL);
v___x_1817_ = lean_usize_shift_right(v___x_1815_, v___x_1816_);
v___x_1818_ = lean_usize_dec_lt(v___x_1814_, v___x_1817_);
if (v___x_1818_ == 0)
{
uint64_t v___x_1819_; 
v___x_1819_ = 0ULL;
return v___x_1819_;
}
else
{
uint64_t v___x_1820_; 
v___x_1820_ = lean_byte_array_uget_uint64_le(v_a_1813_, v___x_1814_);
return v___x_1820_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_low64___boxed(lean_object* v_a_1821_){
_start:
{
uint64_t v_res_1822_; lean_object* v_r_1823_; 
v_res_1822_ = l_Lean_Runtime_Big_low64(v_a_1821_);
lean_dec_ref(v_a_1821_);
v_r_1823_ = lean_box_uint64(v_res_1822_);
return v_r_1823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofDecimalStep(lean_object* v_st_1824_, uint8_t v_c_1825_){
_start:
{
uint8_t v___x_1826_; uint8_t v___x_1827_; 
v___x_1826_ = 48;
v___x_1827_ = lean_uint8_dec_le(v___x_1826_, v_c_1825_);
if (v___x_1827_ == 0)
{
return v_st_1824_;
}
else
{
uint8_t v___x_1828_; uint8_t v___x_1829_; 
v___x_1828_ = 57;
v___x_1829_ = lean_uint8_dec_le(v_c_1825_, v___x_1828_);
if (v___x_1829_ == 0)
{
return v_st_1824_;
}
else
{
lean_object* v_acc_1830_; uint32_t v_chunk_1831_; uint32_t v_ndig_1832_; lean_object* v___x_1834_; uint8_t v_isShared_1835_; uint8_t v_isSharedCheck_1855_; 
v_acc_1830_ = lean_ctor_get(v_st_1824_, 0);
v_chunk_1831_ = lean_ctor_get_uint32(v_st_1824_, sizeof(void*)*1);
v_ndig_1832_ = lean_ctor_get_uint32(v_st_1824_, sizeof(void*)*1 + 4);
v_isSharedCheck_1855_ = !lean_is_exclusive(v_st_1824_);
if (v_isSharedCheck_1855_ == 0)
{
v___x_1834_ = v_st_1824_;
v_isShared_1835_ = v_isSharedCheck_1855_;
goto v_resetjp_1833_;
}
else
{
lean_inc(v_acc_1830_);
lean_dec(v_st_1824_);
v___x_1834_ = lean_box(0);
v_isShared_1835_ = v_isSharedCheck_1855_;
goto v_resetjp_1833_;
}
v_resetjp_1833_:
{
uint32_t v___x_1836_; uint32_t v___x_1837_; uint8_t v___x_1838_; uint32_t v___x_1839_; uint32_t v_chunk_1840_; uint32_t v___x_1841_; uint32_t v___x_1842_; uint32_t v___x_1843_; uint8_t v___x_1844_; 
v___x_1836_ = 10;
v___x_1837_ = lean_uint32_mul(v_chunk_1831_, v___x_1836_);
v___x_1838_ = lean_uint8_sub(v_c_1825_, v___x_1826_);
v___x_1839_ = lean_uint8_to_uint32(v___x_1838_);
v_chunk_1840_ = lean_uint32_add(v___x_1837_, v___x_1839_);
v___x_1841_ = 1;
v___x_1842_ = lean_uint32_add(v_ndig_1832_, v___x_1841_);
v___x_1843_ = 9;
v___x_1844_ = lean_uint32_dec_eq(v___x_1842_, v___x_1843_);
if (v___x_1844_ == 0)
{
lean_object* v___x_1846_; 
if (v_isShared_1835_ == 0)
{
v___x_1846_ = v___x_1834_;
goto v_reusejp_1845_;
}
else
{
lean_object* v_reuseFailAlloc_1847_; 
v_reuseFailAlloc_1847_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1847_, 0, v_acc_1830_);
v___x_1846_ = v_reuseFailAlloc_1847_;
goto v_reusejp_1845_;
}
v_reusejp_1845_:
{
lean_ctor_set_uint32(v___x_1846_, sizeof(void*)*1, v_chunk_1840_);
lean_ctor_set_uint32(v___x_1846_, sizeof(void*)*1 + 4, v___x_1842_);
return v___x_1846_;
}
}
else
{
uint64_t v___x_1848_; uint64_t v___x_1849_; lean_object* v___x_1850_; uint32_t v___x_1851_; lean_object* v___x_1853_; 
v___x_1848_ = 1000000000ULL;
v___x_1849_ = lean_uint32_to_uint64(v_chunk_1840_);
v___x_1850_ = l_Lean_Runtime_Big_mulAddSmall(v_acc_1830_, v___x_1848_, v___x_1849_);
lean_dec_ref(v_acc_1830_);
v___x_1851_ = 0;
if (v_isShared_1835_ == 0)
{
lean_ctor_set(v___x_1834_, 0, v___x_1850_);
v___x_1853_ = v___x_1834_;
goto v_reusejp_1852_;
}
else
{
lean_object* v_reuseFailAlloc_1854_; 
v_reuseFailAlloc_1854_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1854_, 0, v___x_1850_);
v___x_1853_ = v_reuseFailAlloc_1854_;
goto v_reusejp_1852_;
}
v_reusejp_1852_:
{
lean_ctor_set_uint32(v___x_1853_, sizeof(void*)*1, v___x_1851_);
lean_ctor_set_uint32(v___x_1853_, sizeof(void*)*1 + 4, v___x_1851_);
return v___x_1853_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofDecimalStep___boxed(lean_object* v_st_1856_, lean_object* v_c_1857_){
_start:
{
uint8_t v_c_boxed_1858_; lean_object* v_res_1859_; 
v_c_boxed_1858_ = lean_unbox(v_c_1857_);
v_res_1859_ = l_Lean_Runtime_Big_ofDecimalStep(v_st_1856_, v_c_boxed_1858_);
return v_res_1859_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofDecimalLoop(lean_object* v_b_1860_, lean_object* v_stop_1861_, lean_object* v_i_1862_, lean_object* v_st_1863_){
_start:
{
uint8_t v___x_1864_; 
v___x_1864_ = lean_nat_dec_lt(v_i_1862_, v_stop_1861_);
if (v___x_1864_ == 0)
{
lean_dec(v_i_1862_);
return v_st_1863_;
}
else
{
lean_object* v___x_1865_; uint8_t v___x_1866_; 
v___x_1865_ = lean_byte_array_size(v_b_1860_);
v___x_1866_ = lean_nat_dec_lt(v_i_1862_, v___x_1865_);
if (v___x_1866_ == 0)
{
lean_dec(v_i_1862_);
return v_st_1863_;
}
else
{
uint8_t v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; 
v___x_1867_ = lean_byte_array_fget(v_b_1860_, v_i_1862_);
v___x_1868_ = l_Lean_Runtime_Big_ofDecimalStep(v_st_1863_, v___x_1867_);
v___x_1869_ = lean_unsigned_to_nat(1u);
v___x_1870_ = lean_nat_add(v_i_1862_, v___x_1869_);
lean_dec(v_i_1862_);
v_i_1862_ = v___x_1870_;
v_st_1863_ = v___x_1868_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofDecimalLoop___boxed(lean_object* v_b_1872_, lean_object* v_stop_1873_, lean_object* v_i_1874_, lean_object* v_st_1875_){
_start:
{
lean_object* v_res_1876_; 
v_res_1876_ = l_Lean_Runtime_Big_ofDecimalLoop(v_b_1872_, v_stop_1873_, v_i_1874_, v_st_1875_);
lean_dec(v_stop_1873_);
lean_dec_ref(v_b_1872_);
return v_res_1876_;
}
}
LEAN_EXPORT uint32_t l_Lean_Runtime_Big_pow10(uint32_t v_n_1877_, uint32_t v_acc_1878_){
_start:
{
uint32_t v___x_1879_; uint8_t v___x_1880_; 
v___x_1879_ = 0;
v___x_1880_ = lean_uint32_dec_eq(v_n_1877_, v___x_1879_);
if (v___x_1880_ == 0)
{
uint32_t v___x_1881_; uint32_t v___x_1882_; uint32_t v___x_1883_; uint32_t v___x_1884_; 
v___x_1881_ = 1;
v___x_1882_ = lean_uint32_sub(v_n_1877_, v___x_1881_);
v___x_1883_ = 10;
v___x_1884_ = lean_uint32_mul(v_acc_1878_, v___x_1883_);
v_n_1877_ = v___x_1882_;
v_acc_1878_ = v___x_1884_;
goto _start;
}
else
{
return v_acc_1878_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_pow10___boxed(lean_object* v_n_1886_, lean_object* v_acc_1887_){
_start:
{
uint32_t v_n_boxed_1888_; uint32_t v_acc_boxed_1889_; uint32_t v_res_1890_; lean_object* v_r_1891_; 
v_n_boxed_1888_ = lean_unbox_uint32(v_n_1886_);
lean_dec(v_n_1886_);
v_acc_boxed_1889_ = lean_unbox_uint32(v_acc_1887_);
lean_dec(v_acc_1887_);
v_res_1890_ = l_Lean_Runtime_Big_pow10(v_n_boxed_1888_, v_acc_boxed_1889_);
v_r_1891_ = lean_box_uint32(v_res_1890_);
return v_r_1891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofDigits(lean_object* v_b_1892_, lean_object* v_lo_1893_, lean_object* v_len_1894_){
_start:
{
lean_object* v___x_1895_; lean_object* v___x_1896_; uint8_t v___x_1897_; lean_object* v___x_1898_; uint32_t v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v_acc_1902_; uint32_t v_chunk_1903_; uint32_t v_ndig_1904_; uint32_t v___x_1905_; uint32_t v___x_1906_; uint64_t v___x_1907_; uint64_t v___x_1908_; lean_object* v___x_1909_; 
v___x_1895_ = lean_nat_add(v_lo_1893_, v_len_1894_);
v___x_1896_ = lean_unsigned_to_nat(0u);
v___x_1897_ = 0;
v___x_1898_ = lean_byte_array_replicate(v___x_1896_, v___x_1897_);
v___x_1899_ = 0;
v___x_1900_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1900_, 0, v___x_1898_);
lean_ctor_set_uint32(v___x_1900_, sizeof(void*)*1, v___x_1899_);
lean_ctor_set_uint32(v___x_1900_, sizeof(void*)*1 + 4, v___x_1899_);
v___x_1901_ = l_Lean_Runtime_Big_ofDecimalLoop(v_b_1892_, v___x_1895_, v_lo_1893_, v___x_1900_);
lean_dec(v___x_1895_);
v_acc_1902_ = lean_ctor_get(v___x_1901_, 0);
lean_inc_ref(v_acc_1902_);
v_chunk_1903_ = lean_ctor_get_uint32(v___x_1901_, sizeof(void*)*1);
v_ndig_1904_ = lean_ctor_get_uint32(v___x_1901_, sizeof(void*)*1 + 4);
lean_dec_ref(v___x_1901_);
v___x_1905_ = 1;
v___x_1906_ = l_Lean_Runtime_Big_pow10(v_ndig_1904_, v___x_1905_);
v___x_1907_ = lean_uint32_to_uint64(v___x_1906_);
v___x_1908_ = lean_uint32_to_uint64(v_chunk_1903_);
v___x_1909_ = l_Lean_Runtime_Big_mulAddSmall(v_acc_1902_, v___x_1907_, v___x_1908_);
lean_dec_ref(v_acc_1902_);
return v___x_1909_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofDigits___boxed(lean_object* v_b_1910_, lean_object* v_lo_1911_, lean_object* v_len_1912_){
_start:
{
lean_object* v_res_1913_; 
v_res_1913_ = l_Lean_Runtime_Big_ofDigits(v_b_1910_, v_lo_1911_, v_len_1912_);
lean_dec(v_len_1912_);
lean_dec_ref(v_b_1910_);
return v_res_1913_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_chunksLoop_spec__0___redArg___lam__0(lean_object* v_fst_1914_, lean_object* v_____r_1915_, lean_object* v_acc_1916_){
_start:
{
lean_object* v___x_1917_; lean_object* v___x_1918_; 
v___x_1917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1917_, 0, v_fst_1914_);
lean_ctor_set(v___x_1917_, 1, v_acc_1916_);
v___x_1918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1918_, 0, v___x_1917_);
return v___x_1918_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_chunksLoop_spec__0___redArg(lean_object* v_a_1919_){
_start:
{
lean_object* v___y_1921_; lean_object* v_fst_1925_; lean_object* v_snd_1926_; lean_object* v___x_1928_; uint8_t v_isShared_1929_; uint8_t v_isSharedCheck_1963_; 
v_fst_1925_ = lean_ctor_get(v_a_1919_, 0);
v_snd_1926_ = lean_ctor_get(v_a_1919_, 1);
v_isSharedCheck_1963_ = !lean_is_exclusive(v_a_1919_);
if (v_isSharedCheck_1963_ == 0)
{
v___x_1928_ = v_a_1919_;
v_isShared_1929_ = v_isSharedCheck_1963_;
goto v_resetjp_1927_;
}
else
{
lean_inc(v_snd_1926_);
lean_inc(v_fst_1925_);
lean_dec(v_a_1919_);
v___x_1928_ = lean_box(0);
v_isShared_1929_ = v_isSharedCheck_1963_;
goto v_resetjp_1927_;
}
v___jp_1920_:
{
if (lean_obj_tag(v___y_1921_) == 0)
{
lean_object* v_a_1922_; 
v_a_1922_ = lean_ctor_get(v___y_1921_, 0);
lean_inc(v_a_1922_);
lean_dec_ref_known(v___y_1921_, 1);
return v_a_1922_;
}
else
{
lean_object* v_a_1923_; 
v_a_1923_ = lean_ctor_get(v___y_1921_, 0);
lean_inc(v_a_1923_);
lean_dec_ref_known(v___y_1921_, 1);
v_a_1919_ = v_a_1923_;
goto _start;
}
}
v_resetjp_1927_:
{
size_t v___x_1930_; size_t v___x_1931_; size_t v___x_1932_; size_t v___x_1933_; uint8_t v___x_1934_; 
v___x_1930_ = lean_sarray_size(v_fst_1925_);
v___x_1931_ = ((size_t)3ULL);
v___x_1932_ = lean_usize_shift_right(v___x_1930_, v___x_1931_);
v___x_1933_ = ((size_t)0ULL);
v___x_1934_ = lean_usize_dec_eq(v___x_1932_, v___x_1933_);
if (v___x_1934_ == 0)
{
uint64_t v___x_1935_; lean_object* v___x_1936_; lean_object* v_fst_1937_; lean_object* v_snd_1938_; uint64_t v___x_1939_; uint64_t v___x_1940_; uint64_t v___x_1941_; uint32_t v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; size_t v___x_1953_; size_t v___x_1954_; uint8_t v___x_1955_; 
lean_del_object(v___x_1928_);
v___x_1935_ = 1000000000000000000ULL;
v___x_1936_ = l_Lean_Runtime_Big_divModSmall(v_fst_1925_, v___x_1935_);
lean_dec(v_fst_1925_);
v_fst_1937_ = lean_ctor_get(v___x_1936_, 0);
lean_inc(v_fst_1937_);
v_snd_1938_ = lean_ctor_get(v___x_1936_, 1);
lean_inc(v_snd_1938_);
lean_dec_ref(v___x_1936_);
v___x_1939_ = 1000000000ULL;
v___x_1940_ = lean_unbox_uint64(v_snd_1938_);
v___x_1941_ = lean_uint64_mod(v___x_1940_, v___x_1939_);
v___x_1942_ = lean_uint64_to_uint32(v___x_1941_);
v___x_1943_ = lean_box_uint32(v___x_1942_);
v___x_1944_ = lean_array_push(v_snd_1926_, v___x_1943_);
v___x_1953_ = lean_sarray_size(v_fst_1937_);
v___x_1954_ = lean_usize_shift_right(v___x_1953_, v___x_1931_);
v___x_1955_ = lean_usize_dec_eq(v___x_1954_, v___x_1933_);
if (v___x_1955_ == 0)
{
goto v___jp_1945_;
}
else
{
uint64_t v___x_1956_; uint8_t v___x_1957_; 
v___x_1956_ = lean_unbox_uint64(v_snd_1938_);
v___x_1957_ = lean_uint64_dec_le(v___x_1939_, v___x_1956_);
if (v___x_1957_ == 0)
{
lean_object* v___x_1958_; lean_object* v___x_1959_; 
lean_dec(v_snd_1938_);
v___x_1958_ = lean_box(0);
v___x_1959_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_chunksLoop_spec__0___redArg___lam__0(v_fst_1937_, v___x_1958_, v___x_1944_);
v___y_1921_ = v___x_1959_;
goto v___jp_1920_;
}
else
{
goto v___jp_1945_;
}
}
v___jp_1945_:
{
uint64_t v___x_1946_; uint64_t v___x_1947_; uint32_t v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; 
v___x_1946_ = lean_unbox_uint64(v_snd_1938_);
lean_dec(v_snd_1938_);
v___x_1947_ = lean_uint64_div(v___x_1946_, v___x_1939_);
v___x_1948_ = lean_uint64_to_uint32(v___x_1947_);
v___x_1949_ = lean_box_uint32(v___x_1948_);
v___x_1950_ = lean_array_push(v___x_1944_, v___x_1949_);
v___x_1951_ = lean_box(0);
v___x_1952_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_chunksLoop_spec__0___redArg___lam__0(v_fst_1937_, v___x_1951_, v___x_1950_);
v___y_1921_ = v___x_1952_;
goto v___jp_1920_;
}
}
else
{
lean_object* v___x_1961_; 
if (v_isShared_1929_ == 0)
{
v___x_1961_ = v___x_1928_;
goto v_reusejp_1960_;
}
else
{
lean_object* v_reuseFailAlloc_1962_; 
v_reuseFailAlloc_1962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1962_, 0, v_fst_1925_);
lean_ctor_set(v_reuseFailAlloc_1962_, 1, v_snd_1926_);
v___x_1961_ = v_reuseFailAlloc_1962_;
goto v_reusejp_1960_;
}
v_reusejp_1960_:
{
return v___x_1961_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_chunksLoop(lean_object* v_a_1964_, lean_object* v_acc_1965_){
_start:
{
lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v_snd_1968_; 
v___x_1966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1966_, 0, v_a_1964_);
lean_ctor_set(v___x_1966_, 1, v_acc_1965_);
v___x_1967_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_chunksLoop_spec__0___redArg(v___x_1966_);
v_snd_1968_ = lean_ctor_get(v___x_1967_, 1);
lean_inc(v_snd_1968_);
lean_dec_ref(v___x_1967_);
return v_snd_1968_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_chunksLoop_spec__0(lean_object* v_inst_1969_, lean_object* v_a_1970_){
_start:
{
lean_object* v___x_1971_; 
v___x_1971_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_chunksLoop_spec__0___redArg(v_a_1970_);
return v___x_1971_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Runtime_Big_renderDecimal_spec__0(lean_object* v_x_1972_, lean_object* v_x_1973_){
_start:
{
lean_object* v_zero_1974_; uint8_t v_isZero_1975_; 
v_zero_1974_ = lean_unsigned_to_nat(0u);
v_isZero_1975_ = lean_nat_dec_eq(v_x_1972_, v_zero_1974_);
if (v_isZero_1975_ == 1)
{
lean_dec(v_x_1972_);
return v_x_1973_;
}
else
{
uint32_t v___x_1976_; lean_object* v_one_1977_; lean_object* v_n_1978_; lean_object* v___x_1979_; 
v___x_1976_ = 48;
v_one_1977_ = lean_unsigned_to_nat(1u);
v_n_1978_ = lean_nat_sub(v_x_1972_, v_one_1977_);
lean_dec(v_x_1972_);
v___x_1979_ = lean_string_push(v_x_1973_, v___x_1976_);
v_x_1972_ = v_n_1978_;
v_x_1973_ = v___x_1979_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Runtime_Big_renderDecimal_spec__1(lean_object* v_as_1981_, size_t v_i_1982_, size_t v_stop_1983_, lean_object* v_b_1984_){
_start:
{
uint8_t v___x_1985_; 
v___x_1985_ = lean_usize_dec_eq(v_i_1982_, v_stop_1983_);
if (v___x_1985_ == 0)
{
size_t v___x_1986_; size_t v___x_1987_; lean_object* v___x_1988_; uint32_t v___x_1989_; lean_object* v___x_1990_; lean_object* v_d_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; 
v___x_1986_ = ((size_t)1ULL);
v___x_1987_ = lean_usize_sub(v_i_1982_, v___x_1986_);
v___x_1988_ = lean_array_uget_borrowed(v_as_1981_, v___x_1987_);
v___x_1989_ = lean_unbox_uint32(v___x_1988_);
v___x_1990_ = lean_uint32_to_nat(v___x_1989_);
v_d_1991_ = l_Nat_reprFast(v___x_1990_);
lean_dec(v___x_1990_);
v___x_1992_ = lean_mk_string_unchecked("", 0, 0);
v___x_1993_ = lean_unsigned_to_nat(9u);
v___x_1994_ = lean_string_length(v_d_1991_);
v___x_1995_ = lean_nat_sub(v___x_1993_, v___x_1994_);
v___x_1996_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Runtime_Big_renderDecimal_spec__0(v___x_1995_, v___x_1992_);
v___x_1997_ = lean_string_append(v_b_1984_, v___x_1996_);
lean_dec_ref(v___x_1996_);
v___x_1998_ = lean_string_append(v___x_1997_, v_d_1991_);
lean_dec_ref(v_d_1991_);
v_i_1982_ = v___x_1987_;
v_b_1984_ = v___x_1998_;
goto _start;
}
else
{
return v_b_1984_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Runtime_Big_renderDecimal_spec__1___boxed(lean_object* v_as_2000_, lean_object* v_i_2001_, lean_object* v_stop_2002_, lean_object* v_b_2003_){
_start:
{
size_t v_i_boxed_2004_; size_t v_stop_boxed_2005_; lean_object* v_res_2006_; 
v_i_boxed_2004_ = lean_unbox_usize(v_i_2001_);
lean_dec(v_i_2001_);
v_stop_boxed_2005_ = lean_unbox_usize(v_stop_2002_);
lean_dec(v_stop_2002_);
v_res_2006_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Runtime_Big_renderDecimal_spec__1(v_as_2000_, v_i_boxed_2004_, v_stop_boxed_2005_, v_b_2003_);
lean_dec_ref(v_as_2000_);
return v_res_2006_;
}
}
static lean_object* _init_l_Lean_Runtime_Big_renderDecimal___boxed__const__1(void){
_start:
{
uint32_t v___x_2007_; lean_object* v___x_2008_; 
v___x_2007_ = 0;
v___x_2008_ = lean_box_uint32(v___x_2007_);
return v___x_2008_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_renderDecimal(lean_object* v_chunks_2009_){
_start:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; uint8_t v___x_2012_; 
v___x_2010_ = lean_array_get_size(v_chunks_2009_);
v___x_2011_ = lean_unsigned_to_nat(0u);
v___x_2012_ = lean_nat_dec_eq(v___x_2010_, v___x_2011_);
if (v___x_2012_ == 0)
{
lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; uint32_t v___x_2017_; lean_object* v___x_2018_; lean_object* v_top_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; uint8_t v___x_2022_; 
v___x_2013_ = lean_unsigned_to_nat(1u);
v___x_2014_ = lean_nat_sub(v___x_2010_, v___x_2013_);
v___x_2015_ = l_Lean_Runtime_Big_renderDecimal___boxed__const__1;
v___x_2016_ = lean_array_get_borrowed(v___x_2015_, v_chunks_2009_, v___x_2014_);
lean_dec(v___x_2014_);
v___x_2017_ = lean_unbox_uint32(v___x_2016_);
v___x_2018_ = lean_uint32_to_nat(v___x_2017_);
v_top_2019_ = l_Nat_reprFast(v___x_2018_);
lean_dec(v___x_2018_);
v___x_2020_ = lean_array_pop(v_chunks_2009_);
v___x_2021_ = lean_array_get_size(v___x_2020_);
v___x_2022_ = lean_nat_dec_lt(v___x_2011_, v___x_2021_);
if (v___x_2022_ == 0)
{
lean_dec_ref(v___x_2020_);
return v_top_2019_;
}
else
{
size_t v___x_2023_; size_t v___x_2024_; lean_object* v___x_2025_; 
v___x_2023_ = lean_usize_of_nat(v___x_2021_);
v___x_2024_ = ((size_t)0ULL);
v___x_2025_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Runtime_Big_renderDecimal_spec__1(v___x_2020_, v___x_2023_, v___x_2024_, v_top_2019_);
lean_dec_ref(v___x_2020_);
return v___x_2025_;
}
}
else
{
lean_object* v___x_2026_; 
lean_dec_ref(v_chunks_2009_);
v___x_2026_ = lean_mk_string_unchecked("0", 1, 1);
return v___x_2026_;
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
lean_object* runtime_initialize_Init_While(uint8_t builtin);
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
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Runtime_Big_maxBytes = _init_l_Lean_Runtime_Big_maxBytes();
lean_mark_persistent(l_Lean_Runtime_Big_maxBytes);
l_Lean_Runtime_Big_BigNat_empty = _init_l_Lean_Runtime_Big_BigNat_empty();
lean_mark_persistent(l_Lean_Runtime_Big_BigNat_empty);
l_Lean_Runtime_Big_BigNat_instInhabited = _init_l_Lean_Runtime_Big_BigNat_instInhabited();
lean_mark_persistent(l_Lean_Runtime_Big_BigNat_instInhabited);
l_Lean_Runtime_Big_instMonadRes = _init_l_Lean_Runtime_Big_instMonadRes();
lean_mark_persistent(l_Lean_Runtime_Big_instMonadRes);
l_Lean_Runtime_Big_renderDecimal___boxed__const__1 = _init_l_Lean_Runtime_Big_renderDecimal___boxed__const__1();
lean_mark_persistent(l_Lean_Runtime_Big_renderDecimal___boxed__const__1);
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
lean_object* initialize_Init_While(uint8_t builtin);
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
res = initialize_Init_While(builtin);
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
