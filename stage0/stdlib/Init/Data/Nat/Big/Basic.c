// Lean compiler output
// Module: Init.Data.Nat.Big.Basic
// Imports: public import Init.Data.ByteArray.Lemmas public import Init.Data.ByteArray.Extra public import Init.Data.ByteArray.Wide public import Init.Data.String.Defs public import Init.Data.Ord.Basic public import Init.Data.UInt.Log2 public import Init.Data.UInt.Wide public import Init.Data.UInt.Basic public import Init.Data.Repr public import Init.Data.Array.Basic import all Init.Data.ByteArray.Extra import all Init.Data.ByteArray.Wide import Init.Data.Array.Extract public import Init.Omega public import Init.ByCases public import Init.Data.UInt.Lemmas public import Init.Data.UInt.Bitwise public import Init.Data.Nat.Lemmas public import Init.Data.Nat.Bitwise.Lemmas public import Init.Data.Array.Lemmas public import Init.Data.String.Length public import Init.While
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
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_zeros___redArg(size_t v_k_67_){
_start:
{
lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; uint8_t v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; 
v___x_68_ = lean_usize_to_nat(v_k_67_);
v___x_69_ = lean_unsigned_to_nat(8u);
v___x_70_ = lean_nat_mul(v___x_68_, v___x_69_);
lean_dec(v___x_68_);
v___x_71_ = lean_unsigned_to_nat(1u);
v___x_72_ = lean_nat_add(v___x_70_, v___x_71_);
v___x_73_ = 0;
v___x_74_ = lean_byte_array_replicate(v___x_72_, v___x_73_);
lean_dec(v___x_72_);
v___x_75_ = lean_byte_array_shrink(v___x_74_, v___x_70_);
lean_dec(v___x_70_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_zeros___redArg___boxed(lean_object* v_k_76_){
_start:
{
size_t v_k_boxed_77_; lean_object* v_res_78_; 
v_k_boxed_77_ = lean_unbox_usize(v_k_76_);
lean_dec(v_k_76_);
v_res_78_ = l_Lean_Runtime_Big_BigNat_zeros___redArg(v_k_boxed_77_);
return v_res_78_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_zeros(size_t v_k_79_, lean_object* v_h_80_){
_start:
{
lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; uint8_t v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_81_ = lean_usize_to_nat(v_k_79_);
v___x_82_ = lean_unsigned_to_nat(8u);
v___x_83_ = lean_nat_mul(v___x_81_, v___x_82_);
lean_dec(v___x_81_);
v___x_84_ = lean_unsigned_to_nat(1u);
v___x_85_ = lean_nat_add(v___x_83_, v___x_84_);
v___x_86_ = 0;
v___x_87_ = lean_byte_array_replicate(v___x_85_, v___x_86_);
lean_dec(v___x_85_);
v___x_88_ = lean_byte_array_shrink(v___x_87_, v___x_83_);
lean_dec(v___x_83_);
return v___x_88_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_zeros___boxed(lean_object* v_k_89_, lean_object* v_h_90_){
_start:
{
size_t v_k_boxed_91_; lean_object* v_res_92_; 
v_k_boxed_91_ = lean_unbox_usize(v_k_89_);
lean_dec(v_k_89_);
v_res_92_ = l_Lean_Runtime_Big_BigNat_zeros(v_k_boxed_91_, v_h_90_);
return v_res_92_;
}
}
static lean_object* _init_l_Lean_Runtime_Big_BigNat_empty(void){
_start:
{
lean_object* v___x_93_; uint8_t v___x_94_; lean_object* v___x_95_; 
v___x_93_ = lean_unsigned_to_nat(0u);
v___x_94_ = 0;
v___x_95_ = lean_byte_array_replicate(v___x_93_, v___x_94_);
return v___x_95_;
}
}
static lean_object* _init_l_Lean_Runtime_Big_BigNat_instInhabited(void){
_start:
{
lean_object* v___x_96_; uint8_t v___x_97_; lean_object* v___x_98_; 
v___x_96_ = lean_unsigned_to_nat(0u);
v___x_97_ = 0;
v___x_98_ = lean_byte_array_replicate(v___x_96_, v___x_97_);
return v___x_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_outOfMemory___boxed(lean_object* v_x_00___x40_Init_Data_Nat_Big_Basic_3677976964____hygCtx___hyg_100_){
_start:
{
lean_object* v_res_101_; 
v_res_101_ = lean_bignum_panic_out_of_memory(v_x_00___x40_Init_Data_Nat_Big_Basic_3677976964____hygCtx___hyg_100_);
return v_res_101_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_take___redArg(lean_object* v_a_102_, size_t v_k_103_){
_start:
{
lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; 
v___x_104_ = lean_usize_to_nat(v_k_103_);
v___x_105_ = lean_unsigned_to_nat(8u);
v___x_106_ = lean_nat_mul(v___x_104_, v___x_105_);
lean_dec(v___x_104_);
v___x_107_ = lean_byte_array_shrink(v_a_102_, v___x_106_);
lean_dec(v___x_106_);
return v___x_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_take___redArg___boxed(lean_object* v_a_108_, lean_object* v_k_109_){
_start:
{
size_t v_k_boxed_110_; lean_object* v_res_111_; 
v_k_boxed_110_ = lean_unbox_usize(v_k_109_);
lean_dec(v_k_109_);
v_res_111_ = l_Lean_Runtime_Big_BigNat_take___redArg(v_a_108_, v_k_boxed_110_);
return v_res_111_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_take(lean_object* v_a_112_, size_t v_k_113_, lean_object* v_hk_114_){
_start:
{
lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; 
v___x_115_ = lean_usize_to_nat(v_k_113_);
v___x_116_ = lean_unsigned_to_nat(8u);
v___x_117_ = lean_nat_mul(v___x_115_, v___x_116_);
lean_dec(v___x_115_);
v___x_118_ = lean_byte_array_shrink(v_a_112_, v___x_117_);
lean_dec(v___x_117_);
return v___x_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_take___boxed(lean_object* v_a_119_, lean_object* v_k_120_, lean_object* v_hk_121_){
_start:
{
size_t v_k_boxed_122_; lean_object* v_res_123_; 
v_k_boxed_122_ = lean_unbox_usize(v_k_120_);
lean_dec(v_k_120_);
v_res_123_ = l_Lean_Runtime_Big_BigNat_take(v_a_119_, v_k_boxed_122_, v_hk_121_);
return v_res_123_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_Big_BigNat_topNonzero___redArg(lean_object* v_a_124_, size_t v_k_125_){
_start:
{
lean_object* v___x_126_; lean_object* v___x_127_; uint8_t v___x_128_; 
v___x_126_ = lean_unsigned_to_nat(0u);
v___x_127_ = lean_usize_to_nat(v_k_125_);
v___x_128_ = lean_nat_dec_lt(v___x_126_, v___x_127_);
lean_dec(v___x_127_);
if (v___x_128_ == 0)
{
return v_k_125_;
}
else
{
size_t v___x_129_; size_t v___x_130_; size_t v___x_131_; size_t v___x_132_; uint64_t v___x_133_; uint64_t v___x_134_; uint8_t v___x_135_; 
v___x_129_ = ((size_t)1ULL);
v___x_130_ = lean_usize_sub(v_k_125_, v___x_129_);
v___x_131_ = ((size_t)3ULL);
v___x_132_ = lean_usize_shift_left(v___x_130_, v___x_131_);
v___x_133_ = lean_byte_array_uget_uint64_le(v_a_124_, v___x_132_);
v___x_134_ = 0ULL;
v___x_135_ = lean_uint64_dec_eq(v___x_133_, v___x_134_);
if (v___x_135_ == 0)
{
return v_k_125_;
}
else
{
v_k_125_ = v___x_130_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_topNonzero___redArg___boxed(lean_object* v_a_137_, lean_object* v_k_138_){
_start:
{
size_t v_k_boxed_139_; size_t v_res_140_; lean_object* v_r_141_; 
v_k_boxed_139_ = lean_unbox_usize(v_k_138_);
lean_dec(v_k_138_);
v_res_140_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v_a_137_, v_k_boxed_139_);
lean_dec_ref(v_a_137_);
v_r_141_ = lean_box_usize(v_res_140_);
return v_r_141_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_Big_BigNat_topNonzero(lean_object* v_a_142_, size_t v_k_143_, lean_object* v_hk_144_){
_start:
{
size_t v___x_145_; 
v___x_145_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v_a_142_, v_k_143_);
return v___x_145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_topNonzero___boxed(lean_object* v_a_146_, lean_object* v_k_147_, lean_object* v_hk_148_){
_start:
{
size_t v_k_boxed_149_; size_t v_res_150_; lean_object* v_r_151_; 
v_k_boxed_149_ = lean_unbox_usize(v_k_147_);
lean_dec(v_k_147_);
v_res_150_ = l_Lean_Runtime_Big_BigNat_topNonzero(v_a_146_, v_k_boxed_149_, v_hk_148_);
lean_dec_ref(v_a_146_);
v_r_151_ = lean_box_usize(v_res_150_);
return v_r_151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigNat_normalize(lean_object* v_a_152_){
_start:
{
size_t v___x_153_; size_t v___x_154_; size_t v___x_155_; size_t v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; 
v___x_153_ = lean_sarray_size(v_a_152_);
v___x_154_ = ((size_t)3ULL);
v___x_155_ = lean_usize_shift_right(v___x_153_, v___x_154_);
v___x_156_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v_a_152_, v___x_155_);
v___x_157_ = lean_usize_to_nat(v___x_156_);
v___x_158_ = lean_unsigned_to_nat(8u);
v___x_159_ = lean_nat_mul(v___x_157_, v___x_158_);
lean_dec(v___x_157_);
v___x_160_ = lean_byte_array_shrink(v_a_152_, v___x_159_);
lean_dec(v___x_159_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_pure___redArg(lean_object* v_a_161_){
_start:
{
lean_inc(v_a_161_);
return v_a_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_pure___redArg___boxed(lean_object* v_a_162_){
_start:
{
lean_object* v_res_163_; 
v_res_163_ = l_Lean_Runtime_Big_Res_pure___redArg(v_a_162_);
lean_dec(v_a_162_);
return v_res_163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_pure(lean_object* v_00_u03b1_164_, lean_object* v_a_165_){
_start:
{
lean_inc(v_a_165_);
return v_a_165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_pure___boxed(lean_object* v_00_u03b1_166_, lean_object* v_a_167_){
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l_Lean_Runtime_Big_Res_pure(v_00_u03b1_166_, v_a_167_);
lean_dec(v_a_167_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_bind___redArg(lean_object* v_x_169_, lean_object* v_f_170_){
_start:
{
lean_object* v___x_171_; 
v___x_171_ = lean_apply_1(v_f_170_, v_x_169_);
return v___x_171_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_bind(lean_object* v_00_u03b1_172_, lean_object* v_00_u03b2_173_, lean_object* v_x_174_, lean_object* v_f_175_){
_start:
{
lean_object* v___x_176_; 
v___x_176_ = lean_apply_1(v_f_175_, v_x_174_);
return v___x_176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_map___redArg(lean_object* v_f_177_, lean_object* v_x_178_){
_start:
{
lean_object* v___x_179_; 
v___x_179_ = lean_apply_1(v_f_177_, v_x_178_);
return v___x_179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_map(lean_object* v_00_u03b1_180_, lean_object* v_00_u03b2_181_, lean_object* v_f_182_, lean_object* v_x_183_){
_start:
{
lean_object* v___x_184_; 
v___x_184_ = lean_apply_1(v_f_182_, v_x_183_);
return v___x_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__0(lean_object* v_00_u03b1_185_, lean_object* v_00_u03b2_186_, lean_object* v___y_187_, lean_object* v___y_188_){
_start:
{
lean_inc(v___y_187_);
return v___y_187_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__0___boxed(lean_object* v_00_u03b1_189_, lean_object* v_00_u03b2_190_, lean_object* v___y_191_, lean_object* v___y_192_){
_start:
{
lean_object* v_res_193_; 
v_res_193_ = l_Lean_Runtime_Big_instMonadRes___lam__0(v_00_u03b1_189_, v_00_u03b2_190_, v___y_191_, v___y_192_);
lean_dec(v___y_192_);
lean_dec(v___y_191_);
return v_res_193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__1(lean_object* v_00_u03b1_194_, lean_object* v_00_u03b2_195_, lean_object* v_f_196_, lean_object* v_x_197_){
_start:
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_198_ = lean_box(0);
v___x_199_ = lean_apply_1(v_x_197_, v___x_198_);
v___x_200_ = lean_apply_1(v_f_196_, v___x_199_);
return v___x_200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__2(lean_object* v_00_u03b1_201_, lean_object* v_00_u03b2_202_, lean_object* v_x_203_, lean_object* v_y_204_){
_start:
{
lean_inc(v_x_203_);
return v_x_203_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__2___boxed(lean_object* v_00_u03b1_205_, lean_object* v_00_u03b2_206_, lean_object* v_x_207_, lean_object* v_y_208_){
_start:
{
lean_object* v_res_209_; 
v_res_209_ = l_Lean_Runtime_Big_instMonadRes___lam__2(v_00_u03b1_205_, v_00_u03b2_206_, v_x_207_, v_y_208_);
lean_dec(v_y_208_);
lean_dec(v_x_207_);
return v_res_209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__3(lean_object* v_00_u03b1_210_, lean_object* v_00_u03b2_211_, lean_object* v_x_212_, lean_object* v_y_213_){
_start:
{
lean_object* v___x_214_; lean_object* v___x_215_; 
v___x_214_ = lean_box(0);
v___x_215_ = lean_apply_1(v_y_213_, v___x_214_);
return v___x_215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_instMonadRes___lam__3___boxed(lean_object* v_00_u03b1_216_, lean_object* v_00_u03b2_217_, lean_object* v_x_218_, lean_object* v_y_219_){
_start:
{
lean_object* v_res_220_; 
v_res_220_ = l_Lean_Runtime_Big_instMonadRes___lam__3(v_00_u03b1_216_, v_00_u03b2_217_, v_x_218_, v_y_219_);
lean_dec(v_x_218_);
return v_res_220_;
}
}
static lean_object* _init_l_Lean_Runtime_Big_instMonadRes(void){
_start:
{
lean_object* v___f_221_; lean_object* v___f_222_; lean_object* v___f_223_; lean_object* v___f_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; 
v___f_221_ = lean_alloc_closure((void*)(l_Lean_Runtime_Big_instMonadRes___lam__0___boxed), 4, 0);
v___f_222_ = lean_alloc_closure((void*)(l_Lean_Runtime_Big_instMonadRes___lam__1), 4, 0);
v___f_223_ = lean_alloc_closure((void*)(l_Lean_Runtime_Big_instMonadRes___lam__2___boxed), 4, 0);
v___f_224_ = lean_alloc_closure((void*)(l_Lean_Runtime_Big_instMonadRes___lam__3___boxed), 4, 0);
v___x_225_ = lean_alloc_closure((void*)(l_Lean_Runtime_Big_Res_map), 4, 0);
v___x_226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_226_, 0, v___x_225_);
lean_ctor_set(v___x_226_, 1, v___f_221_);
v___x_227_ = lean_alloc_closure((void*)(l_Lean_Runtime_Big_Res_pure___boxed), 2, 0);
v___x_228_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_228_, 0, v___x_226_);
lean_ctor_set(v___x_228_, 1, v___x_227_);
lean_ctor_set(v___x_228_, 2, v___f_222_);
lean_ctor_set(v___x_228_, 3, v___f_223_);
lean_ctor_set(v___x_228_, 4, v___f_224_);
v___x_229_ = lean_alloc_closure((void*)(l_Lean_Runtime_Big_Res_bind), 4, 0);
v___x_230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_230_, 0, v___x_228_);
lean_ctor_set(v___x_230_, 1, v___x_229_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_oom___redArg(){
_start:
{
lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_232_ = lean_box(0);
v___x_233_ = lean_bignum_panic_out_of_memory(v___x_232_);
return v___x_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_oom___redArg___boxed(lean_object* v___dummy_234_){
_start:
{
lean_object* v_res_235_; 
v_res_235_ = l_Lean_Runtime_Big_Res_oom___redArg();
return v_res_235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_oom(lean_object* v_x_236_){
_start:
{
lean_object* v___x_237_; lean_object* v___x_238_; 
v___x_237_ = lean_box(0);
v___x_238_ = lean_bignum_panic_out_of_memory(v___x_237_);
return v___x_238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_attach___redArg(lean_object* v_x_239_){
_start:
{
lean_inc(v_x_239_);
return v_x_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_attach___redArg___boxed(lean_object* v_x_240_){
_start:
{
lean_object* v_res_241_; 
v_res_241_ = l_Lean_Runtime_Big_Res_attach___redArg(v_x_240_);
lean_dec(v_x_240_);
return v_res_241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_attach(lean_object* v_00_u03b1_242_, lean_object* v_x_243_){
_start:
{
lean_inc(v_x_243_);
return v_x_243_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_Res_attach___boxed(lean_object* v_00_u03b1_244_, lean_object* v_x_245_){
_start:
{
lean_object* v_res_246_; 
v_res_246_ = l_Lean_Runtime_Big_Res_attach(v_00_u03b1_244_, v_x_245_);
lean_dec(v_x_245_);
return v_res_246_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addc(uint64_t v_a_247_, uint64_t v_b_248_, uint64_t v_k_249_){
_start:
{
uint64_t v_s_250_; uint64_t v_t_251_; uint64_t v___y_253_; uint64_t v___y_254_; uint64_t v___y_260_; uint8_t v___x_264_; 
v_s_250_ = lean_uint64_add(v_a_247_, v_b_248_);
v_t_251_ = lean_uint64_add(v_s_250_, v_k_249_);
v___x_264_ = lean_uint64_dec_lt(v_s_250_, v_a_247_);
if (v___x_264_ == 0)
{
uint64_t v___x_265_; 
v___x_265_ = 0ULL;
v___y_260_ = v___x_265_;
goto v___jp_259_;
}
else
{
uint64_t v___x_266_; 
v___x_266_ = 1ULL;
v___y_260_ = v___x_266_;
goto v___jp_259_;
}
v___jp_252_:
{
uint64_t v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; 
v___x_255_ = lean_uint64_add(v___y_253_, v___y_254_);
v___x_256_ = lean_box_uint64(v_t_251_);
v___x_257_ = lean_box_uint64(v___x_255_);
v___x_258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_258_, 0, v___x_256_);
lean_ctor_set(v___x_258_, 1, v___x_257_);
return v___x_258_;
}
v___jp_259_:
{
uint8_t v___x_261_; 
v___x_261_ = lean_uint64_dec_lt(v_t_251_, v_s_250_);
if (v___x_261_ == 0)
{
uint64_t v___x_262_; 
v___x_262_ = 0ULL;
v___y_253_ = v___y_260_;
v___y_254_ = v___x_262_;
goto v___jp_252_;
}
else
{
uint64_t v___x_263_; 
v___x_263_ = 1ULL;
v___y_253_ = v___y_260_;
v___y_254_ = v___x_263_;
goto v___jp_252_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addc___boxed(lean_object* v_a_267_, lean_object* v_b_268_, lean_object* v_k_269_){
_start:
{
uint64_t v_a_boxed_270_; uint64_t v_b_boxed_271_; uint64_t v_k_boxed_272_; lean_object* v_res_273_; 
v_a_boxed_270_ = lean_unbox_uint64(v_a_267_);
lean_dec_ref(v_a_267_);
v_b_boxed_271_ = lean_unbox_uint64(v_b_268_);
lean_dec_ref(v_b_268_);
v_k_boxed_272_ = lean_unbox_uint64(v_k_269_);
lean_dec_ref(v_k_269_);
v_res_273_ = l_Lean_Runtime_Big_addc(v_a_boxed_270_, v_b_boxed_271_, v_k_boxed_272_);
return v_res_273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subb(uint64_t v_a_274_, uint64_t v_b_275_, uint64_t v_k_276_){
_start:
{
uint64_t v_d_277_; uint64_t v___x_278_; uint64_t v___y_280_; uint64_t v___y_281_; uint64_t v___y_287_; uint8_t v___x_291_; 
v_d_277_ = lean_uint64_sub(v_a_274_, v_b_275_);
v___x_278_ = lean_uint64_sub(v_d_277_, v_k_276_);
v___x_291_ = lean_uint64_dec_lt(v_a_274_, v_b_275_);
if (v___x_291_ == 0)
{
uint64_t v___x_292_; 
v___x_292_ = 0ULL;
v___y_287_ = v___x_292_;
goto v___jp_286_;
}
else
{
uint64_t v___x_293_; 
v___x_293_ = 1ULL;
v___y_287_ = v___x_293_;
goto v___jp_286_;
}
v___jp_279_:
{
uint64_t v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; 
v___x_282_ = lean_uint64_add(v___y_280_, v___y_281_);
v___x_283_ = lean_box_uint64(v___x_278_);
v___x_284_ = lean_box_uint64(v___x_282_);
v___x_285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_285_, 0, v___x_283_);
lean_ctor_set(v___x_285_, 1, v___x_284_);
return v___x_285_;
}
v___jp_286_:
{
uint8_t v___x_288_; 
v___x_288_ = lean_uint64_dec_lt(v_d_277_, v_k_276_);
if (v___x_288_ == 0)
{
uint64_t v___x_289_; 
v___x_289_ = 0ULL;
v___y_280_ = v___y_287_;
v___y_281_ = v___x_289_;
goto v___jp_279_;
}
else
{
uint64_t v___x_290_; 
v___x_290_ = 1ULL;
v___y_280_ = v___y_287_;
v___y_281_ = v___x_290_;
goto v___jp_279_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subb___boxed(lean_object* v_a_294_, lean_object* v_b_295_, lean_object* v_k_296_){
_start:
{
uint64_t v_a_boxed_297_; uint64_t v_b_boxed_298_; uint64_t v_k_boxed_299_; lean_object* v_res_300_; 
v_a_boxed_297_ = lean_unbox_uint64(v_a_294_);
lean_dec_ref(v_a_294_);
v_b_boxed_298_ = lean_unbox_uint64(v_b_295_);
lean_dec_ref(v_b_295_);
v_k_boxed_299_ = lean_unbox_uint64(v_k_296_);
lean_dec_ref(v_k_296_);
v_res_300_ = l_Lean_Runtime_Big_subb(v_a_boxed_297_, v_b_boxed_298_, v_k_boxed_299_);
return v_res_300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAdd(uint64_t v_a_301_, uint64_t v_b_302_, uint64_t v_c_303_, uint64_t v_k_304_){
_start:
{
uint64_t v___y_306_; uint64_t v___y_307_; uint64_t v___y_308_; uint64_t v_lo_313_; uint64_t v_hi_314_; uint64_t v_l1_315_; uint64_t v___y_317_; uint8_t v___x_323_; 
v_lo_313_ = lean_uint64_mul(v_a_301_, v_b_302_);
v_hi_314_ = lean_uint64_mul_hi(v_a_301_, v_b_302_);
v_l1_315_ = lean_uint64_add(v_lo_313_, v_c_303_);
v___x_323_ = lean_uint64_dec_lt(v_l1_315_, v_lo_313_);
if (v___x_323_ == 0)
{
uint64_t v___x_324_; 
v___x_324_ = 0ULL;
v___y_317_ = v___x_324_;
goto v___jp_316_;
}
else
{
uint64_t v___x_325_; 
v___x_325_ = 1ULL;
v___y_317_ = v___x_325_;
goto v___jp_316_;
}
v___jp_305_:
{
uint64_t v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_309_ = lean_uint64_add(v___y_306_, v___y_308_);
v___x_310_ = lean_box_uint64(v___y_307_);
v___x_311_ = lean_box_uint64(v___x_309_);
v___x_312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_312_, 0, v___x_310_);
lean_ctor_set(v___x_312_, 1, v___x_311_);
return v___x_312_;
}
v___jp_316_:
{
uint64_t v_h1_318_; uint64_t v_l2_319_; uint8_t v___x_320_; 
v_h1_318_ = lean_uint64_add(v_hi_314_, v___y_317_);
v_l2_319_ = lean_uint64_add(v_l1_315_, v_k_304_);
v___x_320_ = lean_uint64_dec_lt(v_l2_319_, v_l1_315_);
if (v___x_320_ == 0)
{
uint64_t v___x_321_; 
v___x_321_ = 0ULL;
v___y_306_ = v_h1_318_;
v___y_307_ = v_l2_319_;
v___y_308_ = v___x_321_;
goto v___jp_305_;
}
else
{
uint64_t v___x_322_; 
v___x_322_ = 1ULL;
v___y_306_ = v_h1_318_;
v___y_307_ = v_l2_319_;
v___y_308_ = v___x_322_;
goto v___jp_305_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAdd___boxed(lean_object* v_a_326_, lean_object* v_b_327_, lean_object* v_c_328_, lean_object* v_k_329_){
_start:
{
uint64_t v_a_boxed_330_; uint64_t v_b_boxed_331_; uint64_t v_c_boxed_332_; uint64_t v_k_boxed_333_; lean_object* v_res_334_; 
v_a_boxed_330_ = lean_unbox_uint64(v_a_326_);
lean_dec_ref(v_a_326_);
v_b_boxed_331_ = lean_unbox_uint64(v_b_327_);
lean_dec_ref(v_b_327_);
v_c_boxed_332_ = lean_unbox_uint64(v_c_328_);
lean_dec_ref(v_c_328_);
v_k_boxed_333_ = lean_unbox_uint64(v_k_329_);
lean_dec_ref(v_k_329_);
v_res_334_ = l_Lean_Runtime_Big_mulAdd(v_a_boxed_330_, v_b_boxed_331_, v_c_boxed_332_, v_k_boxed_333_);
return v_res_334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_divStep(uint64_t v_r_335_, uint64_t v_a_336_, uint64_t v_d_337_){
_start:
{
uint64_t v_q_338_; uint64_t v___x_339_; uint64_t v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; 
v_q_338_ = lean_uint64_div_wide(v_r_335_, v_a_336_, v_d_337_);
v___x_339_ = lean_uint64_mul(v_q_338_, v_d_337_);
v___x_340_ = lean_uint64_sub(v_a_336_, v___x_339_);
v___x_341_ = lean_box_uint64(v_q_338_);
v___x_342_ = lean_box_uint64(v___x_340_);
v___x_343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_343_, 0, v___x_341_);
lean_ctor_set(v___x_343_, 1, v___x_342_);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_divStep___boxed(lean_object* v_r_344_, lean_object* v_a_345_, lean_object* v_d_346_){
_start:
{
uint64_t v_r_boxed_347_; uint64_t v_a_boxed_348_; uint64_t v_d_boxed_349_; lean_object* v_res_350_; 
v_r_boxed_347_ = lean_unbox_uint64(v_r_344_);
lean_dec_ref(v_r_344_);
v_a_boxed_348_ = lean_unbox_uint64(v_a_345_);
lean_dec_ref(v_a_345_);
v_d_boxed_349_ = lean_unbox_uint64(v_d_346_);
lean_dec_ref(v_d_346_);
v_res_350_ = l_Lean_Runtime_Big_divStep(v_r_boxed_347_, v_a_boxed_348_, v_d_boxed_349_);
return v_res_350_;
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_Big_cmpLoop___redArg(lean_object* v_a_351_, lean_object* v_b_352_, size_t v_i_353_){
_start:
{
lean_object* v___x_354_; lean_object* v___x_355_; uint8_t v___x_356_; 
v___x_354_ = lean_unsigned_to_nat(0u);
v___x_355_ = lean_usize_to_nat(v_i_353_);
v___x_356_ = lean_nat_dec_lt(v___x_354_, v___x_355_);
lean_dec(v___x_355_);
if (v___x_356_ == 0)
{
uint8_t v___x_357_; 
v___x_357_ = 1;
return v___x_357_;
}
else
{
size_t v___x_358_; size_t v___x_359_; size_t v___x_360_; size_t v___x_361_; uint64_t v_x_362_; uint64_t v_y_363_; uint8_t v___x_364_; 
v___x_358_ = ((size_t)1ULL);
v___x_359_ = lean_usize_sub(v_i_353_, v___x_358_);
v___x_360_ = ((size_t)3ULL);
v___x_361_ = lean_usize_shift_left(v___x_359_, v___x_360_);
v_x_362_ = lean_byte_array_uget_uint64_le(v_a_351_, v___x_361_);
v_y_363_ = lean_byte_array_uget_uint64_le(v_b_352_, v___x_361_);
v___x_364_ = lean_uint64_dec_eq(v_x_362_, v_y_363_);
if (v___x_364_ == 0)
{
uint8_t v___x_365_; 
v___x_365_ = lean_uint64_dec_lt(v_x_362_, v_y_363_);
if (v___x_365_ == 0)
{
uint8_t v___x_366_; 
v___x_366_ = 2;
return v___x_366_;
}
else
{
uint8_t v___x_367_; 
v___x_367_ = 0;
return v___x_367_;
}
}
else
{
v_i_353_ = v___x_359_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_cmpLoop___redArg___boxed(lean_object* v_a_369_, lean_object* v_b_370_, lean_object* v_i_371_){
_start:
{
size_t v_i_boxed_372_; uint8_t v_res_373_; lean_object* v_r_374_; 
v_i_boxed_372_ = lean_unbox_usize(v_i_371_);
lean_dec(v_i_371_);
v_res_373_ = l_Lean_Runtime_Big_cmpLoop___redArg(v_a_369_, v_b_370_, v_i_boxed_372_);
lean_dec_ref(v_b_370_);
lean_dec_ref(v_a_369_);
v_r_374_ = lean_box(v_res_373_);
return v_r_374_;
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_Big_cmpLoop(lean_object* v_a_375_, lean_object* v_b_376_, size_t v_i_377_, lean_object* v_ha_378_, lean_object* v_hb_379_){
_start:
{
uint8_t v___x_380_; 
v___x_380_ = l_Lean_Runtime_Big_cmpLoop___redArg(v_a_375_, v_b_376_, v_i_377_);
return v___x_380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_cmpLoop___boxed(lean_object* v_a_381_, lean_object* v_b_382_, lean_object* v_i_383_, lean_object* v_ha_384_, lean_object* v_hb_385_){
_start:
{
size_t v_i_boxed_386_; uint8_t v_res_387_; lean_object* v_r_388_; 
v_i_boxed_386_ = lean_unbox_usize(v_i_383_);
lean_dec(v_i_383_);
v_res_387_ = l_Lean_Runtime_Big_cmpLoop(v_a_381_, v_b_382_, v_i_boxed_386_, v_ha_384_, v_hb_385_);
lean_dec_ref(v_b_382_);
lean_dec_ref(v_a_381_);
v_r_388_ = lean_box(v_res_387_);
return v_r_388_;
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_Big_cmp(lean_object* v_a_389_, lean_object* v_b_390_){
_start:
{
size_t v___x_391_; size_t v___x_392_; size_t v_la_393_; size_t v___x_394_; size_t v_lb_395_; uint8_t v___x_396_; 
v___x_391_ = lean_sarray_size(v_a_389_);
v___x_392_ = ((size_t)3ULL);
v_la_393_ = lean_usize_shift_right(v___x_391_, v___x_392_);
v___x_394_ = lean_sarray_size(v_b_390_);
v_lb_395_ = lean_usize_shift_right(v___x_394_, v___x_392_);
v___x_396_ = lean_usize_dec_eq(v_la_393_, v_lb_395_);
if (v___x_396_ == 0)
{
uint8_t v___x_397_; 
v___x_397_ = lean_usize_dec_lt(v_la_393_, v_lb_395_);
if (v___x_397_ == 0)
{
uint8_t v___x_398_; 
v___x_398_ = 2;
return v___x_398_;
}
else
{
uint8_t v___x_399_; 
v___x_399_ = 0;
return v___x_399_;
}
}
else
{
uint8_t v___x_400_; 
v___x_400_ = l_Lean_Runtime_Big_cmpLoop___redArg(v_a_389_, v_b_390_, v_la_393_);
return v___x_400_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_cmp___boxed(lean_object* v_a_401_, lean_object* v_b_402_){
_start:
{
uint8_t v_res_403_; lean_object* v_r_404_; 
v_res_403_ = l_Lean_Runtime_Big_cmp(v_a_401_, v_b_402_);
lean_dec_ref(v_b_402_);
lean_dec_ref(v_a_401_);
v_r_404_ = lean_box(v_res_403_);
return v_r_404_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addTail___redArg(lean_object* v_a_405_, size_t v_la_406_, size_t v_i_407_, uint64_t v_k_408_, lean_object* v_c_409_){
_start:
{
uint8_t v___x_410_; 
v___x_410_ = lean_usize_dec_lt(v_i_407_, v_la_406_);
if (v___x_410_ == 0)
{
size_t v___x_411_; size_t v___x_412_; lean_object* v___x_413_; 
v___x_411_ = ((size_t)3ULL);
v___x_412_ = lean_usize_shift_left(v_i_407_, v___x_411_);
v___x_413_ = lean_byte_array_uset_uint64_le(v_c_409_, v___x_412_, v_k_408_);
return v___x_413_;
}
else
{
size_t v___x_414_; size_t v___x_415_; uint64_t v_s_416_; uint64_t v_t_417_; uint64_t v___y_419_; uint64_t v___y_420_; uint64_t v___y_427_; uint8_t v___x_431_; 
v___x_414_ = ((size_t)3ULL);
v___x_415_ = lean_usize_shift_left(v_i_407_, v___x_414_);
v_s_416_ = lean_byte_array_uget_uint64_le(v_a_405_, v___x_415_);
v_t_417_ = lean_uint64_add(v_s_416_, v_k_408_);
v___x_431_ = lean_uint64_dec_lt(v_s_416_, v_s_416_);
if (v___x_431_ == 0)
{
uint64_t v___x_432_; 
v___x_432_ = 0ULL;
v___y_427_ = v___x_432_;
goto v___jp_426_;
}
else
{
uint64_t v___x_433_; 
v___x_433_ = 1ULL;
v___y_427_ = v___x_433_;
goto v___jp_426_;
}
v___jp_418_:
{
uint64_t v___x_421_; size_t v___x_422_; size_t v___x_423_; lean_object* v___x_424_; 
v___x_421_ = lean_uint64_add(v___y_419_, v___y_420_);
v___x_422_ = ((size_t)1ULL);
v___x_423_ = lean_usize_add(v_i_407_, v___x_422_);
v___x_424_ = lean_byte_array_uset_uint64_le(v_c_409_, v___x_415_, v_t_417_);
v_i_407_ = v___x_423_;
v_k_408_ = v___x_421_;
v_c_409_ = v___x_424_;
goto _start;
}
v___jp_426_:
{
uint8_t v___x_428_; 
v___x_428_ = lean_uint64_dec_lt(v_t_417_, v_s_416_);
if (v___x_428_ == 0)
{
uint64_t v___x_429_; 
v___x_429_ = 0ULL;
v___y_419_ = v___y_427_;
v___y_420_ = v___x_429_;
goto v___jp_418_;
}
else
{
uint64_t v___x_430_; 
v___x_430_ = 1ULL;
v___y_419_ = v___y_427_;
v___y_420_ = v___x_430_;
goto v___jp_418_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addTail___redArg___boxed(lean_object* v_a_434_, lean_object* v_la_435_, lean_object* v_i_436_, lean_object* v_k_437_, lean_object* v_c_438_){
_start:
{
size_t v_la_boxed_439_; size_t v_i_boxed_440_; uint64_t v_k_boxed_441_; lean_object* v_res_442_; 
v_la_boxed_439_ = lean_unbox_usize(v_la_435_);
lean_dec(v_la_435_);
v_i_boxed_440_ = lean_unbox_usize(v_i_436_);
lean_dec(v_i_436_);
v_k_boxed_441_ = lean_unbox_uint64(v_k_437_);
lean_dec_ref(v_k_437_);
v_res_442_ = l_Lean_Runtime_Big_addTail___redArg(v_a_434_, v_la_boxed_439_, v_i_boxed_440_, v_k_boxed_441_, v_c_438_);
lean_dec_ref(v_a_434_);
return v_res_442_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addTail(lean_object* v_a_443_, size_t v_la_444_, size_t v_i_445_, lean_object* v_hla_446_, uint64_t v_k_447_, lean_object* v_c_448_, lean_object* v_hc_449_, lean_object* v_hi_450_){
_start:
{
lean_object* v___x_451_; 
v___x_451_ = l_Lean_Runtime_Big_addTail___redArg(v_a_443_, v_la_444_, v_i_445_, v_k_447_, v_c_448_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addTail___boxed(lean_object* v_a_452_, lean_object* v_la_453_, lean_object* v_i_454_, lean_object* v_hla_455_, lean_object* v_k_456_, lean_object* v_c_457_, lean_object* v_hc_458_, lean_object* v_hi_459_){
_start:
{
size_t v_la_boxed_460_; size_t v_i_boxed_461_; uint64_t v_k_boxed_462_; lean_object* v_res_463_; 
v_la_boxed_460_ = lean_unbox_usize(v_la_453_);
lean_dec(v_la_453_);
v_i_boxed_461_ = lean_unbox_usize(v_i_454_);
lean_dec(v_i_454_);
v_k_boxed_462_ = lean_unbox_uint64(v_k_456_);
lean_dec_ref(v_k_456_);
v_res_463_ = l_Lean_Runtime_Big_addTail(v_a_452_, v_la_boxed_460_, v_i_boxed_461_, v_hla_455_, v_k_boxed_462_, v_c_457_, v_hc_458_, v_hi_459_);
lean_dec_ref(v_a_452_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addLoop___redArg(lean_object* v_a_464_, lean_object* v_b_465_, size_t v_la_466_, size_t v_lb_467_, size_t v_i_468_, uint64_t v_k_469_, lean_object* v_c_470_){
_start:
{
uint8_t v___x_471_; 
v___x_471_ = lean_usize_dec_lt(v_i_468_, v_lb_467_);
if (v___x_471_ == 0)
{
lean_object* v___x_472_; 
v___x_472_ = l_Lean_Runtime_Big_addTail___redArg(v_a_464_, v_la_466_, v_i_468_, v_k_469_, v_c_470_);
return v___x_472_;
}
else
{
size_t v___x_473_; size_t v___x_474_; uint64_t v___x_475_; uint64_t v___x_476_; uint64_t v_s_477_; uint64_t v_t_478_; uint64_t v___y_480_; uint64_t v___y_481_; uint64_t v___y_488_; uint8_t v___x_492_; 
v___x_473_ = ((size_t)3ULL);
v___x_474_ = lean_usize_shift_left(v_i_468_, v___x_473_);
v___x_475_ = lean_byte_array_uget_uint64_le(v_a_464_, v___x_474_);
v___x_476_ = lean_byte_array_uget_uint64_le(v_b_465_, v___x_474_);
v_s_477_ = lean_uint64_add(v___x_475_, v___x_476_);
v_t_478_ = lean_uint64_add(v_s_477_, v_k_469_);
v___x_492_ = lean_uint64_dec_lt(v_s_477_, v___x_475_);
if (v___x_492_ == 0)
{
uint64_t v___x_493_; 
v___x_493_ = 0ULL;
v___y_488_ = v___x_493_;
goto v___jp_487_;
}
else
{
uint64_t v___x_494_; 
v___x_494_ = 1ULL;
v___y_488_ = v___x_494_;
goto v___jp_487_;
}
v___jp_479_:
{
uint64_t v___x_482_; size_t v___x_483_; size_t v___x_484_; lean_object* v___x_485_; 
v___x_482_ = lean_uint64_add(v___y_480_, v___y_481_);
v___x_483_ = ((size_t)1ULL);
v___x_484_ = lean_usize_add(v_i_468_, v___x_483_);
v___x_485_ = lean_byte_array_uset_uint64_le(v_c_470_, v___x_474_, v_t_478_);
v_i_468_ = v___x_484_;
v_k_469_ = v___x_482_;
v_c_470_ = v___x_485_;
goto _start;
}
v___jp_487_:
{
uint8_t v___x_489_; 
v___x_489_ = lean_uint64_dec_lt(v_t_478_, v_s_477_);
if (v___x_489_ == 0)
{
uint64_t v___x_490_; 
v___x_490_ = 0ULL;
v___y_480_ = v___y_488_;
v___y_481_ = v___x_490_;
goto v___jp_479_;
}
else
{
uint64_t v___x_491_; 
v___x_491_ = 1ULL;
v___y_480_ = v___y_488_;
v___y_481_ = v___x_491_;
goto v___jp_479_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addLoop___redArg___boxed(lean_object* v_a_495_, lean_object* v_b_496_, lean_object* v_la_497_, lean_object* v_lb_498_, lean_object* v_i_499_, lean_object* v_k_500_, lean_object* v_c_501_){
_start:
{
size_t v_la_boxed_502_; size_t v_lb_boxed_503_; size_t v_i_boxed_504_; uint64_t v_k_boxed_505_; lean_object* v_res_506_; 
v_la_boxed_502_ = lean_unbox_usize(v_la_497_);
lean_dec(v_la_497_);
v_lb_boxed_503_ = lean_unbox_usize(v_lb_498_);
lean_dec(v_lb_498_);
v_i_boxed_504_ = lean_unbox_usize(v_i_499_);
lean_dec(v_i_499_);
v_k_boxed_505_ = lean_unbox_uint64(v_k_500_);
lean_dec_ref(v_k_500_);
v_res_506_ = l_Lean_Runtime_Big_addLoop___redArg(v_a_495_, v_b_496_, v_la_boxed_502_, v_lb_boxed_503_, v_i_boxed_504_, v_k_boxed_505_, v_c_501_);
lean_dec_ref(v_b_496_);
lean_dec_ref(v_a_495_);
return v_res_506_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addLoop(lean_object* v_a_507_, lean_object* v_b_508_, size_t v_la_509_, size_t v_lb_510_, size_t v_i_511_, lean_object* v_hla_512_, lean_object* v_hlb_513_, lean_object* v_hab_514_, uint64_t v_k_515_, lean_object* v_c_516_, lean_object* v_hc_517_, lean_object* v_hi_518_){
_start:
{
lean_object* v___x_519_; 
v___x_519_ = l_Lean_Runtime_Big_addLoop___redArg(v_a_507_, v_b_508_, v_la_509_, v_lb_510_, v_i_511_, v_k_515_, v_c_516_);
return v___x_519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addLoop___boxed(lean_object* v_a_520_, lean_object* v_b_521_, lean_object* v_la_522_, lean_object* v_lb_523_, lean_object* v_i_524_, lean_object* v_hla_525_, lean_object* v_hlb_526_, lean_object* v_hab_527_, lean_object* v_k_528_, lean_object* v_c_529_, lean_object* v_hc_530_, lean_object* v_hi_531_){
_start:
{
size_t v_la_boxed_532_; size_t v_lb_boxed_533_; size_t v_i_boxed_534_; uint64_t v_k_boxed_535_; lean_object* v_res_536_; 
v_la_boxed_532_ = lean_unbox_usize(v_la_522_);
lean_dec(v_la_522_);
v_lb_boxed_533_ = lean_unbox_usize(v_lb_523_);
lean_dec(v_lb_523_);
v_i_boxed_534_ = lean_unbox_usize(v_i_524_);
lean_dec(v_i_524_);
v_k_boxed_535_ = lean_unbox_uint64(v_k_528_);
lean_dec_ref(v_k_528_);
v_res_536_ = l_Lean_Runtime_Big_addLoop(v_a_520_, v_b_521_, v_la_boxed_532_, v_lb_boxed_533_, v_i_boxed_534_, v_hla_525_, v_hlb_526_, v_hab_527_, v_k_boxed_535_, v_c_529_, v_hc_530_, v_hi_531_);
lean_dec_ref(v_b_521_);
lean_dec_ref(v_a_520_);
return v_res_536_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addCore___redArg(lean_object* v_a_537_, lean_object* v_b_538_){
_start:
{
size_t v___x_539_; size_t v___x_540_; size_t v___x_541_; size_t v___x_542_; size_t v___x_543_; size_t v___x_544_; uint64_t v___x_545_; size_t v___x_546_; size_t v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; uint8_t v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; 
v___x_539_ = lean_sarray_size(v_a_537_);
v___x_540_ = ((size_t)3ULL);
v___x_541_ = lean_usize_shift_right(v___x_539_, v___x_540_);
v___x_542_ = lean_sarray_size(v_b_538_);
v___x_543_ = lean_usize_shift_right(v___x_542_, v___x_540_);
v___x_544_ = ((size_t)0ULL);
v___x_545_ = 0ULL;
v___x_546_ = ((size_t)1ULL);
v___x_547_ = lean_usize_add(v___x_541_, v___x_546_);
v___x_548_ = lean_usize_to_nat(v___x_547_);
v___x_549_ = lean_unsigned_to_nat(8u);
v___x_550_ = lean_nat_mul(v___x_548_, v___x_549_);
lean_dec(v___x_548_);
v___x_551_ = lean_unsigned_to_nat(1u);
v___x_552_ = lean_nat_add(v___x_550_, v___x_551_);
v___x_553_ = 0;
v___x_554_ = lean_byte_array_replicate(v___x_552_, v___x_553_);
lean_dec(v___x_552_);
v___x_555_ = lean_byte_array_shrink(v___x_554_, v___x_550_);
lean_dec(v___x_550_);
v___x_556_ = l_Lean_Runtime_Big_addLoop___redArg(v_a_537_, v_b_538_, v___x_541_, v___x_543_, v___x_544_, v___x_545_, v___x_555_);
return v___x_556_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addCore___redArg___boxed(lean_object* v_a_557_, lean_object* v_b_558_){
_start:
{
lean_object* v_res_559_; 
v_res_559_ = l_Lean_Runtime_Big_addCore___redArg(v_a_557_, v_b_558_);
lean_dec_ref(v_b_558_);
lean_dec_ref(v_a_557_);
return v_res_559_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addCore(lean_object* v_a_560_, lean_object* v_b_561_, lean_object* v_hab_562_, lean_object* v_h_563_){
_start:
{
lean_object* v___x_564_; 
v___x_564_ = l_Lean_Runtime_Big_addCore___redArg(v_a_560_, v_b_561_);
return v___x_564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_addCore___boxed(lean_object* v_a_565_, lean_object* v_b_566_, lean_object* v_hab_567_, lean_object* v_h_568_){
_start:
{
lean_object* v_res_569_; 
v_res_569_ = l_Lean_Runtime_Big_addCore(v_a_565_, v_b_566_, v_hab_567_, v_h_568_);
lean_dec_ref(v_b_566_);
lean_dec_ref(v_a_565_);
return v_res_569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_add(lean_object* v_a_570_, lean_object* v_b_571_){
_start:
{
lean_object* v___x_572_; lean_object* v___x_573_; uint8_t v___x_574_; 
v___x_572_ = l_Lean_Runtime_Big_BigNat_n(v_b_571_);
v___x_573_ = l_Lean_Runtime_Big_BigNat_n(v_a_570_);
v___x_574_ = lean_nat_dec_le(v___x_572_, v___x_573_);
if (v___x_574_ == 0)
{
lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___y_580_; lean_object* v___x_592_; lean_object* v___x_593_; uint8_t v___x_594_; 
lean_dec(v___x_573_);
v___x_575_ = lean_unsigned_to_nat(1u);
v___x_576_ = lean_nat_add(v___x_572_, v___x_575_);
lean_dec(v___x_572_);
v___x_577_ = lean_unsigned_to_nat(8u);
v___x_578_ = lean_nat_mul(v___x_576_, v___x_577_);
lean_dec(v___x_576_);
v___x_592_ = l_System_Platform_numBits;
v___x_593_ = lean_unsigned_to_nat(64u);
v___x_594_ = lean_nat_dec_eq(v___x_592_, v___x_593_);
if (v___x_594_ == 0)
{
lean_object* v___x_595_; 
v___x_595_ = lean_unsigned_to_nat(268435456u);
v___y_580_ = v___x_595_;
goto v___jp_579_;
}
else
{
lean_object* v___x_596_; 
v___x_596_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_580_ = v___x_596_;
goto v___jp_579_;
}
v___jp_579_:
{
uint8_t v___x_581_; 
v___x_581_ = lean_nat_dec_le(v___x_578_, v___y_580_);
lean_dec(v___y_580_);
lean_dec(v___x_578_);
if (v___x_581_ == 0)
{
lean_object* v___x_582_; lean_object* v___x_583_; 
v___x_582_ = lean_box(0);
v___x_583_ = lean_bignum_panic_out_of_memory(v___x_582_);
return v___x_583_;
}
else
{
lean_object* v___x_584_; size_t v___x_585_; size_t v___x_586_; size_t v___x_587_; size_t v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_584_ = l_Lean_Runtime_Big_addCore___redArg(v_b_571_, v_a_570_);
v___x_585_ = lean_sarray_size(v___x_584_);
v___x_586_ = ((size_t)3ULL);
v___x_587_ = lean_usize_shift_right(v___x_585_, v___x_586_);
v___x_588_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___x_584_, v___x_587_);
v___x_589_ = lean_usize_to_nat(v___x_588_);
v___x_590_ = lean_nat_mul(v___x_589_, v___x_577_);
lean_dec(v___x_589_);
v___x_591_ = lean_byte_array_shrink(v___x_584_, v___x_590_);
lean_dec(v___x_590_);
return v___x_591_;
}
}
}
else
{
lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___y_602_; lean_object* v___x_614_; lean_object* v___x_615_; uint8_t v___x_616_; 
lean_dec(v___x_572_);
v___x_597_ = lean_unsigned_to_nat(1u);
v___x_598_ = lean_nat_add(v___x_573_, v___x_597_);
lean_dec(v___x_573_);
v___x_599_ = lean_unsigned_to_nat(8u);
v___x_600_ = lean_nat_mul(v___x_598_, v___x_599_);
lean_dec(v___x_598_);
v___x_614_ = l_System_Platform_numBits;
v___x_615_ = lean_unsigned_to_nat(64u);
v___x_616_ = lean_nat_dec_eq(v___x_614_, v___x_615_);
if (v___x_616_ == 0)
{
lean_object* v___x_617_; 
v___x_617_ = lean_unsigned_to_nat(268435456u);
v___y_602_ = v___x_617_;
goto v___jp_601_;
}
else
{
lean_object* v___x_618_; 
v___x_618_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_602_ = v___x_618_;
goto v___jp_601_;
}
v___jp_601_:
{
uint8_t v___x_603_; 
v___x_603_ = lean_nat_dec_le(v___x_600_, v___y_602_);
lean_dec(v___y_602_);
lean_dec(v___x_600_);
if (v___x_603_ == 0)
{
lean_object* v___x_604_; lean_object* v___x_605_; 
v___x_604_ = lean_box(0);
v___x_605_ = lean_bignum_panic_out_of_memory(v___x_604_);
return v___x_605_;
}
else
{
lean_object* v___x_606_; size_t v___x_607_; size_t v___x_608_; size_t v___x_609_; size_t v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; 
v___x_606_ = l_Lean_Runtime_Big_addCore___redArg(v_a_570_, v_b_571_);
v___x_607_ = lean_sarray_size(v___x_606_);
v___x_608_ = ((size_t)3ULL);
v___x_609_ = lean_usize_shift_right(v___x_607_, v___x_608_);
v___x_610_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___x_606_, v___x_609_);
v___x_611_ = lean_usize_to_nat(v___x_610_);
v___x_612_ = lean_nat_mul(v___x_611_, v___x_599_);
lean_dec(v___x_611_);
v___x_613_ = lean_byte_array_shrink(v___x_606_, v___x_612_);
lean_dec(v___x_612_);
return v___x_613_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_add___boxed(lean_object* v_a_619_, lean_object* v_b_620_){
_start:
{
lean_object* v_res_621_; 
v_res_621_ = l_Lean_Runtime_Big_add(v_a_619_, v_b_620_);
lean_dec_ref(v_b_620_);
lean_dec_ref(v_a_619_);
return v_res_621_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subTail___redArg(lean_object* v_a_622_, size_t v_la_623_, size_t v_i_624_, uint64_t v_k_625_, lean_object* v_c_626_){
_start:
{
uint8_t v___x_627_; 
v___x_627_ = lean_usize_dec_lt(v_i_624_, v_la_623_);
if (v___x_627_ == 0)
{
return v_c_626_;
}
else
{
size_t v___x_628_; size_t v___x_629_; uint64_t v_d_630_; uint64_t v___x_631_; uint64_t v___x_632_; uint64_t v___y_634_; uint64_t v___y_635_; uint64_t v___y_642_; uint8_t v___x_645_; 
v___x_628_ = ((size_t)3ULL);
v___x_629_ = lean_usize_shift_left(v_i_624_, v___x_628_);
v_d_630_ = lean_byte_array_uget_uint64_le(v_a_622_, v___x_629_);
v___x_631_ = 0ULL;
v___x_632_ = lean_uint64_sub(v_d_630_, v_k_625_);
v___x_645_ = lean_uint64_dec_lt(v_d_630_, v___x_631_);
if (v___x_645_ == 0)
{
v___y_642_ = v___x_631_;
goto v___jp_641_;
}
else
{
uint64_t v___x_646_; 
v___x_646_ = 1ULL;
v___y_642_ = v___x_646_;
goto v___jp_641_;
}
v___jp_633_:
{
uint64_t v___x_636_; size_t v___x_637_; size_t v___x_638_; lean_object* v___x_639_; 
v___x_636_ = lean_uint64_add(v___y_634_, v___y_635_);
v___x_637_ = ((size_t)1ULL);
v___x_638_ = lean_usize_add(v_i_624_, v___x_637_);
v___x_639_ = lean_byte_array_uset_uint64_le(v_c_626_, v___x_629_, v___x_632_);
v_i_624_ = v___x_638_;
v_k_625_ = v___x_636_;
v_c_626_ = v___x_639_;
goto _start;
}
v___jp_641_:
{
uint8_t v___x_643_; 
v___x_643_ = lean_uint64_dec_lt(v_d_630_, v_k_625_);
if (v___x_643_ == 0)
{
v___y_634_ = v___y_642_;
v___y_635_ = v___x_631_;
goto v___jp_633_;
}
else
{
uint64_t v___x_644_; 
v___x_644_ = 1ULL;
v___y_634_ = v___y_642_;
v___y_635_ = v___x_644_;
goto v___jp_633_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subTail___redArg___boxed(lean_object* v_a_647_, lean_object* v_la_648_, lean_object* v_i_649_, lean_object* v_k_650_, lean_object* v_c_651_){
_start:
{
size_t v_la_boxed_652_; size_t v_i_boxed_653_; uint64_t v_k_boxed_654_; lean_object* v_res_655_; 
v_la_boxed_652_ = lean_unbox_usize(v_la_648_);
lean_dec(v_la_648_);
v_i_boxed_653_ = lean_unbox_usize(v_i_649_);
lean_dec(v_i_649_);
v_k_boxed_654_ = lean_unbox_uint64(v_k_650_);
lean_dec_ref(v_k_650_);
v_res_655_ = l_Lean_Runtime_Big_subTail___redArg(v_a_647_, v_la_boxed_652_, v_i_boxed_653_, v_k_boxed_654_, v_c_651_);
lean_dec_ref(v_a_647_);
return v_res_655_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subTail(lean_object* v_a_656_, size_t v_la_657_, size_t v_i_658_, lean_object* v_hla_659_, uint64_t v_k_660_, lean_object* v_c_661_, lean_object* v_hc_662_, lean_object* v___hi_663_){
_start:
{
lean_object* v___x_664_; 
v___x_664_ = l_Lean_Runtime_Big_subTail___redArg(v_a_656_, v_la_657_, v_i_658_, v_k_660_, v_c_661_);
return v___x_664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subTail___boxed(lean_object* v_a_665_, lean_object* v_la_666_, lean_object* v_i_667_, lean_object* v_hla_668_, lean_object* v_k_669_, lean_object* v_c_670_, lean_object* v_hc_671_, lean_object* v___hi_672_){
_start:
{
size_t v_la_boxed_673_; size_t v_i_boxed_674_; uint64_t v_k_boxed_675_; lean_object* v_res_676_; 
v_la_boxed_673_ = lean_unbox_usize(v_la_666_);
lean_dec(v_la_666_);
v_i_boxed_674_ = lean_unbox_usize(v_i_667_);
lean_dec(v_i_667_);
v_k_boxed_675_ = lean_unbox_uint64(v_k_669_);
lean_dec_ref(v_k_669_);
v_res_676_ = l_Lean_Runtime_Big_subTail(v_a_665_, v_la_boxed_673_, v_i_boxed_674_, v_hla_668_, v_k_boxed_675_, v_c_670_, v_hc_671_, v___hi_672_);
lean_dec_ref(v_a_665_);
return v_res_676_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subLoop___redArg(lean_object* v_a_677_, lean_object* v_b_678_, size_t v_la_679_, size_t v_lb_680_, size_t v_i_681_, uint64_t v_k_682_, lean_object* v_c_683_){
_start:
{
uint8_t v___x_684_; 
v___x_684_ = lean_usize_dec_lt(v_i_681_, v_lb_680_);
if (v___x_684_ == 0)
{
lean_object* v___x_685_; 
v___x_685_ = l_Lean_Runtime_Big_subTail___redArg(v_a_677_, v_la_679_, v_i_681_, v_k_682_, v_c_683_);
return v___x_685_;
}
else
{
size_t v___x_686_; size_t v___x_687_; uint64_t v___x_688_; uint64_t v___x_689_; uint64_t v_d_690_; uint64_t v___x_691_; uint64_t v___y_693_; uint64_t v___y_694_; uint64_t v___y_701_; uint8_t v___x_705_; 
v___x_686_ = ((size_t)3ULL);
v___x_687_ = lean_usize_shift_left(v_i_681_, v___x_686_);
v___x_688_ = lean_byte_array_uget_uint64_le(v_a_677_, v___x_687_);
v___x_689_ = lean_byte_array_uget_uint64_le(v_b_678_, v___x_687_);
v_d_690_ = lean_uint64_sub(v___x_688_, v___x_689_);
v___x_691_ = lean_uint64_sub(v_d_690_, v_k_682_);
v___x_705_ = lean_uint64_dec_lt(v___x_688_, v___x_689_);
if (v___x_705_ == 0)
{
uint64_t v___x_706_; 
v___x_706_ = 0ULL;
v___y_701_ = v___x_706_;
goto v___jp_700_;
}
else
{
uint64_t v___x_707_; 
v___x_707_ = 1ULL;
v___y_701_ = v___x_707_;
goto v___jp_700_;
}
v___jp_692_:
{
uint64_t v___x_695_; size_t v___x_696_; size_t v___x_697_; lean_object* v___x_698_; 
v___x_695_ = lean_uint64_add(v___y_693_, v___y_694_);
v___x_696_ = ((size_t)1ULL);
v___x_697_ = lean_usize_add(v_i_681_, v___x_696_);
v___x_698_ = lean_byte_array_uset_uint64_le(v_c_683_, v___x_687_, v___x_691_);
v_i_681_ = v___x_697_;
v_k_682_ = v___x_695_;
v_c_683_ = v___x_698_;
goto _start;
}
v___jp_700_:
{
uint8_t v___x_702_; 
v___x_702_ = lean_uint64_dec_lt(v_d_690_, v_k_682_);
if (v___x_702_ == 0)
{
uint64_t v___x_703_; 
v___x_703_ = 0ULL;
v___y_693_ = v___y_701_;
v___y_694_ = v___x_703_;
goto v___jp_692_;
}
else
{
uint64_t v___x_704_; 
v___x_704_ = 1ULL;
v___y_693_ = v___y_701_;
v___y_694_ = v___x_704_;
goto v___jp_692_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subLoop___redArg___boxed(lean_object* v_a_708_, lean_object* v_b_709_, lean_object* v_la_710_, lean_object* v_lb_711_, lean_object* v_i_712_, lean_object* v_k_713_, lean_object* v_c_714_){
_start:
{
size_t v_la_boxed_715_; size_t v_lb_boxed_716_; size_t v_i_boxed_717_; uint64_t v_k_boxed_718_; lean_object* v_res_719_; 
v_la_boxed_715_ = lean_unbox_usize(v_la_710_);
lean_dec(v_la_710_);
v_lb_boxed_716_ = lean_unbox_usize(v_lb_711_);
lean_dec(v_lb_711_);
v_i_boxed_717_ = lean_unbox_usize(v_i_712_);
lean_dec(v_i_712_);
v_k_boxed_718_ = lean_unbox_uint64(v_k_713_);
lean_dec_ref(v_k_713_);
v_res_719_ = l_Lean_Runtime_Big_subLoop___redArg(v_a_708_, v_b_709_, v_la_boxed_715_, v_lb_boxed_716_, v_i_boxed_717_, v_k_boxed_718_, v_c_714_);
lean_dec_ref(v_b_709_);
lean_dec_ref(v_a_708_);
return v_res_719_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subLoop(lean_object* v_a_720_, lean_object* v_b_721_, size_t v_la_722_, size_t v_lb_723_, size_t v_i_724_, lean_object* v_hla_725_, lean_object* v_hlb_726_, lean_object* v_hab_727_, uint64_t v_k_728_, lean_object* v_c_729_, lean_object* v_hc_730_, lean_object* v_hi_731_){
_start:
{
lean_object* v___x_732_; 
v___x_732_ = l_Lean_Runtime_Big_subLoop___redArg(v_a_720_, v_b_721_, v_la_722_, v_lb_723_, v_i_724_, v_k_728_, v_c_729_);
return v___x_732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subLoop___boxed(lean_object* v_a_733_, lean_object* v_b_734_, lean_object* v_la_735_, lean_object* v_lb_736_, lean_object* v_i_737_, lean_object* v_hla_738_, lean_object* v_hlb_739_, lean_object* v_hab_740_, lean_object* v_k_741_, lean_object* v_c_742_, lean_object* v_hc_743_, lean_object* v_hi_744_){
_start:
{
size_t v_la_boxed_745_; size_t v_lb_boxed_746_; size_t v_i_boxed_747_; uint64_t v_k_boxed_748_; lean_object* v_res_749_; 
v_la_boxed_745_ = lean_unbox_usize(v_la_735_);
lean_dec(v_la_735_);
v_lb_boxed_746_ = lean_unbox_usize(v_lb_736_);
lean_dec(v_lb_736_);
v_i_boxed_747_ = lean_unbox_usize(v_i_737_);
lean_dec(v_i_737_);
v_k_boxed_748_ = lean_unbox_uint64(v_k_741_);
lean_dec_ref(v_k_741_);
v_res_749_ = l_Lean_Runtime_Big_subLoop(v_a_733_, v_b_734_, v_la_boxed_745_, v_lb_boxed_746_, v_i_boxed_747_, v_hla_738_, v_hlb_739_, v_hab_740_, v_k_boxed_748_, v_c_742_, v_hc_743_, v_hi_744_);
lean_dec_ref(v_b_734_);
lean_dec_ref(v_a_733_);
return v_res_749_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subCore___redArg(lean_object* v_a_750_, lean_object* v_b_751_){
_start:
{
size_t v___x_752_; size_t v___x_753_; size_t v___x_754_; size_t v___x_755_; size_t v___x_756_; size_t v___x_757_; uint64_t v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; uint8_t v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; 
v___x_752_ = lean_sarray_size(v_a_750_);
v___x_753_ = ((size_t)3ULL);
v___x_754_ = lean_usize_shift_right(v___x_752_, v___x_753_);
v___x_755_ = lean_sarray_size(v_b_751_);
v___x_756_ = lean_usize_shift_right(v___x_755_, v___x_753_);
v___x_757_ = ((size_t)0ULL);
v___x_758_ = 0ULL;
v___x_759_ = lean_usize_to_nat(v___x_754_);
v___x_760_ = lean_unsigned_to_nat(8u);
v___x_761_ = lean_nat_mul(v___x_759_, v___x_760_);
lean_dec(v___x_759_);
v___x_762_ = lean_unsigned_to_nat(1u);
v___x_763_ = lean_nat_add(v___x_761_, v___x_762_);
v___x_764_ = 0;
v___x_765_ = lean_byte_array_replicate(v___x_763_, v___x_764_);
lean_dec(v___x_763_);
v___x_766_ = lean_byte_array_shrink(v___x_765_, v___x_761_);
lean_dec(v___x_761_);
v___x_767_ = l_Lean_Runtime_Big_subLoop___redArg(v_a_750_, v_b_751_, v___x_754_, v___x_756_, v___x_757_, v___x_758_, v___x_766_);
return v___x_767_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subCore___redArg___boxed(lean_object* v_a_768_, lean_object* v_b_769_){
_start:
{
lean_object* v_res_770_; 
v_res_770_ = l_Lean_Runtime_Big_subCore___redArg(v_a_768_, v_b_769_);
lean_dec_ref(v_b_769_);
lean_dec_ref(v_a_768_);
return v_res_770_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subCore(lean_object* v_a_771_, lean_object* v_b_772_, lean_object* v_hab_773_){
_start:
{
lean_object* v___x_774_; 
v___x_774_ = l_Lean_Runtime_Big_subCore___redArg(v_a_771_, v_b_772_);
return v___x_774_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_subCore___boxed(lean_object* v_a_775_, lean_object* v_b_776_, lean_object* v_hab_777_){
_start:
{
lean_object* v_res_778_; 
v_res_778_ = l_Lean_Runtime_Big_subCore(v_a_775_, v_b_776_, v_hab_777_);
lean_dec_ref(v_b_776_);
lean_dec_ref(v_a_775_);
return v_res_778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_sub(lean_object* v_a_779_, lean_object* v_b_780_){
_start:
{
uint8_t v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; uint8_t v___x_785_; 
v___x_781_ = l_Lean_Runtime_Big_cmp(v_a_779_, v_b_780_);
v___x_782_ = lean_box(v___x_781_);
v___x_783_ = lean_obj_tag_nat(v___x_782_);
lean_dec(v___x_782_);
v___x_784_ = lean_unsigned_to_nat(0u);
v___x_785_ = lean_nat_dec_eq(v___x_783_, v___x_784_);
if (v___x_785_ == 0)
{
lean_object* v___x_786_; lean_object* v___x_787_; uint8_t v___x_788_; 
v___x_786_ = l_Lean_Runtime_Big_BigNat_n(v_b_780_);
v___x_787_ = l_Lean_Runtime_Big_BigNat_n(v_a_779_);
v___x_788_ = lean_nat_dec_le(v___x_786_, v___x_787_);
lean_dec(v___x_787_);
lean_dec(v___x_786_);
if (v___x_788_ == 0)
{
uint8_t v___x_789_; lean_object* v___x_790_; 
v___x_789_ = 0;
v___x_790_ = lean_byte_array_replicate(v___x_784_, v___x_789_);
return v___x_790_;
}
else
{
lean_object* v___x_791_; size_t v___x_792_; size_t v___x_793_; size_t v___x_794_; size_t v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; 
v___x_791_ = l_Lean_Runtime_Big_subCore___redArg(v_a_779_, v_b_780_);
v___x_792_ = lean_sarray_size(v___x_791_);
v___x_793_ = ((size_t)3ULL);
v___x_794_ = lean_usize_shift_right(v___x_792_, v___x_793_);
v___x_795_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___x_791_, v___x_794_);
v___x_796_ = lean_usize_to_nat(v___x_795_);
v___x_797_ = lean_unsigned_to_nat(8u);
v___x_798_ = lean_nat_mul(v___x_796_, v___x_797_);
lean_dec(v___x_796_);
v___x_799_ = lean_byte_array_shrink(v___x_791_, v___x_798_);
lean_dec(v___x_798_);
return v___x_799_;
}
}
else
{
uint8_t v___x_800_; lean_object* v___x_801_; 
v___x_800_ = 0;
v___x_801_ = lean_byte_array_replicate(v___x_784_, v___x_800_);
return v___x_801_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_sub___boxed(lean_object* v_a_802_, lean_object* v_b_803_){
_start:
{
lean_object* v_res_804_; 
v_res_804_ = l_Lean_Runtime_Big_sub(v_a_802_, v_b_803_);
lean_dec_ref(v_b_803_);
lean_dec_ref(v_a_802_);
return v_res_804_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyLoop___redArg(lean_object* v_a_805_, size_t v_la_806_, size_t v_q_807_, size_t v_i_808_, lean_object* v_c_809_){
_start:
{
uint8_t v___x_810_; 
v___x_810_ = lean_usize_dec_lt(v_i_808_, v_la_806_);
if (v___x_810_ == 0)
{
return v_c_809_;
}
else
{
size_t v___x_811_; size_t v___x_812_; size_t v___x_813_; size_t v___x_814_; size_t v___x_815_; uint64_t v___x_816_; size_t v___x_817_; lean_object* v___x_818_; 
v___x_811_ = ((size_t)1ULL);
v___x_812_ = lean_usize_add(v_i_808_, v___x_811_);
v___x_813_ = lean_usize_add(v_q_807_, v_i_808_);
v___x_814_ = ((size_t)3ULL);
v___x_815_ = lean_usize_shift_left(v_i_808_, v___x_814_);
v___x_816_ = lean_byte_array_uget_uint64_le(v_a_805_, v___x_815_);
v___x_817_ = lean_usize_shift_left(v___x_813_, v___x_814_);
v___x_818_ = lean_byte_array_uset_uint64_le(v_c_809_, v___x_817_, v___x_816_);
v_i_808_ = v___x_812_;
v_c_809_ = v___x_818_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyLoop___redArg___boxed(lean_object* v_a_820_, lean_object* v_la_821_, lean_object* v_q_822_, lean_object* v_i_823_, lean_object* v_c_824_){
_start:
{
size_t v_la_boxed_825_; size_t v_q_boxed_826_; size_t v_i_boxed_827_; lean_object* v_res_828_; 
v_la_boxed_825_ = lean_unbox_usize(v_la_821_);
lean_dec(v_la_821_);
v_q_boxed_826_ = lean_unbox_usize(v_q_822_);
lean_dec(v_q_822_);
v_i_boxed_827_ = lean_unbox_usize(v_i_823_);
lean_dec(v_i_823_);
v_res_828_ = l_Lean_Runtime_Big_copyLoop___redArg(v_a_820_, v_la_boxed_825_, v_q_boxed_826_, v_i_boxed_827_, v_c_824_);
lean_dec_ref(v_a_820_);
return v_res_828_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyLoop(lean_object* v_a_829_, size_t v_la_830_, size_t v_q_831_, size_t v_i_832_, lean_object* v_hla_833_, lean_object* v_c_834_, lean_object* v_hc_835_, lean_object* v___hi_836_){
_start:
{
lean_object* v___x_837_; 
v___x_837_ = l_Lean_Runtime_Big_copyLoop___redArg(v_a_829_, v_la_830_, v_q_831_, v_i_832_, v_c_834_);
return v___x_837_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyLoop___boxed(lean_object* v_a_838_, lean_object* v_la_839_, lean_object* v_q_840_, lean_object* v_i_841_, lean_object* v_hla_842_, lean_object* v_c_843_, lean_object* v_hc_844_, lean_object* v___hi_845_){
_start:
{
size_t v_la_boxed_846_; size_t v_q_boxed_847_; size_t v_i_boxed_848_; lean_object* v_res_849_; 
v_la_boxed_846_ = lean_unbox_usize(v_la_839_);
lean_dec(v_la_839_);
v_q_boxed_847_ = lean_unbox_usize(v_q_840_);
lean_dec(v_q_840_);
v_i_boxed_848_ = lean_unbox_usize(v_i_841_);
lean_dec(v_i_841_);
v_res_849_ = l_Lean_Runtime_Big_copyLoop(v_a_838_, v_la_boxed_846_, v_q_boxed_847_, v_i_boxed_848_, v_hla_842_, v_c_843_, v_hc_844_, v___hi_845_);
lean_dec_ref(v_a_838_);
return v_res_849_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shlLoop___redArg(lean_object* v_a_850_, size_t v_la_851_, size_t v_q_852_, uint64_t v_s_853_, size_t v_i_854_, uint64_t v_prev_855_, lean_object* v_c_856_){
_start:
{
uint8_t v___x_857_; 
v___x_857_ = lean_usize_dec_lt(v_i_854_, v_la_851_);
if (v___x_857_ == 0)
{
size_t v___x_858_; uint64_t v___x_859_; uint64_t v___x_860_; uint64_t v___x_861_; size_t v___x_862_; size_t v___x_863_; lean_object* v___x_864_; 
v___x_858_ = lean_usize_add(v_q_852_, v_la_851_);
v___x_859_ = 64ULL;
v___x_860_ = lean_uint64_sub(v___x_859_, v_s_853_);
v___x_861_ = lean_uint64_shift_right(v_prev_855_, v___x_860_);
v___x_862_ = ((size_t)3ULL);
v___x_863_ = lean_usize_shift_left(v___x_858_, v___x_862_);
v___x_864_ = lean_byte_array_uset_uint64_le(v_c_856_, v___x_863_, v___x_861_);
return v___x_864_;
}
else
{
size_t v___x_865_; size_t v___x_866_; uint64_t v_x_867_; size_t v___x_868_; size_t v___x_869_; size_t v___x_870_; uint64_t v___x_871_; uint64_t v___x_872_; uint64_t v___x_873_; uint64_t v___x_874_; uint64_t v___x_875_; size_t v___x_876_; lean_object* v___x_877_; 
v___x_865_ = ((size_t)3ULL);
v___x_866_ = lean_usize_shift_left(v_i_854_, v___x_865_);
v_x_867_ = lean_byte_array_uget_uint64_le(v_a_850_, v___x_866_);
v___x_868_ = ((size_t)1ULL);
v___x_869_ = lean_usize_add(v_i_854_, v___x_868_);
v___x_870_ = lean_usize_add(v_q_852_, v_i_854_);
v___x_871_ = lean_uint64_shift_left(v_x_867_, v_s_853_);
v___x_872_ = 64ULL;
v___x_873_ = lean_uint64_sub(v___x_872_, v_s_853_);
v___x_874_ = lean_uint64_shift_right(v_prev_855_, v___x_873_);
v___x_875_ = lean_uint64_lor(v___x_871_, v___x_874_);
v___x_876_ = lean_usize_shift_left(v___x_870_, v___x_865_);
v___x_877_ = lean_byte_array_uset_uint64_le(v_c_856_, v___x_876_, v___x_875_);
v_i_854_ = v___x_869_;
v_prev_855_ = v_x_867_;
v_c_856_ = v___x_877_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shlLoop___redArg___boxed(lean_object* v_a_879_, lean_object* v_la_880_, lean_object* v_q_881_, lean_object* v_s_882_, lean_object* v_i_883_, lean_object* v_prev_884_, lean_object* v_c_885_){
_start:
{
size_t v_la_boxed_886_; size_t v_q_boxed_887_; uint64_t v_s_boxed_888_; size_t v_i_boxed_889_; uint64_t v_prev_boxed_890_; lean_object* v_res_891_; 
v_la_boxed_886_ = lean_unbox_usize(v_la_880_);
lean_dec(v_la_880_);
v_q_boxed_887_ = lean_unbox_usize(v_q_881_);
lean_dec(v_q_881_);
v_s_boxed_888_ = lean_unbox_uint64(v_s_882_);
lean_dec_ref(v_s_882_);
v_i_boxed_889_ = lean_unbox_usize(v_i_883_);
lean_dec(v_i_883_);
v_prev_boxed_890_ = lean_unbox_uint64(v_prev_884_);
lean_dec_ref(v_prev_884_);
v_res_891_ = l_Lean_Runtime_Big_shlLoop___redArg(v_a_879_, v_la_boxed_886_, v_q_boxed_887_, v_s_boxed_888_, v_i_boxed_889_, v_prev_boxed_890_, v_c_885_);
lean_dec_ref(v_a_879_);
return v_res_891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shlLoop(lean_object* v_a_892_, size_t v_la_893_, size_t v_q_894_, uint64_t v_s_895_, size_t v_i_896_, lean_object* v_hla_897_, uint64_t v_prev_898_, lean_object* v_c_899_, lean_object* v_hc_900_, lean_object* v___hi_901_){
_start:
{
lean_object* v___x_902_; 
v___x_902_ = l_Lean_Runtime_Big_shlLoop___redArg(v_a_892_, v_la_893_, v_q_894_, v_s_895_, v_i_896_, v_prev_898_, v_c_899_);
return v___x_902_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shlLoop___boxed(lean_object* v_a_903_, lean_object* v_la_904_, lean_object* v_q_905_, lean_object* v_s_906_, lean_object* v_i_907_, lean_object* v_hla_908_, lean_object* v_prev_909_, lean_object* v_c_910_, lean_object* v_hc_911_, lean_object* v___hi_912_){
_start:
{
size_t v_la_boxed_913_; size_t v_q_boxed_914_; uint64_t v_s_boxed_915_; size_t v_i_boxed_916_; uint64_t v_prev_boxed_917_; lean_object* v_res_918_; 
v_la_boxed_913_ = lean_unbox_usize(v_la_904_);
lean_dec(v_la_904_);
v_q_boxed_914_ = lean_unbox_usize(v_q_905_);
lean_dec(v_q_905_);
v_s_boxed_915_ = lean_unbox_uint64(v_s_906_);
lean_dec_ref(v_s_906_);
v_i_boxed_916_ = lean_unbox_usize(v_i_907_);
lean_dec(v_i_907_);
v_prev_boxed_917_ = lean_unbox_uint64(v_prev_909_);
lean_dec_ref(v_prev_909_);
v_res_918_ = l_Lean_Runtime_Big_shlLoop(v_a_903_, v_la_boxed_913_, v_q_boxed_914_, v_s_boxed_915_, v_i_boxed_916_, v_hla_908_, v_prev_boxed_917_, v_c_910_, v_hc_911_, v___hi_912_);
lean_dec_ref(v_a_903_);
return v_res_918_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shiftLeft(lean_object* v_a_919_, size_t v_sh_920_){
_start:
{
lean_object* v___y_922_; size_t v___x_931_; size_t v_q_932_; size_t v___x_933_; size_t v___x_934_; uint64_t v_s_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___y_944_; lean_object* v___x_966_; lean_object* v___x_967_; uint8_t v___x_968_; 
v___x_931_ = ((size_t)6ULL);
v_q_932_ = lean_usize_shift_right(v_sh_920_, v___x_931_);
v___x_933_ = ((size_t)63ULL);
v___x_934_ = lean_usize_land(v_sh_920_, v___x_933_);
v_s_935_ = lean_usize_to_uint64(v___x_934_);
v___x_936_ = l_Lean_Runtime_Big_BigNat_n(v_a_919_);
v___x_937_ = lean_usize_to_nat(v_q_932_);
v___x_938_ = lean_nat_add(v___x_936_, v___x_937_);
lean_dec(v___x_937_);
lean_dec(v___x_936_);
v___x_939_ = lean_unsigned_to_nat(1u);
v___x_940_ = lean_nat_add(v___x_938_, v___x_939_);
lean_dec(v___x_938_);
v___x_941_ = lean_unsigned_to_nat(8u);
v___x_942_ = lean_nat_mul(v___x_940_, v___x_941_);
lean_dec(v___x_940_);
v___x_966_ = l_System_Platform_numBits;
v___x_967_ = lean_unsigned_to_nat(64u);
v___x_968_ = lean_nat_dec_eq(v___x_966_, v___x_967_);
if (v___x_968_ == 0)
{
lean_object* v___x_969_; 
v___x_969_ = lean_unsigned_to_nat(268435456u);
v___y_944_ = v___x_969_;
goto v___jp_943_;
}
else
{
lean_object* v___x_970_; 
v___x_970_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_944_ = v___x_970_;
goto v___jp_943_;
}
v___jp_921_:
{
size_t v___x_923_; size_t v___x_924_; size_t v___x_925_; size_t v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; 
v___x_923_ = lean_sarray_size(v___y_922_);
v___x_924_ = ((size_t)3ULL);
v___x_925_ = lean_usize_shift_right(v___x_923_, v___x_924_);
v___x_926_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___y_922_, v___x_925_);
v___x_927_ = lean_usize_to_nat(v___x_926_);
v___x_928_ = lean_unsigned_to_nat(8u);
v___x_929_ = lean_nat_mul(v___x_927_, v___x_928_);
lean_dec(v___x_927_);
v___x_930_ = lean_byte_array_shrink(v___y_922_, v___x_929_);
lean_dec(v___x_929_);
return v___x_930_;
}
v___jp_943_:
{
uint8_t v___x_945_; 
v___x_945_ = lean_nat_dec_le(v___x_942_, v___y_944_);
lean_dec(v___y_944_);
lean_dec(v___x_942_);
if (v___x_945_ == 0)
{
lean_object* v___x_946_; lean_object* v___x_947_; 
v___x_946_ = lean_box(0);
v___x_947_ = lean_bignum_panic_out_of_memory(v___x_946_);
return v___x_947_;
}
else
{
size_t v___x_948_; size_t v___x_949_; size_t v___x_950_; size_t v___x_951_; size_t v___x_952_; size_t v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; uint8_t v___x_957_; lean_object* v___x_958_; lean_object* v_c_959_; uint64_t v___x_960_; uint8_t v___x_961_; 
v___x_948_ = lean_sarray_size(v_a_919_);
v___x_949_ = ((size_t)3ULL);
v___x_950_ = lean_usize_shift_right(v___x_948_, v___x_949_);
v___x_951_ = lean_usize_add(v___x_950_, v_q_932_);
v___x_952_ = ((size_t)1ULL);
v___x_953_ = lean_usize_add(v___x_951_, v___x_952_);
v___x_954_ = lean_usize_to_nat(v___x_953_);
v___x_955_ = lean_nat_mul(v___x_954_, v___x_941_);
lean_dec(v___x_954_);
v___x_956_ = lean_nat_add(v___x_955_, v___x_939_);
v___x_957_ = 0;
v___x_958_ = lean_byte_array_replicate(v___x_956_, v___x_957_);
lean_dec(v___x_956_);
v_c_959_ = lean_byte_array_shrink(v___x_958_, v___x_955_);
lean_dec(v___x_955_);
v___x_960_ = 0ULL;
v___x_961_ = lean_uint64_dec_eq(v_s_935_, v___x_960_);
if (v___x_961_ == 0)
{
size_t v___x_962_; lean_object* v___x_963_; 
v___x_962_ = ((size_t)0ULL);
v___x_963_ = l_Lean_Runtime_Big_shlLoop___redArg(v_a_919_, v___x_950_, v_q_932_, v_s_935_, v___x_962_, v___x_960_, v_c_959_);
v___y_922_ = v___x_963_;
goto v___jp_921_;
}
else
{
size_t v___x_964_; lean_object* v___x_965_; 
v___x_964_ = ((size_t)0ULL);
v___x_965_ = l_Lean_Runtime_Big_copyLoop___redArg(v_a_919_, v___x_950_, v_q_932_, v___x_964_, v_c_959_);
v___y_922_ = v___x_965_;
goto v___jp_921_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shiftLeft___boxed(lean_object* v_a_971_, lean_object* v_sh_972_){
_start:
{
size_t v_sh_boxed_973_; lean_object* v_res_974_; 
v_sh_boxed_973_ = lean_unbox_usize(v_sh_972_);
lean_dec(v_sh_972_);
v_res_974_ = l_Lean_Runtime_Big_shiftLeft(v_a_971_, v_sh_boxed_973_);
lean_dec_ref(v_a_971_);
return v_res_974_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyDown___redArg(lean_object* v_a_975_, size_t v_q_976_, size_t v_n_977_, size_t v_i_978_, lean_object* v_c_979_){
_start:
{
uint8_t v___x_980_; 
v___x_980_ = lean_usize_dec_lt(v_i_978_, v_n_977_);
if (v___x_980_ == 0)
{
return v_c_979_;
}
else
{
size_t v___x_981_; size_t v___x_982_; size_t v___x_983_; size_t v___x_984_; size_t v___x_985_; uint64_t v___x_986_; size_t v___x_987_; lean_object* v___x_988_; 
v___x_981_ = ((size_t)1ULL);
v___x_982_ = lean_usize_add(v_i_978_, v___x_981_);
v___x_983_ = lean_usize_add(v_q_976_, v_i_978_);
v___x_984_ = ((size_t)3ULL);
v___x_985_ = lean_usize_shift_left(v___x_983_, v___x_984_);
v___x_986_ = lean_byte_array_uget_uint64_le(v_a_975_, v___x_985_);
v___x_987_ = lean_usize_shift_left(v_i_978_, v___x_984_);
v___x_988_ = lean_byte_array_uset_uint64_le(v_c_979_, v___x_987_, v___x_986_);
v_i_978_ = v___x_982_;
v_c_979_ = v___x_988_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyDown___redArg___boxed(lean_object* v_a_990_, lean_object* v_q_991_, lean_object* v_n_992_, lean_object* v_i_993_, lean_object* v_c_994_){
_start:
{
size_t v_q_boxed_995_; size_t v_n_boxed_996_; size_t v_i_boxed_997_; lean_object* v_res_998_; 
v_q_boxed_995_ = lean_unbox_usize(v_q_991_);
lean_dec(v_q_991_);
v_n_boxed_996_ = lean_unbox_usize(v_n_992_);
lean_dec(v_n_992_);
v_i_boxed_997_ = lean_unbox_usize(v_i_993_);
lean_dec(v_i_993_);
v_res_998_ = l_Lean_Runtime_Big_copyDown___redArg(v_a_990_, v_q_boxed_995_, v_n_boxed_996_, v_i_boxed_997_, v_c_994_);
lean_dec_ref(v_a_990_);
return v_res_998_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyDown(lean_object* v_a_999_, size_t v_q_1000_, size_t v_n_1001_, lean_object* v_hqn_1002_, size_t v_i_1003_, lean_object* v_c_1004_, lean_object* v_hc_1005_, lean_object* v___hi_1006_){
_start:
{
lean_object* v___x_1007_; 
v___x_1007_ = l_Lean_Runtime_Big_copyDown___redArg(v_a_999_, v_q_1000_, v_n_1001_, v_i_1003_, v_c_1004_);
return v___x_1007_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_copyDown___boxed(lean_object* v_a_1008_, lean_object* v_q_1009_, lean_object* v_n_1010_, lean_object* v_hqn_1011_, lean_object* v_i_1012_, lean_object* v_c_1013_, lean_object* v_hc_1014_, lean_object* v___hi_1015_){
_start:
{
size_t v_q_boxed_1016_; size_t v_n_boxed_1017_; size_t v_i_boxed_1018_; lean_object* v_res_1019_; 
v_q_boxed_1016_ = lean_unbox_usize(v_q_1009_);
lean_dec(v_q_1009_);
v_n_boxed_1017_ = lean_unbox_usize(v_n_1010_);
lean_dec(v_n_1010_);
v_i_boxed_1018_ = lean_unbox_usize(v_i_1012_);
lean_dec(v_i_1012_);
v_res_1019_ = l_Lean_Runtime_Big_copyDown(v_a_1008_, v_q_boxed_1016_, v_n_boxed_1017_, v_hqn_1011_, v_i_boxed_1018_, v_c_1013_, v_hc_1014_, v___hi_1015_);
lean_dec_ref(v_a_1008_);
return v_res_1019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shrLoop___redArg(lean_object* v_a_1020_, size_t v_q_1021_, size_t v_n_1022_, uint64_t v_s_1023_, size_t v_i_1024_, lean_object* v_c_1025_){
_start:
{
uint8_t v___x_1026_; 
v___x_1026_ = lean_usize_dec_lt(v_i_1024_, v_n_1022_);
if (v___x_1026_ == 0)
{
return v_c_1025_;
}
else
{
size_t v___x_1027_; size_t v___x_1028_; size_t v___x_1029_; uint64_t v_x_1030_; size_t v___x_1031_; size_t v___x_1032_; uint64_t v___y_1034_; uint8_t v___x_1043_; 
v___x_1027_ = lean_usize_add(v_q_1021_, v_i_1024_);
v___x_1028_ = ((size_t)3ULL);
v___x_1029_ = lean_usize_shift_left(v___x_1027_, v___x_1028_);
v_x_1030_ = lean_byte_array_uget_uint64_le(v_a_1020_, v___x_1029_);
v___x_1031_ = ((size_t)1ULL);
v___x_1032_ = lean_usize_add(v_i_1024_, v___x_1031_);
v___x_1043_ = lean_usize_dec_lt(v___x_1032_, v_n_1022_);
if (v___x_1043_ == 0)
{
uint64_t v___x_1044_; 
v___x_1044_ = 0ULL;
v___y_1034_ = v___x_1044_;
goto v___jp_1033_;
}
else
{
size_t v___x_1045_; size_t v___x_1046_; uint64_t v___x_1047_; 
v___x_1045_ = lean_usize_add(v___x_1027_, v___x_1031_);
v___x_1046_ = lean_usize_shift_left(v___x_1045_, v___x_1028_);
v___x_1047_ = lean_byte_array_uget_uint64_le(v_a_1020_, v___x_1046_);
v___y_1034_ = v___x_1047_;
goto v___jp_1033_;
}
v___jp_1033_:
{
uint64_t v___x_1035_; uint64_t v___x_1036_; uint64_t v___x_1037_; uint64_t v___x_1038_; uint64_t v___x_1039_; size_t v___x_1040_; lean_object* v___x_1041_; 
v___x_1035_ = lean_uint64_shift_right(v_x_1030_, v_s_1023_);
v___x_1036_ = 64ULL;
v___x_1037_ = lean_uint64_sub(v___x_1036_, v_s_1023_);
v___x_1038_ = lean_uint64_shift_left(v___y_1034_, v___x_1037_);
v___x_1039_ = lean_uint64_lor(v___x_1035_, v___x_1038_);
v___x_1040_ = lean_usize_shift_left(v_i_1024_, v___x_1028_);
v___x_1041_ = lean_byte_array_uset_uint64_le(v_c_1025_, v___x_1040_, v___x_1039_);
v_i_1024_ = v___x_1032_;
v_c_1025_ = v___x_1041_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shrLoop___redArg___boxed(lean_object* v_a_1048_, lean_object* v_q_1049_, lean_object* v_n_1050_, lean_object* v_s_1051_, lean_object* v_i_1052_, lean_object* v_c_1053_){
_start:
{
size_t v_q_boxed_1054_; size_t v_n_boxed_1055_; uint64_t v_s_boxed_1056_; size_t v_i_boxed_1057_; lean_object* v_res_1058_; 
v_q_boxed_1054_ = lean_unbox_usize(v_q_1049_);
lean_dec(v_q_1049_);
v_n_boxed_1055_ = lean_unbox_usize(v_n_1050_);
lean_dec(v_n_1050_);
v_s_boxed_1056_ = lean_unbox_uint64(v_s_1051_);
lean_dec_ref(v_s_1051_);
v_i_boxed_1057_ = lean_unbox_usize(v_i_1052_);
lean_dec(v_i_1052_);
v_res_1058_ = l_Lean_Runtime_Big_shrLoop___redArg(v_a_1048_, v_q_boxed_1054_, v_n_boxed_1055_, v_s_boxed_1056_, v_i_boxed_1057_, v_c_1053_);
lean_dec_ref(v_a_1048_);
return v_res_1058_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shrLoop(lean_object* v_a_1059_, size_t v_q_1060_, size_t v_n_1061_, uint64_t v_s_1062_, lean_object* v_hqn_1063_, size_t v_i_1064_, lean_object* v_c_1065_, lean_object* v_hc_1066_, lean_object* v___hi_1067_){
_start:
{
lean_object* v___x_1068_; 
v___x_1068_ = l_Lean_Runtime_Big_shrLoop___redArg(v_a_1059_, v_q_1060_, v_n_1061_, v_s_1062_, v_i_1064_, v_c_1065_);
return v___x_1068_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shrLoop___boxed(lean_object* v_a_1069_, lean_object* v_q_1070_, lean_object* v_n_1071_, lean_object* v_s_1072_, lean_object* v_hqn_1073_, lean_object* v_i_1074_, lean_object* v_c_1075_, lean_object* v_hc_1076_, lean_object* v___hi_1077_){
_start:
{
size_t v_q_boxed_1078_; size_t v_n_boxed_1079_; uint64_t v_s_boxed_1080_; size_t v_i_boxed_1081_; lean_object* v_res_1082_; 
v_q_boxed_1078_ = lean_unbox_usize(v_q_1070_);
lean_dec(v_q_1070_);
v_n_boxed_1079_ = lean_unbox_usize(v_n_1071_);
lean_dec(v_n_1071_);
v_s_boxed_1080_ = lean_unbox_uint64(v_s_1072_);
lean_dec_ref(v_s_1072_);
v_i_boxed_1081_ = lean_unbox_usize(v_i_1074_);
lean_dec(v_i_1074_);
v_res_1082_ = l_Lean_Runtime_Big_shrLoop(v_a_1069_, v_q_boxed_1078_, v_n_boxed_1079_, v_s_boxed_1080_, v_hqn_1073_, v_i_boxed_1081_, v_c_1075_, v_hc_1076_, v___hi_1077_);
lean_dec_ref(v_a_1069_);
return v_res_1082_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shiftRight(lean_object* v_a_1083_, size_t v_sh_1084_){
_start:
{
lean_object* v___y_1086_; size_t v___x_1095_; size_t v_q_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; uint8_t v___x_1099_; 
v___x_1095_ = ((size_t)6ULL);
v_q_1096_ = lean_usize_shift_right(v_sh_1084_, v___x_1095_);
v___x_1097_ = lean_usize_to_nat(v_q_1096_);
v___x_1098_ = l_Lean_Runtime_Big_BigNat_n(v_a_1083_);
v___x_1099_ = lean_nat_dec_lt(v___x_1097_, v___x_1098_);
lean_dec(v___x_1098_);
lean_dec(v___x_1097_);
if (v___x_1099_ == 0)
{
lean_object* v___x_1100_; uint8_t v___x_1101_; lean_object* v___x_1102_; 
v___x_1100_ = lean_unsigned_to_nat(0u);
v___x_1101_ = 0;
v___x_1102_ = lean_byte_array_replicate(v___x_1100_, v___x_1101_);
return v___x_1102_;
}
else
{
size_t v___x_1103_; size_t v___x_1104_; uint64_t v_s_1105_; size_t v___x_1106_; size_t v___x_1107_; size_t v___x_1108_; size_t v_n_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; uint8_t v___x_1115_; lean_object* v___x_1116_; lean_object* v_c_1117_; uint64_t v___x_1118_; uint8_t v___x_1119_; 
v___x_1103_ = ((size_t)63ULL);
v___x_1104_ = lean_usize_land(v_sh_1084_, v___x_1103_);
v_s_1105_ = lean_usize_to_uint64(v___x_1104_);
v___x_1106_ = lean_sarray_size(v_a_1083_);
v___x_1107_ = ((size_t)3ULL);
v___x_1108_ = lean_usize_shift_right(v___x_1106_, v___x_1107_);
v_n_1109_ = lean_usize_sub(v___x_1108_, v_q_1096_);
v___x_1110_ = lean_usize_to_nat(v_n_1109_);
v___x_1111_ = lean_unsigned_to_nat(8u);
v___x_1112_ = lean_nat_mul(v___x_1110_, v___x_1111_);
lean_dec(v___x_1110_);
v___x_1113_ = lean_unsigned_to_nat(1u);
v___x_1114_ = lean_nat_add(v___x_1112_, v___x_1113_);
v___x_1115_ = 0;
v___x_1116_ = lean_byte_array_replicate(v___x_1114_, v___x_1115_);
lean_dec(v___x_1114_);
v_c_1117_ = lean_byte_array_shrink(v___x_1116_, v___x_1112_);
lean_dec(v___x_1112_);
v___x_1118_ = 0ULL;
v___x_1119_ = lean_uint64_dec_eq(v_s_1105_, v___x_1118_);
if (v___x_1119_ == 0)
{
size_t v___x_1120_; lean_object* v___x_1121_; 
v___x_1120_ = ((size_t)0ULL);
v___x_1121_ = l_Lean_Runtime_Big_shrLoop___redArg(v_a_1083_, v_q_1096_, v_n_1109_, v_s_1105_, v___x_1120_, v_c_1117_);
v___y_1086_ = v___x_1121_;
goto v___jp_1085_;
}
else
{
size_t v___x_1122_; lean_object* v___x_1123_; 
v___x_1122_ = ((size_t)0ULL);
v___x_1123_ = l_Lean_Runtime_Big_copyDown___redArg(v_a_1083_, v_q_1096_, v_n_1109_, v___x_1122_, v_c_1117_);
v___y_1086_ = v___x_1123_;
goto v___jp_1085_;
}
}
v___jp_1085_:
{
size_t v___x_1087_; size_t v___x_1088_; size_t v___x_1089_; size_t v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; 
v___x_1087_ = lean_sarray_size(v___y_1086_);
v___x_1088_ = ((size_t)3ULL);
v___x_1089_ = lean_usize_shift_right(v___x_1087_, v___x_1088_);
v___x_1090_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___y_1086_, v___x_1089_);
v___x_1091_ = lean_usize_to_nat(v___x_1090_);
v___x_1092_ = lean_unsigned_to_nat(8u);
v___x_1093_ = lean_nat_mul(v___x_1091_, v___x_1092_);
lean_dec(v___x_1091_);
v___x_1094_ = lean_byte_array_shrink(v___y_1086_, v___x_1093_);
lean_dec(v___x_1093_);
return v___x_1094_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shiftRight___boxed(lean_object* v_a_1124_, lean_object* v_sh_1125_){
_start:
{
size_t v_sh_boxed_1126_; lean_object* v_res_1127_; 
v_sh_boxed_1126_ = lean_unbox_usize(v_sh_1125_);
lean_dec(v_sh_1125_);
v_res_1127_ = l_Lean_Runtime_Big_shiftRight(v_a_1124_, v_sh_boxed_1126_);
lean_dec_ref(v_a_1124_);
return v_res_1127_;
}
}
LEAN_EXPORT uint64_t l_Lean_Runtime_Big_getOr0(lean_object* v_a_1128_, size_t v_i_1129_){
_start:
{
size_t v___x_1130_; size_t v___x_1131_; size_t v___x_1132_; uint8_t v___x_1133_; 
v___x_1130_ = lean_sarray_size(v_a_1128_);
v___x_1131_ = ((size_t)3ULL);
v___x_1132_ = lean_usize_shift_right(v___x_1130_, v___x_1131_);
v___x_1133_ = lean_usize_dec_lt(v_i_1129_, v___x_1132_);
if (v___x_1133_ == 0)
{
uint64_t v___x_1134_; 
v___x_1134_ = 0ULL;
return v___x_1134_;
}
else
{
size_t v___x_1135_; uint64_t v___x_1136_; 
v___x_1135_ = lean_usize_shift_left(v_i_1129_, v___x_1131_);
v___x_1136_ = lean_byte_array_uget_uint64_le(v_a_1128_, v___x_1135_);
return v___x_1136_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_getOr0___boxed(lean_object* v_a_1137_, lean_object* v_i_1138_){
_start:
{
size_t v_i_boxed_1139_; uint64_t v_res_1140_; lean_object* v_r_1141_; 
v_i_boxed_1139_ = lean_unbox_usize(v_i_1138_);
lean_dec(v_i_1138_);
v_res_1140_ = l_Lean_Runtime_Big_getOr0(v_a_1137_, v_i_boxed_1139_);
lean_dec_ref(v_a_1137_);
v_r_1141_ = lean_box_uint64(v_res_1140_);
return v_r_1141_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___redArg(lean_object* v_f_1142_, lean_object* v_a_1143_, lean_object* v_b_1144_, size_t v_n_1145_, size_t v_i_1146_, lean_object* v_c_1147_){
_start:
{
uint8_t v___x_1148_; 
v___x_1148_ = lean_usize_dec_lt(v_i_1146_, v_n_1145_);
if (v___x_1148_ == 0)
{
lean_dec_ref(v_f_1142_);
return v_c_1147_;
}
else
{
size_t v___x_1149_; size_t v___x_1150_; uint64_t v___y_1152_; uint64_t v___y_1153_; uint64_t v___y_1163_; size_t v___x_1171_; size_t v___x_1172_; size_t v___x_1173_; uint8_t v___x_1174_; 
v___x_1149_ = ((size_t)1ULL);
v___x_1150_ = lean_usize_add(v_i_1146_, v___x_1149_);
v___x_1171_ = lean_sarray_size(v_a_1143_);
v___x_1172_ = ((size_t)3ULL);
v___x_1173_ = lean_usize_shift_right(v___x_1171_, v___x_1172_);
v___x_1174_ = lean_usize_dec_lt(v_i_1146_, v___x_1173_);
if (v___x_1174_ == 0)
{
uint64_t v___x_1175_; 
v___x_1175_ = 0ULL;
v___y_1163_ = v___x_1175_;
goto v___jp_1162_;
}
else
{
size_t v___x_1176_; uint64_t v___x_1177_; 
v___x_1176_ = lean_usize_shift_left(v_i_1146_, v___x_1172_);
v___x_1177_ = lean_byte_array_uget_uint64_le(v_a_1143_, v___x_1176_);
v___y_1163_ = v___x_1177_;
goto v___jp_1162_;
}
v___jp_1151_:
{
lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; size_t v___x_1157_; size_t v___x_1158_; uint64_t v___x_1159_; lean_object* v___x_1160_; 
v___x_1154_ = lean_box_uint64(v___y_1152_);
v___x_1155_ = lean_box_uint64(v___y_1153_);
lean_inc_ref(v_f_1142_);
v___x_1156_ = lean_apply_2(v_f_1142_, v___x_1154_, v___x_1155_);
v___x_1157_ = ((size_t)3ULL);
v___x_1158_ = lean_usize_shift_left(v_i_1146_, v___x_1157_);
v___x_1159_ = lean_unbox_uint64(v___x_1156_);
lean_dec_ref(v___x_1156_);
v___x_1160_ = lean_byte_array_uset_uint64_le(v_c_1147_, v___x_1158_, v___x_1159_);
v_i_1146_ = v___x_1150_;
v_c_1147_ = v___x_1160_;
goto _start;
}
v___jp_1162_:
{
size_t v___x_1164_; size_t v___x_1165_; size_t v___x_1166_; uint8_t v___x_1167_; 
v___x_1164_ = lean_sarray_size(v_b_1144_);
v___x_1165_ = ((size_t)3ULL);
v___x_1166_ = lean_usize_shift_right(v___x_1164_, v___x_1165_);
v___x_1167_ = lean_usize_dec_lt(v_i_1146_, v___x_1166_);
if (v___x_1167_ == 0)
{
uint64_t v___x_1168_; 
v___x_1168_ = 0ULL;
v___y_1152_ = v___y_1163_;
v___y_1153_ = v___x_1168_;
goto v___jp_1151_;
}
else
{
size_t v___x_1169_; uint64_t v___x_1170_; 
v___x_1169_ = lean_usize_shift_left(v_i_1146_, v___x_1165_);
v___x_1170_ = lean_byte_array_uget_uint64_le(v_b_1144_, v___x_1169_);
v___y_1152_ = v___y_1163_;
v___y_1153_ = v___x_1170_;
goto v___jp_1151_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___redArg___boxed(lean_object* v_f_1178_, lean_object* v_a_1179_, lean_object* v_b_1180_, lean_object* v_n_1181_, lean_object* v_i_1182_, lean_object* v_c_1183_){
_start:
{
size_t v_n_boxed_1184_; size_t v_i_boxed_1185_; lean_object* v_res_1186_; 
v_n_boxed_1184_ = lean_unbox_usize(v_n_1181_);
lean_dec(v_n_1181_);
v_i_boxed_1185_ = lean_unbox_usize(v_i_1182_);
lean_dec(v_i_1182_);
v_res_1186_ = l_Lean_Runtime_Big_zipLoop___redArg(v_f_1178_, v_a_1179_, v_b_1180_, v_n_boxed_1184_, v_i_boxed_1185_, v_c_1183_);
lean_dec_ref(v_b_1180_);
lean_dec_ref(v_a_1179_);
return v_res_1186_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop(lean_object* v_f_1187_, lean_object* v_a_1188_, lean_object* v_b_1189_, size_t v_n_1190_, size_t v_i_1191_, lean_object* v_c_1192_, lean_object* v_hc_1193_, lean_object* v___hi_1194_){
_start:
{
lean_object* v___x_1195_; 
v___x_1195_ = l_Lean_Runtime_Big_zipLoop___redArg(v_f_1187_, v_a_1188_, v_b_1189_, v_n_1190_, v_i_1191_, v_c_1192_);
return v___x_1195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___boxed(lean_object* v_f_1196_, lean_object* v_a_1197_, lean_object* v_b_1198_, lean_object* v_n_1199_, lean_object* v_i_1200_, lean_object* v_c_1201_, lean_object* v_hc_1202_, lean_object* v___hi_1203_){
_start:
{
size_t v_n_boxed_1204_; size_t v_i_boxed_1205_; lean_object* v_res_1206_; 
v_n_boxed_1204_ = lean_unbox_usize(v_n_1199_);
lean_dec(v_n_1199_);
v_i_boxed_1205_ = lean_unbox_usize(v_i_1200_);
lean_dec(v_i_1200_);
v_res_1206_ = l_Lean_Runtime_Big_zipLoop(v_f_1196_, v_a_1197_, v_b_1198_, v_n_boxed_1204_, v_i_boxed_1205_, v_c_1201_, v_hc_1202_, v___hi_1203_);
lean_dec_ref(v_b_1198_);
lean_dec_ref(v_a_1197_);
return v_res_1206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipWith___redArg(lean_object* v_f_1207_, lean_object* v_a_1208_, lean_object* v_b_1209_, size_t v_n_1210_){
_start:
{
size_t v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; uint8_t v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; 
v___x_1211_ = ((size_t)0ULL);
v___x_1212_ = lean_usize_to_nat(v_n_1210_);
v___x_1213_ = lean_unsigned_to_nat(8u);
v___x_1214_ = lean_nat_mul(v___x_1212_, v___x_1213_);
lean_dec(v___x_1212_);
v___x_1215_ = lean_unsigned_to_nat(1u);
v___x_1216_ = lean_nat_add(v___x_1214_, v___x_1215_);
v___x_1217_ = 0;
v___x_1218_ = lean_byte_array_replicate(v___x_1216_, v___x_1217_);
lean_dec(v___x_1216_);
v___x_1219_ = lean_byte_array_shrink(v___x_1218_, v___x_1214_);
lean_dec(v___x_1214_);
v___x_1220_ = l_Lean_Runtime_Big_zipLoop___redArg(v_f_1207_, v_a_1208_, v_b_1209_, v_n_1210_, v___x_1211_, v___x_1219_);
return v___x_1220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipWith___redArg___boxed(lean_object* v_f_1221_, lean_object* v_a_1222_, lean_object* v_b_1223_, lean_object* v_n_1224_){
_start:
{
size_t v_n_boxed_1225_; lean_object* v_res_1226_; 
v_n_boxed_1225_ = lean_unbox_usize(v_n_1224_);
lean_dec(v_n_1224_);
v_res_1226_ = l_Lean_Runtime_Big_zipWith___redArg(v_f_1221_, v_a_1222_, v_b_1223_, v_n_boxed_1225_);
lean_dec_ref(v_b_1223_);
lean_dec_ref(v_a_1222_);
return v_res_1226_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipWith(lean_object* v_f_1227_, lean_object* v_a_1228_, lean_object* v_b_1229_, size_t v_n_1230_, lean_object* v_hn_1231_){
_start:
{
size_t v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; uint8_t v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; 
v___x_1232_ = ((size_t)0ULL);
v___x_1233_ = lean_usize_to_nat(v_n_1230_);
v___x_1234_ = lean_unsigned_to_nat(8u);
v___x_1235_ = lean_nat_mul(v___x_1233_, v___x_1234_);
lean_dec(v___x_1233_);
v___x_1236_ = lean_unsigned_to_nat(1u);
v___x_1237_ = lean_nat_add(v___x_1235_, v___x_1236_);
v___x_1238_ = 0;
v___x_1239_ = lean_byte_array_replicate(v___x_1237_, v___x_1238_);
lean_dec(v___x_1237_);
v___x_1240_ = lean_byte_array_shrink(v___x_1239_, v___x_1235_);
lean_dec(v___x_1235_);
v___x_1241_ = l_Lean_Runtime_Big_zipLoop___redArg(v_f_1227_, v_a_1228_, v_b_1229_, v_n_1230_, v___x_1232_, v___x_1240_);
return v___x_1241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipWith___boxed(lean_object* v_f_1242_, lean_object* v_a_1243_, lean_object* v_b_1244_, lean_object* v_n_1245_, lean_object* v_hn_1246_){
_start:
{
size_t v_n_boxed_1247_; lean_object* v_res_1248_; 
v_n_boxed_1247_ = lean_unbox_usize(v_n_1245_);
lean_dec(v_n_1245_);
v_res_1248_ = l_Lean_Runtime_Big_zipWith(v_f_1242_, v_a_1243_, v_b_1244_, v_n_boxed_1247_, v_hn_1246_);
lean_dec_ref(v_b_1244_);
lean_dec_ref(v_a_1243_);
return v_res_1248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0___redArg(lean_object* v_a_1249_, lean_object* v_b_1250_, size_t v_n_1251_, size_t v_i_1252_, lean_object* v_c_1253_){
_start:
{
uint8_t v___x_1254_; 
v___x_1254_ = lean_usize_dec_lt(v_i_1252_, v_n_1251_);
if (v___x_1254_ == 0)
{
return v_c_1253_;
}
else
{
size_t v___x_1255_; size_t v___x_1256_; uint64_t v___y_1258_; uint64_t v___y_1259_; uint64_t v___y_1266_; size_t v___x_1274_; size_t v___x_1275_; size_t v___x_1276_; uint8_t v___x_1277_; 
v___x_1255_ = ((size_t)1ULL);
v___x_1256_ = lean_usize_add(v_i_1252_, v___x_1255_);
v___x_1274_ = lean_sarray_size(v_a_1249_);
v___x_1275_ = ((size_t)3ULL);
v___x_1276_ = lean_usize_shift_right(v___x_1274_, v___x_1275_);
v___x_1277_ = lean_usize_dec_lt(v_i_1252_, v___x_1276_);
if (v___x_1277_ == 0)
{
uint64_t v___x_1278_; 
v___x_1278_ = 0ULL;
v___y_1266_ = v___x_1278_;
goto v___jp_1265_;
}
else
{
size_t v___x_1279_; uint64_t v___x_1280_; 
v___x_1279_ = lean_usize_shift_left(v_i_1252_, v___x_1275_);
v___x_1280_ = lean_byte_array_uget_uint64_le(v_a_1249_, v___x_1279_);
v___y_1266_ = v___x_1280_;
goto v___jp_1265_;
}
v___jp_1257_:
{
uint64_t v___x_1260_; size_t v___x_1261_; size_t v___x_1262_; lean_object* v___x_1263_; 
v___x_1260_ = lean_uint64_land(v___y_1258_, v___y_1259_);
v___x_1261_ = ((size_t)3ULL);
v___x_1262_ = lean_usize_shift_left(v_i_1252_, v___x_1261_);
v___x_1263_ = lean_byte_array_uset_uint64_le(v_c_1253_, v___x_1262_, v___x_1260_);
v_i_1252_ = v___x_1256_;
v_c_1253_ = v___x_1263_;
goto _start;
}
v___jp_1265_:
{
size_t v___x_1267_; size_t v___x_1268_; size_t v___x_1269_; uint8_t v___x_1270_; 
v___x_1267_ = lean_sarray_size(v_b_1250_);
v___x_1268_ = ((size_t)3ULL);
v___x_1269_ = lean_usize_shift_right(v___x_1267_, v___x_1268_);
v___x_1270_ = lean_usize_dec_lt(v_i_1252_, v___x_1269_);
if (v___x_1270_ == 0)
{
uint64_t v___x_1271_; 
v___x_1271_ = 0ULL;
v___y_1258_ = v___y_1266_;
v___y_1259_ = v___x_1271_;
goto v___jp_1257_;
}
else
{
size_t v___x_1272_; uint64_t v___x_1273_; 
v___x_1272_ = lean_usize_shift_left(v_i_1252_, v___x_1268_);
v___x_1273_ = lean_byte_array_uget_uint64_le(v_b_1250_, v___x_1272_);
v___y_1258_ = v___y_1266_;
v___y_1259_ = v___x_1273_;
goto v___jp_1257_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0___redArg___boxed(lean_object* v_a_1281_, lean_object* v_b_1282_, lean_object* v_n_1283_, lean_object* v_i_1284_, lean_object* v_c_1285_){
_start:
{
size_t v_n_boxed_1286_; size_t v_i_boxed_1287_; lean_object* v_res_1288_; 
v_n_boxed_1286_ = lean_unbox_usize(v_n_1283_);
lean_dec(v_n_1283_);
v_i_boxed_1287_ = lean_unbox_usize(v_i_1284_);
lean_dec(v_i_1284_);
v_res_1288_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0___redArg(v_a_1281_, v_b_1282_, v_n_boxed_1286_, v_i_boxed_1287_, v_c_1285_);
lean_dec_ref(v_b_1282_);
lean_dec_ref(v_a_1281_);
return v_res_1288_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_land(lean_object* v_a_1289_, lean_object* v_b_1290_){
_start:
{
size_t v___y_1292_; size_t v___x_1310_; size_t v___x_1311_; size_t v___x_1312_; size_t v___x_1313_; size_t v___x_1314_; uint8_t v___x_1315_; 
v___x_1310_ = lean_sarray_size(v_a_1289_);
v___x_1311_ = ((size_t)3ULL);
v___x_1312_ = lean_usize_shift_right(v___x_1310_, v___x_1311_);
v___x_1313_ = lean_sarray_size(v_b_1290_);
v___x_1314_ = lean_usize_shift_right(v___x_1313_, v___x_1311_);
v___x_1315_ = lean_usize_dec_le(v___x_1312_, v___x_1314_);
if (v___x_1315_ == 0)
{
v___y_1292_ = v___x_1314_;
goto v___jp_1291_;
}
else
{
v___y_1292_ = v___x_1312_;
goto v___jp_1291_;
}
v___jp_1291_:
{
size_t v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; uint8_t v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; size_t v___x_1303_; size_t v___x_1304_; size_t v___x_1305_; size_t v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; 
v___x_1293_ = ((size_t)0ULL);
v___x_1294_ = lean_usize_to_nat(v___y_1292_);
v___x_1295_ = lean_unsigned_to_nat(8u);
v___x_1296_ = lean_nat_mul(v___x_1294_, v___x_1295_);
lean_dec(v___x_1294_);
v___x_1297_ = lean_unsigned_to_nat(1u);
v___x_1298_ = lean_nat_add(v___x_1296_, v___x_1297_);
v___x_1299_ = 0;
v___x_1300_ = lean_byte_array_replicate(v___x_1298_, v___x_1299_);
lean_dec(v___x_1298_);
v___x_1301_ = lean_byte_array_shrink(v___x_1300_, v___x_1296_);
lean_dec(v___x_1296_);
v___x_1302_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0___redArg(v_a_1289_, v_b_1290_, v___y_1292_, v___x_1293_, v___x_1301_);
v___x_1303_ = lean_sarray_size(v___x_1302_);
v___x_1304_ = ((size_t)3ULL);
v___x_1305_ = lean_usize_shift_right(v___x_1303_, v___x_1304_);
v___x_1306_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___x_1302_, v___x_1305_);
v___x_1307_ = lean_usize_to_nat(v___x_1306_);
v___x_1308_ = lean_nat_mul(v___x_1307_, v___x_1295_);
lean_dec(v___x_1307_);
v___x_1309_ = lean_byte_array_shrink(v___x_1302_, v___x_1308_);
lean_dec(v___x_1308_);
return v___x_1309_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_land___boxed(lean_object* v_a_1316_, lean_object* v_b_1317_){
_start:
{
lean_object* v_res_1318_; 
v_res_1318_ = l_Lean_Runtime_Big_land(v_a_1316_, v_b_1317_);
lean_dec_ref(v_b_1317_);
lean_dec_ref(v_a_1316_);
return v_res_1318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0(lean_object* v_a_1319_, lean_object* v_b_1320_, size_t v_n_1321_, size_t v_i_1322_, lean_object* v_c_1323_, lean_object* v_hc_1324_, lean_object* v___hi_1325_){
_start:
{
lean_object* v___x_1326_; 
v___x_1326_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0___redArg(v_a_1319_, v_b_1320_, v_n_1321_, v_i_1322_, v_c_1323_);
return v___x_1326_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0___boxed(lean_object* v_a_1327_, lean_object* v_b_1328_, lean_object* v_n_1329_, lean_object* v_i_1330_, lean_object* v_c_1331_, lean_object* v_hc_1332_, lean_object* v___hi_1333_){
_start:
{
size_t v_n_boxed_1334_; size_t v_i_boxed_1335_; lean_object* v_res_1336_; 
v_n_boxed_1334_ = lean_unbox_usize(v_n_1329_);
lean_dec(v_n_1329_);
v_i_boxed_1335_ = lean_unbox_usize(v_i_1330_);
lean_dec(v_i_1330_);
v_res_1336_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_land_spec__0(v_a_1327_, v_b_1328_, v_n_boxed_1334_, v_i_boxed_1335_, v_c_1331_, v_hc_1332_, v___hi_1333_);
lean_dec_ref(v_b_1328_);
lean_dec_ref(v_a_1327_);
return v_res_1336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0___redArg(lean_object* v_a_1337_, lean_object* v_b_1338_, size_t v_n_1339_, size_t v_i_1340_, lean_object* v_c_1341_){
_start:
{
uint8_t v___x_1342_; 
v___x_1342_ = lean_usize_dec_lt(v_i_1340_, v_n_1339_);
if (v___x_1342_ == 0)
{
return v_c_1341_;
}
else
{
size_t v___x_1343_; size_t v___x_1344_; uint64_t v___y_1346_; uint64_t v___y_1347_; uint64_t v___y_1354_; size_t v___x_1362_; size_t v___x_1363_; size_t v___x_1364_; uint8_t v___x_1365_; 
v___x_1343_ = ((size_t)1ULL);
v___x_1344_ = lean_usize_add(v_i_1340_, v___x_1343_);
v___x_1362_ = lean_sarray_size(v_a_1337_);
v___x_1363_ = ((size_t)3ULL);
v___x_1364_ = lean_usize_shift_right(v___x_1362_, v___x_1363_);
v___x_1365_ = lean_usize_dec_lt(v_i_1340_, v___x_1364_);
if (v___x_1365_ == 0)
{
uint64_t v___x_1366_; 
v___x_1366_ = 0ULL;
v___y_1354_ = v___x_1366_;
goto v___jp_1353_;
}
else
{
size_t v___x_1367_; uint64_t v___x_1368_; 
v___x_1367_ = lean_usize_shift_left(v_i_1340_, v___x_1363_);
v___x_1368_ = lean_byte_array_uget_uint64_le(v_a_1337_, v___x_1367_);
v___y_1354_ = v___x_1368_;
goto v___jp_1353_;
}
v___jp_1345_:
{
uint64_t v___x_1348_; size_t v___x_1349_; size_t v___x_1350_; lean_object* v___x_1351_; 
v___x_1348_ = lean_uint64_lor(v___y_1346_, v___y_1347_);
v___x_1349_ = ((size_t)3ULL);
v___x_1350_ = lean_usize_shift_left(v_i_1340_, v___x_1349_);
v___x_1351_ = lean_byte_array_uset_uint64_le(v_c_1341_, v___x_1350_, v___x_1348_);
v_i_1340_ = v___x_1344_;
v_c_1341_ = v___x_1351_;
goto _start;
}
v___jp_1353_:
{
size_t v___x_1355_; size_t v___x_1356_; size_t v___x_1357_; uint8_t v___x_1358_; 
v___x_1355_ = lean_sarray_size(v_b_1338_);
v___x_1356_ = ((size_t)3ULL);
v___x_1357_ = lean_usize_shift_right(v___x_1355_, v___x_1356_);
v___x_1358_ = lean_usize_dec_lt(v_i_1340_, v___x_1357_);
if (v___x_1358_ == 0)
{
uint64_t v___x_1359_; 
v___x_1359_ = 0ULL;
v___y_1346_ = v___y_1354_;
v___y_1347_ = v___x_1359_;
goto v___jp_1345_;
}
else
{
size_t v___x_1360_; uint64_t v___x_1361_; 
v___x_1360_ = lean_usize_shift_left(v_i_1340_, v___x_1356_);
v___x_1361_ = lean_byte_array_uget_uint64_le(v_b_1338_, v___x_1360_);
v___y_1346_ = v___y_1354_;
v___y_1347_ = v___x_1361_;
goto v___jp_1345_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0___redArg___boxed(lean_object* v_a_1369_, lean_object* v_b_1370_, lean_object* v_n_1371_, lean_object* v_i_1372_, lean_object* v_c_1373_){
_start:
{
size_t v_n_boxed_1374_; size_t v_i_boxed_1375_; lean_object* v_res_1376_; 
v_n_boxed_1374_ = lean_unbox_usize(v_n_1371_);
lean_dec(v_n_1371_);
v_i_boxed_1375_ = lean_unbox_usize(v_i_1372_);
lean_dec(v_i_1372_);
v_res_1376_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0___redArg(v_a_1369_, v_b_1370_, v_n_boxed_1374_, v_i_boxed_1375_, v_c_1373_);
lean_dec_ref(v_b_1370_);
lean_dec_ref(v_a_1369_);
return v_res_1376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_lor(lean_object* v_a_1377_, lean_object* v_b_1378_){
_start:
{
size_t v___y_1380_; size_t v___x_1391_; size_t v___x_1392_; size_t v___x_1393_; size_t v___x_1394_; size_t v___x_1395_; uint8_t v___x_1396_; 
v___x_1391_ = lean_sarray_size(v_a_1377_);
v___x_1392_ = ((size_t)3ULL);
v___x_1393_ = lean_usize_shift_right(v___x_1391_, v___x_1392_);
v___x_1394_ = lean_sarray_size(v_b_1378_);
v___x_1395_ = lean_usize_shift_right(v___x_1394_, v___x_1392_);
v___x_1396_ = lean_usize_dec_le(v___x_1393_, v___x_1395_);
if (v___x_1396_ == 0)
{
v___y_1380_ = v___x_1393_;
goto v___jp_1379_;
}
else
{
v___y_1380_ = v___x_1395_;
goto v___jp_1379_;
}
v___jp_1379_:
{
size_t v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; uint8_t v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; 
v___x_1381_ = ((size_t)0ULL);
v___x_1382_ = lean_usize_to_nat(v___y_1380_);
v___x_1383_ = lean_unsigned_to_nat(8u);
v___x_1384_ = lean_nat_mul(v___x_1382_, v___x_1383_);
lean_dec(v___x_1382_);
v___x_1385_ = lean_unsigned_to_nat(1u);
v___x_1386_ = lean_nat_add(v___x_1384_, v___x_1385_);
v___x_1387_ = 0;
v___x_1388_ = lean_byte_array_replicate(v___x_1386_, v___x_1387_);
lean_dec(v___x_1386_);
v___x_1389_ = lean_byte_array_shrink(v___x_1388_, v___x_1384_);
lean_dec(v___x_1384_);
v___x_1390_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0___redArg(v_a_1377_, v_b_1378_, v___y_1380_, v___x_1381_, v___x_1389_);
return v___x_1390_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_lor___boxed(lean_object* v_a_1397_, lean_object* v_b_1398_){
_start:
{
lean_object* v_res_1399_; 
v_res_1399_ = l_Lean_Runtime_Big_lor(v_a_1397_, v_b_1398_);
lean_dec_ref(v_b_1398_);
lean_dec_ref(v_a_1397_);
return v_res_1399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0(lean_object* v_a_1400_, lean_object* v_b_1401_, size_t v_n_1402_, size_t v_i_1403_, lean_object* v_c_1404_, lean_object* v_hc_1405_, lean_object* v___hi_1406_){
_start:
{
lean_object* v___x_1407_; 
v___x_1407_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0___redArg(v_a_1400_, v_b_1401_, v_n_1402_, v_i_1403_, v_c_1404_);
return v___x_1407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0___boxed(lean_object* v_a_1408_, lean_object* v_b_1409_, lean_object* v_n_1410_, lean_object* v_i_1411_, lean_object* v_c_1412_, lean_object* v_hc_1413_, lean_object* v___hi_1414_){
_start:
{
size_t v_n_boxed_1415_; size_t v_i_boxed_1416_; lean_object* v_res_1417_; 
v_n_boxed_1415_ = lean_unbox_usize(v_n_1410_);
lean_dec(v_n_1410_);
v_i_boxed_1416_ = lean_unbox_usize(v_i_1411_);
lean_dec(v_i_1411_);
v_res_1417_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_lor_spec__0(v_a_1408_, v_b_1409_, v_n_boxed_1415_, v_i_boxed_1416_, v_c_1412_, v_hc_1413_, v___hi_1414_);
lean_dec_ref(v_b_1409_);
lean_dec_ref(v_a_1408_);
return v_res_1417_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0___redArg(lean_object* v_a_1418_, lean_object* v_b_1419_, size_t v_n_1420_, size_t v_i_1421_, lean_object* v_c_1422_){
_start:
{
uint8_t v___x_1423_; 
v___x_1423_ = lean_usize_dec_lt(v_i_1421_, v_n_1420_);
if (v___x_1423_ == 0)
{
return v_c_1422_;
}
else
{
size_t v___x_1424_; size_t v___x_1425_; uint64_t v___y_1427_; uint64_t v___y_1428_; uint64_t v___y_1435_; size_t v___x_1443_; size_t v___x_1444_; size_t v___x_1445_; uint8_t v___x_1446_; 
v___x_1424_ = ((size_t)1ULL);
v___x_1425_ = lean_usize_add(v_i_1421_, v___x_1424_);
v___x_1443_ = lean_sarray_size(v_a_1418_);
v___x_1444_ = ((size_t)3ULL);
v___x_1445_ = lean_usize_shift_right(v___x_1443_, v___x_1444_);
v___x_1446_ = lean_usize_dec_lt(v_i_1421_, v___x_1445_);
if (v___x_1446_ == 0)
{
uint64_t v___x_1447_; 
v___x_1447_ = 0ULL;
v___y_1435_ = v___x_1447_;
goto v___jp_1434_;
}
else
{
size_t v___x_1448_; uint64_t v___x_1449_; 
v___x_1448_ = lean_usize_shift_left(v_i_1421_, v___x_1444_);
v___x_1449_ = lean_byte_array_uget_uint64_le(v_a_1418_, v___x_1448_);
v___y_1435_ = v___x_1449_;
goto v___jp_1434_;
}
v___jp_1426_:
{
uint64_t v___x_1429_; size_t v___x_1430_; size_t v___x_1431_; lean_object* v___x_1432_; 
v___x_1429_ = lean_uint64_xor(v___y_1427_, v___y_1428_);
v___x_1430_ = ((size_t)3ULL);
v___x_1431_ = lean_usize_shift_left(v_i_1421_, v___x_1430_);
v___x_1432_ = lean_byte_array_uset_uint64_le(v_c_1422_, v___x_1431_, v___x_1429_);
v_i_1421_ = v___x_1425_;
v_c_1422_ = v___x_1432_;
goto _start;
}
v___jp_1434_:
{
size_t v___x_1436_; size_t v___x_1437_; size_t v___x_1438_; uint8_t v___x_1439_; 
v___x_1436_ = lean_sarray_size(v_b_1419_);
v___x_1437_ = ((size_t)3ULL);
v___x_1438_ = lean_usize_shift_right(v___x_1436_, v___x_1437_);
v___x_1439_ = lean_usize_dec_lt(v_i_1421_, v___x_1438_);
if (v___x_1439_ == 0)
{
uint64_t v___x_1440_; 
v___x_1440_ = 0ULL;
v___y_1427_ = v___y_1435_;
v___y_1428_ = v___x_1440_;
goto v___jp_1426_;
}
else
{
size_t v___x_1441_; uint64_t v___x_1442_; 
v___x_1441_ = lean_usize_shift_left(v_i_1421_, v___x_1437_);
v___x_1442_ = lean_byte_array_uget_uint64_le(v_b_1419_, v___x_1441_);
v___y_1427_ = v___y_1435_;
v___y_1428_ = v___x_1442_;
goto v___jp_1426_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0___redArg___boxed(lean_object* v_a_1450_, lean_object* v_b_1451_, lean_object* v_n_1452_, lean_object* v_i_1453_, lean_object* v_c_1454_){
_start:
{
size_t v_n_boxed_1455_; size_t v_i_boxed_1456_; lean_object* v_res_1457_; 
v_n_boxed_1455_ = lean_unbox_usize(v_n_1452_);
lean_dec(v_n_1452_);
v_i_boxed_1456_ = lean_unbox_usize(v_i_1453_);
lean_dec(v_i_1453_);
v_res_1457_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0___redArg(v_a_1450_, v_b_1451_, v_n_boxed_1455_, v_i_boxed_1456_, v_c_1454_);
lean_dec_ref(v_b_1451_);
lean_dec_ref(v_a_1450_);
return v_res_1457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_xor(lean_object* v_a_1458_, lean_object* v_b_1459_){
_start:
{
size_t v___y_1461_; size_t v___x_1479_; size_t v___x_1480_; size_t v___x_1481_; size_t v___x_1482_; size_t v___x_1483_; uint8_t v___x_1484_; 
v___x_1479_ = lean_sarray_size(v_a_1458_);
v___x_1480_ = ((size_t)3ULL);
v___x_1481_ = lean_usize_shift_right(v___x_1479_, v___x_1480_);
v___x_1482_ = lean_sarray_size(v_b_1459_);
v___x_1483_ = lean_usize_shift_right(v___x_1482_, v___x_1480_);
v___x_1484_ = lean_usize_dec_le(v___x_1481_, v___x_1483_);
if (v___x_1484_ == 0)
{
v___y_1461_ = v___x_1481_;
goto v___jp_1460_;
}
else
{
v___y_1461_ = v___x_1483_;
goto v___jp_1460_;
}
v___jp_1460_:
{
size_t v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; uint8_t v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; size_t v___x_1472_; size_t v___x_1473_; size_t v___x_1474_; size_t v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; 
v___x_1462_ = ((size_t)0ULL);
v___x_1463_ = lean_usize_to_nat(v___y_1461_);
v___x_1464_ = lean_unsigned_to_nat(8u);
v___x_1465_ = lean_nat_mul(v___x_1463_, v___x_1464_);
lean_dec(v___x_1463_);
v___x_1466_ = lean_unsigned_to_nat(1u);
v___x_1467_ = lean_nat_add(v___x_1465_, v___x_1466_);
v___x_1468_ = 0;
v___x_1469_ = lean_byte_array_replicate(v___x_1467_, v___x_1468_);
lean_dec(v___x_1467_);
v___x_1470_ = lean_byte_array_shrink(v___x_1469_, v___x_1465_);
lean_dec(v___x_1465_);
v___x_1471_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0___redArg(v_a_1458_, v_b_1459_, v___y_1461_, v___x_1462_, v___x_1470_);
v___x_1472_ = lean_sarray_size(v___x_1471_);
v___x_1473_ = ((size_t)3ULL);
v___x_1474_ = lean_usize_shift_right(v___x_1472_, v___x_1473_);
v___x_1475_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___x_1471_, v___x_1474_);
v___x_1476_ = lean_usize_to_nat(v___x_1475_);
v___x_1477_ = lean_nat_mul(v___x_1476_, v___x_1464_);
lean_dec(v___x_1476_);
v___x_1478_ = lean_byte_array_shrink(v___x_1471_, v___x_1477_);
lean_dec(v___x_1477_);
return v___x_1478_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_xor___boxed(lean_object* v_a_1485_, lean_object* v_b_1486_){
_start:
{
lean_object* v_res_1487_; 
v_res_1487_ = l_Lean_Runtime_Big_xor(v_a_1485_, v_b_1486_);
lean_dec_ref(v_b_1486_);
lean_dec_ref(v_a_1485_);
return v_res_1487_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0(lean_object* v_a_1488_, lean_object* v_b_1489_, size_t v_n_1490_, size_t v_i_1491_, lean_object* v_c_1492_, lean_object* v_hc_1493_, lean_object* v___hi_1494_){
_start:
{
lean_object* v___x_1495_; 
v___x_1495_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0___redArg(v_a_1488_, v_b_1489_, v_n_1490_, v_i_1491_, v_c_1492_);
return v___x_1495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0___boxed(lean_object* v_a_1496_, lean_object* v_b_1497_, lean_object* v_n_1498_, lean_object* v_i_1499_, lean_object* v_c_1500_, lean_object* v_hc_1501_, lean_object* v___hi_1502_){
_start:
{
size_t v_n_boxed_1503_; size_t v_i_boxed_1504_; lean_object* v_res_1505_; 
v_n_boxed_1503_ = lean_unbox_usize(v_n_1498_);
lean_dec(v_n_1498_);
v_i_boxed_1504_ = lean_unbox_usize(v_i_1499_);
lean_dec(v_i_1499_);
v_res_1505_ = l_Lean_Runtime_Big_zipLoop___at___00Lean_Runtime_Big_xor_spec__0(v_a_1496_, v_b_1497_, v_n_boxed_1503_, v_i_boxed_1504_, v_c_1500_, v_hc_1501_, v___hi_1502_);
lean_dec_ref(v_b_1497_);
lean_dec_ref(v_a_1496_);
return v_res_1505_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAddSmallLoop___redArg(lean_object* v_a_1506_, size_t v_la_1507_, uint64_t v_m_1508_, size_t v_i_1509_, uint64_t v_k_1510_, lean_object* v_c_1511_){
_start:
{
uint8_t v___x_1512_; 
v___x_1512_ = lean_usize_dec_lt(v_i_1509_, v_la_1507_);
if (v___x_1512_ == 0)
{
size_t v___x_1513_; size_t v___x_1514_; lean_object* v___x_1515_; 
v___x_1513_ = ((size_t)3ULL);
v___x_1514_ = lean_usize_shift_left(v_la_1507_, v___x_1513_);
v___x_1515_ = lean_byte_array_uset_uint64_le(v_c_1511_, v___x_1514_, v_k_1510_);
return v___x_1515_;
}
else
{
size_t v___x_1516_; size_t v___x_1517_; uint64_t v___y_1519_; uint64_t v___y_1520_; uint64_t v___y_1521_; uint64_t v___x_1527_; uint64_t v_lo_1528_; uint64_t v_hi_1529_; uint64_t v___y_1531_; uint8_t v___x_1537_; 
v___x_1516_ = ((size_t)3ULL);
v___x_1517_ = lean_usize_shift_left(v_i_1509_, v___x_1516_);
v___x_1527_ = lean_byte_array_uget_uint64_le(v_a_1506_, v___x_1517_);
v_lo_1528_ = lean_uint64_mul(v___x_1527_, v_m_1508_);
v_hi_1529_ = lean_uint64_mul_hi(v___x_1527_, v_m_1508_);
v___x_1537_ = lean_uint64_dec_lt(v_lo_1528_, v_lo_1528_);
if (v___x_1537_ == 0)
{
uint64_t v___x_1538_; 
v___x_1538_ = 0ULL;
v___y_1531_ = v___x_1538_;
goto v___jp_1530_;
}
else
{
uint64_t v___x_1539_; 
v___x_1539_ = 1ULL;
v___y_1531_ = v___x_1539_;
goto v___jp_1530_;
}
v___jp_1518_:
{
uint64_t v___x_1522_; size_t v___x_1523_; size_t v___x_1524_; lean_object* v___x_1525_; 
v___x_1522_ = lean_uint64_add(v___y_1520_, v___y_1521_);
v___x_1523_ = ((size_t)1ULL);
v___x_1524_ = lean_usize_add(v_i_1509_, v___x_1523_);
v___x_1525_ = lean_byte_array_uset_uint64_le(v_c_1511_, v___x_1517_, v___y_1519_);
v_i_1509_ = v___x_1524_;
v_k_1510_ = v___x_1522_;
v_c_1511_ = v___x_1525_;
goto _start;
}
v___jp_1530_:
{
uint64_t v_h1_1532_; uint64_t v_l2_1533_; uint8_t v___x_1534_; 
v_h1_1532_ = lean_uint64_add(v_hi_1529_, v___y_1531_);
v_l2_1533_ = lean_uint64_add(v_lo_1528_, v_k_1510_);
v___x_1534_ = lean_uint64_dec_lt(v_l2_1533_, v_lo_1528_);
if (v___x_1534_ == 0)
{
uint64_t v___x_1535_; 
v___x_1535_ = 0ULL;
v___y_1519_ = v_l2_1533_;
v___y_1520_ = v_h1_1532_;
v___y_1521_ = v___x_1535_;
goto v___jp_1518_;
}
else
{
uint64_t v___x_1536_; 
v___x_1536_ = 1ULL;
v___y_1519_ = v_l2_1533_;
v___y_1520_ = v_h1_1532_;
v___y_1521_ = v___x_1536_;
goto v___jp_1518_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAddSmallLoop___redArg___boxed(lean_object* v_a_1540_, lean_object* v_la_1541_, lean_object* v_m_1542_, lean_object* v_i_1543_, lean_object* v_k_1544_, lean_object* v_c_1545_){
_start:
{
size_t v_la_boxed_1546_; uint64_t v_m_boxed_1547_; size_t v_i_boxed_1548_; uint64_t v_k_boxed_1549_; lean_object* v_res_1550_; 
v_la_boxed_1546_ = lean_unbox_usize(v_la_1541_);
lean_dec(v_la_1541_);
v_m_boxed_1547_ = lean_unbox_uint64(v_m_1542_);
lean_dec_ref(v_m_1542_);
v_i_boxed_1548_ = lean_unbox_usize(v_i_1543_);
lean_dec(v_i_1543_);
v_k_boxed_1549_ = lean_unbox_uint64(v_k_1544_);
lean_dec_ref(v_k_1544_);
v_res_1550_ = l_Lean_Runtime_Big_mulAddSmallLoop___redArg(v_a_1540_, v_la_boxed_1546_, v_m_boxed_1547_, v_i_boxed_1548_, v_k_boxed_1549_, v_c_1545_);
lean_dec_ref(v_a_1540_);
return v_res_1550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAddSmallLoop(lean_object* v_a_1551_, size_t v_la_1552_, lean_object* v_hla_1553_, uint64_t v_m_1554_, size_t v_i_1555_, uint64_t v_k_1556_, lean_object* v_c_1557_, lean_object* v_hc_1558_, lean_object* v___hi_1559_){
_start:
{
lean_object* v___x_1560_; 
v___x_1560_ = l_Lean_Runtime_Big_mulAddSmallLoop___redArg(v_a_1551_, v_la_1552_, v_m_1554_, v_i_1555_, v_k_1556_, v_c_1557_);
return v___x_1560_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAddSmallLoop___boxed(lean_object* v_a_1561_, lean_object* v_la_1562_, lean_object* v_hla_1563_, lean_object* v_m_1564_, lean_object* v_i_1565_, lean_object* v_k_1566_, lean_object* v_c_1567_, lean_object* v_hc_1568_, lean_object* v___hi_1569_){
_start:
{
size_t v_la_boxed_1570_; uint64_t v_m_boxed_1571_; size_t v_i_boxed_1572_; uint64_t v_k_boxed_1573_; lean_object* v_res_1574_; 
v_la_boxed_1570_ = lean_unbox_usize(v_la_1562_);
lean_dec(v_la_1562_);
v_m_boxed_1571_ = lean_unbox_uint64(v_m_1564_);
lean_dec_ref(v_m_1564_);
v_i_boxed_1572_ = lean_unbox_usize(v_i_1565_);
lean_dec(v_i_1565_);
v_k_boxed_1573_ = lean_unbox_uint64(v_k_1566_);
lean_dec_ref(v_k_1566_);
v_res_1574_ = l_Lean_Runtime_Big_mulAddSmallLoop(v_a_1561_, v_la_boxed_1570_, v_hla_1563_, v_m_boxed_1571_, v_i_boxed_1572_, v_k_boxed_1573_, v_c_1567_, v_hc_1568_, v___hi_1569_);
lean_dec_ref(v_a_1561_);
return v_res_1574_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAddSmall(lean_object* v_a_1575_, uint64_t v_m_1576_, uint64_t v_k_1577_){
_start:
{
lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___y_1584_; lean_object* v___x_1607_; lean_object* v___x_1608_; uint8_t v___x_1609_; 
v___x_1578_ = l_Lean_Runtime_Big_BigNat_n(v_a_1575_);
v___x_1579_ = lean_unsigned_to_nat(1u);
v___x_1580_ = lean_nat_add(v___x_1578_, v___x_1579_);
lean_dec(v___x_1578_);
v___x_1581_ = lean_unsigned_to_nat(8u);
v___x_1582_ = lean_nat_mul(v___x_1580_, v___x_1581_);
lean_dec(v___x_1580_);
v___x_1607_ = l_System_Platform_numBits;
v___x_1608_ = lean_unsigned_to_nat(64u);
v___x_1609_ = lean_nat_dec_eq(v___x_1607_, v___x_1608_);
if (v___x_1609_ == 0)
{
lean_object* v___x_1610_; 
v___x_1610_ = lean_unsigned_to_nat(268435456u);
v___y_1584_ = v___x_1610_;
goto v___jp_1583_;
}
else
{
lean_object* v___x_1611_; 
v___x_1611_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_1584_ = v___x_1611_;
goto v___jp_1583_;
}
v___jp_1583_:
{
uint8_t v___x_1585_; 
v___x_1585_ = lean_nat_dec_le(v___x_1582_, v___y_1584_);
lean_dec(v___y_1584_);
lean_dec(v___x_1582_);
if (v___x_1585_ == 0)
{
lean_object* v___x_1586_; lean_object* v___x_1587_; 
v___x_1586_ = lean_box(0);
v___x_1587_ = lean_bignum_panic_out_of_memory(v___x_1586_);
return v___x_1587_;
}
else
{
size_t v___x_1588_; size_t v___x_1589_; size_t v___x_1590_; size_t v___x_1591_; size_t v___x_1592_; size_t v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; uint8_t v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; size_t v___x_1601_; size_t v___x_1602_; size_t v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; 
v___x_1588_ = lean_sarray_size(v_a_1575_);
v___x_1589_ = ((size_t)3ULL);
v___x_1590_ = lean_usize_shift_right(v___x_1588_, v___x_1589_);
v___x_1591_ = ((size_t)0ULL);
v___x_1592_ = ((size_t)1ULL);
v___x_1593_ = lean_usize_add(v___x_1590_, v___x_1592_);
v___x_1594_ = lean_usize_to_nat(v___x_1593_);
v___x_1595_ = lean_nat_mul(v___x_1594_, v___x_1581_);
lean_dec(v___x_1594_);
v___x_1596_ = lean_nat_add(v___x_1595_, v___x_1579_);
v___x_1597_ = 0;
v___x_1598_ = lean_byte_array_replicate(v___x_1596_, v___x_1597_);
lean_dec(v___x_1596_);
v___x_1599_ = lean_byte_array_shrink(v___x_1598_, v___x_1595_);
lean_dec(v___x_1595_);
v___x_1600_ = l_Lean_Runtime_Big_mulAddSmallLoop___redArg(v_a_1575_, v___x_1590_, v_m_1576_, v___x_1591_, v_k_1577_, v___x_1599_);
v___x_1601_ = lean_sarray_size(v___x_1600_);
v___x_1602_ = lean_usize_shift_right(v___x_1601_, v___x_1589_);
v___x_1603_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___x_1600_, v___x_1602_);
v___x_1604_ = lean_usize_to_nat(v___x_1603_);
v___x_1605_ = lean_nat_mul(v___x_1604_, v___x_1581_);
lean_dec(v___x_1604_);
v___x_1606_ = lean_byte_array_shrink(v___x_1600_, v___x_1605_);
lean_dec(v___x_1605_);
return v___x_1606_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulAddSmall___boxed(lean_object* v_a_1612_, lean_object* v_m_1613_, lean_object* v_k_1614_){
_start:
{
uint64_t v_m_boxed_1615_; uint64_t v_k_boxed_1616_; lean_object* v_res_1617_; 
v_m_boxed_1615_ = lean_unbox_uint64(v_m_1613_);
lean_dec_ref(v_m_1613_);
v_k_boxed_1616_ = lean_unbox_uint64(v_k_1614_);
lean_dec_ref(v_k_1614_);
v_res_1617_ = l_Lean_Runtime_Big_mulAddSmall(v_a_1612_, v_m_boxed_1615_, v_k_boxed_1616_);
lean_dec_ref(v_a_1612_);
return v_res_1617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_div1Loop___redArg(lean_object* v_a_1618_, uint64_t v_d_1619_, size_t v_j_1620_, uint64_t v_r_1621_, lean_object* v_q_1622_){
_start:
{
size_t v___x_1623_; uint8_t v___x_1624_; 
v___x_1623_ = ((size_t)0ULL);
v___x_1624_ = lean_usize_dec_lt(v___x_1623_, v_j_1620_);
if (v___x_1624_ == 0)
{
lean_object* v___x_1625_; lean_object* v___x_1626_; 
v___x_1625_ = lean_box_uint64(v_r_1621_);
v___x_1626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1626_, 0, v_q_1622_);
lean_ctor_set(v___x_1626_, 1, v___x_1625_);
return v___x_1626_;
}
else
{
size_t v___x_1627_; size_t v___x_1628_; size_t v___x_1629_; size_t v___x_1630_; uint64_t v___x_1631_; uint64_t v_q_1632_; uint64_t v___x_1633_; uint64_t v___x_1634_; lean_object* v___x_1635_; 
v___x_1627_ = ((size_t)1ULL);
v___x_1628_ = lean_usize_sub(v_j_1620_, v___x_1627_);
v___x_1629_ = ((size_t)3ULL);
v___x_1630_ = lean_usize_shift_left(v___x_1628_, v___x_1629_);
v___x_1631_ = lean_byte_array_uget_uint64_le(v_a_1618_, v___x_1630_);
v_q_1632_ = lean_uint64_div_wide(v_r_1621_, v___x_1631_, v_d_1619_);
v___x_1633_ = lean_uint64_mul(v_q_1632_, v_d_1619_);
v___x_1634_ = lean_uint64_sub(v___x_1631_, v___x_1633_);
v___x_1635_ = lean_byte_array_uset_uint64_le(v_q_1622_, v___x_1630_, v_q_1632_);
v_j_1620_ = v___x_1628_;
v_r_1621_ = v___x_1634_;
v_q_1622_ = v___x_1635_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_div1Loop___redArg___boxed(lean_object* v_a_1637_, lean_object* v_d_1638_, lean_object* v_j_1639_, lean_object* v_r_1640_, lean_object* v_q_1641_){
_start:
{
uint64_t v_d_boxed_1642_; size_t v_j_boxed_1643_; uint64_t v_r_boxed_1644_; lean_object* v_res_1645_; 
v_d_boxed_1642_ = lean_unbox_uint64(v_d_1638_);
lean_dec_ref(v_d_1638_);
v_j_boxed_1643_ = lean_unbox_usize(v_j_1639_);
lean_dec(v_j_1639_);
v_r_boxed_1644_ = lean_unbox_uint64(v_r_1640_);
lean_dec_ref(v_r_1640_);
v_res_1645_ = l_Lean_Runtime_Big_div1Loop___redArg(v_a_1637_, v_d_boxed_1642_, v_j_boxed_1643_, v_r_boxed_1644_, v_q_1641_);
lean_dec_ref(v_a_1637_);
return v_res_1645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_div1Loop(lean_object* v_a_1646_, uint64_t v_d_1647_, size_t v_j_1648_, lean_object* v_hj_1649_, uint64_t v_r_1650_, lean_object* v_q_1651_, lean_object* v_hq_1652_){
_start:
{
lean_object* v___x_1653_; 
v___x_1653_ = l_Lean_Runtime_Big_div1Loop___redArg(v_a_1646_, v_d_1647_, v_j_1648_, v_r_1650_, v_q_1651_);
return v___x_1653_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_div1Loop___boxed(lean_object* v_a_1654_, lean_object* v_d_1655_, lean_object* v_j_1656_, lean_object* v_hj_1657_, lean_object* v_r_1658_, lean_object* v_q_1659_, lean_object* v_hq_1660_){
_start:
{
uint64_t v_d_boxed_1661_; size_t v_j_boxed_1662_; uint64_t v_r_boxed_1663_; lean_object* v_res_1664_; 
v_d_boxed_1661_ = lean_unbox_uint64(v_d_1655_);
lean_dec_ref(v_d_1655_);
v_j_boxed_1662_ = lean_unbox_usize(v_j_1656_);
lean_dec(v_j_1656_);
v_r_boxed_1663_ = lean_unbox_uint64(v_r_1658_);
lean_dec_ref(v_r_1658_);
v_res_1664_ = l_Lean_Runtime_Big_div1Loop(v_a_1654_, v_d_boxed_1661_, v_j_boxed_1662_, v_hj_1657_, v_r_boxed_1663_, v_q_1659_, v_hq_1660_);
lean_dec_ref(v_a_1654_);
return v_res_1664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_divModSmall(lean_object* v_a_1665_, uint64_t v_d_1666_){
_start:
{
size_t v___x_1667_; size_t v___x_1668_; size_t v___x_1669_; uint64_t v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; uint8_t v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v_p_1679_; lean_object* v_fst_1680_; lean_object* v_snd_1681_; lean_object* v___x_1683_; uint8_t v_isShared_1684_; uint8_t v_isSharedCheck_1694_; 
v___x_1667_ = lean_sarray_size(v_a_1665_);
v___x_1668_ = ((size_t)3ULL);
v___x_1669_ = lean_usize_shift_right(v___x_1667_, v___x_1668_);
v___x_1670_ = 0ULL;
v___x_1671_ = lean_usize_to_nat(v___x_1669_);
v___x_1672_ = lean_unsigned_to_nat(8u);
v___x_1673_ = lean_nat_mul(v___x_1671_, v___x_1672_);
lean_dec(v___x_1671_);
v___x_1674_ = lean_unsigned_to_nat(1u);
v___x_1675_ = lean_nat_add(v___x_1673_, v___x_1674_);
v___x_1676_ = 0;
v___x_1677_ = lean_byte_array_replicate(v___x_1675_, v___x_1676_);
lean_dec(v___x_1675_);
v___x_1678_ = lean_byte_array_shrink(v___x_1677_, v___x_1673_);
lean_dec(v___x_1673_);
v_p_1679_ = l_Lean_Runtime_Big_div1Loop___redArg(v_a_1665_, v_d_1666_, v___x_1669_, v___x_1670_, v___x_1678_);
v_fst_1680_ = lean_ctor_get(v_p_1679_, 0);
v_snd_1681_ = lean_ctor_get(v_p_1679_, 1);
v_isSharedCheck_1694_ = !lean_is_exclusive(v_p_1679_);
if (v_isSharedCheck_1694_ == 0)
{
v___x_1683_ = v_p_1679_;
v_isShared_1684_ = v_isSharedCheck_1694_;
goto v_resetjp_1682_;
}
else
{
lean_inc(v_snd_1681_);
lean_inc(v_fst_1680_);
lean_dec(v_p_1679_);
v___x_1683_ = lean_box(0);
v_isShared_1684_ = v_isSharedCheck_1694_;
goto v_resetjp_1682_;
}
v_resetjp_1682_:
{
size_t v___x_1685_; size_t v___x_1686_; size_t v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1692_; 
v___x_1685_ = lean_sarray_size(v_fst_1680_);
v___x_1686_ = lean_usize_shift_right(v___x_1685_, v___x_1668_);
v___x_1687_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v_fst_1680_, v___x_1686_);
v___x_1688_ = lean_usize_to_nat(v___x_1687_);
v___x_1689_ = lean_nat_mul(v___x_1688_, v___x_1672_);
lean_dec(v___x_1688_);
v___x_1690_ = lean_byte_array_shrink(v_fst_1680_, v___x_1689_);
lean_dec(v___x_1689_);
if (v_isShared_1684_ == 0)
{
lean_ctor_set(v___x_1683_, 0, v___x_1690_);
v___x_1692_ = v___x_1683_;
goto v_reusejp_1691_;
}
else
{
lean_object* v_reuseFailAlloc_1693_; 
v_reuseFailAlloc_1693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1693_, 0, v___x_1690_);
lean_ctor_set(v_reuseFailAlloc_1693_, 1, v_snd_1681_);
v___x_1692_ = v_reuseFailAlloc_1693_;
goto v_reusejp_1691_;
}
v_reusejp_1691_:
{
return v___x_1692_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_divModSmall___boxed(lean_object* v_a_1695_, lean_object* v_d_1696_){
_start:
{
uint64_t v_d_boxed_1697_; lean_object* v_res_1698_; 
v_d_boxed_1697_ = lean_unbox_uint64(v_d_1696_);
lean_dec_ref(v_d_1696_);
v_res_1698_ = l_Lean_Runtime_Big_divModSmall(v_a_1695_, v_d_boxed_1697_);
lean_dec_ref(v_a_1695_);
return v_res_1698_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofUInt64(uint64_t v_x_1699_){
_start:
{
lean_object* v___x_1700_; lean_object* v___x_1701_; uint8_t v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; size_t v___x_1705_; lean_object* v___x_1706_; size_t v___x_1707_; size_t v___x_1708_; size_t v___x_1709_; size_t v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; 
v___x_1700_ = lean_unsigned_to_nat(8u);
v___x_1701_ = lean_unsigned_to_nat(9u);
v___x_1702_ = 0;
v___x_1703_ = lean_byte_array_replicate(v___x_1701_, v___x_1702_);
v___x_1704_ = lean_byte_array_shrink(v___x_1703_, v___x_1700_);
v___x_1705_ = ((size_t)0ULL);
v___x_1706_ = lean_byte_array_uset_uint64_le(v___x_1704_, v___x_1705_, v_x_1699_);
v___x_1707_ = lean_sarray_size(v___x_1706_);
v___x_1708_ = ((size_t)3ULL);
v___x_1709_ = lean_usize_shift_right(v___x_1707_, v___x_1708_);
v___x_1710_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___x_1706_, v___x_1709_);
v___x_1711_ = lean_usize_to_nat(v___x_1710_);
v___x_1712_ = lean_nat_mul(v___x_1711_, v___x_1700_);
lean_dec(v___x_1711_);
v___x_1713_ = lean_byte_array_shrink(v___x_1706_, v___x_1712_);
lean_dec(v___x_1712_);
return v___x_1713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofUInt64___boxed(lean_object* v_x_1714_){
_start:
{
uint64_t v_x_boxed_1715_; lean_object* v_res_1716_; 
v_x_boxed_1715_ = lean_unbox_uint64(v_x_1714_);
lean_dec_ref(v_x_1714_);
v_res_1716_ = l_Lean_Runtime_Big_ofUInt64(v_x_boxed_1715_);
return v_res_1716_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_Big_log2(lean_object* v_a_1717_){
_start:
{
size_t v___x_1718_; size_t v___x_1719_; size_t v_n_1720_; size_t v___x_1721_; uint8_t v___x_1722_; 
v___x_1718_ = lean_sarray_size(v_a_1717_);
v___x_1719_ = ((size_t)3ULL);
v_n_1720_ = lean_usize_shift_right(v___x_1718_, v___x_1719_);
v___x_1721_ = ((size_t)0ULL);
v___x_1722_ = lean_usize_dec_eq(v_n_1720_, v___x_1721_);
if (v___x_1722_ == 0)
{
size_t v___x_1723_; size_t v___x_1724_; size_t v___x_1725_; size_t v___x_1726_; size_t v___x_1727_; uint64_t v___x_1728_; uint64_t v___x_1729_; size_t v___x_1730_; size_t v___x_1731_; 
v___x_1723_ = ((size_t)1ULL);
v___x_1724_ = lean_usize_sub(v_n_1720_, v___x_1723_);
v___x_1725_ = ((size_t)6ULL);
v___x_1726_ = lean_usize_shift_left(v___x_1724_, v___x_1725_);
v___x_1727_ = lean_usize_shift_left(v___x_1724_, v___x_1719_);
v___x_1728_ = lean_byte_array_uget_uint64_le(v_a_1717_, v___x_1727_);
v___x_1729_ = lean_uint64_log2(v___x_1728_);
v___x_1730_ = lean_uint64_to_usize(v___x_1729_);
v___x_1731_ = lean_usize_add(v___x_1726_, v___x_1730_);
return v___x_1731_;
}
else
{
return v___x_1721_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_log2___boxed(lean_object* v_a_1732_){
_start:
{
size_t v_res_1733_; lean_object* v_r_1734_; 
v_res_1733_ = l_Lean_Runtime_Big_log2(v_a_1732_);
lean_dec_ref(v_a_1732_);
v_r_1734_ = lean_box_usize(v_res_1733_);
return v_r_1734_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_Big_ctz64___redArg(uint64_t v_x_1735_, size_t v_i_1736_){
_start:
{
size_t v___x_1737_; uint8_t v___x_1738_; 
v___x_1737_ = ((size_t)64ULL);
v___x_1738_ = lean_usize_dec_lt(v_i_1736_, v___x_1737_);
if (v___x_1738_ == 0)
{
return v_i_1736_;
}
else
{
uint64_t v___x_1739_; uint64_t v___x_1740_; uint64_t v___x_1741_; uint8_t v___x_1742_; 
v___x_1739_ = 1ULL;
v___x_1740_ = lean_uint64_land(v_x_1735_, v___x_1739_);
v___x_1741_ = 0ULL;
v___x_1742_ = lean_uint64_dec_eq(v___x_1740_, v___x_1741_);
if (v___x_1742_ == 0)
{
return v_i_1736_;
}
else
{
uint64_t v___x_1743_; size_t v___x_1744_; size_t v___x_1745_; 
v___x_1743_ = lean_uint64_shift_right(v_x_1735_, v___x_1739_);
v___x_1744_ = ((size_t)1ULL);
v___x_1745_ = lean_usize_add(v_i_1736_, v___x_1744_);
v_x_1735_ = v___x_1743_;
v_i_1736_ = v___x_1745_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ctz64___redArg___boxed(lean_object* v_x_1747_, lean_object* v_i_1748_){
_start:
{
uint64_t v_x_boxed_1749_; size_t v_i_boxed_1750_; size_t v_res_1751_; lean_object* v_r_1752_; 
v_x_boxed_1749_ = lean_unbox_uint64(v_x_1747_);
lean_dec_ref(v_x_1747_);
v_i_boxed_1750_ = lean_unbox_usize(v_i_1748_);
lean_dec(v_i_1748_);
v_res_1751_ = l_Lean_Runtime_Big_ctz64___redArg(v_x_boxed_1749_, v_i_boxed_1750_);
v_r_1752_ = lean_box_usize(v_res_1751_);
return v_r_1752_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_Big_ctz64(uint64_t v_x_1753_, size_t v_i_1754_, lean_object* v_hi_1755_){
_start:
{
size_t v___x_1756_; 
v___x_1756_ = l_Lean_Runtime_Big_ctz64___redArg(v_x_1753_, v_i_1754_);
return v___x_1756_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ctz64___boxed(lean_object* v_x_1757_, lean_object* v_i_1758_, lean_object* v_hi_1759_){
_start:
{
uint64_t v_x_boxed_1760_; size_t v_i_boxed_1761_; size_t v_res_1762_; lean_object* v_r_1763_; 
v_x_boxed_1760_ = lean_unbox_uint64(v_x_1757_);
lean_dec_ref(v_x_1757_);
v_i_boxed_1761_ = lean_unbox_usize(v_i_1758_);
lean_dec(v_i_1758_);
v_res_1762_ = l_Lean_Runtime_Big_ctz64(v_x_boxed_1760_, v_i_boxed_1761_, v_hi_1759_);
v_r_1763_ = lean_box_usize(v_res_1762_);
return v_r_1763_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_Big_trailingZerosLoop___redArg(lean_object* v_a_1764_, size_t v_i_1765_){
_start:
{
size_t v___x_1766_; size_t v___x_1767_; size_t v___x_1768_; uint8_t v___x_1769_; 
v___x_1766_ = lean_sarray_size(v_a_1764_);
v___x_1767_ = ((size_t)3ULL);
v___x_1768_ = lean_usize_shift_right(v___x_1766_, v___x_1767_);
v___x_1769_ = lean_usize_dec_lt(v_i_1765_, v___x_1768_);
if (v___x_1769_ == 0)
{
size_t v___x_1770_; 
v___x_1770_ = ((size_t)0ULL);
return v___x_1770_;
}
else
{
size_t v___x_1771_; uint64_t v_x_1772_; uint64_t v___x_1773_; uint8_t v___x_1774_; 
v___x_1771_ = lean_usize_shift_left(v_i_1765_, v___x_1767_);
v_x_1772_ = lean_byte_array_uget_uint64_le(v_a_1764_, v___x_1771_);
v___x_1773_ = 0ULL;
v___x_1774_ = lean_uint64_dec_eq(v_x_1772_, v___x_1773_);
if (v___x_1774_ == 0)
{
size_t v___x_1775_; size_t v___x_1776_; size_t v___x_1777_; size_t v___x_1778_; size_t v___x_1779_; 
v___x_1775_ = ((size_t)6ULL);
v___x_1776_ = lean_usize_shift_left(v_i_1765_, v___x_1775_);
v___x_1777_ = ((size_t)0ULL);
v___x_1778_ = l_Lean_Runtime_Big_ctz64___redArg(v_x_1772_, v___x_1777_);
v___x_1779_ = lean_usize_add(v___x_1776_, v___x_1778_);
return v___x_1779_;
}
else
{
size_t v___x_1780_; size_t v___x_1781_; 
v___x_1780_ = ((size_t)1ULL);
v___x_1781_ = lean_usize_add(v_i_1765_, v___x_1780_);
v_i_1765_ = v___x_1781_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_trailingZerosLoop___redArg___boxed(lean_object* v_a_1783_, lean_object* v_i_1784_){
_start:
{
size_t v_i_boxed_1785_; size_t v_res_1786_; lean_object* v_r_1787_; 
v_i_boxed_1785_ = lean_unbox_usize(v_i_1784_);
lean_dec(v_i_1784_);
v_res_1786_ = l_Lean_Runtime_Big_trailingZerosLoop___redArg(v_a_1783_, v_i_boxed_1785_);
lean_dec_ref(v_a_1783_);
v_r_1787_ = lean_box_usize(v_res_1786_);
return v_r_1787_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_Big_trailingZerosLoop(lean_object* v_a_1788_, size_t v_i_1789_, lean_object* v___hi_1790_){
_start:
{
size_t v___x_1791_; 
v___x_1791_ = l_Lean_Runtime_Big_trailingZerosLoop___redArg(v_a_1788_, v_i_1789_);
return v___x_1791_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_trailingZerosLoop___boxed(lean_object* v_a_1792_, lean_object* v_i_1793_, lean_object* v___hi_1794_){
_start:
{
size_t v_i_boxed_1795_; size_t v_res_1796_; lean_object* v_r_1797_; 
v_i_boxed_1795_ = lean_unbox_usize(v_i_1793_);
lean_dec(v_i_1793_);
v_res_1796_ = l_Lean_Runtime_Big_trailingZerosLoop(v_a_1792_, v_i_boxed_1795_, v___hi_1794_);
lean_dec_ref(v_a_1792_);
v_r_1797_ = lean_box_usize(v_res_1796_);
return v_r_1797_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_Big_trailingZeros(lean_object* v_a_1798_){
_start:
{
size_t v___x_1799_; size_t v___x_1800_; 
v___x_1799_ = ((size_t)0ULL);
v___x_1800_ = l_Lean_Runtime_Big_trailingZerosLoop___redArg(v_a_1798_, v___x_1799_);
return v___x_1800_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_trailingZeros___boxed(lean_object* v_a_1801_){
_start:
{
size_t v_res_1802_; lean_object* v_r_1803_; 
v_res_1802_ = l_Lean_Runtime_Big_trailingZeros(v_a_1801_);
lean_dec_ref(v_a_1801_);
v_r_1803_ = lean_box_usize(v_res_1802_);
return v_r_1803_;
}
}
LEAN_EXPORT uint64_t l_Lean_Runtime_Big_low64(lean_object* v_a_1804_){
_start:
{
size_t v___x_1805_; size_t v___x_1806_; size_t v___x_1807_; size_t v___x_1808_; uint8_t v___x_1809_; 
v___x_1805_ = ((size_t)0ULL);
v___x_1806_ = lean_sarray_size(v_a_1804_);
v___x_1807_ = ((size_t)3ULL);
v___x_1808_ = lean_usize_shift_right(v___x_1806_, v___x_1807_);
v___x_1809_ = lean_usize_dec_lt(v___x_1805_, v___x_1808_);
if (v___x_1809_ == 0)
{
uint64_t v___x_1810_; 
v___x_1810_ = 0ULL;
return v___x_1810_;
}
else
{
uint64_t v___x_1811_; 
v___x_1811_ = lean_byte_array_uget_uint64_le(v_a_1804_, v___x_1805_);
return v___x_1811_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_low64___boxed(lean_object* v_a_1812_){
_start:
{
uint64_t v_res_1813_; lean_object* v_r_1814_; 
v_res_1813_ = l_Lean_Runtime_Big_low64(v_a_1812_);
lean_dec_ref(v_a_1812_);
v_r_1814_ = lean_box_uint64(v_res_1813_);
return v_r_1814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofDecimalStep(lean_object* v_st_1815_, uint8_t v_c_1816_){
_start:
{
uint8_t v___x_1817_; uint8_t v___x_1818_; 
v___x_1817_ = 48;
v___x_1818_ = lean_uint8_dec_le(v___x_1817_, v_c_1816_);
if (v___x_1818_ == 0)
{
return v_st_1815_;
}
else
{
uint8_t v___x_1819_; uint8_t v___x_1820_; 
v___x_1819_ = 57;
v___x_1820_ = lean_uint8_dec_le(v_c_1816_, v___x_1819_);
if (v___x_1820_ == 0)
{
return v_st_1815_;
}
else
{
lean_object* v_acc_1821_; uint32_t v_chunk_1822_; uint32_t v_ndig_1823_; lean_object* v___x_1825_; uint8_t v_isShared_1826_; uint8_t v_isSharedCheck_1846_; 
v_acc_1821_ = lean_ctor_get(v_st_1815_, 0);
v_chunk_1822_ = lean_ctor_get_uint32(v_st_1815_, sizeof(void*)*1);
v_ndig_1823_ = lean_ctor_get_uint32(v_st_1815_, sizeof(void*)*1 + 4);
v_isSharedCheck_1846_ = !lean_is_exclusive(v_st_1815_);
if (v_isSharedCheck_1846_ == 0)
{
v___x_1825_ = v_st_1815_;
v_isShared_1826_ = v_isSharedCheck_1846_;
goto v_resetjp_1824_;
}
else
{
lean_inc(v_acc_1821_);
lean_dec(v_st_1815_);
v___x_1825_ = lean_box(0);
v_isShared_1826_ = v_isSharedCheck_1846_;
goto v_resetjp_1824_;
}
v_resetjp_1824_:
{
uint32_t v___x_1827_; uint32_t v___x_1828_; uint8_t v___x_1829_; uint32_t v___x_1830_; uint32_t v_chunk_1831_; uint32_t v___x_1832_; uint32_t v___x_1833_; uint32_t v___x_1834_; uint8_t v___x_1835_; 
v___x_1827_ = 10;
v___x_1828_ = lean_uint32_mul(v_chunk_1822_, v___x_1827_);
v___x_1829_ = lean_uint8_sub(v_c_1816_, v___x_1817_);
v___x_1830_ = lean_uint8_to_uint32(v___x_1829_);
v_chunk_1831_ = lean_uint32_add(v___x_1828_, v___x_1830_);
v___x_1832_ = 1;
v___x_1833_ = lean_uint32_add(v_ndig_1823_, v___x_1832_);
v___x_1834_ = 9;
v___x_1835_ = lean_uint32_dec_eq(v___x_1833_, v___x_1834_);
if (v___x_1835_ == 0)
{
lean_object* v___x_1837_; 
if (v_isShared_1826_ == 0)
{
v___x_1837_ = v___x_1825_;
goto v_reusejp_1836_;
}
else
{
lean_object* v_reuseFailAlloc_1838_; 
v_reuseFailAlloc_1838_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1838_, 0, v_acc_1821_);
v___x_1837_ = v_reuseFailAlloc_1838_;
goto v_reusejp_1836_;
}
v_reusejp_1836_:
{
lean_ctor_set_uint32(v___x_1837_, sizeof(void*)*1, v_chunk_1831_);
lean_ctor_set_uint32(v___x_1837_, sizeof(void*)*1 + 4, v___x_1833_);
return v___x_1837_;
}
}
else
{
uint64_t v___x_1839_; uint64_t v___x_1840_; lean_object* v___x_1841_; uint32_t v___x_1842_; lean_object* v___x_1844_; 
v___x_1839_ = 1000000000ULL;
v___x_1840_ = lean_uint32_to_uint64(v_chunk_1831_);
v___x_1841_ = l_Lean_Runtime_Big_mulAddSmall(v_acc_1821_, v___x_1839_, v___x_1840_);
lean_dec_ref(v_acc_1821_);
v___x_1842_ = 0;
if (v_isShared_1826_ == 0)
{
lean_ctor_set(v___x_1825_, 0, v___x_1841_);
v___x_1844_ = v___x_1825_;
goto v_reusejp_1843_;
}
else
{
lean_object* v_reuseFailAlloc_1845_; 
v_reuseFailAlloc_1845_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1845_, 0, v___x_1841_);
v___x_1844_ = v_reuseFailAlloc_1845_;
goto v_reusejp_1843_;
}
v_reusejp_1843_:
{
lean_ctor_set_uint32(v___x_1844_, sizeof(void*)*1, v___x_1842_);
lean_ctor_set_uint32(v___x_1844_, sizeof(void*)*1 + 4, v___x_1842_);
return v___x_1844_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofDecimalStep___boxed(lean_object* v_st_1847_, lean_object* v_c_1848_){
_start:
{
uint8_t v_c_boxed_1849_; lean_object* v_res_1850_; 
v_c_boxed_1849_ = lean_unbox(v_c_1848_);
v_res_1850_ = l_Lean_Runtime_Big_ofDecimalStep(v_st_1847_, v_c_boxed_1849_);
return v_res_1850_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofDecimalLoop(lean_object* v_b_1851_, lean_object* v_stop_1852_, lean_object* v_i_1853_, lean_object* v_st_1854_){
_start:
{
uint8_t v___x_1855_; 
v___x_1855_ = lean_nat_dec_lt(v_i_1853_, v_stop_1852_);
if (v___x_1855_ == 0)
{
lean_dec(v_i_1853_);
return v_st_1854_;
}
else
{
lean_object* v___x_1856_; uint8_t v___x_1857_; 
v___x_1856_ = lean_byte_array_size(v_b_1851_);
v___x_1857_ = lean_nat_dec_lt(v_i_1853_, v___x_1856_);
if (v___x_1857_ == 0)
{
lean_dec(v_i_1853_);
return v_st_1854_;
}
else
{
uint8_t v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; 
v___x_1858_ = lean_byte_array_fget(v_b_1851_, v_i_1853_);
v___x_1859_ = l_Lean_Runtime_Big_ofDecimalStep(v_st_1854_, v___x_1858_);
v___x_1860_ = lean_unsigned_to_nat(1u);
v___x_1861_ = lean_nat_add(v_i_1853_, v___x_1860_);
lean_dec(v_i_1853_);
v_i_1853_ = v___x_1861_;
v_st_1854_ = v___x_1859_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofDecimalLoop___boxed(lean_object* v_b_1863_, lean_object* v_stop_1864_, lean_object* v_i_1865_, lean_object* v_st_1866_){
_start:
{
lean_object* v_res_1867_; 
v_res_1867_ = l_Lean_Runtime_Big_ofDecimalLoop(v_b_1863_, v_stop_1864_, v_i_1865_, v_st_1866_);
lean_dec(v_stop_1864_);
lean_dec_ref(v_b_1863_);
return v_res_1867_;
}
}
LEAN_EXPORT uint32_t l_Lean_Runtime_Big_pow10(uint32_t v_n_1868_, uint32_t v_acc_1869_){
_start:
{
uint32_t v___x_1870_; uint8_t v___x_1871_; 
v___x_1870_ = 0;
v___x_1871_ = lean_uint32_dec_eq(v_n_1868_, v___x_1870_);
if (v___x_1871_ == 0)
{
uint32_t v___x_1872_; uint32_t v___x_1873_; uint32_t v___x_1874_; uint32_t v___x_1875_; 
v___x_1872_ = 1;
v___x_1873_ = lean_uint32_sub(v_n_1868_, v___x_1872_);
v___x_1874_ = 10;
v___x_1875_ = lean_uint32_mul(v_acc_1869_, v___x_1874_);
v_n_1868_ = v___x_1873_;
v_acc_1869_ = v___x_1875_;
goto _start;
}
else
{
return v_acc_1869_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_pow10___boxed(lean_object* v_n_1877_, lean_object* v_acc_1878_){
_start:
{
uint32_t v_n_boxed_1879_; uint32_t v_acc_boxed_1880_; uint32_t v_res_1881_; lean_object* v_r_1882_; 
v_n_boxed_1879_ = lean_unbox_uint32(v_n_1877_);
lean_dec(v_n_1877_);
v_acc_boxed_1880_ = lean_unbox_uint32(v_acc_1878_);
lean_dec(v_acc_1878_);
v_res_1881_ = l_Lean_Runtime_Big_pow10(v_n_boxed_1879_, v_acc_boxed_1880_);
v_r_1882_ = lean_box_uint32(v_res_1881_);
return v_r_1882_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofDigits(lean_object* v_b_1883_, lean_object* v_lo_1884_, lean_object* v_len_1885_){
_start:
{
lean_object* v___x_1886_; lean_object* v___x_1887_; uint8_t v___x_1888_; lean_object* v___x_1889_; uint32_t v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v_acc_1893_; uint32_t v_chunk_1894_; uint32_t v_ndig_1895_; uint32_t v___x_1896_; uint32_t v___x_1897_; uint64_t v___x_1898_; uint64_t v___x_1899_; lean_object* v___x_1900_; 
v___x_1886_ = lean_nat_add(v_lo_1884_, v_len_1885_);
v___x_1887_ = lean_unsigned_to_nat(0u);
v___x_1888_ = 0;
v___x_1889_ = lean_byte_array_replicate(v___x_1887_, v___x_1888_);
v___x_1890_ = 0;
v___x_1891_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1891_, 0, v___x_1889_);
lean_ctor_set_uint32(v___x_1891_, sizeof(void*)*1, v___x_1890_);
lean_ctor_set_uint32(v___x_1891_, sizeof(void*)*1 + 4, v___x_1890_);
v___x_1892_ = l_Lean_Runtime_Big_ofDecimalLoop(v_b_1883_, v___x_1886_, v_lo_1884_, v___x_1891_);
lean_dec(v___x_1886_);
v_acc_1893_ = lean_ctor_get(v___x_1892_, 0);
lean_inc_ref(v_acc_1893_);
v_chunk_1894_ = lean_ctor_get_uint32(v___x_1892_, sizeof(void*)*1);
v_ndig_1895_ = lean_ctor_get_uint32(v___x_1892_, sizeof(void*)*1 + 4);
lean_dec_ref(v___x_1892_);
v___x_1896_ = 1;
v___x_1897_ = l_Lean_Runtime_Big_pow10(v_ndig_1895_, v___x_1896_);
v___x_1898_ = lean_uint32_to_uint64(v___x_1897_);
v___x_1899_ = lean_uint32_to_uint64(v_chunk_1894_);
v___x_1900_ = l_Lean_Runtime_Big_mulAddSmall(v_acc_1893_, v___x_1898_, v___x_1899_);
lean_dec_ref(v_acc_1893_);
return v___x_1900_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_ofDigits___boxed(lean_object* v_b_1901_, lean_object* v_lo_1902_, lean_object* v_len_1903_){
_start:
{
lean_object* v_res_1904_; 
v_res_1904_ = l_Lean_Runtime_Big_ofDigits(v_b_1901_, v_lo_1902_, v_len_1903_);
lean_dec(v_len_1903_);
lean_dec_ref(v_b_1901_);
return v_res_1904_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_chunksLoop_spec__0___redArg___lam__0(lean_object* v_fst_1905_, lean_object* v_____r_1906_, lean_object* v_acc_1907_){
_start:
{
lean_object* v___x_1908_; lean_object* v___x_1909_; 
v___x_1908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1908_, 0, v_fst_1905_);
lean_ctor_set(v___x_1908_, 1, v_acc_1907_);
v___x_1909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1909_, 0, v___x_1908_);
return v___x_1909_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_chunksLoop_spec__0___redArg(lean_object* v_a_1910_){
_start:
{
lean_object* v___y_1912_; lean_object* v_fst_1916_; lean_object* v_snd_1917_; lean_object* v___x_1919_; uint8_t v_isShared_1920_; uint8_t v_isSharedCheck_1954_; 
v_fst_1916_ = lean_ctor_get(v_a_1910_, 0);
v_snd_1917_ = lean_ctor_get(v_a_1910_, 1);
v_isSharedCheck_1954_ = !lean_is_exclusive(v_a_1910_);
if (v_isSharedCheck_1954_ == 0)
{
v___x_1919_ = v_a_1910_;
v_isShared_1920_ = v_isSharedCheck_1954_;
goto v_resetjp_1918_;
}
else
{
lean_inc(v_snd_1917_);
lean_inc(v_fst_1916_);
lean_dec(v_a_1910_);
v___x_1919_ = lean_box(0);
v_isShared_1920_ = v_isSharedCheck_1954_;
goto v_resetjp_1918_;
}
v___jp_1911_:
{
if (lean_obj_tag(v___y_1912_) == 0)
{
lean_object* v_a_1913_; 
v_a_1913_ = lean_ctor_get(v___y_1912_, 0);
lean_inc(v_a_1913_);
lean_dec_ref_known(v___y_1912_, 1);
return v_a_1913_;
}
else
{
lean_object* v_a_1914_; 
v_a_1914_ = lean_ctor_get(v___y_1912_, 0);
lean_inc(v_a_1914_);
lean_dec_ref_known(v___y_1912_, 1);
v_a_1910_ = v_a_1914_;
goto _start;
}
}
v_resetjp_1918_:
{
size_t v___x_1921_; size_t v___x_1922_; size_t v___x_1923_; size_t v___x_1924_; uint8_t v___x_1925_; 
v___x_1921_ = lean_sarray_size(v_fst_1916_);
v___x_1922_ = ((size_t)3ULL);
v___x_1923_ = lean_usize_shift_right(v___x_1921_, v___x_1922_);
v___x_1924_ = ((size_t)0ULL);
v___x_1925_ = lean_usize_dec_eq(v___x_1923_, v___x_1924_);
if (v___x_1925_ == 0)
{
uint64_t v___x_1926_; lean_object* v___x_1927_; lean_object* v_fst_1928_; lean_object* v_snd_1929_; uint64_t v___x_1930_; uint64_t v___x_1931_; uint64_t v___x_1932_; uint32_t v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; size_t v___x_1944_; size_t v___x_1945_; uint8_t v___x_1946_; 
lean_del_object(v___x_1919_);
v___x_1926_ = 1000000000000000000ULL;
v___x_1927_ = l_Lean_Runtime_Big_divModSmall(v_fst_1916_, v___x_1926_);
lean_dec(v_fst_1916_);
v_fst_1928_ = lean_ctor_get(v___x_1927_, 0);
lean_inc(v_fst_1928_);
v_snd_1929_ = lean_ctor_get(v___x_1927_, 1);
lean_inc(v_snd_1929_);
lean_dec_ref(v___x_1927_);
v___x_1930_ = 1000000000ULL;
v___x_1931_ = lean_unbox_uint64(v_snd_1929_);
v___x_1932_ = lean_uint64_mod(v___x_1931_, v___x_1930_);
v___x_1933_ = lean_uint64_to_uint32(v___x_1932_);
v___x_1934_ = lean_box_uint32(v___x_1933_);
v___x_1935_ = lean_array_push(v_snd_1917_, v___x_1934_);
v___x_1944_ = lean_sarray_size(v_fst_1928_);
v___x_1945_ = lean_usize_shift_right(v___x_1944_, v___x_1922_);
v___x_1946_ = lean_usize_dec_eq(v___x_1945_, v___x_1924_);
if (v___x_1946_ == 0)
{
goto v___jp_1936_;
}
else
{
uint64_t v___x_1947_; uint8_t v___x_1948_; 
v___x_1947_ = lean_unbox_uint64(v_snd_1929_);
v___x_1948_ = lean_uint64_dec_le(v___x_1930_, v___x_1947_);
if (v___x_1948_ == 0)
{
lean_object* v___x_1949_; lean_object* v___x_1950_; 
lean_dec(v_snd_1929_);
v___x_1949_ = lean_box(0);
v___x_1950_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_chunksLoop_spec__0___redArg___lam__0(v_fst_1928_, v___x_1949_, v___x_1935_);
v___y_1912_ = v___x_1950_;
goto v___jp_1911_;
}
else
{
goto v___jp_1936_;
}
}
v___jp_1936_:
{
uint64_t v___x_1937_; uint64_t v___x_1938_; uint32_t v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; 
v___x_1937_ = lean_unbox_uint64(v_snd_1929_);
lean_dec(v_snd_1929_);
v___x_1938_ = lean_uint64_div(v___x_1937_, v___x_1930_);
v___x_1939_ = lean_uint64_to_uint32(v___x_1938_);
v___x_1940_ = lean_box_uint32(v___x_1939_);
v___x_1941_ = lean_array_push(v___x_1935_, v___x_1940_);
v___x_1942_ = lean_box(0);
v___x_1943_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_chunksLoop_spec__0___redArg___lam__0(v_fst_1928_, v___x_1942_, v___x_1941_);
v___y_1912_ = v___x_1943_;
goto v___jp_1911_;
}
}
else
{
lean_object* v___x_1952_; 
if (v_isShared_1920_ == 0)
{
v___x_1952_ = v___x_1919_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1953_; 
v_reuseFailAlloc_1953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1953_, 0, v_fst_1916_);
lean_ctor_set(v_reuseFailAlloc_1953_, 1, v_snd_1917_);
v___x_1952_ = v_reuseFailAlloc_1953_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
return v___x_1952_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_chunksLoop(lean_object* v_a_1955_, lean_object* v_acc_1956_){
_start:
{
lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v_snd_1959_; 
v___x_1957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1957_, 0, v_a_1955_);
lean_ctor_set(v___x_1957_, 1, v_acc_1956_);
v___x_1958_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_chunksLoop_spec__0___redArg(v___x_1957_);
v_snd_1959_ = lean_ctor_get(v___x_1958_, 1);
lean_inc(v_snd_1959_);
lean_dec_ref(v___x_1958_);
return v_snd_1959_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_chunksLoop_spec__0(lean_object* v_inst_1960_, lean_object* v_a_1961_){
_start:
{
lean_object* v___x_1962_; 
v___x_1962_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_chunksLoop_spec__0___redArg(v_a_1961_);
return v___x_1962_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Runtime_Big_renderDecimal_spec__0(lean_object* v_x_1963_, lean_object* v_x_1964_){
_start:
{
lean_object* v_zero_1965_; uint8_t v_isZero_1966_; 
v_zero_1965_ = lean_unsigned_to_nat(0u);
v_isZero_1966_ = lean_nat_dec_eq(v_x_1963_, v_zero_1965_);
if (v_isZero_1966_ == 1)
{
lean_dec(v_x_1963_);
return v_x_1964_;
}
else
{
uint32_t v___x_1967_; lean_object* v_one_1968_; lean_object* v_n_1969_; lean_object* v___x_1970_; 
v___x_1967_ = 48;
v_one_1968_ = lean_unsigned_to_nat(1u);
v_n_1969_ = lean_nat_sub(v_x_1963_, v_one_1968_);
lean_dec(v_x_1963_);
v___x_1970_ = lean_string_push(v_x_1964_, v___x_1967_);
v_x_1963_ = v_n_1969_;
v_x_1964_ = v___x_1970_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Runtime_Big_renderDecimal_spec__1(lean_object* v_as_1972_, size_t v_i_1973_, size_t v_stop_1974_, lean_object* v_b_1975_){
_start:
{
uint8_t v___x_1976_; 
v___x_1976_ = lean_usize_dec_eq(v_i_1973_, v_stop_1974_);
if (v___x_1976_ == 0)
{
size_t v___x_1977_; size_t v___x_1978_; lean_object* v___x_1979_; uint32_t v___x_1980_; lean_object* v___x_1981_; lean_object* v_d_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; 
v___x_1977_ = ((size_t)1ULL);
v___x_1978_ = lean_usize_sub(v_i_1973_, v___x_1977_);
v___x_1979_ = lean_array_uget_borrowed(v_as_1972_, v___x_1978_);
v___x_1980_ = lean_unbox_uint32(v___x_1979_);
v___x_1981_ = lean_uint32_to_nat(v___x_1980_);
v_d_1982_ = l_Nat_reprFast(v___x_1981_);
lean_dec(v___x_1981_);
v___x_1983_ = lean_mk_string_unchecked("", 0, 0);
v___x_1984_ = lean_unsigned_to_nat(9u);
v___x_1985_ = lean_string_length(v_d_1982_);
v___x_1986_ = lean_nat_sub(v___x_1984_, v___x_1985_);
v___x_1987_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Runtime_Big_renderDecimal_spec__0(v___x_1986_, v___x_1983_);
v___x_1988_ = lean_string_append(v_b_1975_, v___x_1987_);
lean_dec_ref(v___x_1987_);
v___x_1989_ = lean_string_append(v___x_1988_, v_d_1982_);
lean_dec_ref(v_d_1982_);
v_i_1973_ = v___x_1978_;
v_b_1975_ = v___x_1989_;
goto _start;
}
else
{
return v_b_1975_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Runtime_Big_renderDecimal_spec__1___boxed(lean_object* v_as_1991_, lean_object* v_i_1992_, lean_object* v_stop_1993_, lean_object* v_b_1994_){
_start:
{
size_t v_i_boxed_1995_; size_t v_stop_boxed_1996_; lean_object* v_res_1997_; 
v_i_boxed_1995_ = lean_unbox_usize(v_i_1992_);
lean_dec(v_i_1992_);
v_stop_boxed_1996_ = lean_unbox_usize(v_stop_1993_);
lean_dec(v_stop_1993_);
v_res_1997_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Runtime_Big_renderDecimal_spec__1(v_as_1991_, v_i_boxed_1995_, v_stop_boxed_1996_, v_b_1994_);
lean_dec_ref(v_as_1991_);
return v_res_1997_;
}
}
static lean_object* _init_l_Lean_Runtime_Big_renderDecimal___boxed__const__1(void){
_start:
{
uint32_t v___x_1998_; lean_object* v___x_1999_; 
v___x_1998_ = 0;
v___x_1999_ = lean_box_uint32(v___x_1998_);
return v___x_1999_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_renderDecimal(lean_object* v_chunks_2000_){
_start:
{
lean_object* v___x_2001_; lean_object* v___x_2002_; uint8_t v___x_2003_; 
v___x_2001_ = lean_array_get_size(v_chunks_2000_);
v___x_2002_ = lean_unsigned_to_nat(0u);
v___x_2003_ = lean_nat_dec_eq(v___x_2001_, v___x_2002_);
if (v___x_2003_ == 0)
{
lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; uint32_t v___x_2008_; lean_object* v___x_2009_; lean_object* v_top_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; uint8_t v___x_2013_; 
v___x_2004_ = lean_unsigned_to_nat(1u);
v___x_2005_ = lean_nat_sub(v___x_2001_, v___x_2004_);
v___x_2006_ = l_Lean_Runtime_Big_renderDecimal___boxed__const__1;
v___x_2007_ = lean_array_get_borrowed(v___x_2006_, v_chunks_2000_, v___x_2005_);
lean_dec(v___x_2005_);
v___x_2008_ = lean_unbox_uint32(v___x_2007_);
v___x_2009_ = lean_uint32_to_nat(v___x_2008_);
v_top_2010_ = l_Nat_reprFast(v___x_2009_);
lean_dec(v___x_2009_);
v___x_2011_ = lean_array_pop(v_chunks_2000_);
v___x_2012_ = lean_array_get_size(v___x_2011_);
v___x_2013_ = lean_nat_dec_lt(v___x_2002_, v___x_2012_);
if (v___x_2013_ == 0)
{
lean_dec_ref(v___x_2011_);
return v_top_2010_;
}
else
{
size_t v___x_2014_; size_t v___x_2015_; lean_object* v___x_2016_; 
v___x_2014_ = lean_usize_of_nat(v___x_2012_);
v___x_2015_ = ((size_t)0ULL);
v___x_2016_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Runtime_Big_renderDecimal_spec__1(v___x_2011_, v___x_2014_, v___x_2015_, v_top_2010_);
lean_dec_ref(v___x_2011_);
return v___x_2016_;
}
}
else
{
lean_object* v___x_2017_; 
lean_dec_ref(v_chunks_2000_);
v___x_2017_ = lean_mk_string_unchecked("0", 1, 1);
return v___x_2017_;
}
}
}
lean_object* runtime_initialize_Init_Data_ByteArray_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Extra(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Wide(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Log2(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Wide(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Repr(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Extra(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Wide(uint8_t builtin);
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
res = runtime_initialize_Init_Data_ByteArray_Wide(builtin);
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
res = runtime_initialize_Init_Data_ByteArray_Wide(builtin);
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
lean_object* initialize_Init_Data_ByteArray_Wide(uint8_t builtin);
lean_object* initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Log2(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Wide(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Repr(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_ByteArray_Extra(uint8_t builtin);
lean_object* initialize_Init_Data_ByteArray_Wide(uint8_t builtin);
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
res = initialize_Init_Data_ByteArray_Wide(builtin);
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
res = initialize_Init_Data_ByteArray_Wide(builtin);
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
