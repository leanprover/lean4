// Lean compiler output
// Module: Std.Data.ByteSlice
// Imports: public import Init.Data.ByteArray.Basic public import Init.Data.Slice.Basic public import Init.Data.Slice.Notation public import Init.Data.Range.Polymorphic.Nat import Init.Omega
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
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_byte_array_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_ByteArray_extract(lean_object*, lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* lean_byte_array_mk(lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_byteArray(lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_byteArray___boxed(lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_start(lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_start___boxed(lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_stop(lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_stop___boxed(lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_size(lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_size___boxed(lean_object*);
LEAN_EXPORT uint8_t l_ByteSlice_get(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_get___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_ByteSlice_instGetElemNatUInt8LtSize___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_instGetElemNatUInt8LtSize___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_ByteSlice_instGetElemNatUInt8LtSize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ByteSlice_instGetElemNatUInt8LtSize___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_ByteSlice_instGetElemNatUInt8LtSize___closed__0 = (const lean_object*)&l_ByteSlice_instGetElemNatUInt8LtSize___closed__0_value;
LEAN_EXPORT const lean_object* l_ByteSlice_instGetElemNatUInt8LtSize = (const lean_object*)&l_ByteSlice_instGetElemNatUInt8LtSize___closed__0_value;
LEAN_EXPORT uint8_t l_ByteSlice_getD(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_ByteSlice_getD___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_ByteSlice_get_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_get_x21___boxed(lean_object*, lean_object*);
static const lean_array_object l_ByteSlice_empty___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_ByteSlice_empty___closed__0 = (const lean_object*)&l_ByteSlice_empty___closed__0_value;
static const lean_sarray_object l_ByteSlice_empty___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_sarray_object) + 0, .m_other = 1, .m_tag = 248}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_ByteSlice_empty___closed__1 = (const lean_object*)&l_ByteSlice_empty___closed__1_value;
static const lean_ctor_object l_ByteSlice_empty___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_ByteSlice_empty___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_ByteSlice_empty___closed__2 = (const lean_object*)&l_ByteSlice_empty___closed__2_value;
LEAN_EXPORT const lean_object* l_ByteSlice_empty = (const lean_object*)&l_ByteSlice_empty___closed__2_value;
LEAN_EXPORT lean_object* l_ByteSlice_ofByteArray(lean_object*);
LEAN_EXPORT const lean_object* l_ByteSlice_instEmptyCollection = (const lean_object*)&l_ByteSlice_empty___closed__2_value;
LEAN_EXPORT const lean_object* l_ByteSlice_instInhabited = (const lean_object*)&l_ByteSlice_empty___closed__2_value;
LEAN_EXPORT lean_object* l_ByteSlice_toByteArray(lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_toByteArray___boxed(lean_object*);
uint8_t lean_byteslice_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_ByteSlice_instBEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ByteSlice_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_ByteSlice_instBEq___closed__0 = (const lean_object*)&l_ByteSlice_instBEq___closed__0_value;
LEAN_EXPORT const lean_object* l_ByteSlice_instBEq = (const lean_object*)&l_ByteSlice_instBEq___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Data_ByteSlice_0__ByteSlice_foldrM_loop___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_ByteSlice_0__ByteSlice_foldrM_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_ByteSlice_0__ByteSlice_foldrM_loop___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_ByteSlice_0__ByteSlice_foldrM_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_foldrM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_foldrM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_ByteSlice_0__ByteSlice_forM_loop___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_ByteSlice_0__ByteSlice_forM_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_ByteSlice_0__ByteSlice_forM_loop___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_ByteSlice_0__ByteSlice_forM_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_forM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_forM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_foldr___redArg___lam__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_foldr___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_ByteSlice_foldr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_ByteSlice_foldr___redArg___closed__0 = (const lean_object*)&l_ByteSlice_foldr___redArg___closed__0_value;
static const lean_closure_object l_ByteSlice_foldr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_ByteSlice_foldr___redArg___closed__1 = (const lean_object*)&l_ByteSlice_foldr___redArg___closed__1_value;
static const lean_closure_object l_ByteSlice_foldr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_ByteSlice_foldr___redArg___closed__2 = (const lean_object*)&l_ByteSlice_foldr___redArg___closed__2_value;
static const lean_closure_object l_ByteSlice_foldr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_ByteSlice_foldr___redArg___closed__3 = (const lean_object*)&l_ByteSlice_foldr___redArg___closed__3_value;
static const lean_closure_object l_ByteSlice_foldr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_ByteSlice_foldr___redArg___closed__4 = (const lean_object*)&l_ByteSlice_foldr___redArg___closed__4_value;
static const lean_closure_object l_ByteSlice_foldr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_ByteSlice_foldr___redArg___closed__5 = (const lean_object*)&l_ByteSlice_foldr___redArg___closed__5_value;
static const lean_closure_object l_ByteSlice_foldr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_ByteSlice_foldr___redArg___closed__6 = (const lean_object*)&l_ByteSlice_foldr___redArg___closed__6_value;
static const lean_ctor_object l_ByteSlice_foldr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_ByteSlice_foldr___redArg___closed__0_value),((lean_object*)&l_ByteSlice_foldr___redArg___closed__1_value)}};
static const lean_object* l_ByteSlice_foldr___redArg___closed__7 = (const lean_object*)&l_ByteSlice_foldr___redArg___closed__7_value;
static const lean_ctor_object l_ByteSlice_foldr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_ByteSlice_foldr___redArg___closed__7_value),((lean_object*)&l_ByteSlice_foldr___redArg___closed__2_value),((lean_object*)&l_ByteSlice_foldr___redArg___closed__3_value),((lean_object*)&l_ByteSlice_foldr___redArg___closed__4_value),((lean_object*)&l_ByteSlice_foldr___redArg___closed__5_value)}};
static const lean_object* l_ByteSlice_foldr___redArg___closed__8 = (const lean_object*)&l_ByteSlice_foldr___redArg___closed__8_value;
static const lean_ctor_object l_ByteSlice_foldr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_ByteSlice_foldr___redArg___closed__8_value),((lean_object*)&l_ByteSlice_foldr___redArg___closed__6_value)}};
static const lean_object* l_ByteSlice_foldr___redArg___closed__9 = (const lean_object*)&l_ByteSlice_foldr___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_ByteSlice_foldr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_foldr(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_slice(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteSlice_slice___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Data_ByteSlice_0__ByteSlice_contains_loop(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_ByteSlice_0__ByteSlice_contains_loop___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_ByteSlice_contains(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_ByteSlice_contains___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_toByteSlice(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_instSliceableByteArrayNatByteSlice___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSliceableByteArrayNatByteSlice___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSliceableByteArrayNatByteSlice___closed__0 = (const lean_object*)&l_instSliceableByteArrayNatByteSlice___closed__0_value;
LEAN_EXPORT const lean_object* l_instSliceableByteArrayNatByteSlice = (const lean_object*)&l_instSliceableByteArrayNatByteSlice___closed__0_value;
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__1___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_instSliceableByteArrayNatByteSlice__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSliceableByteArrayNatByteSlice__1___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSliceableByteArrayNatByteSlice__1___closed__0 = (const lean_object*)&l_instSliceableByteArrayNatByteSlice__1___closed__0_value;
LEAN_EXPORT const lean_object* l_instSliceableByteArrayNatByteSlice__1 = (const lean_object*)&l_instSliceableByteArrayNatByteSlice__1___closed__0_value;
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__2___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_instSliceableByteArrayNatByteSlice__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSliceableByteArrayNatByteSlice__2___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSliceableByteArrayNatByteSlice__2___closed__0 = (const lean_object*)&l_instSliceableByteArrayNatByteSlice__2___closed__0_value;
LEAN_EXPORT const lean_object* l_instSliceableByteArrayNatByteSlice__2 = (const lean_object*)&l_instSliceableByteArrayNatByteSlice__2___closed__0_value;
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__3___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__3___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instSliceableByteArrayNatByteSlice__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSliceableByteArrayNatByteSlice__3___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSliceableByteArrayNatByteSlice__3___closed__0 = (const lean_object*)&l_instSliceableByteArrayNatByteSlice__3___closed__0_value;
LEAN_EXPORT const lean_object* l_instSliceableByteArrayNatByteSlice__3 = (const lean_object*)&l_instSliceableByteArrayNatByteSlice__3___closed__0_value;
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__4___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_instSliceableByteArrayNatByteSlice__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSliceableByteArrayNatByteSlice__4___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSliceableByteArrayNatByteSlice__4___closed__0 = (const lean_object*)&l_instSliceableByteArrayNatByteSlice__4___closed__0_value;
LEAN_EXPORT const lean_object* l_instSliceableByteArrayNatByteSlice__4 = (const lean_object*)&l_instSliceableByteArrayNatByteSlice__4___closed__0_value;
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__5___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__5___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instSliceableByteArrayNatByteSlice__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSliceableByteArrayNatByteSlice__5___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSliceableByteArrayNatByteSlice__5___closed__0 = (const lean_object*)&l_instSliceableByteArrayNatByteSlice__5___closed__0_value;
LEAN_EXPORT const lean_object* l_instSliceableByteArrayNatByteSlice__5 = (const lean_object*)&l_instSliceableByteArrayNatByteSlice__5___closed__0_value;
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__6___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__6___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instSliceableByteArrayNatByteSlice__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSliceableByteArrayNatByteSlice__6___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSliceableByteArrayNatByteSlice__6___closed__0 = (const lean_object*)&l_instSliceableByteArrayNatByteSlice__6___closed__0_value;
LEAN_EXPORT const lean_object* l_instSliceableByteArrayNatByteSlice__6 = (const lean_object*)&l_instSliceableByteArrayNatByteSlice__6___closed__0_value;
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__7___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_instSliceableByteArrayNatByteSlice__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSliceableByteArrayNatByteSlice__7___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSliceableByteArrayNatByteSlice__7___closed__0 = (const lean_object*)&l_instSliceableByteArrayNatByteSlice__7___closed__0_value;
LEAN_EXPORT const lean_object* l_instSliceableByteArrayNatByteSlice__7 = (const lean_object*)&l_instSliceableByteArrayNatByteSlice__7___closed__0_value;
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__8___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_instSliceableByteArrayNatByteSlice__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSliceableByteArrayNatByteSlice__8___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSliceableByteArrayNatByteSlice__8___closed__0 = (const lean_object*)&l_instSliceableByteArrayNatByteSlice__8___closed__0_value;
LEAN_EXPORT const lean_object* l_instSliceableByteArrayNatByteSlice__8 = (const lean_object*)&l_instSliceableByteArrayNatByteSlice__8___closed__0_value;
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instSliceableByteSliceNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSliceableByteSliceNat___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSliceableByteSliceNat___closed__0 = (const lean_object*)&l_instSliceableByteSliceNat___closed__0_value;
LEAN_EXPORT const lean_object* l_instSliceableByteSliceNat = (const lean_object*)&l_instSliceableByteSliceNat___closed__0_value;
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__1___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__1___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instSliceableByteSliceNat__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSliceableByteSliceNat__1___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSliceableByteSliceNat__1___closed__0 = (const lean_object*)&l_instSliceableByteSliceNat__1___closed__0_value;
LEAN_EXPORT const lean_object* l_instSliceableByteSliceNat__1 = (const lean_object*)&l_instSliceableByteSliceNat__1___closed__0_value;
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__2___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__2___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instSliceableByteSliceNat__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSliceableByteSliceNat__2___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSliceableByteSliceNat__2___closed__0 = (const lean_object*)&l_instSliceableByteSliceNat__2___closed__0_value;
LEAN_EXPORT const lean_object* l_instSliceableByteSliceNat__2 = (const lean_object*)&l_instSliceableByteSliceNat__2___closed__0_value;
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__3___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__3___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instSliceableByteSliceNat__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSliceableByteSliceNat__3___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSliceableByteSliceNat__3___closed__0 = (const lean_object*)&l_instSliceableByteSliceNat__3___closed__0_value;
LEAN_EXPORT const lean_object* l_instSliceableByteSliceNat__3 = (const lean_object*)&l_instSliceableByteSliceNat__3___closed__0_value;
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__4___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__4___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instSliceableByteSliceNat__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSliceableByteSliceNat__4___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSliceableByteSliceNat__4___closed__0 = (const lean_object*)&l_instSliceableByteSliceNat__4___closed__0_value;
LEAN_EXPORT const lean_object* l_instSliceableByteSliceNat__4 = (const lean_object*)&l_instSliceableByteSliceNat__4___closed__0_value;
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__5___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__5___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instSliceableByteSliceNat__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSliceableByteSliceNat__5___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSliceableByteSliceNat__5___closed__0 = (const lean_object*)&l_instSliceableByteSliceNat__5___closed__0_value;
LEAN_EXPORT const lean_object* l_instSliceableByteSliceNat__5 = (const lean_object*)&l_instSliceableByteSliceNat__5___closed__0_value;
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__6___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__6___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instSliceableByteSliceNat__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSliceableByteSliceNat__6___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSliceableByteSliceNat__6___closed__0 = (const lean_object*)&l_instSliceableByteSliceNat__6___closed__0_value;
LEAN_EXPORT const lean_object* l_instSliceableByteSliceNat__6 = (const lean_object*)&l_instSliceableByteSliceNat__6___closed__0_value;
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__7___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__7___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instSliceableByteSliceNat__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSliceableByteSliceNat__7___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSliceableByteSliceNat__7___closed__0 = (const lean_object*)&l_instSliceableByteSliceNat__7___closed__0_value;
LEAN_EXPORT const lean_object* l_instSliceableByteSliceNat__7 = (const lean_object*)&l_instSliceableByteSliceNat__7___closed__0_value;
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__8___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__8___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instSliceableByteSliceNat__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSliceableByteSliceNat__8___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSliceableByteSliceNat__8___closed__0 = (const lean_object*)&l_instSliceableByteSliceNat__8___closed__0_value;
LEAN_EXPORT const lean_object* l_instSliceableByteSliceNat__8 = (const lean_object*)&l_instSliceableByteSliceNat__8___closed__0_value;
LEAN_EXPORT lean_object* l_ByteSlice_byteArray(lean_object* v_xs_1_){
_start:
{
lean_object* v_byteArray_2_; 
v_byteArray_2_ = lean_ctor_get(v_xs_1_, 0);
lean_inc_ref(v_byteArray_2_);
return v_byteArray_2_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_byteArray___boxed(lean_object* v_xs_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_ByteSlice_byteArray(v_xs_3_);
lean_dec_ref(v_xs_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_start(lean_object* v_xs_5_){
_start:
{
lean_object* v_start_6_; 
v_start_6_ = lean_ctor_get(v_xs_5_, 1);
lean_inc(v_start_6_);
return v_start_6_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_start___boxed(lean_object* v_xs_7_){
_start:
{
lean_object* v_res_8_; 
v_res_8_ = l_ByteSlice_start(v_xs_7_);
lean_dec_ref(v_xs_7_);
return v_res_8_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_stop(lean_object* v_xs_9_){
_start:
{
lean_object* v_stop_10_; 
v_stop_10_ = lean_ctor_get(v_xs_9_, 2);
lean_inc(v_stop_10_);
return v_stop_10_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_stop___boxed(lean_object* v_xs_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l_ByteSlice_stop(v_xs_11_);
lean_dec_ref(v_xs_11_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_size(lean_object* v_s_13_){
_start:
{
lean_object* v_start_14_; lean_object* v_stop_15_; lean_object* v___x_16_; 
v_start_14_ = lean_ctor_get(v_s_13_, 1);
v_stop_15_ = lean_ctor_get(v_s_13_, 2);
v___x_16_ = lean_nat_sub(v_stop_15_, v_start_14_);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_size___boxed(lean_object* v_s_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = l_ByteSlice_size(v_s_17_);
lean_dec_ref(v_s_17_);
return v_res_18_;
}
}
LEAN_EXPORT uint8_t l_ByteSlice_get(lean_object* v_s_19_, lean_object* v_i_20_){
_start:
{
lean_object* v_byteArray_21_; lean_object* v_start_22_; lean_object* v___x_23_; uint8_t v___x_24_; 
v_byteArray_21_ = lean_ctor_get(v_s_19_, 0);
v_start_22_ = lean_ctor_get(v_s_19_, 1);
v___x_23_ = lean_nat_add(v_start_22_, v_i_20_);
v___x_24_ = lean_byte_array_fget(v_byteArray_21_, v___x_23_);
lean_dec(v___x_23_);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_get___boxed(lean_object* v_s_25_, lean_object* v_i_26_){
_start:
{
uint8_t v_res_27_; lean_object* v_r_28_; 
v_res_27_ = l_ByteSlice_get(v_s_25_, v_i_26_);
lean_dec(v_i_26_);
lean_dec_ref(v_s_25_);
v_r_28_ = lean_box(v_res_27_);
return v_r_28_;
}
}
LEAN_EXPORT uint8_t l_ByteSlice_instGetElemNatUInt8LtSize___lam__0(lean_object* v_xs_29_, lean_object* v_i_30_, lean_object* v_h_31_){
_start:
{
uint8_t v___x_32_; 
v___x_32_ = l_ByteSlice_get(v_xs_29_, v_i_30_);
return v___x_32_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_instGetElemNatUInt8LtSize___lam__0___boxed(lean_object* v_xs_33_, lean_object* v_i_34_, lean_object* v_h_35_){
_start:
{
uint8_t v_res_36_; lean_object* v_r_37_; 
v_res_36_ = l_ByteSlice_instGetElemNatUInt8LtSize___lam__0(v_xs_33_, v_i_34_, v_h_35_);
lean_dec(v_i_34_);
lean_dec_ref(v_xs_33_);
v_r_37_ = lean_box(v_res_36_);
return v_r_37_;
}
}
LEAN_EXPORT uint8_t l_ByteSlice_getD(lean_object* v_s_40_, lean_object* v_i_41_, uint8_t v_v_u2080_42_){
_start:
{
lean_object* v___x_43_; uint8_t v___x_44_; 
v___x_43_ = l_ByteSlice_size(v_s_40_);
v___x_44_ = lean_nat_dec_lt(v_i_41_, v___x_43_);
lean_dec(v___x_43_);
if (v___x_44_ == 0)
{
return v_v_u2080_42_;
}
else
{
uint8_t v___x_45_; 
v___x_45_ = l_ByteSlice_get(v_s_40_, v_i_41_);
return v___x_45_;
}
}
}
LEAN_EXPORT lean_object* l_ByteSlice_getD___boxed(lean_object* v_s_46_, lean_object* v_i_47_, lean_object* v_v_u2080_48_){
_start:
{
uint8_t v_v_u2080_boxed_49_; uint8_t v_res_50_; lean_object* v_r_51_; 
v_v_u2080_boxed_49_ = lean_unbox(v_v_u2080_48_);
v_res_50_ = l_ByteSlice_getD(v_s_46_, v_i_47_, v_v_u2080_boxed_49_);
lean_dec(v_i_47_);
lean_dec_ref(v_s_46_);
v_r_51_ = lean_box(v_res_50_);
return v_r_51_;
}
}
LEAN_EXPORT uint8_t l_ByteSlice_get_x21(lean_object* v_s_52_, lean_object* v_i_53_){
_start:
{
lean_object* v___x_54_; uint8_t v___x_55_; 
v___x_54_ = l_ByteSlice_size(v_s_52_);
v___x_55_ = lean_nat_dec_lt(v_i_53_, v___x_54_);
lean_dec(v___x_54_);
if (v___x_55_ == 0)
{
uint8_t v___x_56_; 
v___x_56_ = 0;
return v___x_56_;
}
else
{
uint8_t v___x_57_; 
v___x_57_ = l_ByteSlice_get(v_s_52_, v_i_53_);
return v___x_57_;
}
}
}
LEAN_EXPORT lean_object* l_ByteSlice_get_x21___boxed(lean_object* v_s_58_, lean_object* v_i_59_){
_start:
{
uint8_t v_res_60_; lean_object* v_r_61_; 
v_res_60_ = l_ByteSlice_get_x21(v_s_58_, v_i_59_);
lean_dec(v_i_59_);
lean_dec_ref(v_s_58_);
v_r_61_ = lean_box(v_res_60_);
return v_r_61_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_ofByteArray(lean_object* v_ba_70_){
_start:
{
lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_71_ = lean_unsigned_to_nat(0u);
v___x_72_ = lean_byte_array_size(v_ba_70_);
v___x_73_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_73_, 0, v_ba_70_);
lean_ctor_set(v___x_73_, 1, v___x_71_);
lean_ctor_set(v___x_73_, 2, v___x_72_);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_toByteArray(lean_object* v_s_76_){
_start:
{
lean_object* v_byteArray_77_; lean_object* v_start_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
v_byteArray_77_ = lean_ctor_get(v_s_76_, 0);
v_start_78_ = lean_ctor_get(v_s_76_, 1);
v___x_79_ = l_ByteSlice_size(v_s_76_);
v___x_80_ = lean_nat_add(v_start_78_, v___x_79_);
lean_dec(v___x_79_);
v___x_81_ = l_ByteArray_extract(v_byteArray_77_, v_start_78_, v___x_80_);
lean_dec(v___x_80_);
return v___x_81_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_toByteArray___boxed(lean_object* v_s_82_){
_start:
{
lean_object* v_res_83_; 
v_res_83_ = l_ByteSlice_toByteArray(v_s_82_);
lean_dec_ref(v_s_82_);
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_beq___boxed(lean_object* v_a_86_, lean_object* v_b_87_){
_start:
{
uint8_t v_res_88_; lean_object* v_r_89_; 
v_res_88_ = lean_byteslice_beq(v_a_86_, v_b_87_);
lean_dec_ref(v_b_87_);
lean_dec_ref(v_a_86_);
v_r_89_ = lean_box(v_res_88_);
return v_r_89_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_ByteSlice_0__ByteSlice_foldrM_loop___redArg___lam__0___boxed(lean_object* v_i_92_, lean_object* v___x_93_, lean_object* v_inst_94_, lean_object* v_f_95_, lean_object* v_as_96_, lean_object* v_newAcc_97_){
_start:
{
lean_object* v_res_98_; 
v_res_98_ = l___private_Std_Data_ByteSlice_0__ByteSlice_foldrM_loop___redArg___lam__0(v_i_92_, v___x_93_, v_inst_94_, v_f_95_, v_as_96_, v_newAcc_97_);
lean_dec(v___x_93_);
lean_dec(v_i_92_);
return v_res_98_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_ByteSlice_0__ByteSlice_foldrM_loop___redArg(lean_object* v_inst_99_, lean_object* v_f_100_, lean_object* v_as_101_, lean_object* v_i_102_, lean_object* v_acc_103_){
_start:
{
lean_object* v_toApplicative_104_; lean_object* v_toBind_105_; lean_object* v_toPure_106_; lean_object* v___x_107_; uint8_t v___x_108_; 
v_toApplicative_104_ = lean_ctor_get(v_inst_99_, 0);
v_toBind_105_ = lean_ctor_get(v_inst_99_, 1);
lean_inc(v_toBind_105_);
v_toPure_106_ = lean_ctor_get(v_toApplicative_104_, 1);
v___x_107_ = l_ByteSlice_size(v_as_101_);
v___x_108_ = lean_nat_dec_lt(v_i_102_, v___x_107_);
if (v___x_108_ == 0)
{
lean_object* v___x_109_; 
lean_inc(v_toPure_106_);
lean_dec(v___x_107_);
lean_dec(v_toBind_105_);
lean_dec(v_i_102_);
lean_dec_ref(v_as_101_);
lean_dec(v_f_100_);
lean_dec_ref(v_inst_99_);
v___x_109_ = lean_apply_2(v_toPure_106_, lean_box(0), v_acc_103_);
return v___x_109_;
}
else
{
lean_object* v___x_110_; lean_object* v___f_111_; lean_object* v___x_112_; lean_object* v___x_113_; uint8_t v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_110_ = lean_unsigned_to_nat(1u);
lean_inc_ref(v_as_101_);
lean_inc(v_f_100_);
lean_inc(v_i_102_);
v___f_111_ = lean_alloc_closure((void*)(l___private_Std_Data_ByteSlice_0__ByteSlice_foldrM_loop___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_111_, 0, v_i_102_);
lean_closure_set(v___f_111_, 1, v___x_110_);
lean_closure_set(v___f_111_, 2, v_inst_99_);
lean_closure_set(v___f_111_, 3, v_f_100_);
lean_closure_set(v___f_111_, 4, v_as_101_);
v___x_112_ = lean_nat_sub(v___x_107_, v___x_110_);
lean_dec(v___x_107_);
v___x_113_ = lean_nat_sub(v___x_112_, v_i_102_);
lean_dec(v_i_102_);
lean_dec(v___x_112_);
v___x_114_ = l_ByteSlice_get(v_as_101_, v___x_113_);
lean_dec(v___x_113_);
lean_dec_ref(v_as_101_);
v___x_115_ = lean_box(v___x_114_);
v___x_116_ = lean_apply_2(v_f_100_, v___x_115_, v_acc_103_);
v___x_117_ = lean_apply_4(v_toBind_105_, lean_box(0), lean_box(0), v___x_116_, v___f_111_);
return v___x_117_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_ByteSlice_0__ByteSlice_foldrM_loop___redArg___lam__0(lean_object* v_i_118_, lean_object* v___x_119_, lean_object* v_inst_120_, lean_object* v_f_121_, lean_object* v_as_122_, lean_object* v_newAcc_123_){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_124_ = lean_nat_add(v_i_118_, v___x_119_);
v___x_125_ = l___private_Std_Data_ByteSlice_0__ByteSlice_foldrM_loop___redArg(v_inst_120_, v_f_121_, v_as_122_, v___x_124_, v_newAcc_123_);
return v___x_125_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_ByteSlice_0__ByteSlice_foldrM_loop(lean_object* v_00_u03b2_126_, lean_object* v_m_127_, lean_object* v_inst_128_, lean_object* v_f_129_, lean_object* v_as_130_, lean_object* v_i_131_, lean_object* v_acc_132_){
_start:
{
lean_object* v___x_133_; 
v___x_133_ = l___private_Std_Data_ByteSlice_0__ByteSlice_foldrM_loop___redArg(v_inst_128_, v_f_129_, v_as_130_, v_i_131_, v_acc_132_);
return v___x_133_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_foldrM___redArg(lean_object* v_inst_134_, lean_object* v_f_135_, lean_object* v_init_136_, lean_object* v_as_137_){
_start:
{
lean_object* v___x_138_; lean_object* v___x_139_; 
v___x_138_ = lean_unsigned_to_nat(0u);
v___x_139_ = l___private_Std_Data_ByteSlice_0__ByteSlice_foldrM_loop___redArg(v_inst_134_, v_f_135_, v_as_137_, v___x_138_, v_init_136_);
return v___x_139_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_foldrM(lean_object* v_00_u03b2_140_, lean_object* v_m_141_, lean_object* v_inst_142_, lean_object* v_f_143_, lean_object* v_init_144_, lean_object* v_as_145_){
_start:
{
lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_146_ = lean_unsigned_to_nat(0u);
v___x_147_ = l___private_Std_Data_ByteSlice_0__ByteSlice_foldrM_loop___redArg(v_inst_142_, v_f_143_, v_as_145_, v___x_146_, v_init_144_);
return v___x_147_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_ByteSlice_0__ByteSlice_forM_loop___redArg___lam__0___boxed(lean_object* v_i_148_, lean_object* v_inst_149_, lean_object* v_f_150_, lean_object* v_as_151_, lean_object* v_____r_152_){
_start:
{
lean_object* v_res_153_; 
v_res_153_ = l___private_Std_Data_ByteSlice_0__ByteSlice_forM_loop___redArg___lam__0(v_i_148_, v_inst_149_, v_f_150_, v_as_151_, v_____r_152_);
lean_dec(v_i_148_);
return v_res_153_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_ByteSlice_0__ByteSlice_forM_loop___redArg(lean_object* v_inst_154_, lean_object* v_f_155_, lean_object* v_as_156_, lean_object* v_i_157_){
_start:
{
lean_object* v_toApplicative_158_; lean_object* v_toBind_159_; lean_object* v_toPure_160_; lean_object* v___x_161_; uint8_t v___x_162_; 
v_toApplicative_158_ = lean_ctor_get(v_inst_154_, 0);
v_toBind_159_ = lean_ctor_get(v_inst_154_, 1);
lean_inc(v_toBind_159_);
v_toPure_160_ = lean_ctor_get(v_toApplicative_158_, 1);
v___x_161_ = l_ByteSlice_size(v_as_156_);
v___x_162_ = lean_nat_dec_lt(v_i_157_, v___x_161_);
lean_dec(v___x_161_);
if (v___x_162_ == 0)
{
lean_object* v___x_163_; lean_object* v___x_164_; 
lean_inc(v_toPure_160_);
lean_dec(v_toBind_159_);
lean_dec(v_i_157_);
lean_dec_ref(v_as_156_);
lean_dec(v_f_155_);
lean_dec_ref(v_inst_154_);
v___x_163_ = lean_box(0);
v___x_164_ = lean_apply_2(v_toPure_160_, lean_box(0), v___x_163_);
return v___x_164_;
}
else
{
lean_object* v___f_165_; uint8_t v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
lean_inc_ref(v_as_156_);
lean_inc(v_f_155_);
lean_inc(v_i_157_);
v___f_165_ = lean_alloc_closure((void*)(l___private_Std_Data_ByteSlice_0__ByteSlice_forM_loop___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_165_, 0, v_i_157_);
lean_closure_set(v___f_165_, 1, v_inst_154_);
lean_closure_set(v___f_165_, 2, v_f_155_);
lean_closure_set(v___f_165_, 3, v_as_156_);
v___x_166_ = l_ByteSlice_get(v_as_156_, v_i_157_);
lean_dec(v_i_157_);
lean_dec_ref(v_as_156_);
v___x_167_ = lean_box(v___x_166_);
v___x_168_ = lean_apply_1(v_f_155_, v___x_167_);
v___x_169_ = lean_apply_4(v_toBind_159_, lean_box(0), lean_box(0), v___x_168_, v___f_165_);
return v___x_169_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_ByteSlice_0__ByteSlice_forM_loop___redArg___lam__0(lean_object* v_i_170_, lean_object* v_inst_171_, lean_object* v_f_172_, lean_object* v_as_173_, lean_object* v_____r_174_){
_start:
{
lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; 
v___x_175_ = lean_unsigned_to_nat(1u);
v___x_176_ = lean_nat_add(v_i_170_, v___x_175_);
v___x_177_ = l___private_Std_Data_ByteSlice_0__ByteSlice_forM_loop___redArg(v_inst_171_, v_f_172_, v_as_173_, v___x_176_);
return v___x_177_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_ByteSlice_0__ByteSlice_forM_loop(lean_object* v_m_178_, lean_object* v_inst_179_, lean_object* v_f_180_, lean_object* v_as_181_, lean_object* v_i_182_){
_start:
{
lean_object* v___x_183_; 
v___x_183_ = l___private_Std_Data_ByteSlice_0__ByteSlice_forM_loop___redArg(v_inst_179_, v_f_180_, v_as_181_, v_i_182_);
return v___x_183_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_forM___redArg(lean_object* v_inst_184_, lean_object* v_f_185_, lean_object* v_as_186_){
_start:
{
lean_object* v___x_187_; lean_object* v___x_188_; 
v___x_187_ = lean_unsigned_to_nat(0u);
v___x_188_ = l___private_Std_Data_ByteSlice_0__ByteSlice_forM_loop___redArg(v_inst_184_, v_f_185_, v_as_186_, v___x_187_);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_forM(lean_object* v_m_189_, lean_object* v_inst_190_, lean_object* v_f_191_, lean_object* v_as_192_){
_start:
{
lean_object* v___x_193_; lean_object* v___x_194_; 
v___x_193_ = lean_unsigned_to_nat(0u);
v___x_194_ = l___private_Std_Data_ByteSlice_0__ByteSlice_forM_loop___redArg(v_inst_190_, v_f_191_, v_as_192_, v___x_193_);
return v___x_194_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_foldr___redArg___lam__0(lean_object* v_f_195_, uint8_t v_x1_196_, lean_object* v_x2_197_){
_start:
{
lean_object* v___x_198_; lean_object* v___x_199_; 
v___x_198_ = lean_box(v_x1_196_);
v___x_199_ = lean_apply_2(v_f_195_, v___x_198_, v_x2_197_);
return v___x_199_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_foldr___redArg___lam__0___boxed(lean_object* v_f_200_, lean_object* v_x1_201_, lean_object* v_x2_202_){
_start:
{
uint8_t v_x1_86__boxed_203_; lean_object* v_res_204_; 
v_x1_86__boxed_203_ = lean_unbox(v_x1_201_);
v_res_204_ = l_ByteSlice_foldr___redArg___lam__0(v_f_200_, v_x1_86__boxed_203_, v_x2_202_);
return v_res_204_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_foldr___redArg(lean_object* v_f_224_, lean_object* v_init_225_, lean_object* v_as_226_){
_start:
{
lean_object* v___f_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; 
v___f_227_ = lean_alloc_closure((void*)(l_ByteSlice_foldr___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_227_, 0, v_f_224_);
v___x_228_ = ((lean_object*)(l_ByteSlice_foldr___redArg___closed__9));
v___x_229_ = lean_unsigned_to_nat(0u);
v___x_230_ = l___private_Std_Data_ByteSlice_0__ByteSlice_foldrM_loop___redArg(v___x_228_, v___f_227_, v_as_226_, v___x_229_, v_init_225_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_foldr(lean_object* v_00_u03b2_231_, lean_object* v_f_232_, lean_object* v_init_233_, lean_object* v_as_234_){
_start:
{
lean_object* v___f_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; 
v___f_235_ = lean_alloc_closure((void*)(l_ByteSlice_foldr___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_235_, 0, v_f_232_);
v___x_236_ = ((lean_object*)(l_ByteSlice_foldr___redArg___closed__9));
v___x_237_ = lean_unsigned_to_nat(0u);
v___x_238_ = l___private_Std_Data_ByteSlice_0__ByteSlice_foldrM_loop___redArg(v___x_236_, v___f_235_, v_as_234_, v___x_237_, v_init_233_);
return v___x_238_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_slice(lean_object* v_s_239_, lean_object* v_start_240_, lean_object* v_stop_241_){
_start:
{
lean_object* v_byteArray_242_; lean_object* v_start_243_; lean_object* v___y_245_; lean_object* v___y_246_; lean_object* v___x_254_; lean_object* v___y_256_; uint8_t v___x_259_; 
v_byteArray_242_ = lean_ctor_get(v_s_239_, 0);
v_start_243_ = lean_ctor_get(v_s_239_, 1);
v___x_254_ = l_ByteSlice_size(v_s_239_);
v___x_259_ = lean_nat_dec_le(v_start_240_, v___x_254_);
if (v___x_259_ == 0)
{
lean_dec(v_start_240_);
lean_inc(v___x_254_);
v___y_256_ = v___x_254_;
goto v___jp_255_;
}
else
{
v___y_256_ = v_start_240_;
goto v___jp_255_;
}
v___jp_244_:
{
lean_object* v_actualStop_247_; lean_object* v___x_248_; uint8_t v___x_249_; 
v_actualStop_247_ = lean_nat_add(v_start_243_, v___y_246_);
lean_dec(v___y_246_);
v___x_248_ = lean_byte_array_size(v_byteArray_242_);
v___x_249_ = lean_nat_dec_le(v_actualStop_247_, v___x_248_);
if (v___x_249_ == 0)
{
lean_object* v___x_250_; 
lean_dec(v_actualStop_247_);
lean_dec(v___y_245_);
lean_inc_n(v_start_243_, 2);
lean_inc_ref(v_byteArray_242_);
v___x_250_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_250_, 0, v_byteArray_242_);
lean_ctor_set(v___x_250_, 1, v_start_243_);
lean_ctor_set(v___x_250_, 2, v_start_243_);
return v___x_250_;
}
else
{
uint8_t v___x_251_; 
v___x_251_ = lean_nat_dec_le(v___y_245_, v_actualStop_247_);
if (v___x_251_ == 0)
{
lean_object* v___x_252_; 
lean_dec(v___y_245_);
lean_inc(v_actualStop_247_);
lean_inc_ref(v_byteArray_242_);
v___x_252_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_252_, 0, v_byteArray_242_);
lean_ctor_set(v___x_252_, 1, v_actualStop_247_);
lean_ctor_set(v___x_252_, 2, v_actualStop_247_);
return v___x_252_;
}
else
{
lean_object* v___x_253_; 
lean_inc_ref(v_byteArray_242_);
v___x_253_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_253_, 0, v_byteArray_242_);
lean_ctor_set(v___x_253_, 1, v___y_245_);
lean_ctor_set(v___x_253_, 2, v_actualStop_247_);
return v___x_253_;
}
}
}
v___jp_255_:
{
lean_object* v_actualStart_257_; uint8_t v___x_258_; 
v_actualStart_257_ = lean_nat_add(v_start_243_, v___y_256_);
lean_dec(v___y_256_);
v___x_258_ = lean_nat_dec_le(v_stop_241_, v___x_254_);
if (v___x_258_ == 0)
{
lean_dec(v_stop_241_);
v___y_245_ = v_actualStart_257_;
v___y_246_ = v___x_254_;
goto v___jp_244_;
}
else
{
lean_dec(v___x_254_);
v___y_245_ = v_actualStart_257_;
v___y_246_ = v_stop_241_;
goto v___jp_244_;
}
}
}
}
LEAN_EXPORT lean_object* l_ByteSlice_slice___boxed(lean_object* v_s_260_, lean_object* v_start_261_, lean_object* v_stop_262_){
_start:
{
lean_object* v_res_263_; 
v_res_263_ = l_ByteSlice_slice(v_s_260_, v_start_261_, v_stop_262_);
lean_dec_ref(v_s_260_);
return v_res_263_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Data_ByteSlice_0__ByteSlice_contains_loop(lean_object* v_s_264_, uint8_t v_byte_265_, lean_object* v_i_266_){
_start:
{
lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_267_ = l_ByteSlice_size(v_s_264_);
v___x_268_ = lean_nat_dec_lt(v_i_266_, v___x_267_);
lean_dec(v___x_267_);
if (v___x_268_ == 0)
{
lean_dec(v_i_266_);
return v___x_268_;
}
else
{
uint8_t v___x_269_; uint8_t v___x_270_; 
v___x_269_ = l_ByteSlice_get(v_s_264_, v_i_266_);
v___x_270_ = lean_uint8_dec_eq(v___x_269_, v_byte_265_);
if (v___x_270_ == 0)
{
lean_object* v___x_271_; lean_object* v___x_272_; 
v___x_271_ = lean_unsigned_to_nat(1u);
v___x_272_ = lean_nat_add(v_i_266_, v___x_271_);
lean_dec(v_i_266_);
v_i_266_ = v___x_272_;
goto _start;
}
else
{
lean_dec(v_i_266_);
return v___x_268_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_ByteSlice_0__ByteSlice_contains_loop___boxed(lean_object* v_s_274_, lean_object* v_byte_275_, lean_object* v_i_276_){
_start:
{
uint8_t v_byte_boxed_277_; uint8_t v_res_278_; lean_object* v_r_279_; 
v_byte_boxed_277_ = lean_unbox(v_byte_275_);
v_res_278_ = l___private_Std_Data_ByteSlice_0__ByteSlice_contains_loop(v_s_274_, v_byte_boxed_277_, v_i_276_);
lean_dec_ref(v_s_274_);
v_r_279_ = lean_box(v_res_278_);
return v_r_279_;
}
}
LEAN_EXPORT uint8_t l_ByteSlice_contains(lean_object* v_s_280_, uint8_t v_byte_281_){
_start:
{
lean_object* v___x_282_; uint8_t v___x_283_; 
v___x_282_ = lean_unsigned_to_nat(0u);
v___x_283_ = l___private_Std_Data_ByteSlice_0__ByteSlice_contains_loop(v_s_280_, v_byte_281_, v___x_282_);
return v___x_283_;
}
}
LEAN_EXPORT lean_object* l_ByteSlice_contains___boxed(lean_object* v_s_284_, lean_object* v_byte_285_){
_start:
{
uint8_t v_byte_boxed_286_; uint8_t v_res_287_; lean_object* v_r_288_; 
v_byte_boxed_286_ = lean_unbox(v_byte_285_);
v_res_287_ = l_ByteSlice_contains(v_s_284_, v_byte_boxed_286_);
lean_dec_ref(v_s_284_);
v_r_288_ = lean_box(v_res_287_);
return v_r_288_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_toByteSlice(lean_object* v_as_289_, lean_object* v_start_290_, lean_object* v_stop_291_){
_start:
{
lean_object* v___x_292_; uint8_t v___x_293_; 
v___x_292_ = lean_byte_array_size(v_as_289_);
v___x_293_ = lean_nat_dec_le(v_stop_291_, v___x_292_);
if (v___x_293_ == 0)
{
uint8_t v___x_294_; 
lean_dec(v_stop_291_);
v___x_294_ = lean_nat_dec_le(v_start_290_, v___x_292_);
if (v___x_294_ == 0)
{
lean_object* v___x_295_; 
lean_dec(v_start_290_);
v___x_295_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_295_, 0, v_as_289_);
lean_ctor_set(v___x_295_, 1, v___x_292_);
lean_ctor_set(v___x_295_, 2, v___x_292_);
return v___x_295_;
}
else
{
lean_object* v___x_296_; 
v___x_296_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_296_, 0, v_as_289_);
lean_ctor_set(v___x_296_, 1, v_start_290_);
lean_ctor_set(v___x_296_, 2, v___x_292_);
return v___x_296_;
}
}
else
{
uint8_t v___x_297_; 
v___x_297_ = lean_nat_dec_le(v_start_290_, v_stop_291_);
if (v___x_297_ == 0)
{
lean_object* v___x_298_; 
lean_dec(v_start_290_);
lean_inc(v_stop_291_);
v___x_298_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_298_, 0, v_as_289_);
lean_ctor_set(v___x_298_, 1, v_stop_291_);
lean_ctor_set(v___x_298_, 2, v_stop_291_);
return v___x_298_;
}
else
{
lean_object* v___x_299_; 
v___x_299_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_299_, 0, v_as_289_);
lean_ctor_set(v___x_299_, 1, v_start_290_);
lean_ctor_set(v___x_299_, 2, v_stop_291_);
return v___x_299_;
}
}
}
}
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice___lam__0(lean_object* v_xs_300_, lean_object* v_range_301_){
_start:
{
lean_object* v_lower_302_; lean_object* v_upper_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___y_307_; uint8_t v___x_313_; 
v_lower_302_ = lean_ctor_get(v_range_301_, 0);
lean_inc(v_lower_302_);
v_upper_303_ = lean_ctor_get(v_range_301_, 1);
lean_inc(v_upper_303_);
lean_dec_ref(v_range_301_);
v___x_304_ = lean_unsigned_to_nat(0u);
v___x_305_ = lean_byte_array_size(v_xs_300_);
v___x_313_ = lean_nat_dec_le(v_lower_302_, v___x_304_);
if (v___x_313_ == 0)
{
v___y_307_ = v_lower_302_;
goto v___jp_306_;
}
else
{
lean_dec(v_lower_302_);
v___y_307_ = v___x_304_;
goto v___jp_306_;
}
v___jp_306_:
{
lean_object* v___x_308_; lean_object* v___x_309_; uint8_t v___x_310_; 
v___x_308_ = lean_unsigned_to_nat(1u);
v___x_309_ = lean_nat_add(v_upper_303_, v___x_308_);
lean_dec(v_upper_303_);
v___x_310_ = lean_nat_dec_le(v___x_309_, v___x_305_);
if (v___x_310_ == 0)
{
lean_object* v___x_311_; 
lean_dec(v___x_309_);
v___x_311_ = l_ByteArray_toByteSlice(v_xs_300_, v___y_307_, v___x_305_);
return v___x_311_;
}
else
{
lean_object* v___x_312_; 
v___x_312_ = l_ByteArray_toByteSlice(v_xs_300_, v___y_307_, v___x_309_);
return v___x_312_;
}
}
}
}
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__1___lam__0(lean_object* v_xs_316_, lean_object* v_range_317_){
_start:
{
lean_object* v_lower_318_; lean_object* v_upper_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___y_323_; uint8_t v___x_327_; 
v_lower_318_ = lean_ctor_get(v_range_317_, 0);
lean_inc(v_lower_318_);
v_upper_319_ = lean_ctor_get(v_range_317_, 1);
lean_inc(v_upper_319_);
lean_dec_ref(v_range_317_);
v___x_320_ = lean_unsigned_to_nat(0u);
v___x_321_ = lean_byte_array_size(v_xs_316_);
v___x_327_ = lean_nat_dec_le(v_lower_318_, v___x_320_);
if (v___x_327_ == 0)
{
v___y_323_ = v_lower_318_;
goto v___jp_322_;
}
else
{
lean_dec(v_lower_318_);
v___y_323_ = v___x_320_;
goto v___jp_322_;
}
v___jp_322_:
{
uint8_t v___x_324_; 
v___x_324_ = lean_nat_dec_le(v_upper_319_, v___x_321_);
if (v___x_324_ == 0)
{
lean_object* v___x_325_; 
lean_dec(v_upper_319_);
v___x_325_ = l_ByteArray_toByteSlice(v_xs_316_, v___y_323_, v___x_321_);
return v___x_325_;
}
else
{
lean_object* v___x_326_; 
v___x_326_ = l_ByteArray_toByteSlice(v_xs_316_, v___y_323_, v_upper_319_);
return v___x_326_;
}
}
}
}
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__2___lam__0(lean_object* v_xs_330_, lean_object* v_range_331_){
_start:
{
lean_object* v___x_332_; lean_object* v___x_333_; uint8_t v___x_334_; 
v___x_332_ = lean_unsigned_to_nat(0u);
v___x_333_ = lean_byte_array_size(v_xs_330_);
v___x_334_ = lean_nat_dec_le(v_range_331_, v___x_332_);
if (v___x_334_ == 0)
{
lean_object* v___x_335_; 
v___x_335_ = l_ByteArray_toByteSlice(v_xs_330_, v_range_331_, v___x_333_);
return v___x_335_;
}
else
{
lean_object* v___x_336_; 
lean_dec(v_range_331_);
v___x_336_ = l_ByteArray_toByteSlice(v_xs_330_, v___x_332_, v___x_333_);
return v___x_336_;
}
}
}
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__3___lam__0(lean_object* v_xs_339_, lean_object* v_range_340_){
_start:
{
lean_object* v_lower_341_; lean_object* v_upper_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___y_347_; lean_object* v___x_352_; uint8_t v___x_353_; 
v_lower_341_ = lean_ctor_get(v_range_340_, 0);
v_upper_342_ = lean_ctor_get(v_range_340_, 1);
v___x_343_ = lean_unsigned_to_nat(0u);
v___x_344_ = lean_byte_array_size(v_xs_339_);
v___x_345_ = lean_unsigned_to_nat(1u);
v___x_352_ = lean_nat_add(v_lower_341_, v___x_345_);
v___x_353_ = lean_nat_dec_le(v___x_352_, v___x_343_);
if (v___x_353_ == 0)
{
v___y_347_ = v___x_352_;
goto v___jp_346_;
}
else
{
lean_dec(v___x_352_);
v___y_347_ = v___x_343_;
goto v___jp_346_;
}
v___jp_346_:
{
lean_object* v___x_348_; uint8_t v___x_349_; 
v___x_348_ = lean_nat_add(v_upper_342_, v___x_345_);
v___x_349_ = lean_nat_dec_le(v___x_348_, v___x_344_);
if (v___x_349_ == 0)
{
lean_object* v___x_350_; 
lean_dec(v___x_348_);
v___x_350_ = l_ByteArray_toByteSlice(v_xs_339_, v___y_347_, v___x_344_);
return v___x_350_;
}
else
{
lean_object* v___x_351_; 
v___x_351_ = l_ByteArray_toByteSlice(v_xs_339_, v___y_347_, v___x_348_);
return v___x_351_;
}
}
}
}
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__3___lam__0___boxed(lean_object* v_xs_354_, lean_object* v_range_355_){
_start:
{
lean_object* v_res_356_; 
v_res_356_ = l_instSliceableByteArrayNatByteSlice__3___lam__0(v_xs_354_, v_range_355_);
lean_dec_ref(v_range_355_);
return v_res_356_;
}
}
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__4___lam__0(lean_object* v_xs_359_, lean_object* v_range_360_){
_start:
{
lean_object* v_lower_361_; lean_object* v_upper_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___y_366_; lean_object* v___x_370_; lean_object* v___x_371_; uint8_t v___x_372_; 
v_lower_361_ = lean_ctor_get(v_range_360_, 0);
lean_inc(v_lower_361_);
v_upper_362_ = lean_ctor_get(v_range_360_, 1);
lean_inc(v_upper_362_);
lean_dec_ref(v_range_360_);
v___x_363_ = lean_unsigned_to_nat(0u);
v___x_364_ = lean_byte_array_size(v_xs_359_);
v___x_370_ = lean_unsigned_to_nat(1u);
v___x_371_ = lean_nat_add(v_lower_361_, v___x_370_);
lean_dec(v_lower_361_);
v___x_372_ = lean_nat_dec_le(v___x_371_, v___x_363_);
if (v___x_372_ == 0)
{
v___y_366_ = v___x_371_;
goto v___jp_365_;
}
else
{
lean_dec(v___x_371_);
v___y_366_ = v___x_363_;
goto v___jp_365_;
}
v___jp_365_:
{
uint8_t v___x_367_; 
v___x_367_ = lean_nat_dec_le(v_upper_362_, v___x_364_);
if (v___x_367_ == 0)
{
lean_object* v___x_368_; 
lean_dec(v_upper_362_);
v___x_368_ = l_ByteArray_toByteSlice(v_xs_359_, v___y_366_, v___x_364_);
return v___x_368_;
}
else
{
lean_object* v___x_369_; 
v___x_369_ = l_ByteArray_toByteSlice(v_xs_359_, v___y_366_, v_upper_362_);
return v___x_369_;
}
}
}
}
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__5___lam__0(lean_object* v_xs_375_, lean_object* v_range_376_){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; uint8_t v___x_381_; 
v___x_377_ = lean_unsigned_to_nat(0u);
v___x_378_ = lean_byte_array_size(v_xs_375_);
v___x_379_ = lean_unsigned_to_nat(1u);
v___x_380_ = lean_nat_add(v_range_376_, v___x_379_);
v___x_381_ = lean_nat_dec_le(v___x_380_, v___x_377_);
if (v___x_381_ == 0)
{
lean_object* v___x_382_; 
v___x_382_ = l_ByteArray_toByteSlice(v_xs_375_, v___x_380_, v___x_378_);
return v___x_382_;
}
else
{
lean_object* v___x_383_; 
lean_dec(v___x_380_);
v___x_383_ = l_ByteArray_toByteSlice(v_xs_375_, v___x_377_, v___x_378_);
return v___x_383_;
}
}
}
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__5___lam__0___boxed(lean_object* v_xs_384_, lean_object* v_range_385_){
_start:
{
lean_object* v_res_386_; 
v_res_386_ = l_instSliceableByteArrayNatByteSlice__5___lam__0(v_xs_384_, v_range_385_);
lean_dec(v_range_385_);
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__6___lam__0(lean_object* v_xs_389_, lean_object* v_range_390_){
_start:
{
lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; uint8_t v___x_395_; 
v___x_391_ = lean_unsigned_to_nat(0u);
v___x_392_ = lean_byte_array_size(v_xs_389_);
v___x_393_ = lean_unsigned_to_nat(1u);
v___x_394_ = lean_nat_add(v_range_390_, v___x_393_);
v___x_395_ = lean_nat_dec_le(v___x_394_, v___x_392_);
if (v___x_395_ == 0)
{
lean_object* v___x_396_; 
lean_dec(v___x_394_);
v___x_396_ = l_ByteArray_toByteSlice(v_xs_389_, v___x_391_, v___x_392_);
return v___x_396_;
}
else
{
lean_object* v___x_397_; 
v___x_397_ = l_ByteArray_toByteSlice(v_xs_389_, v___x_391_, v___x_394_);
return v___x_397_;
}
}
}
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__6___lam__0___boxed(lean_object* v_xs_398_, lean_object* v_range_399_){
_start:
{
lean_object* v_res_400_; 
v_res_400_ = l_instSliceableByteArrayNatByteSlice__6___lam__0(v_xs_398_, v_range_399_);
lean_dec(v_range_399_);
return v_res_400_;
}
}
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__7___lam__0(lean_object* v_xs_403_, lean_object* v_range_404_){
_start:
{
lean_object* v___x_405_; lean_object* v___x_406_; uint8_t v___x_407_; 
v___x_405_ = lean_unsigned_to_nat(0u);
v___x_406_ = lean_byte_array_size(v_xs_403_);
v___x_407_ = lean_nat_dec_le(v_range_404_, v___x_406_);
if (v___x_407_ == 0)
{
lean_object* v___x_408_; 
lean_dec(v_range_404_);
v___x_408_ = l_ByteArray_toByteSlice(v_xs_403_, v___x_405_, v___x_406_);
return v___x_408_;
}
else
{
lean_object* v___x_409_; 
v___x_409_ = l_ByteArray_toByteSlice(v_xs_403_, v___x_405_, v_range_404_);
return v___x_409_;
}
}
}
LEAN_EXPORT lean_object* l_instSliceableByteArrayNatByteSlice__8___lam__0(lean_object* v_xs_412_, lean_object* v_x_413_){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; 
v___x_414_ = lean_unsigned_to_nat(0u);
v___x_415_ = lean_byte_array_size(v_xs_412_);
v___x_416_ = l_ByteArray_toByteSlice(v_xs_412_, v___x_414_, v___x_415_);
return v___x_416_;
}
}
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat___lam__0(lean_object* v_xs_419_, lean_object* v_range_420_){
_start:
{
lean_object* v_lower_421_; lean_object* v_upper_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___y_426_; uint8_t v___x_432_; 
v_lower_421_ = lean_ctor_get(v_range_420_, 0);
lean_inc(v_lower_421_);
v_upper_422_ = lean_ctor_get(v_range_420_, 1);
lean_inc(v_upper_422_);
lean_dec_ref(v_range_420_);
v___x_423_ = lean_unsigned_to_nat(0u);
v___x_424_ = l_ByteSlice_size(v_xs_419_);
v___x_432_ = lean_nat_dec_le(v_lower_421_, v___x_423_);
if (v___x_432_ == 0)
{
v___y_426_ = v_lower_421_;
goto v___jp_425_;
}
else
{
lean_dec(v_lower_421_);
v___y_426_ = v___x_423_;
goto v___jp_425_;
}
v___jp_425_:
{
lean_object* v___x_427_; lean_object* v___x_428_; uint8_t v___x_429_; 
v___x_427_ = lean_unsigned_to_nat(1u);
v___x_428_ = lean_nat_add(v_upper_422_, v___x_427_);
lean_dec(v_upper_422_);
v___x_429_ = lean_nat_dec_le(v___x_428_, v___x_424_);
if (v___x_429_ == 0)
{
lean_object* v___x_430_; 
lean_dec(v___x_428_);
v___x_430_ = l_ByteSlice_slice(v_xs_419_, v___y_426_, v___x_424_);
return v___x_430_;
}
else
{
lean_object* v___x_431_; 
lean_dec(v___x_424_);
v___x_431_ = l_ByteSlice_slice(v_xs_419_, v___y_426_, v___x_428_);
return v___x_431_;
}
}
}
}
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat___lam__0___boxed(lean_object* v_xs_433_, lean_object* v_range_434_){
_start:
{
lean_object* v_res_435_; 
v_res_435_ = l_instSliceableByteSliceNat___lam__0(v_xs_433_, v_range_434_);
lean_dec_ref(v_xs_433_);
return v_res_435_;
}
}
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__1___lam__0(lean_object* v_xs_438_, lean_object* v_range_439_){
_start:
{
lean_object* v_lower_440_; lean_object* v_upper_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___y_445_; uint8_t v___x_449_; 
v_lower_440_ = lean_ctor_get(v_range_439_, 0);
lean_inc(v_lower_440_);
v_upper_441_ = lean_ctor_get(v_range_439_, 1);
lean_inc(v_upper_441_);
lean_dec_ref(v_range_439_);
v___x_442_ = lean_unsigned_to_nat(0u);
v___x_443_ = l_ByteSlice_size(v_xs_438_);
v___x_449_ = lean_nat_dec_le(v_lower_440_, v___x_442_);
if (v___x_449_ == 0)
{
v___y_445_ = v_lower_440_;
goto v___jp_444_;
}
else
{
lean_dec(v_lower_440_);
v___y_445_ = v___x_442_;
goto v___jp_444_;
}
v___jp_444_:
{
uint8_t v___x_446_; 
v___x_446_ = lean_nat_dec_le(v_upper_441_, v___x_443_);
if (v___x_446_ == 0)
{
lean_object* v___x_447_; 
lean_dec(v_upper_441_);
v___x_447_ = l_ByteSlice_slice(v_xs_438_, v___y_445_, v___x_443_);
return v___x_447_;
}
else
{
lean_object* v___x_448_; 
lean_dec(v___x_443_);
v___x_448_ = l_ByteSlice_slice(v_xs_438_, v___y_445_, v_upper_441_);
return v___x_448_;
}
}
}
}
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__1___lam__0___boxed(lean_object* v_xs_450_, lean_object* v_range_451_){
_start:
{
lean_object* v_res_452_; 
v_res_452_ = l_instSliceableByteSliceNat__1___lam__0(v_xs_450_, v_range_451_);
lean_dec_ref(v_xs_450_);
return v_res_452_;
}
}
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__2___lam__0(lean_object* v_xs_455_, lean_object* v_range_456_){
_start:
{
lean_object* v___x_457_; lean_object* v___x_458_; uint8_t v___x_459_; 
v___x_457_ = lean_unsigned_to_nat(0u);
v___x_458_ = l_ByteSlice_size(v_xs_455_);
v___x_459_ = lean_nat_dec_le(v_range_456_, v___x_457_);
if (v___x_459_ == 0)
{
lean_object* v___x_460_; 
v___x_460_ = l_ByteSlice_slice(v_xs_455_, v_range_456_, v___x_458_);
return v___x_460_;
}
else
{
lean_object* v___x_461_; 
lean_dec(v_range_456_);
v___x_461_ = l_ByteSlice_slice(v_xs_455_, v___x_457_, v___x_458_);
return v___x_461_;
}
}
}
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__2___lam__0___boxed(lean_object* v_xs_462_, lean_object* v_range_463_){
_start:
{
lean_object* v_res_464_; 
v_res_464_ = l_instSliceableByteSliceNat__2___lam__0(v_xs_462_, v_range_463_);
lean_dec_ref(v_xs_462_);
return v_res_464_;
}
}
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__3___lam__0(lean_object* v_xs_467_, lean_object* v_range_468_){
_start:
{
lean_object* v_lower_469_; lean_object* v_upper_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___y_475_; lean_object* v___x_480_; uint8_t v___x_481_; 
v_lower_469_ = lean_ctor_get(v_range_468_, 0);
v_upper_470_ = lean_ctor_get(v_range_468_, 1);
v___x_471_ = lean_unsigned_to_nat(0u);
v___x_472_ = l_ByteSlice_size(v_xs_467_);
v___x_473_ = lean_unsigned_to_nat(1u);
v___x_480_ = lean_nat_add(v_lower_469_, v___x_473_);
v___x_481_ = lean_nat_dec_le(v___x_480_, v___x_471_);
if (v___x_481_ == 0)
{
v___y_475_ = v___x_480_;
goto v___jp_474_;
}
else
{
lean_dec(v___x_480_);
v___y_475_ = v___x_471_;
goto v___jp_474_;
}
v___jp_474_:
{
lean_object* v___x_476_; uint8_t v___x_477_; 
v___x_476_ = lean_nat_add(v_upper_470_, v___x_473_);
v___x_477_ = lean_nat_dec_le(v___x_476_, v___x_472_);
if (v___x_477_ == 0)
{
lean_object* v___x_478_; 
lean_dec(v___x_476_);
v___x_478_ = l_ByteSlice_slice(v_xs_467_, v___y_475_, v___x_472_);
return v___x_478_;
}
else
{
lean_object* v___x_479_; 
lean_dec(v___x_472_);
v___x_479_ = l_ByteSlice_slice(v_xs_467_, v___y_475_, v___x_476_);
return v___x_479_;
}
}
}
}
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__3___lam__0___boxed(lean_object* v_xs_482_, lean_object* v_range_483_){
_start:
{
lean_object* v_res_484_; 
v_res_484_ = l_instSliceableByteSliceNat__3___lam__0(v_xs_482_, v_range_483_);
lean_dec_ref(v_range_483_);
lean_dec_ref(v_xs_482_);
return v_res_484_;
}
}
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__4___lam__0(lean_object* v_xs_487_, lean_object* v_range_488_){
_start:
{
lean_object* v_lower_489_; lean_object* v_upper_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___y_494_; lean_object* v___x_498_; lean_object* v___x_499_; uint8_t v___x_500_; 
v_lower_489_ = lean_ctor_get(v_range_488_, 0);
lean_inc(v_lower_489_);
v_upper_490_ = lean_ctor_get(v_range_488_, 1);
lean_inc(v_upper_490_);
lean_dec_ref(v_range_488_);
v___x_491_ = lean_unsigned_to_nat(0u);
v___x_492_ = l_ByteSlice_size(v_xs_487_);
v___x_498_ = lean_unsigned_to_nat(1u);
v___x_499_ = lean_nat_add(v_lower_489_, v___x_498_);
lean_dec(v_lower_489_);
v___x_500_ = lean_nat_dec_le(v___x_499_, v___x_491_);
if (v___x_500_ == 0)
{
v___y_494_ = v___x_499_;
goto v___jp_493_;
}
else
{
lean_dec(v___x_499_);
v___y_494_ = v___x_491_;
goto v___jp_493_;
}
v___jp_493_:
{
uint8_t v___x_495_; 
v___x_495_ = lean_nat_dec_le(v_upper_490_, v___x_492_);
if (v___x_495_ == 0)
{
lean_object* v___x_496_; 
lean_dec(v_upper_490_);
v___x_496_ = l_ByteSlice_slice(v_xs_487_, v___y_494_, v___x_492_);
return v___x_496_;
}
else
{
lean_object* v___x_497_; 
lean_dec(v___x_492_);
v___x_497_ = l_ByteSlice_slice(v_xs_487_, v___y_494_, v_upper_490_);
return v___x_497_;
}
}
}
}
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__4___lam__0___boxed(lean_object* v_xs_501_, lean_object* v_range_502_){
_start:
{
lean_object* v_res_503_; 
v_res_503_ = l_instSliceableByteSliceNat__4___lam__0(v_xs_501_, v_range_502_);
lean_dec_ref(v_xs_501_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__5___lam__0(lean_object* v_xs_506_, lean_object* v_range_507_){
_start:
{
lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; uint8_t v___x_512_; 
v___x_508_ = lean_unsigned_to_nat(0u);
v___x_509_ = l_ByteSlice_size(v_xs_506_);
v___x_510_ = lean_unsigned_to_nat(1u);
v___x_511_ = lean_nat_add(v_range_507_, v___x_510_);
v___x_512_ = lean_nat_dec_le(v___x_511_, v___x_508_);
if (v___x_512_ == 0)
{
lean_object* v___x_513_; 
v___x_513_ = l_ByteSlice_slice(v_xs_506_, v___x_511_, v___x_509_);
return v___x_513_;
}
else
{
lean_object* v___x_514_; 
lean_dec(v___x_511_);
v___x_514_ = l_ByteSlice_slice(v_xs_506_, v___x_508_, v___x_509_);
return v___x_514_;
}
}
}
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__5___lam__0___boxed(lean_object* v_xs_515_, lean_object* v_range_516_){
_start:
{
lean_object* v_res_517_; 
v_res_517_ = l_instSliceableByteSliceNat__5___lam__0(v_xs_515_, v_range_516_);
lean_dec(v_range_516_);
lean_dec_ref(v_xs_515_);
return v_res_517_;
}
}
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__6___lam__0(lean_object* v_xs_520_, lean_object* v_range_521_){
_start:
{
lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; uint8_t v___x_526_; 
v___x_522_ = lean_unsigned_to_nat(0u);
v___x_523_ = l_ByteSlice_size(v_xs_520_);
v___x_524_ = lean_unsigned_to_nat(1u);
v___x_525_ = lean_nat_add(v_range_521_, v___x_524_);
v___x_526_ = lean_nat_dec_le(v___x_525_, v___x_523_);
if (v___x_526_ == 0)
{
lean_object* v___x_527_; 
lean_dec(v___x_525_);
v___x_527_ = l_ByteSlice_slice(v_xs_520_, v___x_522_, v___x_523_);
return v___x_527_;
}
else
{
lean_object* v___x_528_; 
lean_dec(v___x_523_);
v___x_528_ = l_ByteSlice_slice(v_xs_520_, v___x_522_, v___x_525_);
return v___x_528_;
}
}
}
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__6___lam__0___boxed(lean_object* v_xs_529_, lean_object* v_range_530_){
_start:
{
lean_object* v_res_531_; 
v_res_531_ = l_instSliceableByteSliceNat__6___lam__0(v_xs_529_, v_range_530_);
lean_dec(v_range_530_);
lean_dec_ref(v_xs_529_);
return v_res_531_;
}
}
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__7___lam__0(lean_object* v_xs_534_, lean_object* v_range_535_){
_start:
{
lean_object* v___x_536_; lean_object* v___x_537_; uint8_t v___x_538_; 
v___x_536_ = lean_unsigned_to_nat(0u);
v___x_537_ = l_ByteSlice_size(v_xs_534_);
v___x_538_ = lean_nat_dec_le(v_range_535_, v___x_537_);
if (v___x_538_ == 0)
{
lean_object* v___x_539_; 
lean_dec(v_range_535_);
v___x_539_ = l_ByteSlice_slice(v_xs_534_, v___x_536_, v___x_537_);
return v___x_539_;
}
else
{
lean_object* v___x_540_; 
lean_dec(v___x_537_);
v___x_540_ = l_ByteSlice_slice(v_xs_534_, v___x_536_, v_range_535_);
return v___x_540_;
}
}
}
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__7___lam__0___boxed(lean_object* v_xs_541_, lean_object* v_range_542_){
_start:
{
lean_object* v_res_543_; 
v_res_543_ = l_instSliceableByteSliceNat__7___lam__0(v_xs_541_, v_range_542_);
lean_dec_ref(v_xs_541_);
return v_res_543_;
}
}
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__8___lam__0(lean_object* v_xs_546_, lean_object* v_x_547_){
_start:
{
lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; 
v___x_548_ = lean_unsigned_to_nat(0u);
v___x_549_ = l_ByteSlice_size(v_xs_546_);
v___x_550_ = l_ByteSlice_slice(v_xs_546_, v___x_548_, v___x_549_);
return v___x_550_;
}
}
LEAN_EXPORT lean_object* l_instSliceableByteSliceNat__8___lam__0___boxed(lean_object* v_xs_551_, lean_object* v_x_552_){
_start:
{
lean_object* v_res_553_; 
v_res_553_ = l_instSliceableByteSliceNat__8___lam__0(v_xs_551_, v_x_552_);
lean_dec_ref(v_xs_551_);
return v_res_553_;
}
}
lean_object* runtime_initialize_Init_Data_ByteArray_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Slice_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Slice_Notation(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Nat(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Data_ByteSlice(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_ByteArray_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Slice_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Slice_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Data_ByteSlice(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_ByteArray_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Slice_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Slice_Notation(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Nat(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Data_ByteSlice(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_ByteArray_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Slice_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Slice_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_ByteSlice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Data_ByteSlice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Data_ByteSlice(builtin);
}
#ifdef __cplusplus
}
#endif
