// Lean compiler output
// Module: Lean.Expr
// Imports: public import Init.Data.Hashable public import Init.System.IO public import Lean.Data.LBool public import Lean.Level import Init.Omega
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
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint64_t l_Lean_Level_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint32_t lean_uint64_to_uint32(uint64_t);
uint8_t l_Lean_Level_hasMVar(lean_object*);
uint8_t l_Lean_Level_hasParam(lean_object*);
uint64_t lean_uint64_add(uint64_t, uint64_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_uint64_to_nat(uint64_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_land(uint64_t, uint64_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
uint32_t lean_uint32_add(uint32_t, uint32_t);
uint8_t lean_uint64_to_uint8(uint64_t);
uint32_t lean_uint8_to_uint32(uint8_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* lean_uint32_to_nat(uint32_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint32_t lean_uint32_mix_hash(uint32_t, uint32_t);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint64_t lean_string_hash(lean_object*);
uint64_t lean_byte_array_hash(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_KVMap_insert(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_sub(uint64_t, uint64_t);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_uint8_to_nat(uint8_t);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_nat_abs(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
uint8_t lean_byte_array_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Name_reprPrec(lean_object*, lean_object*);
lean_object* l_Lean_instReprLevel_repr(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_Bool_repr___redArg(uint8_t);
lean_object* l_String_quote(lean_object*);
lean_object* l_ByteArray_quote(lean_object*);
lean_object* l_Lean_instReprKVMap_repr___redArg(lean_object*);
size_t lean_usize_sub(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_KVMap_size(lean_object*);
uint8_t l_Lean_KVMap_getBool(lean_object*, lean_object*, uint8_t);
uint64_t lean_uint32_to_uint64(uint32_t);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_uint32_dec_lt(uint32_t, uint32_t);
lean_object* l_Lean_mkFreshId___redArg(lean_object*, lean_object*);
lean_object* l_Lean_KVMap_find(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object*, lean_object*);
lean_object* l_Std_TreeSet_ofList___redArg(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t lean_sarray_dec_eq(lean_object*, lean_object*);
lean_object* l_Std_TreeSet_ofArray___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_KVMap_empty;
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_ptrEqList___redArg(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Lean_Name_reprPrec___boxed(lean_object*, lean_object*);
lean_object* l_UInt64_decEq___boxed(lean_object*, lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_natVal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_natVal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_strVal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_strVal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_byteArrayVal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_byteArrayVal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_instInhabitedLiteral_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_instInhabitedLiteral_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedLiteral_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedLiteral_default = (const lean_object*)&l_Lean_instInhabitedLiteral_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedLiteral = (const lean_object*)&l_Lean_instInhabitedLiteral_default___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_instBEqLiteral_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqLiteral_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqLiteral___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqLiteral_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqLiteral___closed__0 = (const lean_object*)&l_Lean_instBEqLiteral___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqLiteral = (const lean_object*)&l_Lean_instBEqLiteral___closed__0_value;
static const lean_string_object l_Lean_instReprLiteral_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Literal.natVal"};
static const lean_object* l_Lean_instReprLiteral_repr___closed__0 = (const lean_object*)&l_Lean_instReprLiteral_repr___closed__0_value;
static const lean_ctor_object l_Lean_instReprLiteral_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLiteral_repr___closed__0_value)}};
static const lean_object* l_Lean_instReprLiteral_repr___closed__1 = (const lean_object*)&l_Lean_instReprLiteral_repr___closed__1_value;
static const lean_ctor_object l_Lean_instReprLiteral_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprLiteral_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprLiteral_repr___closed__2 = (const lean_object*)&l_Lean_instReprLiteral_repr___closed__2_value;
static lean_once_cell_t l_Lean_instReprLiteral_repr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprLiteral_repr___closed__3;
static lean_once_cell_t l_Lean_instReprLiteral_repr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprLiteral_repr___closed__4;
static const lean_string_object l_Lean_instReprLiteral_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Literal.strVal"};
static const lean_object* l_Lean_instReprLiteral_repr___closed__5 = (const lean_object*)&l_Lean_instReprLiteral_repr___closed__5_value;
static const lean_ctor_object l_Lean_instReprLiteral_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLiteral_repr___closed__5_value)}};
static const lean_object* l_Lean_instReprLiteral_repr___closed__6 = (const lean_object*)&l_Lean_instReprLiteral_repr___closed__6_value;
static const lean_ctor_object l_Lean_instReprLiteral_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprLiteral_repr___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprLiteral_repr___closed__7 = (const lean_object*)&l_Lean_instReprLiteral_repr___closed__7_value;
static const lean_string_object l_Lean_instReprLiteral_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.Literal.byteArrayVal"};
static const lean_object* l_Lean_instReprLiteral_repr___closed__8 = (const lean_object*)&l_Lean_instReprLiteral_repr___closed__8_value;
static const lean_ctor_object l_Lean_instReprLiteral_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLiteral_repr___closed__8_value)}};
static const lean_object* l_Lean_instReprLiteral_repr___closed__9 = (const lean_object*)&l_Lean_instReprLiteral_repr___closed__9_value;
static const lean_ctor_object l_Lean_instReprLiteral_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprLiteral_repr___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprLiteral_repr___closed__10 = (const lean_object*)&l_Lean_instReprLiteral_repr___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_instReprLiteral_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprLiteral_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprLiteral___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprLiteral_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprLiteral___closed__0 = (const lean_object*)&l_Lean_instReprLiteral___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprLiteral = (const lean_object*)&l_Lean_instReprLiteral___closed__0_value;
uint64_t lean_nat_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_natHash___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Lean_Literal_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_instHashableLiteral___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Literal_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instHashableLiteral___closed__0 = (const lean_object*)&l_Lean_instHashableLiteral___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instHashableLiteral = (const lean_object*)&l_Lean_instHashableLiteral___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Literal_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_lt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instLTLiteral;
LEAN_EXPORT uint8_t l_Lean_instDecidableLtLiteral(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instDecidableLtLiteral___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_default_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_default_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_default_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_default_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_implicit_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_implicit_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_implicit_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_implicit_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_strictImplicit_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_strictImplicit_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_strictImplicit_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_strictImplicit_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_instImplicit_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_instImplicit_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_instImplicit_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_instImplicit_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instInhabitedBinderInfo_default;
LEAN_EXPORT uint8_t l_Lean_instInhabitedBinderInfo;
LEAN_EXPORT uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_instBEqBinderInfo_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqBinderInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqBinderInfo_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqBinderInfo___closed__0 = (const lean_object*)&l_Lean_instBEqBinderInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqBinderInfo = (const lean_object*)&l_Lean_instBEqBinderInfo___closed__0_value;
static const lean_string_object l_Lean_instReprBinderInfo_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.BinderInfo.default"};
static const lean_object* l_Lean_instReprBinderInfo_repr___closed__0 = (const lean_object*)&l_Lean_instReprBinderInfo_repr___closed__0_value;
static const lean_ctor_object l_Lean_instReprBinderInfo_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprBinderInfo_repr___closed__0_value)}};
static const lean_object* l_Lean_instReprBinderInfo_repr___closed__1 = (const lean_object*)&l_Lean_instReprBinderInfo_repr___closed__1_value;
static const lean_string_object l_Lean_instReprBinderInfo_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.BinderInfo.implicit"};
static const lean_object* l_Lean_instReprBinderInfo_repr___closed__2 = (const lean_object*)&l_Lean_instReprBinderInfo_repr___closed__2_value;
static const lean_ctor_object l_Lean_instReprBinderInfo_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprBinderInfo_repr___closed__2_value)}};
static const lean_object* l_Lean_instReprBinderInfo_repr___closed__3 = (const lean_object*)&l_Lean_instReprBinderInfo_repr___closed__3_value;
static const lean_string_object l_Lean_instReprBinderInfo_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.BinderInfo.strictImplicit"};
static const lean_object* l_Lean_instReprBinderInfo_repr___closed__4 = (const lean_object*)&l_Lean_instReprBinderInfo_repr___closed__4_value;
static const lean_ctor_object l_Lean_instReprBinderInfo_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprBinderInfo_repr___closed__4_value)}};
static const lean_object* l_Lean_instReprBinderInfo_repr___closed__5 = (const lean_object*)&l_Lean_instReprBinderInfo_repr___closed__5_value;
static const lean_string_object l_Lean_instReprBinderInfo_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.BinderInfo.instImplicit"};
static const lean_object* l_Lean_instReprBinderInfo_repr___closed__6 = (const lean_object*)&l_Lean_instReprBinderInfo_repr___closed__6_value;
static const lean_ctor_object l_Lean_instReprBinderInfo_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprBinderInfo_repr___closed__6_value)}};
static const lean_object* l_Lean_instReprBinderInfo_repr___closed__7 = (const lean_object*)&l_Lean_instReprBinderInfo_repr___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_instReprBinderInfo_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprBinderInfo_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprBinderInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprBinderInfo_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprBinderInfo___closed__0 = (const lean_object*)&l_Lean_instReprBinderInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprBinderInfo = (const lean_object*)&l_Lean_instReprBinderInfo___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_BinderInfo_hash(uint8_t);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_hash___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isExplicit(uint8_t);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isExplicit___boxed(lean_object*);
static const lean_closure_object l_Lean_instHashableBinderInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_BinderInfo_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instHashableBinderInfo___closed__0 = (const lean_object*)&l_Lean_instHashableBinderInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instHashableBinderInfo = (const lean_object*)&l_Lean_instHashableBinderInfo___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isInstImplicit(uint8_t);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isInstImplicit___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isImplicit(uint8_t);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isImplicit___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isStrictImplicit(uint8_t);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isStrictImplicit___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MData_empty;
LEAN_EXPORT uint64_t l_Lean_instInhabitedData__1___aux__1;
LEAN_EXPORT uint64_t l_Lean_instInhabitedData__1;
LEAN_EXPORT uint32_t l_Lean_Expr_Data_hash(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_instBEqData__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_UInt64_decEq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqData__1___closed__0 = (const lean_object*)&l_Lean_instBEqData__1___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqData__1 = (const lean_object*)&l_Lean_instBEqData__1___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Expr_Data_approxDepth(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Expr_Data_approxDepth___boxed(lean_object*);
LEAN_EXPORT uint32_t l_Lean_Expr_Data_looseBVarRange(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Expr_Data_looseBVarRange___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasFVar(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasFVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasExprMVar(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasExprMVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasLevelMVar(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasLevelMVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasLevelParam(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasLevelParam___boxed(lean_object*);
uint64_t lean_uint8_to_uint64(uint8_t);
LEAN_EXPORT lean_object* l_Lean_BinderInfo_toUInt64___boxed(lean_object*);
uint64_t lean_expr_mk_data(uint32_t, lean_object*, uint32_t, uint8_t, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_mkData___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t lean_expr_mk_app_data(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Lean_Expr_mkAppData___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Expr_mkDataForBinder(uint32_t, lean_object*, uint32_t, uint8_t, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_mkDataForBinder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Expr_mkDataForLet(uint32_t, lean_object*, uint32_t, uint8_t, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_mkDataForLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_instReprData__1___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = " (hasLevelMVar := "};
static const lean_object* l_Lean_instReprData__1___lam__0___closed__0 = (const lean_object*)&l_Lean_instReprData__1___lam__0___closed__0_value;
static const lean_string_object l_Lean_instReprData__1___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_instReprData__1___lam__0___closed__1 = (const lean_object*)&l_Lean_instReprData__1___lam__0___closed__1_value;
static const lean_string_object l_Lean_instReprData__1___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_instReprData__1___lam__0___closed__2 = (const lean_object*)&l_Lean_instReprData__1___lam__0___closed__2_value;
static const lean_string_object l_Lean_instReprData__1___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = " (hasExprMVar := "};
static const lean_object* l_Lean_instReprData__1___lam__0___closed__3 = (const lean_object*)&l_Lean_instReprData__1___lam__0___closed__3_value;
static const lean_string_object l_Lean_instReprData__1___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = " (hasFVar := "};
static const lean_object* l_Lean_instReprData__1___lam__0___closed__4 = (const lean_object*)&l_Lean_instReprData__1___lam__0___closed__4_value;
static const lean_string_object l_Lean_instReprData__1___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = " (approxDepth := "};
static const lean_object* l_Lean_instReprData__1___lam__0___closed__5 = (const lean_object*)&l_Lean_instReprData__1___lam__0___closed__5_value;
static const lean_string_object l_Lean_instReprData__1___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Expr.mkData "};
static const lean_object* l_Lean_instReprData__1___lam__0___closed__6 = (const lean_object*)&l_Lean_instReprData__1___lam__0___closed__6_value;
static const lean_string_object l_Lean_instReprData__1___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = " (looseBVarRange := "};
static const lean_object* l_Lean_instReprData__1___lam__0___closed__7 = (const lean_object*)&l_Lean_instReprData__1___lam__0___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_instReprData__1___lam__0(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprData__1___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprData__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprData__1___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprData__1___closed__0 = (const lean_object*)&l_Lean_instReprData__1___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprData__1 = (const lean_object*)&l_Lean_instReprData__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarId_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarId;
LEAN_EXPORT uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqFVarId_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqFVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqFVarId_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqFVarId___closed__0 = (const lean_object*)&l_Lean_instBEqFVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqFVarId = (const lean_object*)&l_Lean_instBEqFVarId___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instHashableFVarId_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_instHashableFVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instHashableFVarId_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instHashableFVarId___closed__0 = (const lean_object*)&l_Lean_instHashableFVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instHashableFVarId = (const lean_object*)&l_Lean_instHashableFVarId___closed__0_value;
static const lean_closure_object l_Lean_instReprFVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_reprPrec___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprFVarId___closed__0 = (const lean_object*)&l_Lean_instReprFVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprFVarId = (const lean_object*)&l_Lean_instReprFVarId___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdSet___aux__1;
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdSet;
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdSet___aux__1;
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdSet;
static const lean_closure_object l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0 = (const lean_object*)&l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instSingletonFVarIdFVarIdSet___aux__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instSingletonFVarIdFVarIdSet___lam__0(lean_object*);
static const lean_closure_object l_Lean_instSingletonFVarIdFVarIdSet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instSingletonFVarIdFVarIdSet___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instSingletonFVarIdFVarIdSet___closed__0 = (const lean_object*)&l_Lean_instSingletonFVarIdFVarIdSet___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instSingletonFVarIdFVarIdSet = (const lean_object*)&l_Lean_instSingletonFVarIdFVarIdSet___closed__0_value;
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_union(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofList(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofList___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofArray(lean_object*);
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofArray___boxed(lean_object*);
static lean_once_cell_t l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0;
static lean_once_cell_t l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1;
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdHashSet___aux__1;
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdHashSet;
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdHashSet___aux__1;
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdHashSet;
LEAN_EXPORT lean_object* l_Lean_FVarIdMap_insert___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FVarIdMap_insert(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___aux__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___aux__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___aux__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___redArg();
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdMap___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdMap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdMap(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarId_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarId;
LEAN_EXPORT uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqMVarId_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqMVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqMVarId_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqMVarId___closed__0 = (const lean_object*)&l_Lean_instBEqMVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqMVarId = (const lean_object*)&l_Lean_instBEqMVarId___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instHashableMVarId_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_instHashableMVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instHashableMVarId_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instHashableMVarId___closed__0 = (const lean_object*)&l_Lean_instHashableMVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instHashableMVarId = (const lean_object*)&l_Lean_instHashableMVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprMVarId = (const lean_object*)&l_Lean_instReprFVarId___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdSet___aux__1;
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdSet;
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdSet___aux__1;
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdSet;
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_insert(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofList(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofList___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofArray(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofArray___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarIdMap_insert___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarIdMap_insert(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___aux__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___aux__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___aux__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___redArg();
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdMap___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdMap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdMap(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_bvar_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_bvar_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_fvar_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_fvar_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mvar_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mvar_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_sort_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_sort_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_const_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_const_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_app_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_app_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_lam_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_lam_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallE_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallE_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_letE_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_letE_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_lit_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_lit_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mdata_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mdata_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_proj_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_proj_elim(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t lean_expr_data(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_data___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_casesOn___override___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_casesOn___override(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_bvar___override(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_fvar___override(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mvar___override(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_sort___override(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_lam___override___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_forallE___override___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_letE___override___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_lit___override(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Expr_const___override_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Expr_const___override_spec__5___boxed(lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Expr_const___override_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Expr_const___override_spec__6___boxed(lean_object*);
LEAN_EXPORT uint64_t l_List_foldl___at___00Lean_Expr_const___override_spec__4(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Expr_const___override_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0(lean_object*, lean_object*);
static const lean_string_object l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__0 = (const lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__0_value)}};
static const lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__1 = (const lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__1_value;
static const lean_string_object l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__2 = (const lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__2_value;
static const lean_string_object l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__3 = (const lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__3_value;
static const lean_ctor_object l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__3_value)}};
static const lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__4 = (const lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__4_value;
static const lean_ctor_object l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__5 = (const lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__5_value;
static const lean_string_object l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__6 = (const lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__6_value;
static lean_once_cell_t l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7;
static lean_once_cell_t l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8;
static const lean_ctor_object l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__2_value)}};
static const lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__9 = (const lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__9_value;
static const lean_ctor_object l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__6_value)}};
static const lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__10 = (const lean_object*)&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__10_value;
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg(lean_object*);
static const lean_string_object l_Lean_instReprExpr_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Expr.bvar"};
static const lean_object* l_Lean_instReprExpr_repr___closed__0 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__0_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__0_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__1 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__1_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__2 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__2_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Expr.fvar"};
static const lean_object* l_Lean_instReprExpr_repr___closed__3 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__3_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__3_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__4 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__4_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__5 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__5_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Expr.mvar"};
static const lean_object* l_Lean_instReprExpr_repr___closed__6 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__6_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__6_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__7 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__7_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__7_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__8 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__8_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Expr.sort"};
static const lean_object* l_Lean_instReprExpr_repr___closed__9 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__9_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__9_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__10 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__10_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__10_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__11 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__11_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Lean.Expr.const"};
static const lean_object* l_Lean_instReprExpr_repr___closed__12 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__12_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__12_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__13 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__13_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__13_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__14 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__14_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.Expr.app"};
static const lean_object* l_Lean_instReprExpr_repr___closed__15 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__15_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__15_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__16 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__16_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__16_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__17 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__17_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.Expr.lam"};
static const lean_object* l_Lean_instReprExpr_repr___closed__18 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__18_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__18_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__19 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__19_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__19_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__20 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__20_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Expr.forallE"};
static const lean_object* l_Lean_instReprExpr_repr___closed__21 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__21_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__21_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__22 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__22_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__22_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__23 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__23_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Expr.letE"};
static const lean_object* l_Lean_instReprExpr_repr___closed__24 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__24_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__24_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__25 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__25_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__25_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__26 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__26_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.Expr.lit"};
static const lean_object* l_Lean_instReprExpr_repr___closed__27 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__27_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__27_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__28 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__28_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__28_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__29 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__29_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Lean.Expr.mdata"};
static const lean_object* l_Lean_instReprExpr_repr___closed__30 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__30_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__30_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__31 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__31_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__31_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__32 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__32_value;
static const lean_string_object l_Lean_instReprExpr_repr___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Expr.proj"};
static const lean_object* l_Lean_instReprExpr_repr___closed__33 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__33_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__33_value)}};
static const lean_object* l_Lean_instReprExpr_repr___closed__34 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__34_value;
static const lean_ctor_object l_Lean_instReprExpr_repr___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprExpr_repr___closed__34_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprExpr_repr___closed__35 = (const lean_object*)&l_Lean_instReprExpr_repr___closed__35_value;
LEAN_EXPORT lean_object* l_Lean_instReprExpr_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprExpr_repr___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprExpr_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprExpr___closed__0 = (const lean_object*)&l_Lean_instReprExpr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprExpr = (const lean_object*)&l_Lean_instReprExpr___closed__0_value;
static const lean_string_object l_Lean_instInhabitedExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_instInhabitedExpr___closed__0 = (const lean_object*)&l_Lean_instInhabitedExpr___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instInhabitedExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_instInhabitedExpr___closed__1 = (const lean_object*)&l_Lean_instInhabitedExpr___closed__1_value;
static lean_once_cell_t l_Lean_instInhabitedExpr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedExpr___closed__2;
LEAN_EXPORT lean_object* l_Lean_instInhabitedExpr;
static const lean_string_object l_Lean_Expr_ctorName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "bvar"};
static const lean_object* l_Lean_Expr_ctorName___closed__0 = (const lean_object*)&l_Lean_Expr_ctorName___closed__0_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "fvar"};
static const lean_object* l_Lean_Expr_ctorName___closed__1 = (const lean_object*)&l_Lean_Expr_ctorName___closed__1_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "mvar"};
static const lean_object* l_Lean_Expr_ctorName___closed__2 = (const lean_object*)&l_Lean_Expr_ctorName___closed__2_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "sort"};
static const lean_object* l_Lean_Expr_ctorName___closed__3 = (const lean_object*)&l_Lean_Expr_ctorName___closed__3_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "const"};
static const lean_object* l_Lean_Expr_ctorName___closed__4 = (const lean_object*)&l_Lean_Expr_ctorName___closed__4_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_Lean_Expr_ctorName___closed__5 = (const lean_object*)&l_Lean_Expr_ctorName___closed__5_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lam"};
static const lean_object* l_Lean_Expr_ctorName___closed__6 = (const lean_object*)&l_Lean_Expr_ctorName___closed__6_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "forallE"};
static const lean_object* l_Lean_Expr_ctorName___closed__7 = (const lean_object*)&l_Lean_Expr_ctorName___closed__7_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "letE"};
static const lean_object* l_Lean_Expr_ctorName___closed__8 = (const lean_object*)&l_Lean_Expr_ctorName___closed__8_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lit"};
static const lean_object* l_Lean_Expr_ctorName___closed__9 = (const lean_object*)&l_Lean_Expr_ctorName___closed__9_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "mdata"};
static const lean_object* l_Lean_Expr_ctorName___closed__10 = (const lean_object*)&l_Lean_Expr_ctorName___closed__10_value;
static const lean_string_object l_Lean_Expr_ctorName___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "proj"};
static const lean_object* l_Lean_Expr_ctorName___closed__11 = (const lean_object*)&l_Lean_Expr_ctorName___closed__11_value;
LEAN_EXPORT lean_object* l_Lean_Expr_ctorName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_ctorName___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Lean_Expr_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Expr_instHashable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Expr_instHashable___closed__0 = (const lean_object*)&l_Lean_Expr_instHashable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Expr_instHashable = (const lean_object*)&l_Lean_Expr_instHashable___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Expr_hasFVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasFVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasExprMVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasLevelMVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelMVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasMVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasMVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasLevelParam(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelParam___boxed(lean_object*);
LEAN_EXPORT uint32_t l_Lean_Expr_approxDepth(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_approxDepth___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarRange(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarRange___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_binderInfo(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_binderInfo___boxed(lean_object*);
LEAN_EXPORT uint64_t lean_expr_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hashEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_expr_has_fvar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasFVarEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_expr_has_expr_mvar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasExprMVarEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_expr_has_level_mvar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelMVarEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_expr_has_level_param(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelParamEx___boxed(lean_object*);
LEAN_EXPORT uint32_t lean_expr_loose_bvar_range(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarRangeEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_expr_binder_info(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_binderInfoEx___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkConst(lean_object*, lean_object*);
static const lean_string_object l_Lean_Literal_type___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Literal_type___closed__0 = (const lean_object*)&l_Lean_Literal_type___closed__0_value;
static const lean_ctor_object l_Lean_Literal_type___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Literal_type___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_Literal_type___closed__1 = (const lean_object*)&l_Lean_Literal_type___closed__1_value;
static lean_once_cell_t l_Lean_Literal_type___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Literal_type___closed__2;
static const lean_string_object l_Lean_Literal_type___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "String"};
static const lean_object* l_Lean_Literal_type___closed__3 = (const lean_object*)&l_Lean_Literal_type___closed__3_value;
static const lean_ctor_object l_Lean_Literal_type___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Literal_type___closed__3_value),LEAN_SCALAR_PTR_LITERAL(6, 130, 56, 8, 41, 104, 134, 43)}};
static const lean_object* l_Lean_Literal_type___closed__4 = (const lean_object*)&l_Lean_Literal_type___closed__4_value;
static lean_once_cell_t l_Lean_Literal_type___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Literal_type___closed__5;
static const lean_string_object l_Lean_Literal_type___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ByteArray"};
static const lean_object* l_Lean_Literal_type___closed__6 = (const lean_object*)&l_Lean_Literal_type___closed__6_value;
static const lean_ctor_object l_Lean_Literal_type___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Literal_type___closed__6_value),LEAN_SCALAR_PTR_LITERAL(16, 14, 5, 86, 33, 2, 113, 205)}};
static const lean_object* l_Lean_Literal_type___closed__7 = (const lean_object*)&l_Lean_Literal_type___closed__7_value;
static lean_once_cell_t l_Lean_Literal_type___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Literal_type___closed__8;
LEAN_EXPORT lean_object* l_Lean_Literal_type(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_type___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_lit_type(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_typeEx___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkBVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkSort(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMData(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkProj(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkLambda___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkSimpleThunkType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Lean_mkSimpleThunkType___closed__0 = (const lean_object*)&l_Lean_mkSimpleThunkType___closed__0_value;
static const lean_ctor_object l_Lean_mkSimpleThunkType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkSimpleThunkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(168, 60, 211, 188, 58, 220, 100, 184)}};
static const lean_object* l_Lean_mkSimpleThunkType___closed__1 = (const lean_object*)&l_Lean_mkSimpleThunkType___closed__1_value;
static const lean_string_object l_Lean_mkSimpleThunkType___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Unit"};
static const lean_object* l_Lean_mkSimpleThunkType___closed__2 = (const lean_object*)&l_Lean_mkSimpleThunkType___closed__2_value;
static const lean_ctor_object l_Lean_mkSimpleThunkType___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkSimpleThunkType___closed__2_value),LEAN_SCALAR_PTR_LITERAL(230, 84, 106, 234, 91, 210, 120, 136)}};
static const lean_object* l_Lean_mkSimpleThunkType___closed__3 = (const lean_object*)&l_Lean_mkSimpleThunkType___closed__3_value;
static lean_once_cell_t l_Lean_mkSimpleThunkType___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkSimpleThunkType___closed__4;
LEAN_EXPORT lean_object* l_Lean_mkSimpleThunkType(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkSimpleThunk(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkLet(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkHave(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkApp10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkRawNatLit(lean_object*);
static const lean_string_object l_Lean_mkInstOfNatNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "instOfNatNat"};
static const lean_object* l_Lean_mkInstOfNatNat___closed__0 = (const lean_object*)&l_Lean_mkInstOfNatNat___closed__0_value;
static const lean_ctor_object l_Lean_mkInstOfNatNat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkInstOfNatNat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(217, 8, 172, 44, 179, 254, 147, 95)}};
static const lean_object* l_Lean_mkInstOfNatNat___closed__1 = (const lean_object*)&l_Lean_mkInstOfNatNat___closed__1_value;
static lean_once_cell_t l_Lean_mkInstOfNatNat___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkInstOfNatNat___closed__2;
LEAN_EXPORT lean_object* l_Lean_mkInstOfNatNat(lean_object*);
static const lean_string_object l_Lean_mkNatLitCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l_Lean_mkNatLitCore___closed__0 = (const lean_object*)&l_Lean_mkNatLitCore___closed__0_value;
static const lean_string_object l_Lean_mkNatLitCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_mkNatLitCore___closed__1 = (const lean_object*)&l_Lean_mkNatLitCore___closed__1_value;
static const lean_ctor_object l_Lean_mkNatLitCore___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkNatLitCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l_Lean_mkNatLitCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkNatLitCore___closed__2_value_aux_0),((lean_object*)&l_Lean_mkNatLitCore___closed__1_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l_Lean_mkNatLitCore___closed__2 = (const lean_object*)&l_Lean_mkNatLitCore___closed__2_value;
static const lean_ctor_object l_Lean_mkNatLitCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_mkNatLitCore___closed__3 = (const lean_object*)&l_Lean_mkNatLitCore___closed__3_value;
static lean_once_cell_t l_Lean_mkNatLitCore___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkNatLitCore___closed__4;
LEAN_EXPORT lean_object* l_Lean_mkNatLitCore(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkNatLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkStrLit(lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_bvar(lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_fvar(lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_sort(lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_const(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_app(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_lambda(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkLambdaEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_forall(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkForallEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_let(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkLetEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_lit(lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_mdata(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_expr_mk_proj(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAppN___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_mkAppRangeAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_mkAppRangeAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAppRange(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAppRange___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAppRev(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAppRev___boxed(lean_object*, lean_object*);
lean_object* lean_expr_dbg_to_string(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_dbgToString___boxed(lean_object*);
uint8_t lean_expr_quick_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_quickLt___boxed(lean_object*, lean_object*);
uint8_t lean_expr_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_lt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_quickComp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_quickComp___boxed(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_eqv___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Expr_instBEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_eqv___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Expr_instBEq___closed__0 = (const lean_object*)&l_Lean_Expr_instBEq___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Expr_instBEq = (const lean_object*)&l_Lean_Expr_instBEq___closed__0_value;
uint8_t lean_expr_equal(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_equal___boxed(lean_object*, lean_object*);
uint8_t lean_expr_eqv_budgeted(lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Expr_eqvBudgeted___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_equal_budgeted(lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Expr_equalBudgeted___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isSort(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isSort___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isType(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isType___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isType0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isType0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isProp(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isProp___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isBVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isBVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isMVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isMVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isFVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isFVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isApp(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isApp___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isProj(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isProj___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isConst(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isConst___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isConstOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isFVarOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isFVarOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isForall(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isForall___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isLambda(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isLambda___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isBinding(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isBinding___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isLet(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isLet___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isHave(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isHave___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_expr_is_have(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isHaveEx___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isMData(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isMData___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isLit___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_appFn_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Expr_appFn_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Lean.Expr"};
static const lean_object* l_Lean_Expr_appFn_x21___closed__0 = (const lean_object*)&l_Lean_Expr_appFn_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_appFn_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Lean.Expr.appFn!"};
static const lean_object* l_Lean_Expr_appFn_x21___closed__1 = (const lean_object*)&l_Lean_Expr_appFn_x21___closed__1_value;
static const lean_string_object l_Lean_Expr_appFn_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "application expected"};
static const lean_object* l_Lean_Expr_appFn_x21___closed__2 = (const lean_object*)&l_Lean_Expr_appFn_x21___closed__2_value;
static lean_once_cell_t l_Lean_Expr_appFn_x21___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_appFn_x21___closed__3;
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_appArg_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Expr.appArg!"};
static const lean_object* l_Lean_Expr_appArg_x21___closed__0 = (const lean_object*)&l_Lean_Expr_appArg_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_appArg_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_appArg_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_appFn_x21_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Expr.appFn!'"};
static const lean_object* l_Lean_Expr_appFn_x21_x27___closed__0 = (const lean_object*)&l_Lean_Expr_appFn_x21_x27___closed__0_value;
static lean_once_cell_t l_Lean_Expr_appFn_x21_x27___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_appFn_x21_x27___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21_x27(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21_x27___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_appArg_x21_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.Expr.appArg!'"};
static const lean_object* l_Lean_Expr_appArg_x21_x27___closed__0 = (const lean_object*)&l_Lean_Expr_appArg_x21_x27___closed__0_value;
static lean_once_cell_t l_Lean_Expr_appArg_x21_x27___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_appArg_x21_x27___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21_x27(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21_x27___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appArg___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appArg___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFn___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFn___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFn___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_sortLevel_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Expr_sortLevel_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Expr.sortLevel!"};
static const lean_object* l_Lean_Expr_sortLevel_x21___closed__0 = (const lean_object*)&l_Lean_Expr_sortLevel_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_sortLevel_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "sort expected"};
static const lean_object* l_Lean_Expr_sortLevel_x21___closed__1 = (const lean_object*)&l_Lean_Expr_sortLevel_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_sortLevel_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_sortLevel_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_sortLevel_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_sortLevel_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_litValue_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Expr_litValue_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Expr.litValue!"};
static const lean_object* l_Lean_Expr_litValue_x21___closed__0 = (const lean_object*)&l_Lean_Expr_litValue_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_litValue_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "literal expected"};
static const lean_object* l_Lean_Expr_litValue_x21___closed__1 = (const lean_object*)&l_Lean_Expr_litValue_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_litValue_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_litValue_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_litValue_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_litValue_x21___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isRawNatLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isRawNatLit___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_rawNatLit_x3f(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isStringLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isStringLit___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isByteArrayLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isByteArrayLit___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_isCharLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Char"};
static const lean_object* l_Lean_Expr_isCharLit___closed__0 = (const lean_object*)&l_Lean_Expr_isCharLit___closed__0_value;
static const lean_ctor_object l_Lean_Expr_isCharLit___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isCharLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 67, 155, 167, 151, 71, 146, 196)}};
static const lean_ctor_object l_Lean_Expr_isCharLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_isCharLit___closed__1_value_aux_0),((lean_object*)&l_Lean_mkNatLitCore___closed__1_value),LEAN_SCALAR_PTR_LITERAL(27, 51, 10, 169, 25, 67, 44, 251)}};
static const lean_object* l_Lean_Expr_isCharLit___closed__1 = (const lean_object*)&l_Lean_Expr_isCharLit___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isCharLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isCharLit___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_constName_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Expr_constName_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Expr.constName!"};
static const lean_object* l_Lean_Expr_constName_x21___closed__0 = (const lean_object*)&l_Lean_Expr_constName_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_constName_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "constant expected"};
static const lean_object* l_Lean_Expr_constName_x21___closed__1 = (const lean_object*)&l_Lean_Expr_constName_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_constName_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_constName_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_constName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_constName___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_constLevels_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Expr_constLevels_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Expr.constLevels!"};
static const lean_object* l_Lean_Expr_constLevels_x21___closed__0 = (const lean_object*)&l_Lean_Expr_constLevels_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_constLevels_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_constLevels_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_constLevels_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_bvarIdx_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Expr_bvarIdx_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.Expr.bvarIdx!"};
static const lean_object* l_Lean_Expr_bvarIdx_x21___closed__0 = (const lean_object*)&l_Lean_Expr_bvarIdx_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_bvarIdx_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "bvar expected"};
static const lean_object* l_Lean_Expr_bvarIdx_x21___closed__1 = (const lean_object*)&l_Lean_Expr_bvarIdx_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_bvarIdx_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_bvarIdx_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_bvarIdx_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_bvarIdx_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_fvarId_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Expr_fvarId_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Expr.fvarId!"};
static const lean_object* l_Lean_Expr_fvarId_x21___closed__0 = (const lean_object*)&l_Lean_Expr_fvarId_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_fvarId_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fvar expected"};
static const lean_object* l_Lean_Expr_fvarId_x21___closed__1 = (const lean_object*)&l_Lean_Expr_fvarId_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_fvarId_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_fvarId_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_mvarId_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Expr_mvarId_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Expr.mvarId!"};
static const lean_object* l_Lean_Expr_mvarId_x21___closed__0 = (const lean_object*)&l_Lean_Expr_mvarId_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_mvarId_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "mvar expected"};
static const lean_object* l_Lean_Expr_mvarId_x21___closed__1 = (const lean_object*)&l_Lean_Expr_mvarId_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_mvarId_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_mvarId_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mvarId_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_bindingName_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Expr.bindingName!"};
static const lean_object* l_Lean_Expr_bindingName_x21___closed__0 = (const lean_object*)&l_Lean_Expr_bindingName_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_bindingName_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "binding expected"};
static const lean_object* l_Lean_Expr_bindingName_x21___closed__1 = (const lean_object*)&l_Lean_Expr_bindingName_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_bindingName_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_bindingName_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_bindingName_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_bindingName_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_bindingDomain_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Expr.bindingDomain!"};
static const lean_object* l_Lean_Expr_bindingDomain_x21___closed__0 = (const lean_object*)&l_Lean_Expr_bindingDomain_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_bindingDomain_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_bindingDomain_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_bindingDomain_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_bindingBody_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Expr.bindingBody!"};
static const lean_object* l_Lean_Expr_bindingBody_x21___closed__0 = (const lean_object*)&l_Lean_Expr_bindingBody_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_bindingBody_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_bindingBody_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_bindingBody_x21___boxed(lean_object*);
LEAN_EXPORT uint8_t l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_bindingInfo_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Expr.bindingInfo!"};
static const lean_object* l_Lean_Expr_bindingInfo_x21___closed__0 = (const lean_object*)&l_Lean_Expr_bindingInfo_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_bindingInfo_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_bindingInfo_x21___closed__1;
LEAN_EXPORT uint8_t l_Lean_Expr_bindingInfo_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_bindingInfo_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallName___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallName___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallName___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_forallInfo___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallInfo___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_forallInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_forallInfo___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_letName_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.Expr.letName!"};
static const lean_object* l_Lean_Expr_letName_x21___closed__0 = (const lean_object*)&l_Lean_Expr_letName_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_letName_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "let expression expected"};
static const lean_object* l_Lean_Expr_letName_x21___closed__1 = (const lean_object*)&l_Lean_Expr_letName_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_letName_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_letName_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_letName_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_letName_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_letType_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.Expr.letType!"};
static const lean_object* l_Lean_Expr_letType_x21___closed__0 = (const lean_object*)&l_Lean_Expr_letType_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_letType_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_letType_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_letType_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_letType_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_letValue_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Expr.letValue!"};
static const lean_object* l_Lean_Expr_letValue_x21___closed__0 = (const lean_object*)&l_Lean_Expr_letValue_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_letValue_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_letValue_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_letValue_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_letValue_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_letBody_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.Expr.letBody!"};
static const lean_object* l_Lean_Expr_letBody_x21___closed__0 = (const lean_object*)&l_Lean_Expr_letBody_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_letBody_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_letBody_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_letBody_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_letBody_x21___boxed(lean_object*);
LEAN_EXPORT uint8_t l_panic___at___00Lean_Expr_letNondep_x21_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_letNondep_x21_spec__0___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_letNondep_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Expr.letNondep!"};
static const lean_object* l_Lean_Expr_letNondep_x21___closed__0 = (const lean_object*)&l_Lean_Expr_letNondep_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_letNondep_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_letNondep_x21___closed__1;
LEAN_EXPORT uint8_t l_Lean_Expr_letNondep_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_letNondep_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_consumeMData(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_consumeMData___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_mdataExpr_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Expr.mdataExpr!"};
static const lean_object* l_Lean_Expr_mdataExpr_x21___closed__0 = (const lean_object*)&l_Lean_Expr_mdataExpr_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_mdataExpr_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "mdata expression expected"};
static const lean_object* l_Lean_Expr_mdataExpr_x21___closed__1 = (const lean_object*)&l_Lean_Expr_mdataExpr_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_mdataExpr_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_mdataExpr_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_mdataExpr_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mdataExpr_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_projExpr_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Expr.projExpr!"};
static const lean_object* l_Lean_Expr_projExpr_x21___closed__0 = (const lean_object*)&l_Lean_Expr_projExpr_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_projExpr_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "proj expression expected"};
static const lean_object* l_Lean_Expr_projExpr_x21___closed__1 = (const lean_object*)&l_Lean_Expr_projExpr_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_projExpr_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_projExpr_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_projExpr_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_projExpr_x21___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_projIdx_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.Expr.projIdx!"};
static const lean_object* l_Lean_Expr_projIdx_x21___closed__0 = (const lean_object*)&l_Lean_Expr_projIdx_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_projIdx_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_projIdx_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_projIdx_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_projIdx_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBody(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBody___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBodyMaxDepth(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBodyMaxDepth___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBinderNames(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBinderNames___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadForalls(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadForalls___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn_x27(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn_x27___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isAppOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isAppOfArity___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isAppOfArity_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isAppOfArity_x27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs___boxed(lean_object*);
LEAN_EXPORT uint64_t l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs_x27(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs_x27___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppFn___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_Expr_getAppArgs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Expr_getAppArgs___closed__0 = (const lean_object*)&l_Lean_Expr_getAppArgs___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppRevArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppRevArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withApp___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withApp___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withApp(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withApp___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFnArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFnArgs___boxed(lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "_private.Lean.Expr.0.Lean.Expr.getAppArgsN.loop"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "too few arguments at"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__1_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(uint64_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Expr_getAppArgsN___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_getAppArgsN___closed__0;
static const lean_string_object l_Lean_Expr_getAppArgsN___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Expr.getAppArgsN"};
static const lean_object* l_Lean_Expr_getAppArgsN___closed__1 = (const lean_object*)&l_Lean_Expr_getAppArgsN___closed__1_value;
static lean_once_cell_t l_Lean_Expr_getAppArgsN___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_getAppArgsN___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgsN(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgsN___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppArgs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppArgs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_stripArgsN(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_stripArgsN___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppPrefix(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppPrefix___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Expr_traverseApp___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkAppN___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Expr_traverseApp___redArg___closed__0 = (const lean_object*)&l_Lean_Expr_traverseApp___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppRev___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppRev(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArgD(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArgD___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_getRevArg_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Expr.getRevArg!"};
static const lean_object* l_Lean_Expr_getRevArg_x21___closed__0 = (const lean_object*)&l_Lean_Expr_getRevArg_x21___closed__0_value;
static const lean_string_object l_Lean_Expr_getRevArg_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "invalid index"};
static const lean_object* l_Lean_Expr_getRevArg_x21___closed__1 = (const lean_object*)&l_Lean_Expr_getRevArg_x21___closed__1_value;
static lean_once_cell_t l_Lean_Expr_getRevArg_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_getRevArg_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_getRevArg_x21_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Expr.getRevArg!'"};
static const lean_object* l_Lean_Expr_getRevArg_x21_x27___closed__0 = (const lean_object*)&l_Lean_Expr_getRevArg_x21_x27___closed__0_value;
static lean_once_cell_t l_Lean_Expr_getRevArg_x21_x27___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_getRevArg_x21_x27___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21_x27(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21_x27___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21_x27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getArgD(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getArgD___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasLooseBVars___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isArrow(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isArrow___boxed(lean_object*);
uint8_t lean_expr_has_loose_bvar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasLooseBVar___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasLooseBVarInExplicitDomain(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_hasLooseBVarInExplicitDomain___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_lower_loose_bvars(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_lowerLooseBVars___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_lift_loose_bvars(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_liftLooseBVars___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_inferImplicit(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_inferImplicit___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_explicitToImplicit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallBinderInfos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallBinderInfos___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateBinderNames(lean_object*, lean_object*);
lean_object* lean_expr_instantiate(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiate___boxed(lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiate1___boxed(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateRev___boxed(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_range(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateRange___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev_range(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateRevRange___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_abstract(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_abstract___boxed(lean_object*, lean_object*);
lean_object* lean_expr_abstract_range(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_abstractRange___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVar(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVar___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVarId(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVarId___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVars(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVars___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Expr_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_dbgToString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Expr_instToString___closed__0 = (const lean_object*)&l_Lean_Expr_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Expr_instToString = (const lean_object*)&l_Lean_Expr_instToString___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isAtomic(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isAtomic___boxed(lean_object*);
static const lean_string_object l_Lean_mkDecIsTrue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Decidable"};
static const lean_object* l_Lean_mkDecIsTrue___closed__0 = (const lean_object*)&l_Lean_mkDecIsTrue___closed__0_value;
static const lean_string_object l_Lean_mkDecIsTrue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "isTrue"};
static const lean_object* l_Lean_mkDecIsTrue___closed__1 = (const lean_object*)&l_Lean_mkDecIsTrue___closed__1_value;
static const lean_ctor_object l_Lean_mkDecIsTrue___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkDecIsTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_ctor_object l_Lean_mkDecIsTrue___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkDecIsTrue___closed__2_value_aux_0),((lean_object*)&l_Lean_mkDecIsTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(9, 43, 53, 182, 5, 16, 39, 1)}};
static const lean_object* l_Lean_mkDecIsTrue___closed__2 = (const lean_object*)&l_Lean_mkDecIsTrue___closed__2_value;
static lean_once_cell_t l_Lean_mkDecIsTrue___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkDecIsTrue___closed__3;
LEAN_EXPORT lean_object* l_Lean_mkDecIsTrue(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkDecIsFalse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "isFalse"};
static const lean_object* l_Lean_mkDecIsFalse___closed__0 = (const lean_object*)&l_Lean_mkDecIsFalse___closed__0_value;
static const lean_ctor_object l_Lean_mkDecIsFalse___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkDecIsTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_ctor_object l_Lean_mkDecIsFalse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkDecIsFalse___closed__1_value_aux_0),((lean_object*)&l_Lean_mkDecIsFalse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(21, 55, 194, 143, 15, 194, 124, 204)}};
static const lean_object* l_Lean_mkDecIsFalse___closed__1 = (const lean_object*)&l_Lean_mkDecIsFalse___closed__1_value;
static lean_once_cell_t l_Lean_mkDecIsFalse___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkDecIsFalse___closed__2;
LEAN_EXPORT lean_object* l_Lean_mkDecIsFalse(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedExprStructEq_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedExprStructEq;
LEAN_EXPORT lean_object* l_Lean_instCoeExprExprStructEq___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instCoeExprExprStructEq___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instCoeExprExprStructEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instCoeExprExprStructEq___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instCoeExprExprStructEq___closed__0 = (const lean_object*)&l_Lean_instCoeExprExprStructEq___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instCoeExprExprStructEq = (const lean_object*)&l_Lean_instCoeExprExprStructEq___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExprStructEq_beq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_ExprStructEq_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ExprStructEq_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_ExprStructEq_instBEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ExprStructEq_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ExprStructEq_instBEq___closed__0 = (const lean_object*)&l_Lean_ExprStructEq_instBEq___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_ExprStructEq_instBEq = (const lean_object*)&l_Lean_ExprStructEq_instBEq___closed__0_value;
static const lean_closure_object l_Lean_ExprStructEq_instHashable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ExprStructEq_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ExprStructEq_instHashable___closed__0 = (const lean_object*)&l_Lean_ExprStructEq_instHashable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_ExprStructEq_instHashable = (const lean_object*)&l_Lean_ExprStructEq_instHashable___closed__0_value;
static const lean_closure_object l_Lean_ExprStructEq_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_dbgToString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ExprStructEq_instToString___closed__0 = (const lean_object*)&l_Lean_ExprStructEq_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_ExprStructEq_instToString = (const lean_object*)&l_Lean_ExprStructEq_instToString___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mkAppRevRange(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mkAppRevRange___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_betaRev_go(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_betaRev_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_betaRev(lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_betaRev___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadLambdas(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadLambdas___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getLambdaBody(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getLambdaBody___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isHeadBetaTargetFn(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isHeadBetaTargetFn___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_headBeta(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_headBeta___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isHeadBetaTarget(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_isHeadBetaTarget___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_etaExpandedBody(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_etaExpandedAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_etaExpanded_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_etaExpandedStrict_x3f(lean_object*);
static const lean_string_object l_Lean_Expr_getOptParamDefault_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "optParam"};
static const lean_object* l_Lean_Expr_getOptParamDefault_x3f___closed__0 = (const lean_object*)&l_Lean_Expr_getOptParamDefault_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Expr_getOptParamDefault_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_getOptParamDefault_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(140, 160, 223, 165, 16, 51, 54, 209)}};
static const lean_object* l_Lean_Expr_getOptParamDefault_x3f___closed__1 = (const lean_object*)&l_Lean_Expr_getOptParamDefault_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_getOptParamDefault_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getOptParamDefault_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_getAutoParamTactic_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "autoParam"};
static const lean_object* l_Lean_Expr_getAutoParamTactic_x3f___closed__0 = (const lean_object*)&l_Lean_Expr_getAutoParamTactic_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Expr_getAutoParamTactic_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_getAutoParamTactic_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(140, 161, 241, 39, 119, 172, 48, 112)}};
static const lean_object* l_Lean_Expr_getAutoParamTactic_x3f___closed__1 = (const lean_object*)&l_Lean_Expr_getAutoParamTactic_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_getAutoParamTactic_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAutoParamTactic_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_isOutParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "outParam"};
static const lean_object* l_Lean_Expr_isOutParam___closed__0 = (const lean_object*)&l_Lean_Expr_isOutParam___closed__0_value;
static const lean_ctor_object l_Lean_Expr_isOutParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isOutParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(209, 153, 87, 30, 57, 250, 25, 29)}};
static const lean_object* l_Lean_Expr_isOutParam___closed__1 = (const lean_object*)&l_Lean_Expr_isOutParam___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isOutParam(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isOutParam___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_isSemiOutParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "semiOutParam"};
static const lean_object* l_Lean_Expr_isSemiOutParam___closed__0 = (const lean_object*)&l_Lean_Expr_isSemiOutParam___closed__0_value;
static const lean_ctor_object l_Lean_Expr_isSemiOutParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isSemiOutParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(141, 187, 140, 108, 143, 232, 13, 120)}};
static const lean_object* l_Lean_Expr_isSemiOutParam___closed__1 = (const lean_object*)&l_Lean_Expr_isSemiOutParam___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isSemiOutParam(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isSemiOutParam___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isOptParam(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isOptParam___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isAutoParam(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isAutoParam___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isTypeAnnotation(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isTypeAnnotation___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_expr_consume_type_annotations(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_cleanupAnnotations___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_isFalse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l_Lean_Expr_isFalse___closed__0 = (const lean_object*)&l_Lean_Expr_isFalse___closed__0_value;
static const lean_ctor_object l_Lean_Expr_isFalse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isFalse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_object* l_Lean_Expr_isFalse___closed__1 = (const lean_object*)&l_Lean_Expr_isFalse___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isFalse(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isFalse___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_isTrue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l_Lean_Expr_isTrue___closed__0 = (const lean_object*)&l_Lean_Expr_isTrue___closed__0_value;
static const lean_ctor_object l_Lean_Expr_isTrue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_object* l_Lean_Expr_isTrue___closed__1 = (const lean_object*)&l_Lean_Expr_isTrue___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isTrue(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isTrue___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_isBoolFalse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Expr_isBoolFalse___closed__0 = (const lean_object*)&l_Lean_Expr_isBoolFalse___closed__0_value;
static const lean_string_object l_Lean_Expr_isBoolFalse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_Expr_isBoolFalse___closed__1 = (const lean_object*)&l_Lean_Expr_isBoolFalse___closed__1_value;
static const lean_ctor_object l_Lean_Expr_isBoolFalse___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isBoolFalse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Expr_isBoolFalse___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_isBoolFalse___closed__2_value_aux_0),((lean_object*)&l_Lean_Expr_isBoolFalse___closed__1_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l_Lean_Expr_isBoolFalse___closed__2 = (const lean_object*)&l_Lean_Expr_isBoolFalse___closed__2_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isBoolFalse(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isBoolFalse___boxed(lean_object*);
static const lean_ctor_object l_Lean_Expr_isBoolTrue___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isBoolFalse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Expr_isBoolTrue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_isBoolTrue___closed__0_value_aux_0),((lean_object*)&l_Lean_instReprData__1___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_Lean_Expr_isBoolTrue___closed__0 = (const lean_object*)&l_Lean_Expr_isBoolTrue___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isBoolTrue(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isBoolTrue___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getForallArity(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_nat_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_nat_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_int_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l_Lean_Expr_int_x3f___closed__0 = (const lean_object*)&l_Lean_Expr_int_x3f___closed__0_value;
static const lean_string_object l_Lean_Expr_int_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l_Lean_Expr_int_x3f___closed__1 = (const lean_object*)&l_Lean_Expr_int_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Expr_int_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_int_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l_Lean_Expr_int_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_int_x3f___closed__2_value_aux_0),((lean_object*)&l_Lean_Expr_int_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l_Lean_Expr_int_x3f___closed__2 = (const lean_object*)&l_Lean_Expr_int_x3f___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Expr_int_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_int_x3f___boxed(lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_findImpl_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_find_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_find_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_found_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_found_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_found_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_found_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_visit_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_visit_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_visit_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_visit_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_done_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_done_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_done_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_done_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_find_ext_expr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_findExtImpl_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_findExt_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_findExt_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_occurs___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_occurs___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_occurs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_occurs___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyFVar___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyFVar___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyFVar___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyFVar___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Expr_hasAnyFVar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_hasFVar___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Expr_hasAnyFVar___closed__0 = (const lean_object*)&l_Lean_Expr_hasAnyFVar___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyFVar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyFVar___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_containsFVar___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_containsFVar___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsFVar_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsFVar_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_containsFVar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_containsFVar___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyMVar___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyMVar___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyMVar___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyMVar___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Expr_hasAnyMVar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_hasExprMVar___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Expr_hasAnyMVar___closed__0 = (const lean_object*)&l_Lean_Expr_hasAnyMVar___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyMVar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyMVar___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_containsMVar___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_containsMVar___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsMVar_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsMVar_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_containsMVar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_containsMVar___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateApp!Impl"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__0_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_updateFVar_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Expr.updateFVar!"};
static const lean_object* l_Lean_Expr_updateFVar_x21___closed__0 = (const lean_object*)&l_Lean_Expr_updateFVar_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_updateFVar_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_updateFVar_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_updateFVar_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateFVar_x21___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateConst!Impl"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__0_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateSort!Impl"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "level expected"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__1_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateMData!Impl"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "mdata expected"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__1_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateProj!Impl"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "proj expected"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__1_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateForall!Impl"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "forall expected"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__1_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_updateForallE_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Expr.updateForallE!"};
static const lean_object* l_Lean_Expr_updateForallE_x21___closed__0 = (const lean_object*)&l_Lean_Expr_updateForallE_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_updateForallE_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_updateForallE_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallE_x21(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateLambda!Impl"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "lambda expected"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__1_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_updateLambdaE_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Expr.updateLambdaE!"};
static const lean_object* l_Lean_Expr_updateLambdaE_x21___closed__0 = (const lean_object*)&l_Lean_Expr_updateLambdaE_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_updateLambdaE_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_updateLambdaE_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_updateLambdaE_x21(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateLet!Impl"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__0_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_updateLetE_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Expr.updateLetE!"};
static const lean_object* l_Lean_Expr_updateLetE_x21___closed__0 = (const lean_object*)&l_Lean_Expr_updateLetE_x21___closed__0_value;
static lean_once_cell_t l_Lean_Expr_updateLetE_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_updateLetE_x21___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_updateLetE_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateFn___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateAppN_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateAppN_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateAppN(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateAppN___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_eta(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_setOption___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_setOption(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_setPPExplicit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "pp"};
static const lean_object* l_Lean_Expr_setPPExplicit___closed__0 = (const lean_object*)&l_Lean_Expr_setPPExplicit___closed__0_value;
static const lean_string_object l_Lean_Expr_setPPExplicit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "explicit"};
static const lean_object* l_Lean_Expr_setPPExplicit___closed__1 = (const lean_object*)&l_Lean_Expr_setPPExplicit___closed__1_value;
static const lean_ctor_object l_Lean_Expr_setPPExplicit___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_setPPExplicit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 51, 192, 169, 230, 180, 160, 93)}};
static const lean_ctor_object l_Lean_Expr_setPPExplicit___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_setPPExplicit___closed__2_value_aux_0),((lean_object*)&l_Lean_Expr_setPPExplicit___closed__1_value),LEAN_SCALAR_PTR_LITERAL(135, 109, 223, 122, 147, 21, 229, 249)}};
static const lean_object* l_Lean_Expr_setPPExplicit___closed__2 = (const lean_object*)&l_Lean_Expr_setPPExplicit___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Expr_setPPExplicit(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_setPPExplicit___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_setPPUniverses___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "universes"};
static const lean_object* l_Lean_Expr_setPPUniverses___closed__0 = (const lean_object*)&l_Lean_Expr_setPPUniverses___closed__0_value;
static const lean_ctor_object l_Lean_Expr_setPPUniverses___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_setPPExplicit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 51, 192, 169, 230, 180, 160, 93)}};
static const lean_ctor_object l_Lean_Expr_setPPUniverses___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_setPPUniverses___closed__1_value_aux_0),((lean_object*)&l_Lean_Expr_setPPUniverses___closed__0_value),LEAN_SCALAR_PTR_LITERAL(79, 49, 200, 238, 5, 247, 132, 121)}};
static const lean_object* l_Lean_Expr_setPPUniverses___closed__1 = (const lean_object*)&l_Lean_Expr_setPPUniverses___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_setPPUniverses(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_setPPUniverses___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_setPPPiBinderTypes___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "piBinderTypes"};
static const lean_object* l_Lean_Expr_setPPPiBinderTypes___closed__0 = (const lean_object*)&l_Lean_Expr_setPPPiBinderTypes___closed__0_value;
static const lean_ctor_object l_Lean_Expr_setPPPiBinderTypes___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_setPPExplicit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 51, 192, 169, 230, 180, 160, 93)}};
static const lean_ctor_object l_Lean_Expr_setPPPiBinderTypes___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_setPPPiBinderTypes___closed__1_value_aux_0),((lean_object*)&l_Lean_Expr_setPPPiBinderTypes___closed__0_value),LEAN_SCALAR_PTR_LITERAL(23, 153, 18, 16, 117, 190, 60, 138)}};
static const lean_object* l_Lean_Expr_setPPPiBinderTypes___closed__1 = (const lean_object*)&l_Lean_Expr_setPPPiBinderTypes___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_setPPPiBinderTypes(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_setPPPiBinderTypes___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_setPPFunBinderTypes___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "funBinderTypes"};
static const lean_object* l_Lean_Expr_setPPFunBinderTypes___closed__0 = (const lean_object*)&l_Lean_Expr_setPPFunBinderTypes___closed__0_value;
static const lean_ctor_object l_Lean_Expr_setPPFunBinderTypes___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_setPPExplicit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 51, 192, 169, 230, 180, 160, 93)}};
static const lean_ctor_object l_Lean_Expr_setPPFunBinderTypes___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_setPPFunBinderTypes___closed__1_value_aux_0),((lean_object*)&l_Lean_Expr_setPPFunBinderTypes___closed__0_value),LEAN_SCALAR_PTR_LITERAL(11, 61, 49, 152, 149, 112, 61, 41)}};
static const lean_object* l_Lean_Expr_setPPFunBinderTypes___closed__1 = (const lean_object*)&l_Lean_Expr_setPPFunBinderTypes___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_setPPFunBinderTypes(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_setPPFunBinderTypes___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_setPPNumericTypes___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "numericTypes"};
static const lean_object* l_Lean_Expr_setPPNumericTypes___closed__0 = (const lean_object*)&l_Lean_Expr_setPPNumericTypes___closed__0_value;
static const lean_ctor_object l_Lean_Expr_setPPNumericTypes___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_setPPExplicit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 51, 192, 169, 230, 180, 160, 93)}};
static const lean_ctor_object l_Lean_Expr_setPPNumericTypes___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_setPPNumericTypes___closed__1_value_aux_0),((lean_object*)&l_Lean_Expr_setPPNumericTypes___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 29, 124, 132, 27, 235, 94, 122)}};
static const lean_object* l_Lean_Expr_setPPNumericTypes___closed__1 = (const lean_object*)&l_Lean_Expr_setPPNumericTypes___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_setPPNumericTypes(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Expr_setPPNumericTypes___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicit___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicitForExposingMVars(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicitForExposingMVars___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Expr_foldlM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_foldlM___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Expr_foldlM___redArg___closed__0 = (const lean_object*)&l_Lean_Expr_foldlM___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_sizeWithoutSharing(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_sizeWithoutSharing___boxed(lean_object*);
static const lean_ctor_object l_Lean_mkAnnotation___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 1}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_mkAnnotation___closed__0 = (const lean_object*)&l_Lean_mkAnnotation___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_mkAnnotation(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_annotation_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_annotation_x3f___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkInaccessible___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "_inaccessible"};
static const lean_object* l_Lean_mkInaccessible___closed__0 = (const lean_object*)&l_Lean_mkInaccessible___closed__0_value;
static const lean_ctor_object l_Lean_mkInaccessible___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkInaccessible___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 29, 104, 7, 111, 207, 123, 40)}};
static const lean_object* l_Lean_mkInaccessible___closed__1 = (const lean_object*)&l_Lean_mkInaccessible___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_mkInaccessible(lean_object*);
LEAN_EXPORT lean_object* l_Lean_inaccessible_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_inaccessible_x3f___boxed(lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_patternRefAnnotationKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_patWithRef"};
static const lean_object* l___private_Lean_Expr_0__Lean_patternRefAnnotationKey___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_patternRefAnnotationKey___closed__0_value;
static const lean_ctor_object l___private_Lean_Expr_0__Lean_patternRefAnnotationKey___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Expr_0__Lean_patternRefAnnotationKey___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 181, 220, 147, 186, 176, 190, 234)}};
static const lean_object* l___private_Lean_Expr_0__Lean_patternRefAnnotationKey___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_patternRefAnnotationKey___closed__1_value;
LEAN_EXPORT const lean_object* l___private_Lean_Expr_0__Lean_patternRefAnnotationKey = (const lean_object*)&l___private_Lean_Expr_0__Lean_patternRefAnnotationKey___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_patternWithRef_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_patternWithRef_x3f___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_isPatternWithRef(lean_object*);
LEAN_EXPORT lean_object* l_Lean_isPatternWithRef___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkPatternWithRef(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_patternAnnotation_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_patternAnnotation_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_mkLHSGoalRaw___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_lhsGoal"};
static const lean_object* l_Lean_mkLHSGoalRaw___closed__0 = (const lean_object*)&l_Lean_mkLHSGoalRaw___closed__0_value;
static const lean_ctor_object l_Lean_mkLHSGoalRaw___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkLHSGoalRaw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(163, 54, 195, 36, 174, 14, 147, 139)}};
static const lean_object* l_Lean_mkLHSGoalRaw___closed__1 = (const lean_object*)&l_Lean_mkLHSGoalRaw___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_mkLHSGoalRaw(lean_object*);
static const lean_string_object l_Lean_isLHSGoal_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_isLHSGoal_x3f___closed__0 = (const lean_object*)&l_Lean_isLHSGoal_x3f___closed__0_value;
static const lean_ctor_object l_Lean_isLHSGoal_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_isLHSGoal_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_isLHSGoal_x3f___closed__1 = (const lean_object*)&l_Lean_isLHSGoal_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_isLHSGoal_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLHSGoal_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshMVarId___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshMVarId(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshLMVarId___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshLMVarId(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkNot___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Not"};
static const lean_object* l_Lean_mkNot___closed__0 = (const lean_object*)&l_Lean_mkNot___closed__0_value;
static const lean_ctor_object l_Lean_mkNot___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkNot___closed__0_value),LEAN_SCALAR_PTR_LITERAL(185, 11, 203, 55, 27, 192, 137, 230)}};
static const lean_object* l_Lean_mkNot___closed__1 = (const lean_object*)&l_Lean_mkNot___closed__1_value;
static lean_once_cell_t l_Lean_mkNot___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkNot___closed__2;
LEAN_EXPORT lean_object* l_Lean_mkNot(lean_object*);
static const lean_string_object l_Lean_mkOr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Or"};
static const lean_object* l_Lean_mkOr___closed__0 = (const lean_object*)&l_Lean_mkOr___closed__0_value;
static const lean_ctor_object l_Lean_mkOr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkOr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 237, 162, 225, 217, 98, 205, 196)}};
static const lean_object* l_Lean_mkOr___closed__1 = (const lean_object*)&l_Lean_mkOr___closed__1_value;
static lean_once_cell_t l_Lean_mkOr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkOr___closed__2;
LEAN_EXPORT lean_object* l_Lean_mkOr(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkAnd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l_Lean_mkAnd___closed__0 = (const lean_object*)&l_Lean_mkAnd___closed__0_value;
static const lean_ctor_object l_Lean_mkAnd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkAnd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l_Lean_mkAnd___closed__1 = (const lean_object*)&l_Lean_mkAnd___closed__1_value;
static lean_once_cell_t l_Lean_mkAnd___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkAnd___closed__2;
LEAN_EXPORT lean_object* l_Lean_mkAnd(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkAndN___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkAndN___closed__0;
LEAN_EXPORT lean_object* l_Lean_mkAndN(lean_object*);
static const lean_string_object l_Lean_mkEM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Classical"};
static const lean_object* l_Lean_mkEM___closed__0 = (const lean_object*)&l_Lean_mkEM___closed__0_value;
static const lean_string_object l_Lean_mkEM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "em"};
static const lean_object* l_Lean_mkEM___closed__1 = (const lean_object*)&l_Lean_mkEM___closed__1_value;
static const lean_ctor_object l_Lean_mkEM___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkEM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(40, 236, 220, 79, 38, 141, 161, 150)}};
static const lean_ctor_object l_Lean_mkEM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkEM___closed__2_value_aux_0),((lean_object*)&l_Lean_mkEM___closed__1_value),LEAN_SCALAR_PTR_LITERAL(138, 250, 26, 166, 192, 110, 127, 170)}};
static const lean_object* l_Lean_mkEM___closed__2 = (const lean_object*)&l_Lean_mkEM___closed__2_value;
static lean_once_cell_t l_Lean_mkEM___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkEM___closed__3;
LEAN_EXPORT lean_object* l_Lean_mkEM(lean_object*);
static const lean_string_object l_Lean_mkIff___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Iff"};
static const lean_object* l_Lean_mkIff___closed__0 = (const lean_object*)&l_Lean_mkIff___closed__0_value;
static const lean_ctor_object l_Lean_mkIff___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkIff___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 54, 203, 28, 77, 25, 163, 137)}};
static const lean_object* l_Lean_mkIff___closed__1 = (const lean_object*)&l_Lean_mkIff___closed__1_value;
static lean_once_cell_t l_Lean_mkIff___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkIff___closed__2;
LEAN_EXPORT lean_object* l_Lean_mkIff(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Nat_mkType;
static const lean_string_object l_Lean_Nat_mkInstAdd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instAddNat"};
static const lean_object* l_Lean_Nat_mkInstAdd___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstAdd___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstAdd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstAdd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(228, 164, 175, 25, 228, 165, 175, 183)}};
static const lean_object* l_Lean_Nat_mkInstAdd___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstAdd___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstAdd___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstAdd___closed__2;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstAdd;
static const lean_string_object l_Lean_Nat_mkInstHAdd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHAdd"};
static const lean_object* l_Lean_Nat_mkInstHAdd___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstHAdd___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstHAdd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstHAdd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(229, 81, 239, 34, 203, 244, 36, 133)}};
static const lean_object* l_Lean_Nat_mkInstHAdd___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstHAdd___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstHAdd___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHAdd___closed__2;
static lean_once_cell_t l_Lean_Nat_mkInstHAdd___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHAdd___closed__3;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstHAdd;
static const lean_string_object l_Lean_Nat_mkInstSub___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instSubNat"};
static const lean_object* l_Lean_Nat_mkInstSub___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstSub___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstSub___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstSub___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 126, 242, 252, 139, 96, 73, 92)}};
static const lean_object* l_Lean_Nat_mkInstSub___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstSub___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstSub___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstSub___closed__2;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstSub;
static const lean_string_object l_Lean_Nat_mkInstHSub___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHSub"};
static const lean_object* l_Lean_Nat_mkInstHSub___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstHSub___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstHSub___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstHSub___closed__0_value),LEAN_SCALAR_PTR_LITERAL(32, 225, 92, 14, 170, 61, 170, 140)}};
static const lean_object* l_Lean_Nat_mkInstHSub___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstHSub___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstHSub___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHSub___closed__2;
static lean_once_cell_t l_Lean_Nat_mkInstHSub___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHSub___closed__3;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstHSub;
static const lean_string_object l_Lean_Nat_mkInstMul___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instMulNat"};
static const lean_object* l_Lean_Nat_mkInstMul___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstMul___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstMul___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstMul___closed__0_value),LEAN_SCALAR_PTR_LITERAL(251, 250, 177, 143, 4, 122, 150, 94)}};
static const lean_object* l_Lean_Nat_mkInstMul___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstMul___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstMul___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstMul___closed__2;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstMul;
static const lean_string_object l_Lean_Nat_mkInstHMul___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHMul"};
static const lean_object* l_Lean_Nat_mkInstHMul___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstHMul___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstHMul___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstHMul___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 107, 107, 59, 202, 230, 169, 251)}};
static const lean_object* l_Lean_Nat_mkInstHMul___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstHMul___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstHMul___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHMul___closed__2;
static lean_once_cell_t l_Lean_Nat_mkInstHMul___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHMul___closed__3;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstHMul;
static const lean_string_object l_Lean_Nat_mkInstDiv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instDiv"};
static const lean_object* l_Lean_Nat_mkInstDiv___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstDiv___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstDiv___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Literal_type___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Nat_mkInstDiv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Nat_mkInstDiv___closed__1_value_aux_0),((lean_object*)&l_Lean_Nat_mkInstDiv___closed__0_value),LEAN_SCALAR_PTR_LITERAL(164, 220, 27, 244, 214, 254, 46, 170)}};
static const lean_object* l_Lean_Nat_mkInstDiv___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstDiv___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstDiv___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstDiv___closed__2;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstDiv;
static const lean_string_object l_Lean_Nat_mkInstHDiv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHDiv"};
static const lean_object* l_Lean_Nat_mkInstHDiv___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstHDiv___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstHDiv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstHDiv___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 70, 113, 198, 157, 211, 131, 18)}};
static const lean_object* l_Lean_Nat_mkInstHDiv___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstHDiv___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstHDiv___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHDiv___closed__2;
static lean_once_cell_t l_Lean_Nat_mkInstHDiv___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHDiv___closed__3;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstHDiv;
static const lean_string_object l_Lean_Nat_mkInstMod___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instMod"};
static const lean_object* l_Lean_Nat_mkInstMod___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstMod___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstMod___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Literal_type___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Nat_mkInstMod___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Nat_mkInstMod___closed__1_value_aux_0),((lean_object*)&l_Lean_Nat_mkInstMod___closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 28, 178, 185, 13, 18, 77, 86)}};
static const lean_object* l_Lean_Nat_mkInstMod___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstMod___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstMod___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstMod___closed__2;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstMod;
static const lean_string_object l_Lean_Nat_mkInstHMod___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHMod"};
static const lean_object* l_Lean_Nat_mkInstHMod___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstHMod___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstHMod___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstHMod___closed__0_value),LEAN_SCALAR_PTR_LITERAL(242, 7, 29, 140, 31, 32, 204, 87)}};
static const lean_object* l_Lean_Nat_mkInstHMod___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstHMod___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstHMod___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHMod___closed__2;
static lean_once_cell_t l_Lean_Nat_mkInstHMod___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHMod___closed__3;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstHMod;
static const lean_string_object l_Lean_Nat_mkInstNatPow___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "instNatPowNat"};
static const lean_object* l_Lean_Nat_mkInstNatPow___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstNatPow___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstNatPow___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstNatPow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(151, 252, 138, 245, 102, 141, 87, 126)}};
static const lean_object* l_Lean_Nat_mkInstNatPow___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstNatPow___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstNatPow___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstNatPow___closed__2;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstNatPow;
static const lean_string_object l_Lean_Nat_mkInstPow___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instPowNat"};
static const lean_object* l_Lean_Nat_mkInstPow___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstPow___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstPow___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstPow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(173, 228, 103, 52, 5, 80, 7, 4)}};
static const lean_object* l_Lean_Nat_mkInstPow___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstPow___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstPow___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstPow___closed__2;
static lean_once_cell_t l_Lean_Nat_mkInstPow___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstPow___closed__3;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstPow;
static const lean_string_object l_Lean_Nat_mkInstHPow___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHPow"};
static const lean_object* l_Lean_Nat_mkInstHPow___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstHPow___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstHPow___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstHPow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(213, 197, 76, 235, 199, 0, 254, 199)}};
static const lean_object* l_Lean_Nat_mkInstHPow___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstHPow___closed__1_value;
static const lean_ctor_object l_Lean_Nat_mkInstHPow___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkNatLitCore___closed__3_value)}};
static const lean_object* l_Lean_Nat_mkInstHPow___closed__2 = (const lean_object*)&l_Lean_Nat_mkInstHPow___closed__2_value;
static lean_once_cell_t l_Lean_Nat_mkInstHPow___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHPow___closed__3;
static lean_once_cell_t l_Lean_Nat_mkInstHPow___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstHPow___closed__4;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstHPow;
static const lean_string_object l_Lean_Nat_mkInstLT___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instLTNat"};
static const lean_object* l_Lean_Nat_mkInstLT___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstLT___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstLT___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstLT___closed__0_value),LEAN_SCALAR_PTR_LITERAL(141, 27, 201, 217, 48, 203, 85, 203)}};
static const lean_object* l_Lean_Nat_mkInstLT___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstLT___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstLT___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstLT___closed__2;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstLT;
static const lean_string_object l_Lean_Nat_mkInstLE___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instLENat"};
static const lean_object* l_Lean_Nat_mkInstLE___closed__0 = (const lean_object*)&l_Lean_Nat_mkInstLE___closed__0_value;
static const lean_ctor_object l_Lean_Nat_mkInstLE___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Nat_mkInstLE___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 47, 64, 46, 87, 101, 57, 105)}};
static const lean_object* l_Lean_Nat_mkInstLE___closed__1 = (const lean_object*)&l_Lean_Nat_mkInstLE___closed__1_value;
static lean_once_cell_t l_Lean_Nat_mkInstLE___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Nat_mkInstLE___closed__2;
LEAN_EXPORT lean_object* l_Lean_Nat_mkInstLE;
static const lean_string_object l___private_Lean_Expr_0__Lean_natAddFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l___private_Lean_Expr_0__Lean_natAddFn___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natAddFn___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_natAddFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l___private_Lean_Expr_0__Lean_natAddFn___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natAddFn___closed__1_value;
static const lean_ctor_object l___private_Lean_Expr_0__Lean_natAddFn___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Expr_0__Lean_natAddFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l___private_Lean_Expr_0__Lean_natAddFn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Expr_0__Lean_natAddFn___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Expr_0__Lean_natAddFn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l___private_Lean_Expr_0__Lean_natAddFn___closed__2 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natAddFn___closed__2_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natAddFn___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natAddFn___closed__3;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natAddFn___closed__4;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natAddFn___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natAddFn___closed__5;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natAddFn___closed__6;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natAddFn___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natAddFn___closed__7;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natAddFn___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natAddFn___closed__8;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_natAddFn;
static const lean_string_object l___private_Lean_Expr_0__Lean_natSubFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l___private_Lean_Expr_0__Lean_natSubFn___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natSubFn___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_natSubFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hSub"};
static const lean_object* l___private_Lean_Expr_0__Lean_natSubFn___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natSubFn___closed__1_value;
static const lean_ctor_object l___private_Lean_Expr_0__Lean_natSubFn___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Expr_0__Lean_natSubFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_ctor_object l___private_Lean_Expr_0__Lean_natSubFn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Expr_0__Lean_natSubFn___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Expr_0__Lean_natSubFn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(231, 253, 204, 163, 168, 77, 27, 58)}};
static const lean_object* l___private_Lean_Expr_0__Lean_natSubFn___closed__2 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natSubFn___closed__2_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natSubFn___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natSubFn___closed__3;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natSubFn___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natSubFn___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_natSubFn;
static const lean_string_object l___private_Lean_Expr_0__Lean_natMulFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l___private_Lean_Expr_0__Lean_natMulFn___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natMulFn___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_natMulFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l___private_Lean_Expr_0__Lean_natMulFn___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natMulFn___closed__1_value;
static const lean_ctor_object l___private_Lean_Expr_0__Lean_natMulFn___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Expr_0__Lean_natMulFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l___private_Lean_Expr_0__Lean_natMulFn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Expr_0__Lean_natMulFn___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Expr_0__Lean_natMulFn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l___private_Lean_Expr_0__Lean_natMulFn___closed__2 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natMulFn___closed__2_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natMulFn___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natMulFn___closed__3;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natMulFn___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natMulFn___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_natMulFn;
static const lean_string_object l___private_Lean_Expr_0__Lean_natPowFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HPow"};
static const lean_object* l___private_Lean_Expr_0__Lean_natPowFn___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natPowFn___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_natPowFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hPow"};
static const lean_object* l___private_Lean_Expr_0__Lean_natPowFn___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natPowFn___closed__1_value;
static const lean_ctor_object l___private_Lean_Expr_0__Lean_natPowFn___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Expr_0__Lean_natPowFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 188, 136, 200, 106, 253, 76, 178)}};
static const lean_ctor_object l___private_Lean_Expr_0__Lean_natPowFn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Expr_0__Lean_natPowFn___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Expr_0__Lean_natPowFn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(32, 63, 208, 57, 56, 184, 164, 144)}};
static const lean_object* l___private_Lean_Expr_0__Lean_natPowFn___closed__2 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natPowFn___closed__2_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natPowFn___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natPowFn___closed__3;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natPowFn___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natPowFn___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_natPowFn;
static const lean_string_object l_Lean_mkNatSucc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "succ"};
static const lean_object* l_Lean_mkNatSucc___closed__0 = (const lean_object*)&l_Lean_mkNatSucc___closed__0_value;
static const lean_ctor_object l_Lean_mkNatSucc___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Literal_type___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_mkNatSucc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkNatSucc___closed__1_value_aux_0),((lean_object*)&l_Lean_mkNatSucc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(93, 165, 73, 246, 125, 40, 156, 223)}};
static const lean_object* l_Lean_mkNatSucc___closed__1 = (const lean_object*)&l_Lean_mkNatSucc___closed__1_value;
static lean_once_cell_t l_Lean_mkNatSucc___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkNatSucc___closed__2;
LEAN_EXPORT lean_object* l_Lean_mkNatSucc(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkNatAdd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkNatSub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkNatMul(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkNatDiv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HDiv"};
static const lean_object* l_Lean_mkNatDiv___closed__0 = (const lean_object*)&l_Lean_mkNatDiv___closed__0_value;
static const lean_string_object l_Lean_mkNatDiv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hDiv"};
static const lean_object* l_Lean_mkNatDiv___closed__1 = (const lean_object*)&l_Lean_mkNatDiv___closed__1_value;
static const lean_ctor_object l_Lean_mkNatDiv___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkNatDiv___closed__0_value),LEAN_SCALAR_PTR_LITERAL(74, 223, 78, 88, 255, 236, 144, 164)}};
static const lean_ctor_object l_Lean_mkNatDiv___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkNatDiv___closed__2_value_aux_0),((lean_object*)&l_Lean_mkNatDiv___closed__1_value),LEAN_SCALAR_PTR_LITERAL(26, 183, 188, 240, 156, 118, 170, 84)}};
static const lean_object* l_Lean_mkNatDiv___closed__2 = (const lean_object*)&l_Lean_mkNatDiv___closed__2_value;
static lean_once_cell_t l_Lean_mkNatDiv___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkNatDiv___closed__3;
LEAN_EXPORT lean_object* l_Lean_mkNatDiv(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkNatMod___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMod"};
static const lean_object* l_Lean_mkNatMod___closed__0 = (const lean_object*)&l_Lean_mkNatMod___closed__0_value;
static const lean_string_object l_Lean_mkNatMod___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMod"};
static const lean_object* l_Lean_mkNatMod___closed__1 = (const lean_object*)&l_Lean_mkNatMod___closed__1_value;
static const lean_ctor_object l_Lean_mkNatMod___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkNatMod___closed__0_value),LEAN_SCALAR_PTR_LITERAL(93, 4, 3, 35, 188, 254, 191, 190)}};
static const lean_ctor_object l_Lean_mkNatMod___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkNatMod___closed__2_value_aux_0),((lean_object*)&l_Lean_mkNatMod___closed__1_value),LEAN_SCALAR_PTR_LITERAL(120, 199, 142, 238, 9, 44, 94, 134)}};
static const lean_object* l_Lean_mkNatMod___closed__2 = (const lean_object*)&l_Lean_mkNatMod___closed__2_value;
static lean_once_cell_t l_Lean_mkNatMod___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkNatMod___closed__3;
LEAN_EXPORT lean_object* l_Lean_mkNatMod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkNatPow(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_natLEPred___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LE"};
static const lean_object* l___private_Lean_Expr_0__Lean_natLEPred___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natLEPred___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_natLEPred___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "le"};
static const lean_object* l___private_Lean_Expr_0__Lean_natLEPred___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natLEPred___closed__1_value;
static const lean_ctor_object l___private_Lean_Expr_0__Lean_natLEPred___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Expr_0__Lean_natLEPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 149, 183, 186, 191, 145, 216, 115)}};
static const lean_ctor_object l___private_Lean_Expr_0__Lean_natLEPred___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Expr_0__Lean_natLEPred___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Expr_0__Lean_natLEPred___closed__1_value),LEAN_SCALAR_PTR_LITERAL(109, 14, 90, 172, 72, 170, 136, 101)}};
static const lean_object* l___private_Lean_Expr_0__Lean_natLEPred___closed__2 = (const lean_object*)&l___private_Lean_Expr_0__Lean_natLEPred___closed__2_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natLEPred___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natLEPred___closed__3;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natLEPred___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natLEPred___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_natLEPred;
LEAN_EXPORT lean_object* l_Lean_mkNatLE(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natEqPred___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natEqPred___closed__0;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natEqPred___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natEqPred___closed__1;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natEqPred___closed__2;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_natEqPred___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_natEqPred___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_natEqPred;
LEAN_EXPORT lean_object* l_Lean_mkNatEq(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Expr_0__Lean_propEq___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_propEq___closed__0;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_propEq___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_propEq___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_propEq;
LEAN_EXPORT lean_object* l_Lean_mkPropEq(lean_object*, lean_object*);
static const lean_string_object l_Lean_Int_mkType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l_Lean_Int_mkType___closed__0 = (const lean_object*)&l_Lean_Int_mkType___closed__0_value;
static const lean_ctor_object l_Lean_Int_mkType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l_Lean_Int_mkType___closed__1 = (const lean_object*)&l_Lean_Int_mkType___closed__1_value;
static lean_once_cell_t l_Lean_Int_mkType___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkType___closed__2;
LEAN_EXPORT lean_object* l_Lean_Int_mkType;
static const lean_string_object l_Lean_Int_mkInstNeg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instNegInt"};
static const lean_object* l_Lean_Int_mkInstNeg___closed__0 = (const lean_object*)&l_Lean_Int_mkInstNeg___closed__0_value;
static const lean_ctor_object l_Lean_Int_mkInstNeg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Int_mkInstNeg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Int_mkInstNeg___closed__1_value_aux_0),((lean_object*)&l_Lean_Int_mkInstNeg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(217, 109, 233, 1, 211, 122, 77, 88)}};
static const lean_object* l_Lean_Int_mkInstNeg___closed__1 = (const lean_object*)&l_Lean_Int_mkInstNeg___closed__1_value;
static lean_once_cell_t l_Lean_Int_mkInstNeg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstNeg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstNeg;
static const lean_string_object l_Lean_Int_mkInstAdd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instAdd"};
static const lean_object* l_Lean_Int_mkInstAdd___closed__0 = (const lean_object*)&l_Lean_Int_mkInstAdd___closed__0_value;
static const lean_ctor_object l_Lean_Int_mkInstAdd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Int_mkInstAdd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Int_mkInstAdd___closed__1_value_aux_0),((lean_object*)&l_Lean_Int_mkInstAdd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(142, 99, 69, 75, 84, 154, 200, 179)}};
static const lean_object* l_Lean_Int_mkInstAdd___closed__1 = (const lean_object*)&l_Lean_Int_mkInstAdd___closed__1_value;
static lean_once_cell_t l_Lean_Int_mkInstAdd___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstAdd___closed__2;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstAdd;
static lean_once_cell_t l_Lean_Int_mkInstHAdd___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstHAdd___closed__0;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstHAdd;
static const lean_string_object l_Lean_Int_mkInstSub___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instSub"};
static const lean_object* l_Lean_Int_mkInstSub___closed__0 = (const lean_object*)&l_Lean_Int_mkInstSub___closed__0_value;
static const lean_ctor_object l_Lean_Int_mkInstSub___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Int_mkInstSub___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Int_mkInstSub___closed__1_value_aux_0),((lean_object*)&l_Lean_Int_mkInstSub___closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 85, 79, 77, 38, 86, 116, 189)}};
static const lean_object* l_Lean_Int_mkInstSub___closed__1 = (const lean_object*)&l_Lean_Int_mkInstSub___closed__1_value;
static lean_once_cell_t l_Lean_Int_mkInstSub___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstSub___closed__2;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstSub;
static lean_once_cell_t l_Lean_Int_mkInstHSub___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstHSub___closed__0;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstHSub;
static const lean_string_object l_Lean_Int_mkInstMul___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instMul"};
static const lean_object* l_Lean_Int_mkInstMul___closed__0 = (const lean_object*)&l_Lean_Int_mkInstMul___closed__0_value;
static const lean_ctor_object l_Lean_Int_mkInstMul___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Int_mkInstMul___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Int_mkInstMul___closed__1_value_aux_0),((lean_object*)&l_Lean_Int_mkInstMul___closed__0_value),LEAN_SCALAR_PTR_LITERAL(101, 121, 189, 72, 180, 169, 35, 121)}};
static const lean_object* l_Lean_Int_mkInstMul___closed__1 = (const lean_object*)&l_Lean_Int_mkInstMul___closed__1_value;
static lean_once_cell_t l_Lean_Int_mkInstMul___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstMul___closed__2;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstMul;
static lean_once_cell_t l_Lean_Int_mkInstHMul___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstHMul___closed__0;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstHMul;
static const lean_ctor_object l_Lean_Int_mkInstDiv___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Int_mkInstDiv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Int_mkInstDiv___closed__0_value_aux_0),((lean_object*)&l_Lean_Nat_mkInstDiv___closed__0_value),LEAN_SCALAR_PTR_LITERAL(154, 154, 103, 19, 118, 118, 20, 12)}};
static const lean_object* l_Lean_Int_mkInstDiv___closed__0 = (const lean_object*)&l_Lean_Int_mkInstDiv___closed__0_value;
static lean_once_cell_t l_Lean_Int_mkInstDiv___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstDiv___closed__1;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstDiv;
static lean_once_cell_t l_Lean_Int_mkInstHDiv___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstHDiv___closed__0;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstHDiv;
static const lean_ctor_object l_Lean_Int_mkInstMod___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Int_mkInstMod___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Int_mkInstMod___closed__0_value_aux_0),((lean_object*)&l_Lean_Nat_mkInstMod___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 18, 147, 153, 76, 63, 153, 183)}};
static const lean_object* l_Lean_Int_mkInstMod___closed__0 = (const lean_object*)&l_Lean_Int_mkInstMod___closed__0_value;
static lean_once_cell_t l_Lean_Int_mkInstMod___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstMod___closed__1;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstMod;
static lean_once_cell_t l_Lean_Int_mkInstHMod___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstHMod___closed__0;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstHMod;
static const lean_string_object l_Lean_Int_mkInstPow___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instNatPow"};
static const lean_object* l_Lean_Int_mkInstPow___closed__0 = (const lean_object*)&l_Lean_Int_mkInstPow___closed__0_value;
static const lean_ctor_object l_Lean_Int_mkInstPow___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Int_mkInstPow___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Int_mkInstPow___closed__1_value_aux_0),((lean_object*)&l_Lean_Int_mkInstPow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(27, 111, 246, 9, 99, 98, 200, 100)}};
static const lean_object* l_Lean_Int_mkInstPow___closed__1 = (const lean_object*)&l_Lean_Int_mkInstPow___closed__1_value;
static lean_once_cell_t l_Lean_Int_mkInstPow___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstPow___closed__2;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstPow;
static lean_once_cell_t l_Lean_Int_mkInstPowNat___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstPowNat___closed__0;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstPowNat;
static lean_once_cell_t l_Lean_Int_mkInstHPow___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstHPow___closed__0;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstHPow;
static const lean_string_object l_Lean_Int_mkInstLT___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instLTInt"};
static const lean_object* l_Lean_Int_mkInstLT___closed__0 = (const lean_object*)&l_Lean_Int_mkInstLT___closed__0_value;
static const lean_ctor_object l_Lean_Int_mkInstLT___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Int_mkInstLT___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Int_mkInstLT___closed__1_value_aux_0),((lean_object*)&l_Lean_Int_mkInstLT___closed__0_value),LEAN_SCALAR_PTR_LITERAL(174, 212, 102, 196, 69, 170, 149, 126)}};
static const lean_object* l_Lean_Int_mkInstLT___closed__1 = (const lean_object*)&l_Lean_Int_mkInstLT___closed__1_value;
static lean_once_cell_t l_Lean_Int_mkInstLT___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstLT___closed__2;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstLT;
static const lean_string_object l_Lean_Int_mkInstLE___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instLEInt"};
static const lean_object* l_Lean_Int_mkInstLE___closed__0 = (const lean_object*)&l_Lean_Int_mkInstLE___closed__0_value;
static const lean_ctor_object l_Lean_Int_mkInstLE___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Int_mkInstLE___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Int_mkInstLE___closed__1_value_aux_0),((lean_object*)&l_Lean_Int_mkInstLE___closed__0_value),LEAN_SCALAR_PTR_LITERAL(190, 143, 147, 243, 104, 145, 221, 241)}};
static const lean_object* l_Lean_Int_mkInstLE___closed__1 = (const lean_object*)&l_Lean_Int_mkInstLE___closed__1_value;
static lean_once_cell_t l_Lean_Int_mkInstLE___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstLE___closed__2;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstLE;
static const lean_string_object l_Lean_Int_mkInstNatCast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "instNatCastInt"};
static const lean_object* l_Lean_Int_mkInstNatCast___closed__0 = (const lean_object*)&l_Lean_Int_mkInstNatCast___closed__0_value;
static const lean_ctor_object l_Lean_Int_mkInstNatCast___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkInstNatCast___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 224, 75, 57, 255, 108, 159, 197)}};
static const lean_object* l_Lean_Int_mkInstNatCast___closed__1 = (const lean_object*)&l_Lean_Int_mkInstNatCast___closed__1_value;
static lean_once_cell_t l_Lean_Int_mkInstNatCast___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Int_mkInstNatCast___closed__2;
LEAN_EXPORT lean_object* l_Lean_Int_mkInstNatCast;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intNegFn___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intNegFn___closed__0;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intNegFn___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intNegFn___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intNegFn;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intAddFn___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intAddFn___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intAddFn;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intSubFn___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intSubFn___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intSubFn;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intMulFn___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intMulFn___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intMulFn;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intDivFn___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intDivFn___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intDivFn;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intModFn___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intModFn___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intModFn;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intPowNatFn;
static const lean_string_object l___private_Lean_Expr_0__Lean_intNatCastFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "NatCast"};
static const lean_object* l___private_Lean_Expr_0__Lean_intNatCastFn___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_intNatCastFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "natCast"};
static const lean_object* l___private_Lean_Expr_0__Lean_intNatCastFn___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__1_value;
static const lean_ctor_object l___private_Lean_Expr_0__Lean_intNatCastFn___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 128, 63, 191, 243, 154, 52, 80)}};
static const lean_ctor_object l___private_Lean_Expr_0__Lean_intNatCastFn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(47, 224, 192, 179, 253, 143, 7, 98)}};
static const lean_object* l___private_Lean_Expr_0__Lean_intNatCastFn___closed__2 = (const lean_object*)&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__2_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intNatCastFn;
LEAN_EXPORT lean_object* l_Lean_mkIntNeg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIntAdd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIntSub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIntMul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIntDiv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIntMod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIntNatCast(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIntPowNat(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intLEPred___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intLEPred___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intLEPred;
LEAN_EXPORT lean_object* l_Lean_mkIntLE(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_intLTPred___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LT"};
static const lean_object* l___private_Lean_Expr_0__Lean_intLTPred___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_intLTPred___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_intLTPred___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "lt"};
static const lean_object* l___private_Lean_Expr_0__Lean_intLTPred___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_intLTPred___closed__1_value;
static const lean_ctor_object l___private_Lean_Expr_0__Lean_intLTPred___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Expr_0__Lean_intLTPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(71, 235, 154, 184, 62, 135, 30, 248)}};
static const lean_ctor_object l___private_Lean_Expr_0__Lean_intLTPred___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Expr_0__Lean_intLTPred___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Expr_0__Lean_intLTPred___closed__1_value),LEAN_SCALAR_PTR_LITERAL(54, 235, 251, 9, 4, 74, 57, 164)}};
static const lean_object* l___private_Lean_Expr_0__Lean_intLTPred___closed__2 = (const lean_object*)&l___private_Lean_Expr_0__Lean_intLTPred___closed__2_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intLTPred___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intLTPred___closed__3;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intLTPred___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intLTPred___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intLTPred;
LEAN_EXPORT lean_object* l_Lean_mkIntLT(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Expr_0__Lean_intEqPred___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_intEqPred___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_intEqPred;
LEAN_EXPORT lean_object* l_Lean_mkIntEq(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkIntDvd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Dvd"};
static const lean_object* l_Lean_mkIntDvd___closed__0 = (const lean_object*)&l_Lean_mkIntDvd___closed__0_value;
static const lean_string_object l_Lean_mkIntDvd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "dvd"};
static const lean_object* l_Lean_mkIntDvd___closed__1 = (const lean_object*)&l_Lean_mkIntDvd___closed__1_value;
static const lean_ctor_object l_Lean_mkIntDvd___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkIntDvd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(255, 71, 229, 107, 63, 192, 93, 62)}};
static const lean_ctor_object l_Lean_mkIntDvd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkIntDvd___closed__2_value_aux_0),((lean_object*)&l_Lean_mkIntDvd___closed__1_value),LEAN_SCALAR_PTR_LITERAL(233, 16, 181, 127, 123, 63, 3, 18)}};
static const lean_object* l_Lean_mkIntDvd___closed__2 = (const lean_object*)&l_Lean_mkIntDvd___closed__2_value;
static lean_once_cell_t l_Lean_mkIntDvd___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkIntDvd___closed__3;
static const lean_string_object l_Lean_mkIntDvd___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instDvd"};
static const lean_object* l_Lean_mkIntDvd___closed__4 = (const lean_object*)&l_Lean_mkIntDvd___closed__4_value;
static const lean_ctor_object l_Lean_mkIntDvd___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Int_mkType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_mkIntDvd___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkIntDvd___closed__5_value_aux_0),((lean_object*)&l_Lean_mkIntDvd___closed__4_value),LEAN_SCALAR_PTR_LITERAL(164, 20, 243, 72, 185, 226, 91, 120)}};
static const lean_object* l_Lean_mkIntDvd___closed__5 = (const lean_object*)&l_Lean_mkIntDvd___closed__5_value;
static lean_once_cell_t l_Lean_mkIntDvd___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkIntDvd___closed__6;
LEAN_EXPORT lean_object* l_Lean_mkIntDvd(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkIntLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instOfNat"};
static const lean_object* l_Lean_mkIntLit___closed__0 = (const lean_object*)&l_Lean_mkIntLit___closed__0_value;
static const lean_ctor_object l_Lean_mkIntLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkIntLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 68, 253, 199, 38, 151, 242, 146)}};
static const lean_object* l_Lean_mkIntLit___closed__1 = (const lean_object*)&l_Lean_mkIntLit___closed__1_value;
static lean_once_cell_t l_Lean_mkIntLit___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkIntLit___closed__2;
static lean_once_cell_t l_Lean_mkIntLit___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkIntLit___closed__3;
LEAN_EXPORT lean_object* l_Lean_mkIntLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkIntLit___boxed(lean_object*);
static const lean_string_object l_Lean_reflBoolTrue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l_Lean_reflBoolTrue___closed__0 = (const lean_object*)&l_Lean_reflBoolTrue___closed__0_value;
static const lean_ctor_object l_Lean_reflBoolTrue___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_isLHSGoal_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_reflBoolTrue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_reflBoolTrue___closed__1_value_aux_0),((lean_object*)&l_Lean_reflBoolTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l_Lean_reflBoolTrue___closed__1 = (const lean_object*)&l_Lean_reflBoolTrue___closed__1_value;
static lean_once_cell_t l_Lean_reflBoolTrue___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_reflBoolTrue___closed__2;
static lean_once_cell_t l_Lean_reflBoolTrue___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_reflBoolTrue___closed__3;
static lean_once_cell_t l_Lean_reflBoolTrue___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_reflBoolTrue___closed__4;
static const lean_ctor_object l_Lean_reflBoolTrue___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isBoolFalse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l_Lean_reflBoolTrue___closed__5 = (const lean_object*)&l_Lean_reflBoolTrue___closed__5_value;
static lean_once_cell_t l_Lean_reflBoolTrue___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_reflBoolTrue___closed__6;
static lean_once_cell_t l_Lean_reflBoolTrue___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_reflBoolTrue___closed__7;
static lean_once_cell_t l_Lean_reflBoolTrue___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_reflBoolTrue___closed__8;
LEAN_EXPORT lean_object* l_Lean_reflBoolTrue;
static lean_once_cell_t l_Lean_reflBoolFalse___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_reflBoolFalse___closed__0;
static lean_once_cell_t l_Lean_reflBoolFalse___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_reflBoolFalse___closed__1;
LEAN_EXPORT lean_object* l_Lean_reflBoolFalse;
static const lean_string_object l_Lean_eagerReflBoolTrue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "eagerReduce"};
static const lean_object* l_Lean_eagerReflBoolTrue___closed__0 = (const lean_object*)&l_Lean_eagerReflBoolTrue___closed__0_value;
static const lean_ctor_object l_Lean_eagerReflBoolTrue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_eagerReflBoolTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(238, 243, 67, 12, 220, 84, 120, 222)}};
static const lean_object* l_Lean_eagerReflBoolTrue___closed__1 = (const lean_object*)&l_Lean_eagerReflBoolTrue___closed__1_value;
static lean_once_cell_t l_Lean_eagerReflBoolTrue___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_eagerReflBoolTrue___closed__2;
static lean_once_cell_t l_Lean_eagerReflBoolTrue___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_eagerReflBoolTrue___closed__3;
static lean_once_cell_t l_Lean_eagerReflBoolTrue___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_eagerReflBoolTrue___closed__4;
LEAN_EXPORT lean_object* l_Lean_eagerReflBoolTrue;
static lean_once_cell_t l_Lean_eagerReflBoolFalse___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_eagerReflBoolFalse___closed__0;
static lean_once_cell_t l_Lean_eagerReflBoolFalse___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_eagerReflBoolFalse___closed__1;
LEAN_EXPORT lean_object* l_Lean_eagerReflBoolFalse;
static const lean_string_object l_Lean_Expr_replaceFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Expr.replaceFn"};
static const lean_object* l_Lean_Expr_replaceFn___closed__0 = (const lean_object*)&l_Lean_Expr_replaceFn___closed__0_value;
static const lean_string_object l_Lean_Expr_replaceFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "function application or constant expected"};
static const lean_object* l_Lean_Expr_replaceFn___closed__1 = (const lean_object*)&l_Lean_Expr_replaceFn___closed__1_value;
static lean_once_cell_t l_Lean_Expr_replaceFn___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_replaceFn___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Literal_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Literal_ctorIdx___impl(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_ptr_tag(v_t_5_) == 0)
{
lean_object* v_val_7_; lean_object* v___x_8_; 
v_val_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_val_7_);
lean_dec_ref_known(v_t_5_, 1);
v___x_8_ = lean_apply_1(v_k_6_, v_val_7_);
return v___x_8_;
}
else
{
lean_object* v_val_9_; lean_object* v___x_10_; 
v_val_9_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_val_9_);
lean_dec_ref(v_t_5_);
v___x_10_ = lean_apply_1(v_k_6_, v_val_9_);
return v___x_10_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_ctorElim(lean_object* v_motive_11_, lean_object* v_ctorIdx_12_, lean_object* v_t_13_, lean_object* v_h_14_, lean_object* v_k_15_){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = l_Lean_Literal_ctorElim___redArg(v_t_13_, v_k_15_);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_ctorElim___boxed(lean_object* v_motive_17_, lean_object* v_ctorIdx_18_, lean_object* v_t_19_, lean_object* v_h_20_, lean_object* v_k_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = l_Lean_Literal_ctorElim(v_motive_17_, v_ctorIdx_18_, v_t_19_, v_h_20_, v_k_21_);
lean_dec(v_ctorIdx_18_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_natVal_elim___redArg(lean_object* v_t_23_, lean_object* v_natVal_24_){
_start:
{
lean_object* v___x_25_; 
v___x_25_ = l_Lean_Literal_ctorElim___redArg(v_t_23_, v_natVal_24_);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_natVal_elim(lean_object* v_motive_26_, lean_object* v_t_27_, lean_object* v_h_28_, lean_object* v_natVal_29_){
_start:
{
lean_object* v___x_30_; 
v___x_30_ = l_Lean_Literal_ctorElim___redArg(v_t_27_, v_natVal_29_);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_strVal_elim___redArg(lean_object* v_t_31_, lean_object* v_strVal_32_){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = l_Lean_Literal_ctorElim___redArg(v_t_31_, v_strVal_32_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_strVal_elim(lean_object* v_motive_34_, lean_object* v_t_35_, lean_object* v_h_36_, lean_object* v_strVal_37_){
_start:
{
lean_object* v___x_38_; 
v___x_38_ = l_Lean_Literal_ctorElim___redArg(v_t_35_, v_strVal_37_);
return v___x_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_byteArrayVal_elim___redArg(lean_object* v_t_39_, lean_object* v_byteArrayVal_40_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = l_Lean_Literal_ctorElim___redArg(v_t_39_, v_byteArrayVal_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_byteArrayVal_elim(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_byteArrayVal_45_){
_start:
{
lean_object* v___x_46_; 
v___x_46_ = l_Lean_Literal_ctorElim___redArg(v_t_43_, v_byteArrayVal_45_);
return v___x_46_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqLiteral_beq(lean_object* v_x_51_, lean_object* v_x_52_){
_start:
{
switch(lean_ptr_tag(v_x_51_))
{
case 0:
{
if (lean_ptr_tag(v_x_52_) == 0)
{
lean_object* v_val_53_; lean_object* v_val_54_; uint8_t v___x_55_; 
v_val_53_ = lean_ctor_get(v_x_51_, 0);
v_val_54_ = lean_ctor_get(v_x_52_, 0);
v___x_55_ = lean_nat_dec_eq(v_val_53_, v_val_54_);
return v___x_55_;
}
else
{
uint8_t v___x_56_; 
v___x_56_ = 0;
return v___x_56_;
}
}
case 1:
{
if (lean_ptr_tag(v_x_52_) == 1)
{
lean_object* v_val_57_; lean_object* v_val_58_; uint8_t v___x_59_; 
v_val_57_ = lean_ctor_get(v_x_51_, 0);
v_val_58_ = lean_ctor_get(v_x_52_, 0);
v___x_59_ = lean_string_dec_eq(v_val_57_, v_val_58_);
return v___x_59_;
}
else
{
uint8_t v___x_60_; 
v___x_60_ = 0;
return v___x_60_;
}
}
case 2:
{
if (lean_ptr_tag(v_x_52_) == 2)
{
lean_object* v_val_61_; lean_object* v_val_62_; uint8_t v___x_63_; 
v_val_61_ = lean_ctor_get(v_x_51_, 0);
v_val_62_ = lean_ctor_get(v_x_52_, 0);
v___x_63_ = lean_sarray_dec_eq(v_val_61_, v_val_62_);
return v___x_63_;
}
else
{
uint8_t v___x_64_; 
v___x_64_ = 0;
return v___x_64_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqLiteral_beq___boxed(lean_object* v_x_65_, lean_object* v_x_66_){
_start:
{
uint8_t v_res_67_; lean_object* v_r_68_; 
v_res_67_ = l_Lean_instBEqLiteral_beq(v_x_65_, v_x_66_);
lean_dec_ref(v_x_66_);
lean_dec_ref(v_x_65_);
v_r_68_ = lean_box(v_res_67_);
return v_r_68_;
}
}
static lean_object* _init_l_Lean_instReprLiteral_repr___closed__3(void){
_start:
{
lean_object* v___x_77_; lean_object* v___x_78_; 
v___x_77_ = lean_unsigned_to_nat(2u);
v___x_78_ = lean_nat_to_int(v___x_77_);
return v___x_78_;
}
}
static lean_object* _init_l_Lean_instReprLiteral_repr___closed__4(void){
_start:
{
lean_object* v___x_79_; lean_object* v___x_80_; 
v___x_79_ = lean_unsigned_to_nat(1u);
v___x_80_ = lean_nat_to_int(v___x_79_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLiteral_repr(lean_object* v_x_93_, lean_object* v_prec_94_){
_start:
{
switch(lean_ptr_tag(v_x_93_))
{
case 0:
{
lean_object* v_val_95_; lean_object* v___x_97_; uint8_t v_isShared_98_; uint8_t v_isSharedCheck_115_; 
v_val_95_ = lean_ctor_get(v_x_93_, 0);
v_isSharedCheck_115_ = !lean_is_exclusive(v_x_93_);
if (v_isSharedCheck_115_ == 0)
{
v___x_97_ = v_x_93_;
v_isShared_98_ = v_isSharedCheck_115_;
goto v_resetjp_96_;
}
else
{
lean_inc(v_val_95_);
lean_dec(v_x_93_);
v___x_97_ = lean_box(0);
v_isShared_98_ = v_isSharedCheck_115_;
goto v_resetjp_96_;
}
v_resetjp_96_:
{
lean_object* v___y_100_; lean_object* v___x_111_; uint8_t v___x_112_; 
v___x_111_ = lean_unsigned_to_nat(1024u);
v___x_112_ = lean_nat_dec_le(v___x_111_, v_prec_94_);
if (v___x_112_ == 0)
{
lean_object* v___x_113_; 
v___x_113_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_100_ = v___x_113_;
goto v___jp_99_;
}
else
{
lean_object* v___x_114_; 
v___x_114_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_100_ = v___x_114_;
goto v___jp_99_;
}
v___jp_99_:
{
lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_104_; 
v___x_101_ = ((lean_object*)(l_Lean_instReprLiteral_repr___closed__2));
v___x_102_ = l_Nat_reprFast(v_val_95_);
lean_dec(v_val_95_);
if (v_isShared_98_ == 0)
{
lean_ctor_set_tag(v___x_97_, 3);
lean_ctor_set(v___x_97_, 0, v___x_102_);
v___x_104_ = v___x_97_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_110_; 
v_reuseFailAlloc_110_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_110_, 0, v___x_102_);
v___x_104_ = v_reuseFailAlloc_110_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
lean_object* v___x_105_; lean_object* v___x_106_; uint8_t v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_105_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_105_, 0, v___x_101_);
lean_ctor_set(v___x_105_, 1, v___x_104_);
lean_inc(v___y_100_);
v___x_106_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_106_, 0, v___y_100_);
lean_ctor_set(v___x_106_, 1, v___x_105_);
v___x_107_ = 0;
v___x_108_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_108_, 0, v___x_106_);
lean_ctor_set_uint8(v___x_108_, sizeof(void*)*1, v___x_107_);
v___x_109_ = l_Repr_addAppParen(v___x_108_, v_prec_94_);
return v___x_109_;
}
}
}
}
case 1:
{
lean_object* v_val_116_; lean_object* v___x_118_; uint8_t v_isShared_119_; uint8_t v_isSharedCheck_136_; 
v_val_116_ = lean_ctor_get(v_x_93_, 0);
v_isSharedCheck_136_ = !lean_is_exclusive(v_x_93_);
if (v_isSharedCheck_136_ == 0)
{
v___x_118_ = v_x_93_;
v_isShared_119_ = v_isSharedCheck_136_;
goto v_resetjp_117_;
}
else
{
lean_inc(v_val_116_);
lean_dec(v_x_93_);
v___x_118_ = lean_box(0);
v_isShared_119_ = v_isSharedCheck_136_;
goto v_resetjp_117_;
}
v_resetjp_117_:
{
lean_object* v___y_121_; lean_object* v___x_132_; uint8_t v___x_133_; 
v___x_132_ = lean_unsigned_to_nat(1024u);
v___x_133_ = lean_nat_dec_le(v___x_132_, v_prec_94_);
if (v___x_133_ == 0)
{
lean_object* v___x_134_; 
v___x_134_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_121_ = v___x_134_;
goto v___jp_120_;
}
else
{
lean_object* v___x_135_; 
v___x_135_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_121_ = v___x_135_;
goto v___jp_120_;
}
v___jp_120_:
{
lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_125_; 
v___x_122_ = ((lean_object*)(l_Lean_instReprLiteral_repr___closed__7));
v___x_123_ = l_String_quote(v_val_116_);
if (v_isShared_119_ == 0)
{
lean_ctor_set_tag(v___x_118_, 3);
lean_ctor_set(v___x_118_, 0, v___x_123_);
v___x_125_ = v___x_118_;
goto v_reusejp_124_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v___x_123_);
v___x_125_ = v_reuseFailAlloc_131_;
goto v_reusejp_124_;
}
v_reusejp_124_:
{
lean_object* v___x_126_; lean_object* v___x_127_; uint8_t v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_126_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_126_, 0, v___x_122_);
lean_ctor_set(v___x_126_, 1, v___x_125_);
lean_inc(v___y_121_);
v___x_127_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_127_, 0, v___y_121_);
lean_ctor_set(v___x_127_, 1, v___x_126_);
v___x_128_ = 0;
v___x_129_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_129_, 0, v___x_127_);
lean_ctor_set_uint8(v___x_129_, sizeof(void*)*1, v___x_128_);
v___x_130_ = l_Repr_addAppParen(v___x_129_, v_prec_94_);
return v___x_130_;
}
}
}
}
case 2:
{
lean_object* v_val_137_; lean_object* v___x_139_; uint8_t v_isShared_140_; uint8_t v_isSharedCheck_157_; 
v_val_137_ = lean_ctor_get(v_x_93_, 0);
v_isSharedCheck_157_ = !lean_is_exclusive(v_x_93_);
if (v_isSharedCheck_157_ == 0)
{
v___x_139_ = v_x_93_;
v_isShared_140_ = v_isSharedCheck_157_;
goto v_resetjp_138_;
}
else
{
lean_inc(v_val_137_);
lean_dec(v_x_93_);
v___x_139_ = lean_box(0);
v_isShared_140_ = v_isSharedCheck_157_;
goto v_resetjp_138_;
}
v_resetjp_138_:
{
lean_object* v___y_142_; lean_object* v___x_153_; uint8_t v___x_154_; 
v___x_153_ = lean_unsigned_to_nat(1024u);
v___x_154_ = lean_nat_dec_le(v___x_153_, v_prec_94_);
if (v___x_154_ == 0)
{
lean_object* v___x_155_; 
v___x_155_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_142_ = v___x_155_;
goto v___jp_141_;
}
else
{
lean_object* v___x_156_; 
v___x_156_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_142_ = v___x_156_;
goto v___jp_141_;
}
v___jp_141_:
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_146_; 
v___x_143_ = ((lean_object*)(l_Lean_instReprLiteral_repr___closed__10));
v___x_144_ = l_ByteArray_quote(v_val_137_);
lean_dec_ref(v_val_137_);
if (v_isShared_140_ == 0)
{
lean_ctor_set_tag(v___x_139_, 3);
lean_ctor_set(v___x_139_, 0, v___x_144_);
v___x_146_ = v___x_139_;
goto v_reusejp_145_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v___x_144_);
v___x_146_ = v_reuseFailAlloc_152_;
goto v_reusejp_145_;
}
v_reusejp_145_:
{
lean_object* v___x_147_; lean_object* v___x_148_; uint8_t v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_147_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_147_, 0, v___x_143_);
lean_ctor_set(v___x_147_, 1, v___x_146_);
lean_inc(v___y_142_);
v___x_148_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_148_, 0, v___y_142_);
lean_ctor_set(v___x_148_, 1, v___x_147_);
v___x_149_ = 0;
v___x_150_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_150_, 0, v___x_148_);
lean_ctor_set_uint8(v___x_150_, sizeof(void*)*1, v___x_149_);
v___x_151_ = l_Repr_addAppParen(v___x_150_, v_prec_94_);
return v___x_151_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLiteral_repr___boxed(lean_object* v_x_158_, lean_object* v_prec_159_){
_start:
{
lean_object* v_res_160_; 
v_res_160_ = l_Lean_instReprLiteral_repr(v_x_158_, v_prec_159_);
lean_dec(v_prec_159_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_natHash___boxed(lean_object* v_n_164_){
_start:
{
uint64_t v_res_165_; lean_object* v_r_166_; 
v_res_165_ = lean_nat_hash(v_n_164_);
lean_dec(v_n_164_);
v_r_166_ = lean_box_uint64(v_res_165_);
return v_r_166_;
}
}
LEAN_EXPORT uint64_t l_Lean_Literal_hash(lean_object* v_x_167_){
_start:
{
switch(lean_ptr_tag(v_x_167_))
{
case 0:
{
lean_object* v_val_168_; uint64_t v___x_169_; 
v_val_168_ = lean_ctor_get(v_x_167_, 0);
v___x_169_ = lean_nat_hash(v_val_168_);
return v___x_169_;
}
case 1:
{
lean_object* v_val_170_; uint64_t v___x_171_; 
v_val_170_ = lean_ctor_get(v_x_167_, 0);
v___x_171_ = lean_string_hash(v_val_170_);
return v___x_171_;
}
case 2:
{
lean_object* v_val_172_; uint64_t v___x_173_; 
v_val_172_ = lean_ctor_get(v_x_167_, 0);
v___x_173_ = lean_byte_array_hash(v_val_172_);
return v___x_173_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_hash___boxed(lean_object* v_x_174_){
_start:
{
uint64_t v_res_175_; lean_object* v_r_176_; 
v_res_175_ = l_Lean_Literal_hash(v_x_174_);
lean_dec_ref(v_x_174_);
v_r_176_ = lean_box_uint64(v_res_175_);
return v_r_176_;
}
}
LEAN_EXPORT uint8_t l_Lean_Literal_lt(lean_object* v_x_179_, lean_object* v_x_180_){
_start:
{
switch(lean_ptr_tag(v_x_179_))
{
case 0:
{
if (lean_ptr_tag(v_x_180_) == 0)
{
lean_object* v_val_181_; lean_object* v_val_182_; uint8_t v___x_183_; 
v_val_181_ = lean_ctor_get(v_x_179_, 0);
v_val_182_ = lean_ctor_get(v_x_180_, 0);
v___x_183_ = lean_nat_dec_lt(v_val_181_, v_val_182_);
return v___x_183_;
}
else
{
uint8_t v___x_184_; 
v___x_184_ = 1;
return v___x_184_;
}
}
case 1:
{
switch(lean_ptr_tag(v_x_180_))
{
case 2:
{
uint8_t v___x_185_; 
v___x_185_ = 1;
return v___x_185_;
}
case 1:
{
lean_object* v_val_186_; lean_object* v_val_187_; uint8_t v___x_188_; 
v_val_186_ = lean_ctor_get(v_x_179_, 0);
v_val_187_ = lean_ctor_get(v_x_180_, 0);
v___x_188_ = lean_string_dec_lt(v_val_186_, v_val_187_);
return v___x_188_;
}
default: 
{
uint8_t v___x_189_; 
v___x_189_ = 0;
return v___x_189_;
}
}
}
case 2:
{
if (lean_ptr_tag(v_x_180_) == 2)
{
lean_object* v_val_190_; lean_object* v_val_191_; uint8_t v___x_192_; 
v_val_190_ = lean_ctor_get(v_x_179_, 0);
v_val_191_ = lean_ctor_get(v_x_180_, 0);
v___x_192_ = lean_byte_array_dec_lt(v_val_190_, v_val_191_);
return v___x_192_;
}
else
{
uint8_t v___x_193_; 
v___x_193_ = 0;
return v___x_193_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_lt___boxed(lean_object* v_x_194_, lean_object* v_x_195_){
_start:
{
uint8_t v_res_196_; lean_object* v_r_197_; 
v_res_196_ = l_Lean_Literal_lt(v_x_194_, v_x_195_);
lean_dec_ref(v_x_195_);
lean_dec_ref(v_x_194_);
v_r_197_ = lean_box(v_res_196_);
return v_r_197_;
}
}
static lean_object* _init_l_Lean_instLTLiteral(void){
_start:
{
lean_object* v___x_198_; 
v___x_198_ = lean_box(0);
return v___x_198_;
}
}
LEAN_EXPORT uint8_t l_Lean_instDecidableLtLiteral(lean_object* v_a_199_, lean_object* v_b_200_){
_start:
{
uint8_t v___x_201_; 
v___x_201_ = l_Lean_Literal_lt(v_a_199_, v_b_200_);
return v___x_201_;
}
}
LEAN_EXPORT lean_object* l_Lean_instDecidableLtLiteral___boxed(lean_object* v_a_202_, lean_object* v_b_203_){
_start:
{
uint8_t v_res_204_; lean_object* v_r_205_; 
v_res_204_ = l_Lean_instDecidableLtLiteral(v_a_202_, v_b_203_);
lean_dec_ref(v_b_203_);
lean_dec_ref(v_a_202_);
v_r_205_ = lean_box(v_res_204_);
return v_r_205_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorIdx___impl(uint8_t v_x_206_){
_start:
{
lean_object* v___x_207_; lean_object* v___x_208_; 
v___x_207_ = lean_box(v_x_206_);
v___x_208_ = lean_obj_tag_nat(v___x_207_);
lean_dec(v___x_207_);
return v___x_208_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorIdx___impl___boxed(lean_object* v_x_209_){
_start:
{
uint8_t v_x_4__boxed_210_; lean_object* v_res_211_; 
v_x_4__boxed_210_ = lean_unbox(v_x_209_);
v_res_211_ = l_Lean_BinderInfo_ctorIdx___impl(v_x_4__boxed_210_);
return v_res_211_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorElim___redArg(lean_object* v_k_212_){
_start:
{
lean_inc(v_k_212_);
return v_k_212_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorElim___redArg___boxed(lean_object* v_k_213_){
_start:
{
lean_object* v_res_214_; 
v_res_214_ = l_Lean_BinderInfo_ctorElim___redArg(v_k_213_);
lean_dec(v_k_213_);
return v_res_214_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorElim(lean_object* v_motive_215_, lean_object* v_ctorIdx_216_, uint8_t v_t_217_, lean_object* v_h_218_, lean_object* v_k_219_){
_start:
{
lean_inc(v_k_219_);
return v_k_219_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_ctorElim___boxed(lean_object* v_motive_220_, lean_object* v_ctorIdx_221_, lean_object* v_t_222_, lean_object* v_h_223_, lean_object* v_k_224_){
_start:
{
uint8_t v_t_boxed_225_; lean_object* v_res_226_; 
v_t_boxed_225_ = lean_unbox(v_t_222_);
v_res_226_ = l_Lean_BinderInfo_ctorElim(v_motive_220_, v_ctorIdx_221_, v_t_boxed_225_, v_h_223_, v_k_224_);
lean_dec(v_k_224_);
lean_dec(v_ctorIdx_221_);
return v_res_226_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_default_elim___redArg(lean_object* v_default_227_){
_start:
{
lean_inc(v_default_227_);
return v_default_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_default_elim___redArg___boxed(lean_object* v_default_228_){
_start:
{
lean_object* v_res_229_; 
v_res_229_ = l_Lean_BinderInfo_default_elim___redArg(v_default_228_);
lean_dec(v_default_228_);
return v_res_229_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_default_elim(lean_object* v_motive_230_, uint8_t v_t_231_, lean_object* v_h_232_, lean_object* v_default_233_){
_start:
{
lean_inc(v_default_233_);
return v_default_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_default_elim___boxed(lean_object* v_motive_234_, lean_object* v_t_235_, lean_object* v_h_236_, lean_object* v_default_237_){
_start:
{
uint8_t v_t_boxed_238_; lean_object* v_res_239_; 
v_t_boxed_238_ = lean_unbox(v_t_235_);
v_res_239_ = l_Lean_BinderInfo_default_elim(v_motive_234_, v_t_boxed_238_, v_h_236_, v_default_237_);
lean_dec(v_default_237_);
return v_res_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_implicit_elim___redArg(lean_object* v_implicit_240_){
_start:
{
lean_inc(v_implicit_240_);
return v_implicit_240_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_implicit_elim___redArg___boxed(lean_object* v_implicit_241_){
_start:
{
lean_object* v_res_242_; 
v_res_242_ = l_Lean_BinderInfo_implicit_elim___redArg(v_implicit_241_);
lean_dec(v_implicit_241_);
return v_res_242_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_implicit_elim(lean_object* v_motive_243_, uint8_t v_t_244_, lean_object* v_h_245_, lean_object* v_implicit_246_){
_start:
{
lean_inc(v_implicit_246_);
return v_implicit_246_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_implicit_elim___boxed(lean_object* v_motive_247_, lean_object* v_t_248_, lean_object* v_h_249_, lean_object* v_implicit_250_){
_start:
{
uint8_t v_t_boxed_251_; lean_object* v_res_252_; 
v_t_boxed_251_ = lean_unbox(v_t_248_);
v_res_252_ = l_Lean_BinderInfo_implicit_elim(v_motive_247_, v_t_boxed_251_, v_h_249_, v_implicit_250_);
lean_dec(v_implicit_250_);
return v_res_252_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_strictImplicit_elim___redArg(lean_object* v_strictImplicit_253_){
_start:
{
lean_inc(v_strictImplicit_253_);
return v_strictImplicit_253_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_strictImplicit_elim___redArg___boxed(lean_object* v_strictImplicit_254_){
_start:
{
lean_object* v_res_255_; 
v_res_255_ = l_Lean_BinderInfo_strictImplicit_elim___redArg(v_strictImplicit_254_);
lean_dec(v_strictImplicit_254_);
return v_res_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_strictImplicit_elim(lean_object* v_motive_256_, uint8_t v_t_257_, lean_object* v_h_258_, lean_object* v_strictImplicit_259_){
_start:
{
lean_inc(v_strictImplicit_259_);
return v_strictImplicit_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_strictImplicit_elim___boxed(lean_object* v_motive_260_, lean_object* v_t_261_, lean_object* v_h_262_, lean_object* v_strictImplicit_263_){
_start:
{
uint8_t v_t_boxed_264_; lean_object* v_res_265_; 
v_t_boxed_264_ = lean_unbox(v_t_261_);
v_res_265_ = l_Lean_BinderInfo_strictImplicit_elim(v_motive_260_, v_t_boxed_264_, v_h_262_, v_strictImplicit_263_);
lean_dec(v_strictImplicit_263_);
return v_res_265_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_instImplicit_elim___redArg(lean_object* v_instImplicit_266_){
_start:
{
lean_inc(v_instImplicit_266_);
return v_instImplicit_266_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_instImplicit_elim___redArg___boxed(lean_object* v_instImplicit_267_){
_start:
{
lean_object* v_res_268_; 
v_res_268_ = l_Lean_BinderInfo_instImplicit_elim___redArg(v_instImplicit_267_);
lean_dec(v_instImplicit_267_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_instImplicit_elim(lean_object* v_motive_269_, uint8_t v_t_270_, lean_object* v_h_271_, lean_object* v_instImplicit_272_){
_start:
{
lean_inc(v_instImplicit_272_);
return v_instImplicit_272_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_instImplicit_elim___boxed(lean_object* v_motive_273_, lean_object* v_t_274_, lean_object* v_h_275_, lean_object* v_instImplicit_276_){
_start:
{
uint8_t v_t_boxed_277_; lean_object* v_res_278_; 
v_t_boxed_277_ = lean_unbox(v_t_274_);
v_res_278_ = l_Lean_BinderInfo_instImplicit_elim(v_motive_273_, v_t_boxed_277_, v_h_275_, v_instImplicit_276_);
lean_dec(v_instImplicit_276_);
return v_res_278_;
}
}
static uint8_t _init_l_Lean_instInhabitedBinderInfo_default(void){
_start:
{
uint8_t v___x_279_; 
v___x_279_ = 0;
return v___x_279_;
}
}
static uint8_t _init_l_Lean_instInhabitedBinderInfo(void){
_start:
{
uint8_t v___x_280_; 
v___x_280_ = 0;
return v___x_280_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t v_x_281_, uint8_t v_y_282_){
_start:
{
lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; uint8_t v___x_287_; 
v___x_283_ = lean_box(v_x_281_);
v___x_284_ = lean_obj_tag_nat(v___x_283_);
lean_dec(v___x_283_);
v___x_285_ = lean_box(v_y_282_);
v___x_286_ = lean_obj_tag_nat(v___x_285_);
lean_dec(v___x_285_);
v___x_287_ = lean_nat_dec_eq(v___x_284_, v___x_286_);
return v___x_287_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqBinderInfo_beq___boxed(lean_object* v_x_288_, lean_object* v_y_289_){
_start:
{
uint8_t v_x_24__boxed_290_; uint8_t v_y_25__boxed_291_; uint8_t v_res_292_; lean_object* v_r_293_; 
v_x_24__boxed_290_ = lean_unbox(v_x_288_);
v_y_25__boxed_291_ = lean_unbox(v_y_289_);
v_res_292_ = l_Lean_instBEqBinderInfo_beq(v_x_24__boxed_290_, v_y_25__boxed_291_);
v_r_293_ = lean_box(v_res_292_);
return v_r_293_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprBinderInfo_repr(uint8_t v_x_308_, lean_object* v_prec_309_){
_start:
{
lean_object* v___y_311_; lean_object* v___y_318_; lean_object* v___y_325_; lean_object* v___y_332_; 
switch(v_x_308_)
{
case 0:
{
lean_object* v___x_338_; uint8_t v___x_339_; 
v___x_338_ = lean_unsigned_to_nat(1024u);
v___x_339_ = lean_nat_dec_le(v___x_338_, v_prec_309_);
if (v___x_339_ == 0)
{
lean_object* v___x_340_; 
v___x_340_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_311_ = v___x_340_;
goto v___jp_310_;
}
else
{
lean_object* v___x_341_; 
v___x_341_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_311_ = v___x_341_;
goto v___jp_310_;
}
}
case 1:
{
lean_object* v___x_342_; uint8_t v___x_343_; 
v___x_342_ = lean_unsigned_to_nat(1024u);
v___x_343_ = lean_nat_dec_le(v___x_342_, v_prec_309_);
if (v___x_343_ == 0)
{
lean_object* v___x_344_; 
v___x_344_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_318_ = v___x_344_;
goto v___jp_317_;
}
else
{
lean_object* v___x_345_; 
v___x_345_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_318_ = v___x_345_;
goto v___jp_317_;
}
}
case 2:
{
lean_object* v___x_346_; uint8_t v___x_347_; 
v___x_346_ = lean_unsigned_to_nat(1024u);
v___x_347_ = lean_nat_dec_le(v___x_346_, v_prec_309_);
if (v___x_347_ == 0)
{
lean_object* v___x_348_; 
v___x_348_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_325_ = v___x_348_;
goto v___jp_324_;
}
else
{
lean_object* v___x_349_; 
v___x_349_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_325_ = v___x_349_;
goto v___jp_324_;
}
}
case 3:
{
lean_object* v___x_350_; uint8_t v___x_351_; 
v___x_350_ = lean_unsigned_to_nat(1024u);
v___x_351_ = lean_nat_dec_le(v___x_350_, v_prec_309_);
if (v___x_351_ == 0)
{
lean_object* v___x_352_; 
v___x_352_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_332_ = v___x_352_;
goto v___jp_331_;
}
else
{
lean_object* v___x_353_; 
v___x_353_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_332_ = v___x_353_;
goto v___jp_331_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_310_:
{
lean_object* v___x_312_; lean_object* v___x_313_; uint8_t v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; 
v___x_312_ = ((lean_object*)(l_Lean_instReprBinderInfo_repr___closed__1));
lean_inc(v___y_311_);
v___x_313_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_313_, 0, v___y_311_);
lean_ctor_set(v___x_313_, 1, v___x_312_);
v___x_314_ = 0;
v___x_315_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_315_, 0, v___x_313_);
lean_ctor_set_uint8(v___x_315_, sizeof(void*)*1, v___x_314_);
v___x_316_ = l_Repr_addAppParen(v___x_315_, v_prec_309_);
return v___x_316_;
}
v___jp_317_:
{
lean_object* v___x_319_; lean_object* v___x_320_; uint8_t v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; 
v___x_319_ = ((lean_object*)(l_Lean_instReprBinderInfo_repr___closed__3));
lean_inc(v___y_318_);
v___x_320_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_320_, 0, v___y_318_);
lean_ctor_set(v___x_320_, 1, v___x_319_);
v___x_321_ = 0;
v___x_322_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_322_, 0, v___x_320_);
lean_ctor_set_uint8(v___x_322_, sizeof(void*)*1, v___x_321_);
v___x_323_ = l_Repr_addAppParen(v___x_322_, v_prec_309_);
return v___x_323_;
}
v___jp_324_:
{
lean_object* v___x_326_; lean_object* v___x_327_; uint8_t v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_326_ = ((lean_object*)(l_Lean_instReprBinderInfo_repr___closed__5));
lean_inc(v___y_325_);
v___x_327_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_327_, 0, v___y_325_);
lean_ctor_set(v___x_327_, 1, v___x_326_);
v___x_328_ = 0;
v___x_329_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_329_, 0, v___x_327_);
lean_ctor_set_uint8(v___x_329_, sizeof(void*)*1, v___x_328_);
v___x_330_ = l_Repr_addAppParen(v___x_329_, v_prec_309_);
return v___x_330_;
}
v___jp_331_:
{
lean_object* v___x_333_; lean_object* v___x_334_; uint8_t v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; 
v___x_333_ = ((lean_object*)(l_Lean_instReprBinderInfo_repr___closed__7));
lean_inc(v___y_332_);
v___x_334_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_334_, 0, v___y_332_);
lean_ctor_set(v___x_334_, 1, v___x_333_);
v___x_335_ = 0;
v___x_336_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_336_, 0, v___x_334_);
lean_ctor_set_uint8(v___x_336_, sizeof(void*)*1, v___x_335_);
v___x_337_ = l_Repr_addAppParen(v___x_336_, v_prec_309_);
return v___x_337_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprBinderInfo_repr___boxed(lean_object* v_x_354_, lean_object* v_prec_355_){
_start:
{
uint8_t v_x_221__boxed_356_; lean_object* v_res_357_; 
v_x_221__boxed_356_ = lean_unbox(v_x_354_);
v_res_357_ = l_Lean_instReprBinderInfo_repr(v_x_221__boxed_356_, v_prec_355_);
lean_dec(v_prec_355_);
return v_res_357_;
}
}
LEAN_EXPORT uint64_t l_Lean_BinderInfo_hash(uint8_t v_x_360_){
_start:
{
switch(v_x_360_)
{
case 0:
{
uint64_t v___x_361_; 
v___x_361_ = 947ULL;
return v___x_361_;
}
case 1:
{
uint64_t v___x_362_; 
v___x_362_ = 1019ULL;
return v___x_362_;
}
case 2:
{
uint64_t v___x_363_; 
v___x_363_ = 1087ULL;
return v___x_363_;
}
case 3:
{
uint64_t v___x_364_; 
v___x_364_ = 1153ULL;
return v___x_364_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_hash___boxed(lean_object* v_x_365_){
_start:
{
uint8_t v_x_52__boxed_366_; uint64_t v_res_367_; lean_object* v_r_368_; 
v_x_52__boxed_366_ = lean_unbox(v_x_365_);
v_res_367_ = l_Lean_BinderInfo_hash(v_x_52__boxed_366_);
v_r_368_ = lean_box_uint64(v_res_367_);
return v_r_368_;
}
}
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isExplicit(uint8_t v_x_369_){
_start:
{
switch(v_x_369_)
{
case 1:
{
uint8_t v___x_370_; 
v___x_370_ = 0;
return v___x_370_;
}
case 2:
{
uint8_t v___x_371_; 
v___x_371_ = 0;
return v___x_371_;
}
case 3:
{
uint8_t v___x_372_; 
v___x_372_ = 0;
return v___x_372_;
}
default: 
{
uint8_t v___x_373_; 
v___x_373_ = 1;
return v___x_373_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isExplicit___boxed(lean_object* v_x_374_){
_start:
{
uint8_t v_x_27__boxed_375_; uint8_t v_res_376_; lean_object* v_r_377_; 
v_x_27__boxed_375_ = lean_unbox(v_x_374_);
v_res_376_ = l_Lean_BinderInfo_isExplicit(v_x_27__boxed_375_);
v_r_377_ = lean_box(v_res_376_);
return v_r_377_;
}
}
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isInstImplicit(uint8_t v_x_380_){
_start:
{
if (v_x_380_ == 3)
{
uint8_t v___x_381_; 
v___x_381_ = 1;
return v___x_381_;
}
else
{
uint8_t v___x_382_; 
v___x_382_ = 0;
return v___x_382_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isInstImplicit___boxed(lean_object* v_x_383_){
_start:
{
uint8_t v_x_17__boxed_384_; uint8_t v_res_385_; lean_object* v_r_386_; 
v_x_17__boxed_384_ = lean_unbox(v_x_383_);
v_res_385_ = l_Lean_BinderInfo_isInstImplicit(v_x_17__boxed_384_);
v_r_386_ = lean_box(v_res_385_);
return v_r_386_;
}
}
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isImplicit(uint8_t v_x_387_){
_start:
{
if (v_x_387_ == 1)
{
uint8_t v___x_388_; 
v___x_388_ = 1;
return v___x_388_;
}
else
{
uint8_t v___x_389_; 
v___x_389_ = 0;
return v___x_389_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isImplicit___boxed(lean_object* v_x_390_){
_start:
{
uint8_t v_x_17__boxed_391_; uint8_t v_res_392_; lean_object* v_r_393_; 
v_x_17__boxed_391_ = lean_unbox(v_x_390_);
v_res_392_ = l_Lean_BinderInfo_isImplicit(v_x_17__boxed_391_);
v_r_393_ = lean_box(v_res_392_);
return v_r_393_;
}
}
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isStrictImplicit(uint8_t v_x_394_){
_start:
{
if (v_x_394_ == 2)
{
uint8_t v___x_395_; 
v___x_395_ = 1;
return v___x_395_;
}
else
{
uint8_t v___x_396_; 
v___x_396_ = 0;
return v___x_396_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isStrictImplicit___boxed(lean_object* v_x_397_){
_start:
{
uint8_t v_x_17__boxed_398_; uint8_t v_res_399_; lean_object* v_r_400_; 
v_x_17__boxed_398_ = lean_unbox(v_x_397_);
v_res_399_ = l_Lean_BinderInfo_isStrictImplicit(v_x_17__boxed_398_);
v_r_400_ = lean_box(v_res_399_);
return v_r_400_;
}
}
static lean_object* _init_l_Lean_MData_empty(void){
_start:
{
lean_object* v___x_401_; 
v___x_401_ = lean_box(0);
return v___x_401_;
}
}
static uint64_t _init_l_Lean_instInhabitedData__1___aux__1(void){
_start:
{
uint64_t v___x_402_; 
v___x_402_ = 0ULL;
return v___x_402_;
}
}
static uint64_t _init_l_Lean_instInhabitedData__1(void){
_start:
{
uint64_t v___x_403_; 
v___x_403_ = 0ULL;
return v___x_403_;
}
}
LEAN_EXPORT uint32_t l_Lean_Expr_Data_hash(uint64_t v_c_404_){
_start:
{
uint32_t v___x_405_; 
v___x_405_ = lean_uint64_to_uint32(v_c_404_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hash___boxed(lean_object* v_c_406_){
_start:
{
uint64_t v_c_boxed_407_; uint32_t v_res_408_; lean_object* v_r_409_; 
v_c_boxed_407_ = lean_unbox_uint64(v_c_406_);
lean_dec_ref(v_c_406_);
v_res_408_ = l_Lean_Expr_Data_hash(v_c_boxed_407_);
v_r_409_ = lean_box_uint32(v_res_408_);
return v_r_409_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_Data_approxDepth(uint64_t v_c_412_){
_start:
{
uint64_t v___x_413_; uint64_t v___x_414_; uint64_t v___x_415_; uint64_t v___x_416_; uint8_t v___x_417_; 
v___x_413_ = 32ULL;
v___x_414_ = lean_uint64_shift_right(v_c_412_, v___x_413_);
v___x_415_ = 255ULL;
v___x_416_ = lean_uint64_land(v___x_414_, v___x_415_);
v___x_417_ = lean_uint64_to_uint8(v___x_416_);
return v___x_417_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_approxDepth___boxed(lean_object* v_c_418_){
_start:
{
uint64_t v_c_boxed_419_; uint8_t v_res_420_; lean_object* v_r_421_; 
v_c_boxed_419_ = lean_unbox_uint64(v_c_418_);
lean_dec_ref(v_c_418_);
v_res_420_ = l_Lean_Expr_Data_approxDepth(v_c_boxed_419_);
v_r_421_ = lean_box(v_res_420_);
return v_r_421_;
}
}
LEAN_EXPORT uint32_t l_Lean_Expr_Data_looseBVarRange(uint64_t v_c_422_){
_start:
{
uint64_t v___x_423_; uint64_t v___x_424_; uint32_t v___x_425_; 
v___x_423_ = 44ULL;
v___x_424_ = lean_uint64_shift_right(v_c_422_, v___x_423_);
v___x_425_ = lean_uint64_to_uint32(v___x_424_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_looseBVarRange___boxed(lean_object* v_c_426_){
_start:
{
uint64_t v_c_boxed_427_; uint32_t v_res_428_; lean_object* v_r_429_; 
v_c_boxed_427_ = lean_unbox_uint64(v_c_426_);
lean_dec_ref(v_c_426_);
v_res_428_ = l_Lean_Expr_Data_looseBVarRange(v_c_boxed_427_);
v_r_429_ = lean_box_uint32(v_res_428_);
return v_r_429_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasFVar(uint64_t v_c_430_){
_start:
{
uint64_t v___x_431_; uint64_t v___x_432_; uint64_t v___x_433_; uint64_t v___x_434_; uint8_t v___x_435_; 
v___x_431_ = 40ULL;
v___x_432_ = lean_uint64_shift_right(v_c_430_, v___x_431_);
v___x_433_ = 1ULL;
v___x_434_ = lean_uint64_land(v___x_432_, v___x_433_);
v___x_435_ = lean_uint64_dec_eq(v___x_434_, v___x_433_);
return v___x_435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasFVar___boxed(lean_object* v_c_436_){
_start:
{
uint64_t v_c_boxed_437_; uint8_t v_res_438_; lean_object* v_r_439_; 
v_c_boxed_437_ = lean_unbox_uint64(v_c_436_);
lean_dec_ref(v_c_436_);
v_res_438_ = l_Lean_Expr_Data_hasFVar(v_c_boxed_437_);
v_r_439_ = lean_box(v_res_438_);
return v_r_439_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasExprMVar(uint64_t v_c_440_){
_start:
{
uint64_t v___x_441_; uint64_t v___x_442_; uint64_t v___x_443_; uint64_t v___x_444_; uint8_t v___x_445_; 
v___x_441_ = 41ULL;
v___x_442_ = lean_uint64_shift_right(v_c_440_, v___x_441_);
v___x_443_ = 1ULL;
v___x_444_ = lean_uint64_land(v___x_442_, v___x_443_);
v___x_445_ = lean_uint64_dec_eq(v___x_444_, v___x_443_);
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasExprMVar___boxed(lean_object* v_c_446_){
_start:
{
uint64_t v_c_boxed_447_; uint8_t v_res_448_; lean_object* v_r_449_; 
v_c_boxed_447_ = lean_unbox_uint64(v_c_446_);
lean_dec_ref(v_c_446_);
v_res_448_ = l_Lean_Expr_Data_hasExprMVar(v_c_boxed_447_);
v_r_449_ = lean_box(v_res_448_);
return v_r_449_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasLevelMVar(uint64_t v_c_450_){
_start:
{
uint64_t v___x_451_; uint64_t v___x_452_; uint64_t v___x_453_; uint64_t v___x_454_; uint8_t v___x_455_; 
v___x_451_ = 42ULL;
v___x_452_ = lean_uint64_shift_right(v_c_450_, v___x_451_);
v___x_453_ = 1ULL;
v___x_454_ = lean_uint64_land(v___x_452_, v___x_453_);
v___x_455_ = lean_uint64_dec_eq(v___x_454_, v___x_453_);
return v___x_455_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasLevelMVar___boxed(lean_object* v_c_456_){
_start:
{
uint64_t v_c_boxed_457_; uint8_t v_res_458_; lean_object* v_r_459_; 
v_c_boxed_457_ = lean_unbox_uint64(v_c_456_);
lean_dec_ref(v_c_456_);
v_res_458_ = l_Lean_Expr_Data_hasLevelMVar(v_c_boxed_457_);
v_r_459_ = lean_box(v_res_458_);
return v_r_459_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasLevelParam(uint64_t v_c_460_){
_start:
{
uint64_t v___x_461_; uint64_t v___x_462_; uint64_t v___x_463_; uint64_t v___x_464_; uint8_t v___x_465_; 
v___x_461_ = 43ULL;
v___x_462_ = lean_uint64_shift_right(v_c_460_, v___x_461_);
v___x_463_ = 1ULL;
v___x_464_ = lean_uint64_land(v___x_462_, v___x_463_);
v___x_465_ = lean_uint64_dec_eq(v___x_464_, v___x_463_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasLevelParam___boxed(lean_object* v_c_466_){
_start:
{
uint64_t v_c_boxed_467_; uint8_t v_res_468_; lean_object* v_r_469_; 
v_c_boxed_467_ = lean_unbox_uint64(v_c_466_);
lean_dec_ref(v_c_466_);
v_res_468_ = l_Lean_Expr_Data_hasLevelParam(v_c_boxed_467_);
v_r_469_ = lean_box(v_res_468_);
return v_r_469_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_toUInt64___boxed(lean_object* v_a_00___x40___internal___hyg_471_){
_start:
{
uint8_t v_a_00___x40___internal___hyg_1__boxed_472_; uint64_t v_res_473_; lean_object* v_r_474_; 
v_a_00___x40___internal___hyg_1__boxed_472_ = lean_unbox(v_a_00___x40___internal___hyg_471_);
v_res_473_ = lean_uint8_to_uint64(v_a_00___x40___internal___hyg_1__boxed_472_);
v_r_474_ = lean_box_uint64(v_res_473_);
return v_r_474_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkData___boxed(lean_object* v_h_482_, lean_object* v_looseBVarRange_483_, lean_object* v_approxDepth_484_, lean_object* v_hasFVar_485_, lean_object* v_hasExprMVar_486_, lean_object* v_hasLevelMVar_487_, lean_object* v_hasLevelParam_488_){
_start:
{
uint32_t v_h_boxed_489_; uint32_t v_approxDepth_boxed_490_; uint8_t v_hasFVar_boxed_491_; uint8_t v_hasExprMVar_boxed_492_; uint8_t v_hasLevelMVar_boxed_493_; uint8_t v_hasLevelParam_boxed_494_; uint64_t v_res_495_; lean_object* v_r_496_; 
v_h_boxed_489_ = lean_unbox_uint32(v_h_482_);
lean_dec(v_h_482_);
v_approxDepth_boxed_490_ = lean_unbox_uint32(v_approxDepth_484_);
lean_dec(v_approxDepth_484_);
v_hasFVar_boxed_491_ = lean_unbox(v_hasFVar_485_);
v_hasExprMVar_boxed_492_ = lean_unbox(v_hasExprMVar_486_);
v_hasLevelMVar_boxed_493_ = lean_unbox(v_hasLevelMVar_487_);
v_hasLevelParam_boxed_494_ = lean_unbox(v_hasLevelParam_488_);
v_res_495_ = lean_expr_mk_data(v_h_boxed_489_, v_looseBVarRange_483_, v_approxDepth_boxed_490_, v_hasFVar_boxed_491_, v_hasExprMVar_boxed_492_, v_hasLevelMVar_boxed_493_, v_hasLevelParam_boxed_494_);
v_r_496_ = lean_box_uint64(v_res_495_);
return v_r_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkAppData___boxed(lean_object* v_fData_499_, lean_object* v_aData_500_){
_start:
{
uint64_t v_fData_boxed_501_; uint64_t v_aData_boxed_502_; uint64_t v_res_503_; lean_object* v_r_504_; 
v_fData_boxed_501_ = lean_unbox_uint64(v_fData_499_);
lean_dec_ref(v_fData_499_);
v_aData_boxed_502_ = lean_unbox_uint64(v_aData_500_);
lean_dec_ref(v_aData_500_);
v_res_503_ = lean_expr_mk_app_data(v_fData_boxed_501_, v_aData_boxed_502_);
v_r_504_ = lean_box_uint64(v_res_503_);
return v_r_504_;
}
}
LEAN_EXPORT uint64_t l_Lean_Expr_mkDataForBinder(uint32_t v_h_505_, lean_object* v_looseBVarRange_506_, uint32_t v_approxDepth_507_, uint8_t v_hasFVar_508_, uint8_t v_hasExprMVar_509_, uint8_t v_hasLevelMVar_510_, uint8_t v_hasLevelParam_511_){
_start:
{
uint64_t v___x_512_; 
v___x_512_ = lean_expr_mk_data(v_h_505_, v_looseBVarRange_506_, v_approxDepth_507_, v_hasFVar_508_, v_hasExprMVar_509_, v_hasLevelMVar_510_, v_hasLevelParam_511_);
return v___x_512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkDataForBinder___boxed(lean_object* v_h_513_, lean_object* v_looseBVarRange_514_, lean_object* v_approxDepth_515_, lean_object* v_hasFVar_516_, lean_object* v_hasExprMVar_517_, lean_object* v_hasLevelMVar_518_, lean_object* v_hasLevelParam_519_){
_start:
{
uint32_t v_h_boxed_520_; uint32_t v_approxDepth_boxed_521_; uint8_t v_hasFVar_boxed_522_; uint8_t v_hasExprMVar_boxed_523_; uint8_t v_hasLevelMVar_boxed_524_; uint8_t v_hasLevelParam_boxed_525_; uint64_t v_res_526_; lean_object* v_r_527_; 
v_h_boxed_520_ = lean_unbox_uint32(v_h_513_);
lean_dec(v_h_513_);
v_approxDepth_boxed_521_ = lean_unbox_uint32(v_approxDepth_515_);
lean_dec(v_approxDepth_515_);
v_hasFVar_boxed_522_ = lean_unbox(v_hasFVar_516_);
v_hasExprMVar_boxed_523_ = lean_unbox(v_hasExprMVar_517_);
v_hasLevelMVar_boxed_524_ = lean_unbox(v_hasLevelMVar_518_);
v_hasLevelParam_boxed_525_ = lean_unbox(v_hasLevelParam_519_);
v_res_526_ = l_Lean_Expr_mkDataForBinder(v_h_boxed_520_, v_looseBVarRange_514_, v_approxDepth_boxed_521_, v_hasFVar_boxed_522_, v_hasExprMVar_boxed_523_, v_hasLevelMVar_boxed_524_, v_hasLevelParam_boxed_525_);
v_r_527_ = lean_box_uint64(v_res_526_);
return v_r_527_;
}
}
LEAN_EXPORT uint64_t l_Lean_Expr_mkDataForLet(uint32_t v_h_528_, lean_object* v_looseBVarRange_529_, uint32_t v_approxDepth_530_, uint8_t v_hasFVar_531_, uint8_t v_hasExprMVar_532_, uint8_t v_hasLevelMVar_533_, uint8_t v_hasLevelParam_534_){
_start:
{
uint64_t v___x_535_; 
v___x_535_ = lean_expr_mk_data(v_h_528_, v_looseBVarRange_529_, v_approxDepth_530_, v_hasFVar_531_, v_hasExprMVar_532_, v_hasLevelMVar_533_, v_hasLevelParam_534_);
return v___x_535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkDataForLet___boxed(lean_object* v_h_536_, lean_object* v_looseBVarRange_537_, lean_object* v_approxDepth_538_, lean_object* v_hasFVar_539_, lean_object* v_hasExprMVar_540_, lean_object* v_hasLevelMVar_541_, lean_object* v_hasLevelParam_542_){
_start:
{
uint32_t v_h_boxed_543_; uint32_t v_approxDepth_boxed_544_; uint8_t v_hasFVar_boxed_545_; uint8_t v_hasExprMVar_boxed_546_; uint8_t v_hasLevelMVar_boxed_547_; uint8_t v_hasLevelParam_boxed_548_; uint64_t v_res_549_; lean_object* v_r_550_; 
v_h_boxed_543_ = lean_unbox_uint32(v_h_536_);
lean_dec(v_h_536_);
v_approxDepth_boxed_544_ = lean_unbox_uint32(v_approxDepth_538_);
lean_dec(v_approxDepth_538_);
v_hasFVar_boxed_545_ = lean_unbox(v_hasFVar_539_);
v_hasExprMVar_boxed_546_ = lean_unbox(v_hasExprMVar_540_);
v_hasLevelMVar_boxed_547_ = lean_unbox(v_hasLevelMVar_541_);
v_hasLevelParam_boxed_548_ = lean_unbox(v_hasLevelParam_542_);
v_res_549_ = l_Lean_Expr_mkDataForLet(v_h_boxed_543_, v_looseBVarRange_537_, v_approxDepth_boxed_544_, v_hasFVar_boxed_545_, v_hasExprMVar_boxed_546_, v_hasLevelMVar_boxed_547_, v_hasLevelParam_boxed_548_);
v_r_550_ = lean_box_uint64(v_res_549_);
return v_r_550_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprData__1___lam__0(uint64_t v_v_559_, lean_object* v_prec_560_){
_start:
{
lean_object* v_r_562_; lean_object* v_r_566_; lean_object* v_r_575_; lean_object* v_r_584_; lean_object* v_r_593_; lean_object* v___x_604_; uint32_t v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v_r_608_; uint32_t v___x_609_; uint32_t v___x_610_; uint8_t v___x_611_; 
v___x_604_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__6));
v___x_605_ = lean_uint64_to_uint32(v_v_559_);
v___x_606_ = lean_uint32_to_nat(v___x_605_);
v___x_607_ = l_Nat_reprFast(v___x_606_);
lean_dec(v___x_606_);
v_r_608_ = lean_string_append(v___x_604_, v___x_607_);
lean_dec_ref(v___x_607_);
v___x_609_ = l_Lean_Expr_Data_looseBVarRange(v_v_559_);
v___x_610_ = 0;
v___x_611_ = lean_uint32_dec_eq(v___x_609_, v___x_610_);
if (v___x_611_ == 0)
{
lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v_r_618_; 
v___x_612_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__7));
v___x_613_ = lean_string_append(v_r_608_, v___x_612_);
v___x_614_ = lean_uint32_to_nat(v___x_609_);
v___x_615_ = l_Nat_reprFast(v___x_614_);
lean_dec(v___x_614_);
v___x_616_ = lean_string_append(v___x_613_, v___x_615_);
lean_dec_ref(v___x_615_);
v___x_617_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__2));
v_r_618_ = lean_string_append(v___x_616_, v___x_617_);
v_r_593_ = v_r_618_;
goto v___jp_592_;
}
else
{
v_r_593_ = v_r_608_;
goto v___jp_592_;
}
v___jp_561_:
{
lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_563_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_563_, 0, v_r_562_);
v___x_564_ = l_Repr_addAppParen(v___x_563_, v_prec_560_);
return v___x_564_;
}
v___jp_565_:
{
uint8_t v___x_567_; 
v___x_567_ = l_Lean_Expr_Data_hasLevelMVar(v_v_559_);
if (v___x_567_ == 0)
{
v_r_562_ = v_r_566_;
goto v___jp_561_;
}
else
{
lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v_r_573_; 
v___x_568_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__0));
v___x_569_ = lean_string_append(v_r_566_, v___x_568_);
v___x_570_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__1));
v___x_571_ = lean_string_append(v___x_569_, v___x_570_);
v___x_572_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__2));
v_r_573_ = lean_string_append(v___x_571_, v___x_572_);
v_r_562_ = v_r_573_;
goto v___jp_561_;
}
}
v___jp_574_:
{
uint8_t v___x_576_; 
v___x_576_ = l_Lean_Expr_Data_hasExprMVar(v_v_559_);
if (v___x_576_ == 0)
{
v_r_566_ = v_r_575_;
goto v___jp_565_;
}
else
{
lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v_r_582_; 
v___x_577_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__3));
v___x_578_ = lean_string_append(v_r_575_, v___x_577_);
v___x_579_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__1));
v___x_580_ = lean_string_append(v___x_578_, v___x_579_);
v___x_581_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__2));
v_r_582_ = lean_string_append(v___x_580_, v___x_581_);
v_r_566_ = v_r_582_;
goto v___jp_565_;
}
}
v___jp_583_:
{
uint8_t v___x_585_; 
v___x_585_ = l_Lean_Expr_Data_hasFVar(v_v_559_);
if (v___x_585_ == 0)
{
v_r_575_ = v_r_584_;
goto v___jp_574_;
}
else
{
lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v_r_591_; 
v___x_586_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__4));
v___x_587_ = lean_string_append(v_r_584_, v___x_586_);
v___x_588_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__1));
v___x_589_ = lean_string_append(v___x_587_, v___x_588_);
v___x_590_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__2));
v_r_591_ = lean_string_append(v___x_589_, v___x_590_);
v_r_575_ = v_r_591_;
goto v___jp_574_;
}
}
v___jp_592_:
{
uint8_t v___x_594_; uint8_t v___x_595_; uint8_t v___x_596_; 
v___x_594_ = l_Lean_Expr_Data_approxDepth(v_v_559_);
v___x_595_ = 0;
v___x_596_ = lean_uint8_dec_eq(v___x_594_, v___x_595_);
if (v___x_596_ == 0)
{
lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v_r_603_; 
v___x_597_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__5));
v___x_598_ = lean_string_append(v_r_593_, v___x_597_);
v___x_599_ = lean_uint8_to_nat(v___x_594_);
v___x_600_ = l_Nat_reprFast(v___x_599_);
v___x_601_ = lean_string_append(v___x_598_, v___x_600_);
lean_dec_ref(v___x_600_);
v___x_602_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__2));
v_r_603_ = lean_string_append(v___x_601_, v___x_602_);
v_r_584_ = v_r_603_;
goto v___jp_583_;
}
else
{
v_r_584_ = v_r_593_;
goto v___jp_583_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprData__1___lam__0___boxed(lean_object* v_v_619_, lean_object* v_prec_620_){
_start:
{
uint64_t v_v_boxed_621_; lean_object* v_res_622_; 
v_v_boxed_621_ = lean_unbox_uint64(v_v_619_);
lean_dec_ref(v_v_619_);
v_res_622_ = l_Lean_instReprData__1___lam__0(v_v_boxed_621_, v_prec_620_);
lean_dec(v_prec_620_);
return v_res_622_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarId_default(void){
_start:
{
lean_object* v___x_625_; 
v___x_625_ = lean_box(0);
return v___x_625_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarId(void){
_start:
{
lean_object* v___x_626_; 
v___x_626_ = lean_box(0);
return v___x_626_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqFVarId_beq(lean_object* v_x_627_, lean_object* v_x_628_){
_start:
{
uint8_t v___x_629_; 
v___x_629_ = lean_name_eq(v_x_627_, v_x_628_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqFVarId_beq___boxed(lean_object* v_x_630_, lean_object* v_x_631_){
_start:
{
uint8_t v_res_632_; lean_object* v_r_633_; 
v_res_632_ = l_Lean_instBEqFVarId_beq(v_x_630_, v_x_631_);
lean_dec(v_x_631_);
lean_dec(v_x_630_);
v_r_633_ = lean_box(v_res_632_);
return v_r_633_;
}
}
LEAN_EXPORT uint64_t l_Lean_instHashableFVarId_hash(lean_object* v_t_636_){
_start:
{
if (lean_obj_tag(v_t_636_) == 0)
{
uint64_t v___x_637_; 
v___x_637_ = 1723ULL;
return v___x_637_;
}
else
{
uint64_t v_hash_638_; 
v_hash_638_ = lean_ctor_get_uint64(v_t_636_, sizeof(void*)*2);
return v_hash_638_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instHashableFVarId_hash___boxed(lean_object* v_t_639_){
_start:
{
uint64_t v_res_640_; lean_object* v_r_641_; 
v_res_640_ = l_Lean_instHashableFVarId_hash(v_t_639_);
lean_dec(v_t_639_);
v_r_641_ = lean_box_uint64(v_res_640_);
return v_r_641_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdSet___aux__1(void){
_start:
{
lean_object* v___x_646_; 
v___x_646_ = lean_box(1);
return v___x_646_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdSet(void){
_start:
{
lean_object* v___x_647_; 
v___x_647_ = lean_box(1);
return v___x_647_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionFVarIdSet___aux__1(void){
_start:
{
lean_object* v___x_648_; 
v___x_648_ = lean_box(1);
return v___x_648_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionFVarIdSet(void){
_start:
{
lean_object* v___x_649_; 
v___x_649_ = lean_box(1);
return v___x_649_;
}
}
LEAN_EXPORT lean_object* l_Lean_instSingletonFVarIdFVarIdSet___aux__1(lean_object* v_e_651_){
_start:
{
lean_object* v___f_652_; lean_object* v___x_653_; uint8_t v___x_654_; 
v___f_652_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_653_ = lean_box(1);
lean_inc(v_e_651_);
v___x_654_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v___f_652_, v_e_651_, v___x_653_);
if (v___x_654_ == 0)
{
lean_object* v___x_655_; lean_object* v___x_656_; 
v___x_655_ = lean_box(0);
v___x_656_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___f_652_, v_e_651_, v___x_655_, v___x_653_);
return v___x_656_;
}
else
{
lean_dec(v_e_651_);
return v___x_653_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(lean_object* v_k_657_, lean_object* v_v_658_, lean_object* v_t_659_){
_start:
{
if (!lean_is_scalar(v_t_659_))
{
lean_object* v_size_660_; lean_object* v_k_661_; lean_object* v_v_662_; lean_object* v_l_663_; lean_object* v_r_664_; lean_object* v___x_666_; uint8_t v_isShared_667_; uint8_t v_isSharedCheck_926_; 
v_size_660_ = lean_ctor_get(v_t_659_, 0);
v_k_661_ = lean_ctor_get(v_t_659_, 1);
v_v_662_ = lean_ctor_get(v_t_659_, 2);
v_l_663_ = lean_ctor_get(v_t_659_, 3);
v_r_664_ = lean_ctor_get(v_t_659_, 4);
v_isSharedCheck_926_ = !lean_is_exclusive(v_t_659_);
if (v_isSharedCheck_926_ == 0)
{
v___x_666_ = v_t_659_;
v_isShared_667_ = v_isSharedCheck_926_;
goto v_resetjp_665_;
}
else
{
lean_inc(v_r_664_);
lean_inc(v_l_663_);
lean_inc(v_v_662_);
lean_inc(v_k_661_);
lean_inc(v_size_660_);
lean_dec(v_t_659_);
v___x_666_ = lean_box(0);
v_isShared_667_ = v_isSharedCheck_926_;
goto v_resetjp_665_;
}
v_resetjp_665_:
{
uint8_t v___x_668_; 
v___x_668_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_657_, v_k_661_);
switch(v___x_668_)
{
case 0:
{
lean_object* v_impl_669_; lean_object* v___x_670_; 
lean_dec(v_size_660_);
v_impl_669_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_k_657_, v_v_658_, v_l_663_);
v___x_670_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_664_))
{
lean_object* v_size_671_; lean_object* v_size_672_; lean_object* v_k_673_; lean_object* v_v_674_; lean_object* v_l_675_; lean_object* v_r_676_; lean_object* v___x_677_; lean_object* v___x_678_; uint8_t v___x_679_; 
v_size_671_ = lean_ctor_get(v_r_664_, 0);
v_size_672_ = lean_ctor_get(v_impl_669_, 0);
v_k_673_ = lean_ctor_get(v_impl_669_, 1);
v_v_674_ = lean_ctor_get(v_impl_669_, 2);
v_l_675_ = lean_ctor_get(v_impl_669_, 3);
v_r_676_ = lean_ctor_get(v_impl_669_, 4);
lean_inc(v_r_676_);
v___x_677_ = lean_unsigned_to_nat(3u);
v___x_678_ = lean_nat_mul(v___x_677_, v_size_671_);
v___x_679_ = lean_nat_dec_lt(v___x_678_, v_size_672_);
lean_dec(v___x_678_);
if (v___x_679_ == 0)
{
lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_683_; 
lean_dec(v_r_676_);
v___x_680_ = lean_nat_add(v___x_670_, v_size_672_);
v___x_681_ = lean_nat_add(v___x_680_, v_size_671_);
lean_dec(v___x_680_);
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 3, v_impl_669_);
lean_ctor_set(v___x_666_, 0, v___x_681_);
v___x_683_ = v___x_666_;
goto v_reusejp_682_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v___x_681_);
lean_ctor_set(v_reuseFailAlloc_684_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_684_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_684_, 3, v_impl_669_);
lean_ctor_set(v_reuseFailAlloc_684_, 4, v_r_664_);
v___x_683_ = v_reuseFailAlloc_684_;
goto v_reusejp_682_;
}
v_reusejp_682_:
{
return v___x_683_;
}
}
else
{
lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_741_; 
lean_inc(v_l_675_);
lean_inc(v_v_674_);
lean_inc(v_k_673_);
lean_inc(v_size_672_);
v_isSharedCheck_741_ = !lean_is_exclusive(v_impl_669_);
if (v_isSharedCheck_741_ == 0)
{
lean_object* v_unused_742_; lean_object* v_unused_743_; lean_object* v_unused_744_; lean_object* v_unused_745_; lean_object* v_unused_746_; 
v_unused_742_ = lean_ctor_get(v_impl_669_, 4);
lean_dec(v_unused_742_);
v_unused_743_ = lean_ctor_get(v_impl_669_, 3);
lean_dec(v_unused_743_);
v_unused_744_ = lean_ctor_get(v_impl_669_, 2);
lean_dec(v_unused_744_);
v_unused_745_ = lean_ctor_get(v_impl_669_, 1);
lean_dec(v_unused_745_);
v_unused_746_ = lean_ctor_get(v_impl_669_, 0);
lean_dec(v_unused_746_);
v___x_686_ = v_impl_669_;
v_isShared_687_ = v_isSharedCheck_741_;
goto v_resetjp_685_;
}
else
{
lean_dec(v_impl_669_);
v___x_686_ = lean_box(0);
v_isShared_687_ = v_isSharedCheck_741_;
goto v_resetjp_685_;
}
v_resetjp_685_:
{
lean_object* v_size_688_; lean_object* v_size_689_; lean_object* v_k_690_; lean_object* v_v_691_; lean_object* v_l_692_; lean_object* v_r_693_; lean_object* v___x_694_; lean_object* v___x_695_; uint8_t v___x_696_; 
v_size_688_ = lean_ctor_get(v_l_675_, 0);
v_size_689_ = lean_ctor_get(v_r_676_, 0);
v_k_690_ = lean_ctor_get(v_r_676_, 1);
v_v_691_ = lean_ctor_get(v_r_676_, 2);
v_l_692_ = lean_ctor_get(v_r_676_, 3);
v_r_693_ = lean_ctor_get(v_r_676_, 4);
v___x_694_ = lean_unsigned_to_nat(2u);
v___x_695_ = lean_nat_mul(v___x_694_, v_size_688_);
v___x_696_ = lean_nat_dec_lt(v_size_689_, v___x_695_);
lean_dec(v___x_695_);
if (v___x_696_ == 0)
{
lean_object* v___x_698_; uint8_t v_isShared_699_; uint8_t v_isSharedCheck_725_; 
lean_inc(v_r_693_);
lean_inc(v_l_692_);
lean_inc(v_v_691_);
lean_inc(v_k_690_);
v_isSharedCheck_725_ = !lean_is_exclusive(v_r_676_);
if (v_isSharedCheck_725_ == 0)
{
lean_object* v_unused_726_; lean_object* v_unused_727_; lean_object* v_unused_728_; lean_object* v_unused_729_; lean_object* v_unused_730_; 
v_unused_726_ = lean_ctor_get(v_r_676_, 4);
lean_dec(v_unused_726_);
v_unused_727_ = lean_ctor_get(v_r_676_, 3);
lean_dec(v_unused_727_);
v_unused_728_ = lean_ctor_get(v_r_676_, 2);
lean_dec(v_unused_728_);
v_unused_729_ = lean_ctor_get(v_r_676_, 1);
lean_dec(v_unused_729_);
v_unused_730_ = lean_ctor_get(v_r_676_, 0);
lean_dec(v_unused_730_);
v___x_698_ = v_r_676_;
v_isShared_699_ = v_isSharedCheck_725_;
goto v_resetjp_697_;
}
else
{
lean_dec(v_r_676_);
v___x_698_ = lean_box(0);
v_isShared_699_ = v_isSharedCheck_725_;
goto v_resetjp_697_;
}
v_resetjp_697_:
{
lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___y_703_; lean_object* v___y_704_; lean_object* v___y_705_; lean_object* v___x_713_; lean_object* v___y_715_; 
v___x_700_ = lean_nat_add(v___x_670_, v_size_672_);
lean_dec(v_size_672_);
v___x_701_ = lean_nat_add(v___x_700_, v_size_671_);
lean_dec(v___x_700_);
v___x_713_ = lean_nat_add(v___x_670_, v_size_688_);
if (!lean_is_scalar(v_l_692_))
{
lean_object* v_size_723_; 
v_size_723_ = lean_ctor_get(v_l_692_, 0);
lean_inc(v_size_723_);
v___y_715_ = v_size_723_;
goto v___jp_714_;
}
else
{
lean_object* v___x_724_; 
v___x_724_ = lean_unsigned_to_nat(0u);
v___y_715_ = v___x_724_;
goto v___jp_714_;
}
v___jp_702_:
{
lean_object* v___x_706_; lean_object* v___x_708_; 
v___x_706_ = lean_nat_add(v___y_704_, v___y_705_);
lean_dec(v___y_705_);
lean_dec(v___y_704_);
if (v_isShared_699_ == 0)
{
lean_ctor_set(v___x_698_, 4, v_r_664_);
lean_ctor_set(v___x_698_, 3, v_r_693_);
lean_ctor_set(v___x_698_, 2, v_v_662_);
lean_ctor_set(v___x_698_, 1, v_k_661_);
lean_ctor_set(v___x_698_, 0, v___x_706_);
v___x_708_ = v___x_698_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_712_; 
v_reuseFailAlloc_712_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_712_, 0, v___x_706_);
lean_ctor_set(v_reuseFailAlloc_712_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_712_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_712_, 3, v_r_693_);
lean_ctor_set(v_reuseFailAlloc_712_, 4, v_r_664_);
v___x_708_ = v_reuseFailAlloc_712_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
lean_object* v___x_710_; 
if (v_isShared_687_ == 0)
{
lean_ctor_set(v___x_686_, 4, v___x_708_);
lean_ctor_set(v___x_686_, 3, v___y_703_);
lean_ctor_set(v___x_686_, 2, v_v_691_);
lean_ctor_set(v___x_686_, 1, v_k_690_);
lean_ctor_set(v___x_686_, 0, v___x_701_);
v___x_710_ = v___x_686_;
goto v_reusejp_709_;
}
else
{
lean_object* v_reuseFailAlloc_711_; 
v_reuseFailAlloc_711_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_711_, 0, v___x_701_);
lean_ctor_set(v_reuseFailAlloc_711_, 1, v_k_690_);
lean_ctor_set(v_reuseFailAlloc_711_, 2, v_v_691_);
lean_ctor_set(v_reuseFailAlloc_711_, 3, v___y_703_);
lean_ctor_set(v_reuseFailAlloc_711_, 4, v___x_708_);
v___x_710_ = v_reuseFailAlloc_711_;
goto v_reusejp_709_;
}
v_reusejp_709_:
{
return v___x_710_;
}
}
}
v___jp_714_:
{
lean_object* v___x_716_; lean_object* v___x_718_; 
v___x_716_ = lean_nat_add(v___x_713_, v___y_715_);
lean_dec(v___y_715_);
lean_dec(v___x_713_);
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v_l_692_);
lean_ctor_set(v___x_666_, 3, v_l_675_);
lean_ctor_set(v___x_666_, 2, v_v_674_);
lean_ctor_set(v___x_666_, 1, v_k_673_);
lean_ctor_set(v___x_666_, 0, v___x_716_);
v___x_718_ = v___x_666_;
goto v_reusejp_717_;
}
else
{
lean_object* v_reuseFailAlloc_722_; 
v_reuseFailAlloc_722_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_722_, 0, v___x_716_);
lean_ctor_set(v_reuseFailAlloc_722_, 1, v_k_673_);
lean_ctor_set(v_reuseFailAlloc_722_, 2, v_v_674_);
lean_ctor_set(v_reuseFailAlloc_722_, 3, v_l_675_);
lean_ctor_set(v_reuseFailAlloc_722_, 4, v_l_692_);
v___x_718_ = v_reuseFailAlloc_722_;
goto v_reusejp_717_;
}
v_reusejp_717_:
{
lean_object* v___x_719_; 
v___x_719_ = lean_nat_add(v___x_670_, v_size_671_);
if (!lean_is_scalar(v_r_693_))
{
lean_object* v_size_720_; 
v_size_720_ = lean_ctor_get(v_r_693_, 0);
lean_inc(v_size_720_);
v___y_703_ = v___x_718_;
v___y_704_ = v___x_719_;
v___y_705_ = v_size_720_;
goto v___jp_702_;
}
else
{
lean_object* v___x_721_; 
v___x_721_ = lean_unsigned_to_nat(0u);
v___y_703_ = v___x_718_;
v___y_704_ = v___x_719_;
v___y_705_ = v___x_721_;
goto v___jp_702_;
}
}
}
}
}
else
{
lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_736_; 
v___x_731_ = lean_nat_add(v___x_670_, v_size_672_);
lean_dec(v_size_672_);
v___x_732_ = lean_nat_add(v___x_731_, v_size_671_);
lean_dec(v___x_731_);
v___x_733_ = lean_nat_add(v___x_670_, v_size_671_);
v___x_734_ = lean_nat_add(v___x_733_, v_size_689_);
lean_dec(v___x_733_);
if (v_isShared_687_ == 0)
{
lean_ctor_set(v___x_686_, 4, v_r_664_);
lean_ctor_set(v___x_686_, 3, v_r_676_);
lean_ctor_set(v___x_686_, 2, v_v_662_);
lean_ctor_set(v___x_686_, 1, v_k_661_);
lean_ctor_set(v___x_686_, 0, v___x_734_);
v___x_736_ = v___x_686_;
goto v_reusejp_735_;
}
else
{
lean_object* v_reuseFailAlloc_740_; 
v_reuseFailAlloc_740_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_740_, 0, v___x_734_);
lean_ctor_set(v_reuseFailAlloc_740_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_740_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_740_, 3, v_r_676_);
lean_ctor_set(v_reuseFailAlloc_740_, 4, v_r_664_);
v___x_736_ = v_reuseFailAlloc_740_;
goto v_reusejp_735_;
}
v_reusejp_735_:
{
lean_object* v___x_738_; 
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v___x_736_);
lean_ctor_set(v___x_666_, 3, v_l_675_);
lean_ctor_set(v___x_666_, 2, v_v_674_);
lean_ctor_set(v___x_666_, 1, v_k_673_);
lean_ctor_set(v___x_666_, 0, v___x_732_);
v___x_738_ = v___x_666_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_739_; 
v_reuseFailAlloc_739_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_739_, 0, v___x_732_);
lean_ctor_set(v_reuseFailAlloc_739_, 1, v_k_673_);
lean_ctor_set(v_reuseFailAlloc_739_, 2, v_v_674_);
lean_ctor_set(v_reuseFailAlloc_739_, 3, v_l_675_);
lean_ctor_set(v_reuseFailAlloc_739_, 4, v___x_736_);
v___x_738_ = v_reuseFailAlloc_739_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
return v___x_738_;
}
}
}
}
}
}
else
{
lean_object* v_l_747_; 
v_l_747_ = lean_ctor_get(v_impl_669_, 3);
if (!lean_is_scalar(v_l_747_))
{
lean_object* v_r_748_; lean_object* v_k_749_; lean_object* v_v_750_; lean_object* v___x_752_; uint8_t v_isShared_753_; uint8_t v_isSharedCheck_761_; 
lean_inc_ref(v_l_747_);
v_r_748_ = lean_ctor_get(v_impl_669_, 4);
v_k_749_ = lean_ctor_get(v_impl_669_, 1);
v_v_750_ = lean_ctor_get(v_impl_669_, 2);
v_isSharedCheck_761_ = !lean_is_exclusive(v_impl_669_);
if (v_isSharedCheck_761_ == 0)
{
lean_object* v_unused_762_; lean_object* v_unused_763_; 
v_unused_762_ = lean_ctor_get(v_impl_669_, 3);
lean_dec(v_unused_762_);
v_unused_763_ = lean_ctor_get(v_impl_669_, 0);
lean_dec(v_unused_763_);
v___x_752_ = v_impl_669_;
v_isShared_753_ = v_isSharedCheck_761_;
goto v_resetjp_751_;
}
else
{
lean_inc(v_r_748_);
lean_inc(v_v_750_);
lean_inc(v_k_749_);
lean_dec(v_impl_669_);
v___x_752_ = lean_box(0);
v_isShared_753_ = v_isSharedCheck_761_;
goto v_resetjp_751_;
}
v_resetjp_751_:
{
lean_object* v___x_754_; lean_object* v___x_756_; 
v___x_754_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_748_);
if (v_isShared_753_ == 0)
{
lean_ctor_set(v___x_752_, 3, v_r_748_);
lean_ctor_set(v___x_752_, 2, v_v_662_);
lean_ctor_set(v___x_752_, 1, v_k_661_);
lean_ctor_set(v___x_752_, 0, v___x_670_);
v___x_756_ = v___x_752_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v___x_670_);
lean_ctor_set(v_reuseFailAlloc_760_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_760_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_760_, 3, v_r_748_);
lean_ctor_set(v_reuseFailAlloc_760_, 4, v_r_748_);
v___x_756_ = v_reuseFailAlloc_760_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
lean_object* v___x_758_; 
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v___x_756_);
lean_ctor_set(v___x_666_, 3, v_l_747_);
lean_ctor_set(v___x_666_, 2, v_v_750_);
lean_ctor_set(v___x_666_, 1, v_k_749_);
lean_ctor_set(v___x_666_, 0, v___x_754_);
v___x_758_ = v___x_666_;
goto v_reusejp_757_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v___x_754_);
lean_ctor_set(v_reuseFailAlloc_759_, 1, v_k_749_);
lean_ctor_set(v_reuseFailAlloc_759_, 2, v_v_750_);
lean_ctor_set(v_reuseFailAlloc_759_, 3, v_l_747_);
lean_ctor_set(v_reuseFailAlloc_759_, 4, v___x_756_);
v___x_758_ = v_reuseFailAlloc_759_;
goto v_reusejp_757_;
}
v_reusejp_757_:
{
return v___x_758_;
}
}
}
}
else
{
lean_object* v_r_764_; 
v_r_764_ = lean_ctor_get(v_impl_669_, 4);
lean_inc(v_r_764_);
if (!lean_is_scalar(v_r_764_))
{
lean_object* v_k_765_; lean_object* v_v_766_; lean_object* v___x_768_; uint8_t v_isShared_769_; uint8_t v_isSharedCheck_789_; 
lean_inc(v_l_747_);
v_k_765_ = lean_ctor_get(v_impl_669_, 1);
v_v_766_ = lean_ctor_get(v_impl_669_, 2);
v_isSharedCheck_789_ = !lean_is_exclusive(v_impl_669_);
if (v_isSharedCheck_789_ == 0)
{
lean_object* v_unused_790_; lean_object* v_unused_791_; lean_object* v_unused_792_; 
v_unused_790_ = lean_ctor_get(v_impl_669_, 4);
lean_dec(v_unused_790_);
v_unused_791_ = lean_ctor_get(v_impl_669_, 3);
lean_dec(v_unused_791_);
v_unused_792_ = lean_ctor_get(v_impl_669_, 0);
lean_dec(v_unused_792_);
v___x_768_ = v_impl_669_;
v_isShared_769_ = v_isSharedCheck_789_;
goto v_resetjp_767_;
}
else
{
lean_inc(v_v_766_);
lean_inc(v_k_765_);
lean_dec(v_impl_669_);
v___x_768_ = lean_box(0);
v_isShared_769_ = v_isSharedCheck_789_;
goto v_resetjp_767_;
}
v_resetjp_767_:
{
lean_object* v_k_770_; lean_object* v_v_771_; lean_object* v___x_773_; uint8_t v_isShared_774_; uint8_t v_isSharedCheck_785_; 
v_k_770_ = lean_ctor_get(v_r_764_, 1);
v_v_771_ = lean_ctor_get(v_r_764_, 2);
v_isSharedCheck_785_ = !lean_is_exclusive(v_r_764_);
if (v_isSharedCheck_785_ == 0)
{
lean_object* v_unused_786_; lean_object* v_unused_787_; lean_object* v_unused_788_; 
v_unused_786_ = lean_ctor_get(v_r_764_, 4);
lean_dec(v_unused_786_);
v_unused_787_ = lean_ctor_get(v_r_764_, 3);
lean_dec(v_unused_787_);
v_unused_788_ = lean_ctor_get(v_r_764_, 0);
lean_dec(v_unused_788_);
v___x_773_ = v_r_764_;
v_isShared_774_ = v_isSharedCheck_785_;
goto v_resetjp_772_;
}
else
{
lean_inc(v_v_771_);
lean_inc(v_k_770_);
lean_dec(v_r_764_);
v___x_773_ = lean_box(0);
v_isShared_774_ = v_isSharedCheck_785_;
goto v_resetjp_772_;
}
v_resetjp_772_:
{
lean_object* v___x_775_; lean_object* v___x_777_; 
v___x_775_ = lean_unsigned_to_nat(3u);
if (v_isShared_774_ == 0)
{
lean_ctor_set(v___x_773_, 4, v_l_747_);
lean_ctor_set(v___x_773_, 3, v_l_747_);
lean_ctor_set(v___x_773_, 2, v_v_766_);
lean_ctor_set(v___x_773_, 1, v_k_765_);
lean_ctor_set(v___x_773_, 0, v___x_670_);
v___x_777_ = v___x_773_;
goto v_reusejp_776_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v___x_670_);
lean_ctor_set(v_reuseFailAlloc_784_, 1, v_k_765_);
lean_ctor_set(v_reuseFailAlloc_784_, 2, v_v_766_);
lean_ctor_set(v_reuseFailAlloc_784_, 3, v_l_747_);
lean_ctor_set(v_reuseFailAlloc_784_, 4, v_l_747_);
v___x_777_ = v_reuseFailAlloc_784_;
goto v_reusejp_776_;
}
v_reusejp_776_:
{
lean_object* v___x_779_; 
if (v_isShared_769_ == 0)
{
lean_ctor_set(v___x_768_, 4, v_l_747_);
lean_ctor_set(v___x_768_, 2, v_v_662_);
lean_ctor_set(v___x_768_, 1, v_k_661_);
lean_ctor_set(v___x_768_, 0, v___x_670_);
v___x_779_ = v___x_768_;
goto v_reusejp_778_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v___x_670_);
lean_ctor_set(v_reuseFailAlloc_783_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_783_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_783_, 3, v_l_747_);
lean_ctor_set(v_reuseFailAlloc_783_, 4, v_l_747_);
v___x_779_ = v_reuseFailAlloc_783_;
goto v_reusejp_778_;
}
v_reusejp_778_:
{
lean_object* v___x_781_; 
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v___x_779_);
lean_ctor_set(v___x_666_, 3, v___x_777_);
lean_ctor_set(v___x_666_, 2, v_v_771_);
lean_ctor_set(v___x_666_, 1, v_k_770_);
lean_ctor_set(v___x_666_, 0, v___x_775_);
v___x_781_ = v___x_666_;
goto v_reusejp_780_;
}
else
{
lean_object* v_reuseFailAlloc_782_; 
v_reuseFailAlloc_782_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_782_, 0, v___x_775_);
lean_ctor_set(v_reuseFailAlloc_782_, 1, v_k_770_);
lean_ctor_set(v_reuseFailAlloc_782_, 2, v_v_771_);
lean_ctor_set(v_reuseFailAlloc_782_, 3, v___x_777_);
lean_ctor_set(v_reuseFailAlloc_782_, 4, v___x_779_);
v___x_781_ = v_reuseFailAlloc_782_;
goto v_reusejp_780_;
}
v_reusejp_780_:
{
return v___x_781_;
}
}
}
}
}
}
else
{
lean_object* v___x_793_; lean_object* v___x_795_; 
v___x_793_ = lean_unsigned_to_nat(2u);
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v_r_764_);
lean_ctor_set(v___x_666_, 3, v_impl_669_);
lean_ctor_set(v___x_666_, 0, v___x_793_);
v___x_795_ = v___x_666_;
goto v_reusejp_794_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v___x_793_);
lean_ctor_set(v_reuseFailAlloc_796_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_796_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_796_, 3, v_impl_669_);
lean_ctor_set(v_reuseFailAlloc_796_, 4, v_r_764_);
v___x_795_ = v_reuseFailAlloc_796_;
goto v_reusejp_794_;
}
v_reusejp_794_:
{
return v___x_795_;
}
}
}
}
}
case 1:
{
lean_object* v___x_798_; 
lean_dec(v_v_662_);
lean_dec(v_k_661_);
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 2, v_v_658_);
lean_ctor_set(v___x_666_, 1, v_k_657_);
v___x_798_ = v___x_666_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v_size_660_);
lean_ctor_set(v_reuseFailAlloc_799_, 1, v_k_657_);
lean_ctor_set(v_reuseFailAlloc_799_, 2, v_v_658_);
lean_ctor_set(v_reuseFailAlloc_799_, 3, v_l_663_);
lean_ctor_set(v_reuseFailAlloc_799_, 4, v_r_664_);
v___x_798_ = v_reuseFailAlloc_799_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
return v___x_798_;
}
}
case 2:
{
lean_object* v_impl_800_; lean_object* v___x_801_; 
lean_dec(v_size_660_);
v_impl_800_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_k_657_, v_v_658_, v_r_664_);
v___x_801_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_663_))
{
lean_object* v_size_802_; lean_object* v_size_803_; lean_object* v_k_804_; lean_object* v_v_805_; lean_object* v_l_806_; lean_object* v_r_807_; lean_object* v___x_808_; lean_object* v___x_809_; uint8_t v___x_810_; 
v_size_802_ = lean_ctor_get(v_l_663_, 0);
v_size_803_ = lean_ctor_get(v_impl_800_, 0);
v_k_804_ = lean_ctor_get(v_impl_800_, 1);
v_v_805_ = lean_ctor_get(v_impl_800_, 2);
v_l_806_ = lean_ctor_get(v_impl_800_, 3);
lean_inc(v_l_806_);
v_r_807_ = lean_ctor_get(v_impl_800_, 4);
v___x_808_ = lean_unsigned_to_nat(3u);
v___x_809_ = lean_nat_mul(v___x_808_, v_size_802_);
v___x_810_ = lean_nat_dec_lt(v___x_809_, v_size_803_);
lean_dec(v___x_809_);
if (v___x_810_ == 0)
{
lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_814_; 
lean_dec(v_l_806_);
v___x_811_ = lean_nat_add(v___x_801_, v_size_802_);
v___x_812_ = lean_nat_add(v___x_811_, v_size_803_);
lean_dec(v___x_811_);
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v_impl_800_);
lean_ctor_set(v___x_666_, 0, v___x_812_);
v___x_814_ = v___x_666_;
goto v_reusejp_813_;
}
else
{
lean_object* v_reuseFailAlloc_815_; 
v_reuseFailAlloc_815_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_815_, 0, v___x_812_);
lean_ctor_set(v_reuseFailAlloc_815_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_815_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_815_, 3, v_l_663_);
lean_ctor_set(v_reuseFailAlloc_815_, 4, v_impl_800_);
v___x_814_ = v_reuseFailAlloc_815_;
goto v_reusejp_813_;
}
v_reusejp_813_:
{
return v___x_814_;
}
}
else
{
lean_object* v___x_817_; uint8_t v_isShared_818_; uint8_t v_isSharedCheck_870_; 
lean_inc(v_r_807_);
lean_inc(v_v_805_);
lean_inc(v_k_804_);
lean_inc(v_size_803_);
v_isSharedCheck_870_ = !lean_is_exclusive(v_impl_800_);
if (v_isSharedCheck_870_ == 0)
{
lean_object* v_unused_871_; lean_object* v_unused_872_; lean_object* v_unused_873_; lean_object* v_unused_874_; lean_object* v_unused_875_; 
v_unused_871_ = lean_ctor_get(v_impl_800_, 4);
lean_dec(v_unused_871_);
v_unused_872_ = lean_ctor_get(v_impl_800_, 3);
lean_dec(v_unused_872_);
v_unused_873_ = lean_ctor_get(v_impl_800_, 2);
lean_dec(v_unused_873_);
v_unused_874_ = lean_ctor_get(v_impl_800_, 1);
lean_dec(v_unused_874_);
v_unused_875_ = lean_ctor_get(v_impl_800_, 0);
lean_dec(v_unused_875_);
v___x_817_ = v_impl_800_;
v_isShared_818_ = v_isSharedCheck_870_;
goto v_resetjp_816_;
}
else
{
lean_dec(v_impl_800_);
v___x_817_ = lean_box(0);
v_isShared_818_ = v_isSharedCheck_870_;
goto v_resetjp_816_;
}
v_resetjp_816_:
{
lean_object* v_size_819_; lean_object* v_k_820_; lean_object* v_v_821_; lean_object* v_l_822_; lean_object* v_r_823_; lean_object* v_size_824_; lean_object* v___x_825_; lean_object* v___x_826_; uint8_t v___x_827_; 
v_size_819_ = lean_ctor_get(v_l_806_, 0);
v_k_820_ = lean_ctor_get(v_l_806_, 1);
v_v_821_ = lean_ctor_get(v_l_806_, 2);
v_l_822_ = lean_ctor_get(v_l_806_, 3);
v_r_823_ = lean_ctor_get(v_l_806_, 4);
v_size_824_ = lean_ctor_get(v_r_807_, 0);
v___x_825_ = lean_unsigned_to_nat(2u);
v___x_826_ = lean_nat_mul(v___x_825_, v_size_824_);
v___x_827_ = lean_nat_dec_lt(v_size_819_, v___x_826_);
lean_dec(v___x_826_);
if (v___x_827_ == 0)
{
lean_object* v___x_829_; uint8_t v_isShared_830_; uint8_t v_isSharedCheck_855_; 
lean_inc(v_r_823_);
lean_inc(v_l_822_);
lean_inc(v_v_821_);
lean_inc(v_k_820_);
v_isSharedCheck_855_ = !lean_is_exclusive(v_l_806_);
if (v_isSharedCheck_855_ == 0)
{
lean_object* v_unused_856_; lean_object* v_unused_857_; lean_object* v_unused_858_; lean_object* v_unused_859_; lean_object* v_unused_860_; 
v_unused_856_ = lean_ctor_get(v_l_806_, 4);
lean_dec(v_unused_856_);
v_unused_857_ = lean_ctor_get(v_l_806_, 3);
lean_dec(v_unused_857_);
v_unused_858_ = lean_ctor_get(v_l_806_, 2);
lean_dec(v_unused_858_);
v_unused_859_ = lean_ctor_get(v_l_806_, 1);
lean_dec(v_unused_859_);
v_unused_860_ = lean_ctor_get(v_l_806_, 0);
lean_dec(v_unused_860_);
v___x_829_ = v_l_806_;
v_isShared_830_ = v_isSharedCheck_855_;
goto v_resetjp_828_;
}
else
{
lean_dec(v_l_806_);
v___x_829_ = lean_box(0);
v_isShared_830_ = v_isSharedCheck_855_;
goto v_resetjp_828_;
}
v_resetjp_828_:
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___y_834_; lean_object* v___y_835_; lean_object* v___y_836_; lean_object* v___y_845_; 
v___x_831_ = lean_nat_add(v___x_801_, v_size_802_);
v___x_832_ = lean_nat_add(v___x_831_, v_size_803_);
lean_dec(v_size_803_);
if (!lean_is_scalar(v_l_822_))
{
lean_object* v_size_853_; 
v_size_853_ = lean_ctor_get(v_l_822_, 0);
lean_inc(v_size_853_);
v___y_845_ = v_size_853_;
goto v___jp_844_;
}
else
{
lean_object* v___x_854_; 
v___x_854_ = lean_unsigned_to_nat(0u);
v___y_845_ = v___x_854_;
goto v___jp_844_;
}
v___jp_833_:
{
lean_object* v___x_837_; lean_object* v___x_839_; 
v___x_837_ = lean_nat_add(v___y_834_, v___y_836_);
lean_dec(v___y_836_);
lean_dec(v___y_834_);
if (v_isShared_830_ == 0)
{
lean_ctor_set(v___x_829_, 4, v_r_807_);
lean_ctor_set(v___x_829_, 3, v_r_823_);
lean_ctor_set(v___x_829_, 2, v_v_805_);
lean_ctor_set(v___x_829_, 1, v_k_804_);
lean_ctor_set(v___x_829_, 0, v___x_837_);
v___x_839_ = v___x_829_;
goto v_reusejp_838_;
}
else
{
lean_object* v_reuseFailAlloc_843_; 
v_reuseFailAlloc_843_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_843_, 0, v___x_837_);
lean_ctor_set(v_reuseFailAlloc_843_, 1, v_k_804_);
lean_ctor_set(v_reuseFailAlloc_843_, 2, v_v_805_);
lean_ctor_set(v_reuseFailAlloc_843_, 3, v_r_823_);
lean_ctor_set(v_reuseFailAlloc_843_, 4, v_r_807_);
v___x_839_ = v_reuseFailAlloc_843_;
goto v_reusejp_838_;
}
v_reusejp_838_:
{
lean_object* v___x_841_; 
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 4, v___x_839_);
lean_ctor_set(v___x_817_, 3, v___y_835_);
lean_ctor_set(v___x_817_, 2, v_v_821_);
lean_ctor_set(v___x_817_, 1, v_k_820_);
lean_ctor_set(v___x_817_, 0, v___x_832_);
v___x_841_ = v___x_817_;
goto v_reusejp_840_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v___x_832_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v_k_820_);
lean_ctor_set(v_reuseFailAlloc_842_, 2, v_v_821_);
lean_ctor_set(v_reuseFailAlloc_842_, 3, v___y_835_);
lean_ctor_set(v_reuseFailAlloc_842_, 4, v___x_839_);
v___x_841_ = v_reuseFailAlloc_842_;
goto v_reusejp_840_;
}
v_reusejp_840_:
{
return v___x_841_;
}
}
}
v___jp_844_:
{
lean_object* v___x_846_; lean_object* v___x_848_; 
v___x_846_ = lean_nat_add(v___x_831_, v___y_845_);
lean_dec(v___y_845_);
lean_dec(v___x_831_);
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v_l_822_);
lean_ctor_set(v___x_666_, 0, v___x_846_);
v___x_848_ = v___x_666_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_852_; 
v_reuseFailAlloc_852_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_852_, 0, v___x_846_);
lean_ctor_set(v_reuseFailAlloc_852_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_852_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_852_, 3, v_l_663_);
lean_ctor_set(v_reuseFailAlloc_852_, 4, v_l_822_);
v___x_848_ = v_reuseFailAlloc_852_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
lean_object* v___x_849_; 
v___x_849_ = lean_nat_add(v___x_801_, v_size_824_);
if (!lean_is_scalar(v_r_823_))
{
lean_object* v_size_850_; 
v_size_850_ = lean_ctor_get(v_r_823_, 0);
lean_inc(v_size_850_);
v___y_834_ = v___x_849_;
v___y_835_ = v___x_848_;
v___y_836_ = v_size_850_;
goto v___jp_833_;
}
else
{
lean_object* v___x_851_; 
v___x_851_ = lean_unsigned_to_nat(0u);
v___y_834_ = v___x_849_;
v___y_835_ = v___x_848_;
v___y_836_ = v___x_851_;
goto v___jp_833_;
}
}
}
}
}
else
{
lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_865_; 
v___x_861_ = lean_nat_add(v___x_801_, v_size_802_);
v___x_862_ = lean_nat_add(v___x_861_, v_size_803_);
lean_dec(v_size_803_);
v___x_863_ = lean_nat_add(v___x_861_, v_size_819_);
lean_dec(v___x_861_);
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 4, v_l_806_);
lean_ctor_set(v___x_817_, 3, v_l_663_);
lean_ctor_set(v___x_817_, 2, v_v_662_);
lean_ctor_set(v___x_817_, 1, v_k_661_);
lean_ctor_set(v___x_817_, 0, v___x_863_);
v___x_865_ = v___x_817_;
goto v_reusejp_864_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v___x_863_);
lean_ctor_set(v_reuseFailAlloc_869_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_869_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_869_, 3, v_l_663_);
lean_ctor_set(v_reuseFailAlloc_869_, 4, v_l_806_);
v___x_865_ = v_reuseFailAlloc_869_;
goto v_reusejp_864_;
}
v_reusejp_864_:
{
lean_object* v___x_867_; 
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v_r_807_);
lean_ctor_set(v___x_666_, 3, v___x_865_);
lean_ctor_set(v___x_666_, 2, v_v_805_);
lean_ctor_set(v___x_666_, 1, v_k_804_);
lean_ctor_set(v___x_666_, 0, v___x_862_);
v___x_867_ = v___x_666_;
goto v_reusejp_866_;
}
else
{
lean_object* v_reuseFailAlloc_868_; 
v_reuseFailAlloc_868_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_868_, 0, v___x_862_);
lean_ctor_set(v_reuseFailAlloc_868_, 1, v_k_804_);
lean_ctor_set(v_reuseFailAlloc_868_, 2, v_v_805_);
lean_ctor_set(v_reuseFailAlloc_868_, 3, v___x_865_);
lean_ctor_set(v_reuseFailAlloc_868_, 4, v_r_807_);
v___x_867_ = v_reuseFailAlloc_868_;
goto v_reusejp_866_;
}
v_reusejp_866_:
{
return v___x_867_;
}
}
}
}
}
}
else
{
lean_object* v_l_876_; 
v_l_876_ = lean_ctor_get(v_impl_800_, 3);
lean_inc(v_l_876_);
if (!lean_is_scalar(v_l_876_))
{
lean_object* v_r_877_; lean_object* v_k_878_; lean_object* v_v_879_; lean_object* v___x_881_; uint8_t v_isShared_882_; uint8_t v_isSharedCheck_902_; 
v_r_877_ = lean_ctor_get(v_impl_800_, 4);
v_k_878_ = lean_ctor_get(v_impl_800_, 1);
v_v_879_ = lean_ctor_get(v_impl_800_, 2);
v_isSharedCheck_902_ = !lean_is_exclusive(v_impl_800_);
if (v_isSharedCheck_902_ == 0)
{
lean_object* v_unused_903_; lean_object* v_unused_904_; 
v_unused_903_ = lean_ctor_get(v_impl_800_, 3);
lean_dec(v_unused_903_);
v_unused_904_ = lean_ctor_get(v_impl_800_, 0);
lean_dec(v_unused_904_);
v___x_881_ = v_impl_800_;
v_isShared_882_ = v_isSharedCheck_902_;
goto v_resetjp_880_;
}
else
{
lean_inc(v_r_877_);
lean_inc(v_v_879_);
lean_inc(v_k_878_);
lean_dec(v_impl_800_);
v___x_881_ = lean_box(0);
v_isShared_882_ = v_isSharedCheck_902_;
goto v_resetjp_880_;
}
v_resetjp_880_:
{
lean_object* v_k_883_; lean_object* v_v_884_; lean_object* v___x_886_; uint8_t v_isShared_887_; uint8_t v_isSharedCheck_898_; 
v_k_883_ = lean_ctor_get(v_l_876_, 1);
v_v_884_ = lean_ctor_get(v_l_876_, 2);
v_isSharedCheck_898_ = !lean_is_exclusive(v_l_876_);
if (v_isSharedCheck_898_ == 0)
{
lean_object* v_unused_899_; lean_object* v_unused_900_; lean_object* v_unused_901_; 
v_unused_899_ = lean_ctor_get(v_l_876_, 4);
lean_dec(v_unused_899_);
v_unused_900_ = lean_ctor_get(v_l_876_, 3);
lean_dec(v_unused_900_);
v_unused_901_ = lean_ctor_get(v_l_876_, 0);
lean_dec(v_unused_901_);
v___x_886_ = v_l_876_;
v_isShared_887_ = v_isSharedCheck_898_;
goto v_resetjp_885_;
}
else
{
lean_inc(v_v_884_);
lean_inc(v_k_883_);
lean_dec(v_l_876_);
v___x_886_ = lean_box(0);
v_isShared_887_ = v_isSharedCheck_898_;
goto v_resetjp_885_;
}
v_resetjp_885_:
{
lean_object* v___x_888_; lean_object* v___x_890_; 
v___x_888_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_877_, 2);
if (v_isShared_887_ == 0)
{
lean_ctor_set(v___x_886_, 4, v_r_877_);
lean_ctor_set(v___x_886_, 3, v_r_877_);
lean_ctor_set(v___x_886_, 2, v_v_662_);
lean_ctor_set(v___x_886_, 1, v_k_661_);
lean_ctor_set(v___x_886_, 0, v___x_801_);
v___x_890_ = v___x_886_;
goto v_reusejp_889_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v___x_801_);
lean_ctor_set(v_reuseFailAlloc_897_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_897_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_897_, 3, v_r_877_);
lean_ctor_set(v_reuseFailAlloc_897_, 4, v_r_877_);
v___x_890_ = v_reuseFailAlloc_897_;
goto v_reusejp_889_;
}
v_reusejp_889_:
{
lean_object* v___x_892_; 
lean_inc(v_r_877_);
if (v_isShared_882_ == 0)
{
lean_ctor_set(v___x_881_, 3, v_r_877_);
lean_ctor_set(v___x_881_, 0, v___x_801_);
v___x_892_ = v___x_881_;
goto v_reusejp_891_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v___x_801_);
lean_ctor_set(v_reuseFailAlloc_896_, 1, v_k_878_);
lean_ctor_set(v_reuseFailAlloc_896_, 2, v_v_879_);
lean_ctor_set(v_reuseFailAlloc_896_, 3, v_r_877_);
lean_ctor_set(v_reuseFailAlloc_896_, 4, v_r_877_);
v___x_892_ = v_reuseFailAlloc_896_;
goto v_reusejp_891_;
}
v_reusejp_891_:
{
lean_object* v___x_894_; 
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v___x_892_);
lean_ctor_set(v___x_666_, 3, v___x_890_);
lean_ctor_set(v___x_666_, 2, v_v_884_);
lean_ctor_set(v___x_666_, 1, v_k_883_);
lean_ctor_set(v___x_666_, 0, v___x_888_);
v___x_894_ = v___x_666_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v___x_888_);
lean_ctor_set(v_reuseFailAlloc_895_, 1, v_k_883_);
lean_ctor_set(v_reuseFailAlloc_895_, 2, v_v_884_);
lean_ctor_set(v_reuseFailAlloc_895_, 3, v___x_890_);
lean_ctor_set(v_reuseFailAlloc_895_, 4, v___x_892_);
v___x_894_ = v_reuseFailAlloc_895_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
return v___x_894_;
}
}
}
}
}
}
else
{
lean_object* v_r_905_; 
v_r_905_ = lean_ctor_get(v_impl_800_, 4);
lean_inc(v_r_905_);
if (!lean_is_scalar(v_r_905_))
{
lean_object* v_k_906_; lean_object* v_v_907_; lean_object* v___x_909_; uint8_t v_isShared_910_; uint8_t v_isSharedCheck_918_; 
v_k_906_ = lean_ctor_get(v_impl_800_, 1);
v_v_907_ = lean_ctor_get(v_impl_800_, 2);
v_isSharedCheck_918_ = !lean_is_exclusive(v_impl_800_);
if (v_isSharedCheck_918_ == 0)
{
lean_object* v_unused_919_; lean_object* v_unused_920_; lean_object* v_unused_921_; 
v_unused_919_ = lean_ctor_get(v_impl_800_, 4);
lean_dec(v_unused_919_);
v_unused_920_ = lean_ctor_get(v_impl_800_, 3);
lean_dec(v_unused_920_);
v_unused_921_ = lean_ctor_get(v_impl_800_, 0);
lean_dec(v_unused_921_);
v___x_909_ = v_impl_800_;
v_isShared_910_ = v_isSharedCheck_918_;
goto v_resetjp_908_;
}
else
{
lean_inc(v_v_907_);
lean_inc(v_k_906_);
lean_dec(v_impl_800_);
v___x_909_ = lean_box(0);
v_isShared_910_ = v_isSharedCheck_918_;
goto v_resetjp_908_;
}
v_resetjp_908_:
{
lean_object* v___x_911_; lean_object* v___x_913_; 
v___x_911_ = lean_unsigned_to_nat(3u);
if (v_isShared_910_ == 0)
{
lean_ctor_set(v___x_909_, 4, v_l_876_);
lean_ctor_set(v___x_909_, 2, v_v_662_);
lean_ctor_set(v___x_909_, 1, v_k_661_);
lean_ctor_set(v___x_909_, 0, v___x_801_);
v___x_913_ = v___x_909_;
goto v_reusejp_912_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v___x_801_);
lean_ctor_set(v_reuseFailAlloc_917_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_917_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_917_, 3, v_l_876_);
lean_ctor_set(v_reuseFailAlloc_917_, 4, v_l_876_);
v___x_913_ = v_reuseFailAlloc_917_;
goto v_reusejp_912_;
}
v_reusejp_912_:
{
lean_object* v___x_915_; 
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v_r_905_);
lean_ctor_set(v___x_666_, 3, v___x_913_);
lean_ctor_set(v___x_666_, 2, v_v_907_);
lean_ctor_set(v___x_666_, 1, v_k_906_);
lean_ctor_set(v___x_666_, 0, v___x_911_);
v___x_915_ = v___x_666_;
goto v_reusejp_914_;
}
else
{
lean_object* v_reuseFailAlloc_916_; 
v_reuseFailAlloc_916_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_916_, 0, v___x_911_);
lean_ctor_set(v_reuseFailAlloc_916_, 1, v_k_906_);
lean_ctor_set(v_reuseFailAlloc_916_, 2, v_v_907_);
lean_ctor_set(v_reuseFailAlloc_916_, 3, v___x_913_);
lean_ctor_set(v_reuseFailAlloc_916_, 4, v_r_905_);
v___x_915_ = v_reuseFailAlloc_916_;
goto v_reusejp_914_;
}
v_reusejp_914_:
{
return v___x_915_;
}
}
}
}
else
{
lean_object* v___x_922_; lean_object* v___x_924_; 
v___x_922_ = lean_unsigned_to_nat(2u);
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v_impl_800_);
lean_ctor_set(v___x_666_, 3, v_r_905_);
lean_ctor_set(v___x_666_, 0, v___x_922_);
v___x_924_ = v___x_666_;
goto v_reusejp_923_;
}
else
{
lean_object* v_reuseFailAlloc_925_; 
v_reuseFailAlloc_925_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_925_, 0, v___x_922_);
lean_ctor_set(v_reuseFailAlloc_925_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_925_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_925_, 3, v_r_905_);
lean_ctor_set(v_reuseFailAlloc_925_, 4, v_impl_800_);
v___x_924_ = v_reuseFailAlloc_925_;
goto v_reusejp_923_;
}
v_reusejp_923_:
{
return v___x_924_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_927_; lean_object* v___x_928_; 
v___x_927_ = lean_unsigned_to_nat(1u);
v___x_928_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_928_, 0, v___x_927_);
lean_ctor_set(v___x_928_, 1, v_k_657_);
lean_ctor_set(v___x_928_, 2, v_v_658_);
lean_ctor_set(v___x_928_, 3, v_t_659_);
lean_ctor_set(v___x_928_, 4, v_t_659_);
return v___x_928_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(lean_object* v_k_929_, lean_object* v_t_930_){
_start:
{
if (!lean_is_scalar(v_t_930_))
{
lean_object* v_k_931_; lean_object* v_l_932_; lean_object* v_r_933_; uint8_t v___x_934_; 
v_k_931_ = lean_ctor_get(v_t_930_, 1);
v_l_932_ = lean_ctor_get(v_t_930_, 3);
v_r_933_ = lean_ctor_get(v_t_930_, 4);
v___x_934_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_929_, v_k_931_);
switch(v___x_934_)
{
case 0:
{
v_t_930_ = v_l_932_;
goto _start;
}
case 1:
{
uint8_t v___x_936_; 
v___x_936_ = 1;
return v___x_936_;
}
case 2:
{
v_t_930_ = v_r_933_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_938_; 
v___x_938_ = 0;
return v___x_938_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg___boxed(lean_object* v_k_939_, lean_object* v_t_940_){
_start:
{
uint8_t v_res_941_; lean_object* v_r_942_; 
v_res_941_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(v_k_939_, v_t_940_);
lean_dec(v_t_940_);
lean_dec(v_k_939_);
v_r_942_ = lean_box(v_res_941_);
return v_r_942_;
}
}
LEAN_EXPORT lean_object* l_Lean_instSingletonFVarIdFVarIdSet___lam__0(lean_object* v___y_943_){
_start:
{
lean_object* v___x_944_; uint8_t v___x_945_; 
v___x_944_ = lean_box(1);
v___x_945_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(v___y_943_, v___x_944_);
if (v___x_945_ == 0)
{
lean_object* v___x_946_; lean_object* v___x_947_; 
v___x_946_ = lean_box(0);
v___x_947_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v___y_943_, v___x_946_, v___x_944_);
return v___x_947_;
}
else
{
lean_dec(v___y_943_);
return v___x_944_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0(lean_object* v_00_u03b2_950_, lean_object* v_k_951_, lean_object* v_t_952_){
_start:
{
uint8_t v___x_953_; 
v___x_953_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(v_k_951_, v_t_952_);
return v___x_953_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___boxed(lean_object* v_00_u03b2_954_, lean_object* v_k_955_, lean_object* v_t_956_){
_start:
{
uint8_t v_res_957_; lean_object* v_r_958_; 
v_res_957_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0(v_00_u03b2_954_, v_k_955_, v_t_956_);
lean_dec(v_t_956_);
lean_dec(v_k_955_);
v_r_958_ = lean_box(v_res_957_);
return v_r_958_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1(lean_object* v_00_u03b2_959_, lean_object* v_k_960_, lean_object* v_v_961_, lean_object* v_t_962_, lean_object* v_hl_963_){
_start:
{
lean_object* v___x_964_; 
v___x_964_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_k_960_, v_v_961_, v_t_962_);
return v___x_964_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0(lean_object* v_f_965_, lean_object* v_a_966_, lean_object* v_b_967_, lean_object* v_c_968_){
_start:
{
lean_object* v___x_969_; 
v___x_969_ = lean_apply_2(v_f_965_, v_a_966_, v_c_968_);
return v___x_969_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1(lean_object* v_toPure_970_, lean_object* v_____do__lift_971_){
_start:
{
lean_object* v_a_972_; lean_object* v___x_973_; 
v_a_972_ = lean_ctor_get(v_____do__lift_971_, 0);
lean_inc(v_a_972_);
lean_dec_ref(v_____do__lift_971_);
v___x_973_ = lean_apply_2(v_toPure_970_, lean_box(0), v_a_972_);
return v___x_973_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg(lean_object* v_inst_974_, lean_object* v_m_975_, lean_object* v_init_976_, lean_object* v_f_977_){
_start:
{
lean_object* v_toApplicative_978_; lean_object* v_toBind_979_; lean_object* v_toPure_980_; lean_object* v___f_981_; lean_object* v___x_982_; lean_object* v___f_983_; lean_object* v___x_984_; 
v_toApplicative_978_ = lean_ctor_get(v_inst_974_, 0);
v_toBind_979_ = lean_ctor_get(v_inst_974_, 1);
lean_inc(v_toBind_979_);
v_toPure_980_ = lean_ctor_get(v_toApplicative_978_, 1);
lean_inc(v_toPure_980_);
v___f_981_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_981_, 0, v_f_977_);
v___x_982_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_974_, v___f_981_, v_init_976_, v_m_975_);
v___f_983_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_983_, 0, v_toPure_980_);
v___x_984_ = lean_apply_4(v_toBind_979_, lean_box(0), lean_box(0), v___x_982_, v___f_983_);
return v___x_984_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1(lean_object* v_m_985_, lean_object* v_inst_986_, lean_object* v_00_u03b2_987_, lean_object* v_m_988_, lean_object* v_init_989_, lean_object* v_f_990_){
_start:
{
lean_object* v_toApplicative_991_; lean_object* v_toBind_992_; lean_object* v_toPure_993_; lean_object* v___f_994_; lean_object* v___x_995_; lean_object* v___f_996_; lean_object* v___x_997_; 
v_toApplicative_991_ = lean_ctor_get(v_inst_986_, 0);
v_toBind_992_ = lean_ctor_get(v_inst_986_, 1);
lean_inc(v_toBind_992_);
v_toPure_993_ = lean_ctor_get(v_toApplicative_991_, 1);
lean_inc(v_toPure_993_);
v___f_994_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_994_, 0, v_f_990_);
v___x_995_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_986_, v___f_994_, v_init_989_, v_m_988_);
v___f_996_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_996_, 0, v_toPure_993_);
v___x_997_ = lean_apply_4(v_toBind_992_, lean_box(0), lean_box(0), v___x_995_, v___f_996_);
return v___x_997_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___redArg(lean_object* v_inst_998_){
_start:
{
lean_object* v___x_999_; 
v___x_999_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_999_, 0, lean_box(0));
lean_closure_set(v___x_999_, 1, v_inst_998_);
return v___x_999_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad(lean_object* v_m_1000_, lean_object* v_inst_1001_){
_start:
{
lean_object* v___x_1002_; 
v___x_1002_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_1002_, 0, lean_box(0));
lean_closure_set(v___x_1002_, 1, v_inst_1001_);
return v___x_1002_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_insert(lean_object* v_s_1003_, lean_object* v_fvarId_1004_){
_start:
{
uint8_t v___x_1005_; 
v___x_1005_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(v_fvarId_1004_, v_s_1003_);
if (v___x_1005_ == 0)
{
lean_object* v___x_1006_; lean_object* v___x_1007_; 
v___x_1006_ = lean_box(0);
v___x_1007_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1004_, v___x_1006_, v_s_1003_);
return v___x_1007_;
}
else
{
lean_dec(v_fvarId_1004_);
return v_s_1003_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0_spec__0(lean_object* v_init_1008_, lean_object* v_x_1009_){
_start:
{
if (!lean_is_scalar(v_x_1009_))
{
lean_object* v_k_1010_; lean_object* v_l_1011_; lean_object* v_r_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; 
v_k_1010_ = lean_ctor_get(v_x_1009_, 1);
lean_inc(v_k_1010_);
v_l_1011_ = lean_ctor_get(v_x_1009_, 3);
lean_inc(v_l_1011_);
v_r_1012_ = lean_ctor_get(v_x_1009_, 4);
lean_inc(v_r_1012_);
lean_dec_ref_known(v_x_1009_, 5);
v___x_1013_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0_spec__0(v_init_1008_, v_l_1011_);
v___x_1014_ = l_Lean_FVarIdSet_insert(v___x_1013_, v_k_1010_);
v_init_1008_ = v___x_1014_;
v_x_1009_ = v_r_1012_;
goto _start;
}
else
{
return v_init_1008_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_union(lean_object* v_vs_u2081_1016_, lean_object* v_vs_u2082_1017_){
_start:
{
lean_object* v___x_1018_; 
v___x_1018_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0_spec__0(v_vs_u2082_1017_, v_vs_u2081_1016_);
return v___x_1018_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0(lean_object* v_init_1019_, lean_object* v_t_1020_){
_start:
{
lean_object* v___x_1021_; 
v___x_1021_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0_spec__0(v_init_1019_, v_t_1020_);
return v___x_1021_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofList(lean_object* v_l_1022_){
_start:
{
lean_object* v___f_1023_; lean_object* v___x_1024_; 
v___f_1023_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_1024_ = l_Std_TreeSet_ofList___redArg(v_l_1022_, v___f_1023_);
return v___x_1024_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofList___boxed(lean_object* v_l_1025_){
_start:
{
lean_object* v_res_1026_; 
v_res_1026_ = l_Lean_FVarIdSet_ofList(v_l_1025_);
lean_dec(v_l_1025_);
return v_res_1026_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofArray(lean_object* v_l_1027_){
_start:
{
lean_object* v___f_1028_; lean_object* v___x_1029_; 
v___f_1028_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_1029_ = l_Std_TreeSet_ofArray___redArg(v_l_1027_, v___f_1028_);
return v___x_1029_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofArray___boxed(lean_object* v_l_1030_){
_start:
{
lean_object* v_res_1031_; 
v_res_1031_ = l_Lean_FVarIdSet_ofArray(v_l_1030_);
lean_dec_ref(v_l_1030_);
return v_res_1031_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0(void){
_start:
{
lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; 
v___x_1032_ = lean_box(0);
v___x_1033_ = lean_unsigned_to_nat(16u);
v___x_1034_ = lean_mk_array(v___x_1033_, v___x_1032_);
return v___x_1034_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1(void){
_start:
{
lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; 
v___x_1035_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0);
v___x_1036_ = lean_unsigned_to_nat(0u);
v___x_1037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1037_, 0, v___x_1036_);
lean_ctor_set(v___x_1037_, 1, v___x_1035_);
return v___x_1037_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdHashSet___aux__1(void){
_start:
{
lean_object* v___x_1038_; 
v___x_1038_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1);
return v___x_1038_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdHashSet(void){
_start:
{
lean_object* v___x_1039_; 
v___x_1039_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1);
return v___x_1039_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionFVarIdHashSet___aux__1(void){
_start:
{
lean_object* v___x_1040_; 
v___x_1040_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1);
return v___x_1040_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionFVarIdHashSet(void){
_start:
{
lean_object* v___x_1041_; 
v___x_1041_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1);
return v___x_1041_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdMap_insert___redArg(lean_object* v_s_1042_, lean_object* v_fvarId_1043_, lean_object* v_a_1044_){
_start:
{
lean_object* v___x_1045_; 
v___x_1045_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1043_, v_a_1044_, v_s_1042_);
return v___x_1045_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdMap_insert(lean_object* v_00_u03b1_1046_, lean_object* v_s_1047_, lean_object* v_fvarId_1048_, lean_object* v_a_1049_){
_start:
{
lean_object* v___x_1050_; 
v___x_1050_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1048_, v_a_1049_, v_s_1047_);
return v___x_1050_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___aux__1___redArg(){
_start:
{
lean_object* v___x_1052_; 
v___x_1052_ = lean_box(1);
return v___x_1052_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___aux__1___redArg___boxed(lean_object* v___dummy_1053_){
_start:
{
lean_object* v_res_1054_; 
v_res_1054_ = l_Lean_instEmptyCollectionFVarIdMap___aux__1___redArg();
return v_res_1054_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___aux__1(lean_object* v_00_u03b1_1055_){
_start:
{
lean_object* v___x_1056_; 
v___x_1056_ = lean_box(1);
return v___x_1056_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___redArg(){
_start:
{
lean_object* v___x_1058_; 
v___x_1058_ = lean_box(1);
return v___x_1058_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___redArg___boxed(lean_object* v___dummy_1059_){
_start:
{
lean_object* v_res_1060_; 
v_res_1060_ = l_Lean_instEmptyCollectionFVarIdMap___redArg();
return v_res_1060_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap(lean_object* v_00_u03b1_1061_){
_start:
{
lean_object* v___x_1062_; 
v___x_1062_ = lean_box(1);
return v___x_1062_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdMap___redArg(){
_start:
{
lean_object* v___x_1064_; 
v___x_1064_ = lean_box(1);
return v___x_1064_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdMap___redArg___boxed(lean_object* v___dummy_1065_){
_start:
{
lean_object* v_res_1066_; 
v_res_1066_ = l_Lean_instInhabitedFVarIdMap___redArg();
return v_res_1066_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdMap(lean_object* v_00_u03b1_1067_){
_start:
{
lean_object* v___x_1068_; 
v___x_1068_ = lean_box(1);
return v___x_1068_;
}
}
static lean_object* _init_l_Lean_instInhabitedMVarId_default(void){
_start:
{
lean_object* v___x_1069_; 
v___x_1069_ = lean_box(0);
return v___x_1069_;
}
}
static lean_object* _init_l_Lean_instInhabitedMVarId(void){
_start:
{
lean_object* v___x_1070_; 
v___x_1070_ = lean_box(0);
return v___x_1070_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqMVarId_beq(lean_object* v_x_1071_, lean_object* v_x_1072_){
_start:
{
uint8_t v___x_1073_; 
v___x_1073_ = lean_name_eq(v_x_1071_, v_x_1072_);
return v___x_1073_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqMVarId_beq___boxed(lean_object* v_x_1074_, lean_object* v_x_1075_){
_start:
{
uint8_t v_res_1076_; lean_object* v_r_1077_; 
v_res_1076_ = l_Lean_instBEqMVarId_beq(v_x_1074_, v_x_1075_);
lean_dec(v_x_1075_);
lean_dec(v_x_1074_);
v_r_1077_ = lean_box(v_res_1076_);
return v_r_1077_;
}
}
LEAN_EXPORT uint64_t l_Lean_instHashableMVarId_hash(lean_object* v_t_1080_){
_start:
{
if (lean_obj_tag(v_t_1080_) == 0)
{
uint64_t v___x_1081_; 
v___x_1081_ = 1723ULL;
return v___x_1081_;
}
else
{
uint64_t v_hash_1082_; 
v_hash_1082_ = lean_ctor_get_uint64(v_t_1080_, sizeof(void*)*2);
return v_hash_1082_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instHashableMVarId_hash___boxed(lean_object* v_t_1083_){
_start:
{
uint64_t v_res_1084_; lean_object* v_r_1085_; 
v_res_1084_ = l_Lean_instHashableMVarId_hash(v_t_1083_);
lean_dec(v_t_1083_);
v_r_1085_ = lean_box_uint64(v_res_1084_);
return v_r_1085_;
}
}
static lean_object* _init_l_Lean_instInhabitedMVarIdSet___aux__1(void){
_start:
{
lean_object* v___x_1089_; 
v___x_1089_ = lean_box(1);
return v___x_1089_;
}
}
static lean_object* _init_l_Lean_instInhabitedMVarIdSet(void){
_start:
{
lean_object* v___x_1090_; 
v___x_1090_ = lean_box(1);
return v___x_1090_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionMVarIdSet___aux__1(void){
_start:
{
lean_object* v___x_1091_; 
v___x_1091_ = lean_box(1);
return v___x_1091_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionMVarIdSet(void){
_start:
{
lean_object* v___x_1092_; 
v___x_1092_ = lean_box(1);
return v___x_1092_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg(lean_object* v_k_1093_, lean_object* v_t_1094_){
_start:
{
if (!lean_is_scalar(v_t_1094_))
{
lean_object* v_k_1095_; lean_object* v_l_1096_; lean_object* v_r_1097_; uint8_t v___x_1098_; 
v_k_1095_ = lean_ctor_get(v_t_1094_, 1);
v_l_1096_ = lean_ctor_get(v_t_1094_, 3);
v_r_1097_ = lean_ctor_get(v_t_1094_, 4);
v___x_1098_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1093_, v_k_1095_);
switch(v___x_1098_)
{
case 0:
{
v_t_1094_ = v_l_1096_;
goto _start;
}
case 1:
{
uint8_t v___x_1100_; 
v___x_1100_ = 1;
return v___x_1100_;
}
case 2:
{
v_t_1094_ = v_r_1097_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_1102_; 
v___x_1102_ = 0;
return v___x_1102_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg___boxed(lean_object* v_k_1103_, lean_object* v_t_1104_){
_start:
{
uint8_t v_res_1105_; lean_object* v_r_1106_; 
v_res_1105_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg(v_k_1103_, v_t_1104_);
lean_dec(v_t_1104_);
lean_dec(v_k_1103_);
v_r_1106_ = lean_box(v_res_1105_);
return v_r_1106_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(lean_object* v_k_1107_, lean_object* v_v_1108_, lean_object* v_t_1109_){
_start:
{
if (!lean_is_scalar(v_t_1109_))
{
lean_object* v_size_1110_; lean_object* v_k_1111_; lean_object* v_v_1112_; lean_object* v_l_1113_; lean_object* v_r_1114_; lean_object* v___x_1116_; uint8_t v_isShared_1117_; uint8_t v_isSharedCheck_1376_; 
v_size_1110_ = lean_ctor_get(v_t_1109_, 0);
v_k_1111_ = lean_ctor_get(v_t_1109_, 1);
v_v_1112_ = lean_ctor_get(v_t_1109_, 2);
v_l_1113_ = lean_ctor_get(v_t_1109_, 3);
v_r_1114_ = lean_ctor_get(v_t_1109_, 4);
v_isSharedCheck_1376_ = !lean_is_exclusive(v_t_1109_);
if (v_isSharedCheck_1376_ == 0)
{
v___x_1116_ = v_t_1109_;
v_isShared_1117_ = v_isSharedCheck_1376_;
goto v_resetjp_1115_;
}
else
{
lean_inc(v_r_1114_);
lean_inc(v_l_1113_);
lean_inc(v_v_1112_);
lean_inc(v_k_1111_);
lean_inc(v_size_1110_);
lean_dec(v_t_1109_);
v___x_1116_ = lean_box(0);
v_isShared_1117_ = v_isSharedCheck_1376_;
goto v_resetjp_1115_;
}
v_resetjp_1115_:
{
uint8_t v___x_1118_; 
v___x_1118_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1107_, v_k_1111_);
switch(v___x_1118_)
{
case 0:
{
lean_object* v_impl_1119_; lean_object* v___x_1120_; 
lean_dec(v_size_1110_);
v_impl_1119_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_k_1107_, v_v_1108_, v_l_1113_);
v___x_1120_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_1114_))
{
lean_object* v_size_1121_; lean_object* v_size_1122_; lean_object* v_k_1123_; lean_object* v_v_1124_; lean_object* v_l_1125_; lean_object* v_r_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; uint8_t v___x_1129_; 
v_size_1121_ = lean_ctor_get(v_r_1114_, 0);
v_size_1122_ = lean_ctor_get(v_impl_1119_, 0);
v_k_1123_ = lean_ctor_get(v_impl_1119_, 1);
v_v_1124_ = lean_ctor_get(v_impl_1119_, 2);
v_l_1125_ = lean_ctor_get(v_impl_1119_, 3);
v_r_1126_ = lean_ctor_get(v_impl_1119_, 4);
lean_inc(v_r_1126_);
v___x_1127_ = lean_unsigned_to_nat(3u);
v___x_1128_ = lean_nat_mul(v___x_1127_, v_size_1121_);
v___x_1129_ = lean_nat_dec_lt(v___x_1128_, v_size_1122_);
lean_dec(v___x_1128_);
if (v___x_1129_ == 0)
{
lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1133_; 
lean_dec(v_r_1126_);
v___x_1130_ = lean_nat_add(v___x_1120_, v_size_1122_);
v___x_1131_ = lean_nat_add(v___x_1130_, v_size_1121_);
lean_dec(v___x_1130_);
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 3, v_impl_1119_);
lean_ctor_set(v___x_1116_, 0, v___x_1131_);
v___x_1133_ = v___x_1116_;
goto v_reusejp_1132_;
}
else
{
lean_object* v_reuseFailAlloc_1134_; 
v_reuseFailAlloc_1134_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1134_, 0, v___x_1131_);
lean_ctor_set(v_reuseFailAlloc_1134_, 1, v_k_1111_);
lean_ctor_set(v_reuseFailAlloc_1134_, 2, v_v_1112_);
lean_ctor_set(v_reuseFailAlloc_1134_, 3, v_impl_1119_);
lean_ctor_set(v_reuseFailAlloc_1134_, 4, v_r_1114_);
v___x_1133_ = v_reuseFailAlloc_1134_;
goto v_reusejp_1132_;
}
v_reusejp_1132_:
{
return v___x_1133_;
}
}
else
{
lean_object* v___x_1136_; uint8_t v_isShared_1137_; uint8_t v_isSharedCheck_1191_; 
lean_inc(v_l_1125_);
lean_inc(v_v_1124_);
lean_inc(v_k_1123_);
lean_inc(v_size_1122_);
v_isSharedCheck_1191_ = !lean_is_exclusive(v_impl_1119_);
if (v_isSharedCheck_1191_ == 0)
{
lean_object* v_unused_1192_; lean_object* v_unused_1193_; lean_object* v_unused_1194_; lean_object* v_unused_1195_; lean_object* v_unused_1196_; 
v_unused_1192_ = lean_ctor_get(v_impl_1119_, 4);
lean_dec(v_unused_1192_);
v_unused_1193_ = lean_ctor_get(v_impl_1119_, 3);
lean_dec(v_unused_1193_);
v_unused_1194_ = lean_ctor_get(v_impl_1119_, 2);
lean_dec(v_unused_1194_);
v_unused_1195_ = lean_ctor_get(v_impl_1119_, 1);
lean_dec(v_unused_1195_);
v_unused_1196_ = lean_ctor_get(v_impl_1119_, 0);
lean_dec(v_unused_1196_);
v___x_1136_ = v_impl_1119_;
v_isShared_1137_ = v_isSharedCheck_1191_;
goto v_resetjp_1135_;
}
else
{
lean_dec(v_impl_1119_);
v___x_1136_ = lean_box(0);
v_isShared_1137_ = v_isSharedCheck_1191_;
goto v_resetjp_1135_;
}
v_resetjp_1135_:
{
lean_object* v_size_1138_; lean_object* v_size_1139_; lean_object* v_k_1140_; lean_object* v_v_1141_; lean_object* v_l_1142_; lean_object* v_r_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; uint8_t v___x_1146_; 
v_size_1138_ = lean_ctor_get(v_l_1125_, 0);
v_size_1139_ = lean_ctor_get(v_r_1126_, 0);
v_k_1140_ = lean_ctor_get(v_r_1126_, 1);
v_v_1141_ = lean_ctor_get(v_r_1126_, 2);
v_l_1142_ = lean_ctor_get(v_r_1126_, 3);
v_r_1143_ = lean_ctor_get(v_r_1126_, 4);
v___x_1144_ = lean_unsigned_to_nat(2u);
v___x_1145_ = lean_nat_mul(v___x_1144_, v_size_1138_);
v___x_1146_ = lean_nat_dec_lt(v_size_1139_, v___x_1145_);
lean_dec(v___x_1145_);
if (v___x_1146_ == 0)
{
lean_object* v___x_1148_; uint8_t v_isShared_1149_; uint8_t v_isSharedCheck_1175_; 
lean_inc(v_r_1143_);
lean_inc(v_l_1142_);
lean_inc(v_v_1141_);
lean_inc(v_k_1140_);
v_isSharedCheck_1175_ = !lean_is_exclusive(v_r_1126_);
if (v_isSharedCheck_1175_ == 0)
{
lean_object* v_unused_1176_; lean_object* v_unused_1177_; lean_object* v_unused_1178_; lean_object* v_unused_1179_; lean_object* v_unused_1180_; 
v_unused_1176_ = lean_ctor_get(v_r_1126_, 4);
lean_dec(v_unused_1176_);
v_unused_1177_ = lean_ctor_get(v_r_1126_, 3);
lean_dec(v_unused_1177_);
v_unused_1178_ = lean_ctor_get(v_r_1126_, 2);
lean_dec(v_unused_1178_);
v_unused_1179_ = lean_ctor_get(v_r_1126_, 1);
lean_dec(v_unused_1179_);
v_unused_1180_ = lean_ctor_get(v_r_1126_, 0);
lean_dec(v_unused_1180_);
v___x_1148_ = v_r_1126_;
v_isShared_1149_ = v_isSharedCheck_1175_;
goto v_resetjp_1147_;
}
else
{
lean_dec(v_r_1126_);
v___x_1148_ = lean_box(0);
v_isShared_1149_ = v_isSharedCheck_1175_;
goto v_resetjp_1147_;
}
v_resetjp_1147_:
{
lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___y_1153_; lean_object* v___y_1154_; lean_object* v___y_1155_; lean_object* v___x_1163_; lean_object* v___y_1165_; 
v___x_1150_ = lean_nat_add(v___x_1120_, v_size_1122_);
lean_dec(v_size_1122_);
v___x_1151_ = lean_nat_add(v___x_1150_, v_size_1121_);
lean_dec(v___x_1150_);
v___x_1163_ = lean_nat_add(v___x_1120_, v_size_1138_);
if (!lean_is_scalar(v_l_1142_))
{
lean_object* v_size_1173_; 
v_size_1173_ = lean_ctor_get(v_l_1142_, 0);
lean_inc(v_size_1173_);
v___y_1165_ = v_size_1173_;
goto v___jp_1164_;
}
else
{
lean_object* v___x_1174_; 
v___x_1174_ = lean_unsigned_to_nat(0u);
v___y_1165_ = v___x_1174_;
goto v___jp_1164_;
}
v___jp_1152_:
{
lean_object* v___x_1156_; lean_object* v___x_1158_; 
v___x_1156_ = lean_nat_add(v___y_1153_, v___y_1155_);
lean_dec(v___y_1155_);
lean_dec(v___y_1153_);
if (v_isShared_1149_ == 0)
{
lean_ctor_set(v___x_1148_, 4, v_r_1114_);
lean_ctor_set(v___x_1148_, 3, v_r_1143_);
lean_ctor_set(v___x_1148_, 2, v_v_1112_);
lean_ctor_set(v___x_1148_, 1, v_k_1111_);
lean_ctor_set(v___x_1148_, 0, v___x_1156_);
v___x_1158_ = v___x_1148_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1162_; 
v_reuseFailAlloc_1162_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1162_, 0, v___x_1156_);
lean_ctor_set(v_reuseFailAlloc_1162_, 1, v_k_1111_);
lean_ctor_set(v_reuseFailAlloc_1162_, 2, v_v_1112_);
lean_ctor_set(v_reuseFailAlloc_1162_, 3, v_r_1143_);
lean_ctor_set(v_reuseFailAlloc_1162_, 4, v_r_1114_);
v___x_1158_ = v_reuseFailAlloc_1162_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
lean_object* v___x_1160_; 
if (v_isShared_1137_ == 0)
{
lean_ctor_set(v___x_1136_, 4, v___x_1158_);
lean_ctor_set(v___x_1136_, 3, v___y_1154_);
lean_ctor_set(v___x_1136_, 2, v_v_1141_);
lean_ctor_set(v___x_1136_, 1, v_k_1140_);
lean_ctor_set(v___x_1136_, 0, v___x_1151_);
v___x_1160_ = v___x_1136_;
goto v_reusejp_1159_;
}
else
{
lean_object* v_reuseFailAlloc_1161_; 
v_reuseFailAlloc_1161_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1161_, 0, v___x_1151_);
lean_ctor_set(v_reuseFailAlloc_1161_, 1, v_k_1140_);
lean_ctor_set(v_reuseFailAlloc_1161_, 2, v_v_1141_);
lean_ctor_set(v_reuseFailAlloc_1161_, 3, v___y_1154_);
lean_ctor_set(v_reuseFailAlloc_1161_, 4, v___x_1158_);
v___x_1160_ = v_reuseFailAlloc_1161_;
goto v_reusejp_1159_;
}
v_reusejp_1159_:
{
return v___x_1160_;
}
}
}
v___jp_1164_:
{
lean_object* v___x_1166_; lean_object* v___x_1168_; 
v___x_1166_ = lean_nat_add(v___x_1163_, v___y_1165_);
lean_dec(v___y_1165_);
lean_dec(v___x_1163_);
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 4, v_l_1142_);
lean_ctor_set(v___x_1116_, 3, v_l_1125_);
lean_ctor_set(v___x_1116_, 2, v_v_1124_);
lean_ctor_set(v___x_1116_, 1, v_k_1123_);
lean_ctor_set(v___x_1116_, 0, v___x_1166_);
v___x_1168_ = v___x_1116_;
goto v_reusejp_1167_;
}
else
{
lean_object* v_reuseFailAlloc_1172_; 
v_reuseFailAlloc_1172_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1172_, 0, v___x_1166_);
lean_ctor_set(v_reuseFailAlloc_1172_, 1, v_k_1123_);
lean_ctor_set(v_reuseFailAlloc_1172_, 2, v_v_1124_);
lean_ctor_set(v_reuseFailAlloc_1172_, 3, v_l_1125_);
lean_ctor_set(v_reuseFailAlloc_1172_, 4, v_l_1142_);
v___x_1168_ = v_reuseFailAlloc_1172_;
goto v_reusejp_1167_;
}
v_reusejp_1167_:
{
lean_object* v___x_1169_; 
v___x_1169_ = lean_nat_add(v___x_1120_, v_size_1121_);
if (!lean_is_scalar(v_r_1143_))
{
lean_object* v_size_1170_; 
v_size_1170_ = lean_ctor_get(v_r_1143_, 0);
lean_inc(v_size_1170_);
v___y_1153_ = v___x_1169_;
v___y_1154_ = v___x_1168_;
v___y_1155_ = v_size_1170_;
goto v___jp_1152_;
}
else
{
lean_object* v___x_1171_; 
v___x_1171_ = lean_unsigned_to_nat(0u);
v___y_1153_ = v___x_1169_;
v___y_1154_ = v___x_1168_;
v___y_1155_ = v___x_1171_;
goto v___jp_1152_;
}
}
}
}
}
else
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1186_; 
v___x_1181_ = lean_nat_add(v___x_1120_, v_size_1122_);
lean_dec(v_size_1122_);
v___x_1182_ = lean_nat_add(v___x_1181_, v_size_1121_);
lean_dec(v___x_1181_);
v___x_1183_ = lean_nat_add(v___x_1120_, v_size_1121_);
v___x_1184_ = lean_nat_add(v___x_1183_, v_size_1139_);
lean_dec(v___x_1183_);
if (v_isShared_1137_ == 0)
{
lean_ctor_set(v___x_1136_, 4, v_r_1114_);
lean_ctor_set(v___x_1136_, 3, v_r_1126_);
lean_ctor_set(v___x_1136_, 2, v_v_1112_);
lean_ctor_set(v___x_1136_, 1, v_k_1111_);
lean_ctor_set(v___x_1136_, 0, v___x_1184_);
v___x_1186_ = v___x_1136_;
goto v_reusejp_1185_;
}
else
{
lean_object* v_reuseFailAlloc_1190_; 
v_reuseFailAlloc_1190_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1190_, 0, v___x_1184_);
lean_ctor_set(v_reuseFailAlloc_1190_, 1, v_k_1111_);
lean_ctor_set(v_reuseFailAlloc_1190_, 2, v_v_1112_);
lean_ctor_set(v_reuseFailAlloc_1190_, 3, v_r_1126_);
lean_ctor_set(v_reuseFailAlloc_1190_, 4, v_r_1114_);
v___x_1186_ = v_reuseFailAlloc_1190_;
goto v_reusejp_1185_;
}
v_reusejp_1185_:
{
lean_object* v___x_1188_; 
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 4, v___x_1186_);
lean_ctor_set(v___x_1116_, 3, v_l_1125_);
lean_ctor_set(v___x_1116_, 2, v_v_1124_);
lean_ctor_set(v___x_1116_, 1, v_k_1123_);
lean_ctor_set(v___x_1116_, 0, v___x_1182_);
v___x_1188_ = v___x_1116_;
goto v_reusejp_1187_;
}
else
{
lean_object* v_reuseFailAlloc_1189_; 
v_reuseFailAlloc_1189_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1189_, 0, v___x_1182_);
lean_ctor_set(v_reuseFailAlloc_1189_, 1, v_k_1123_);
lean_ctor_set(v_reuseFailAlloc_1189_, 2, v_v_1124_);
lean_ctor_set(v_reuseFailAlloc_1189_, 3, v_l_1125_);
lean_ctor_set(v_reuseFailAlloc_1189_, 4, v___x_1186_);
v___x_1188_ = v_reuseFailAlloc_1189_;
goto v_reusejp_1187_;
}
v_reusejp_1187_:
{
return v___x_1188_;
}
}
}
}
}
}
else
{
lean_object* v_l_1197_; 
v_l_1197_ = lean_ctor_get(v_impl_1119_, 3);
if (!lean_is_scalar(v_l_1197_))
{
lean_object* v_r_1198_; lean_object* v_k_1199_; lean_object* v_v_1200_; lean_object* v___x_1202_; uint8_t v_isShared_1203_; uint8_t v_isSharedCheck_1211_; 
lean_inc_ref(v_l_1197_);
v_r_1198_ = lean_ctor_get(v_impl_1119_, 4);
v_k_1199_ = lean_ctor_get(v_impl_1119_, 1);
v_v_1200_ = lean_ctor_get(v_impl_1119_, 2);
v_isSharedCheck_1211_ = !lean_is_exclusive(v_impl_1119_);
if (v_isSharedCheck_1211_ == 0)
{
lean_object* v_unused_1212_; lean_object* v_unused_1213_; 
v_unused_1212_ = lean_ctor_get(v_impl_1119_, 3);
lean_dec(v_unused_1212_);
v_unused_1213_ = lean_ctor_get(v_impl_1119_, 0);
lean_dec(v_unused_1213_);
v___x_1202_ = v_impl_1119_;
v_isShared_1203_ = v_isSharedCheck_1211_;
goto v_resetjp_1201_;
}
else
{
lean_inc(v_r_1198_);
lean_inc(v_v_1200_);
lean_inc(v_k_1199_);
lean_dec(v_impl_1119_);
v___x_1202_ = lean_box(0);
v_isShared_1203_ = v_isSharedCheck_1211_;
goto v_resetjp_1201_;
}
v_resetjp_1201_:
{
lean_object* v___x_1204_; lean_object* v___x_1206_; 
v___x_1204_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_1198_);
if (v_isShared_1203_ == 0)
{
lean_ctor_set(v___x_1202_, 3, v_r_1198_);
lean_ctor_set(v___x_1202_, 2, v_v_1112_);
lean_ctor_set(v___x_1202_, 1, v_k_1111_);
lean_ctor_set(v___x_1202_, 0, v___x_1120_);
v___x_1206_ = v___x_1202_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v___x_1120_);
lean_ctor_set(v_reuseFailAlloc_1210_, 1, v_k_1111_);
lean_ctor_set(v_reuseFailAlloc_1210_, 2, v_v_1112_);
lean_ctor_set(v_reuseFailAlloc_1210_, 3, v_r_1198_);
lean_ctor_set(v_reuseFailAlloc_1210_, 4, v_r_1198_);
v___x_1206_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
lean_object* v___x_1208_; 
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 4, v___x_1206_);
lean_ctor_set(v___x_1116_, 3, v_l_1197_);
lean_ctor_set(v___x_1116_, 2, v_v_1200_);
lean_ctor_set(v___x_1116_, 1, v_k_1199_);
lean_ctor_set(v___x_1116_, 0, v___x_1204_);
v___x_1208_ = v___x_1116_;
goto v_reusejp_1207_;
}
else
{
lean_object* v_reuseFailAlloc_1209_; 
v_reuseFailAlloc_1209_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1209_, 0, v___x_1204_);
lean_ctor_set(v_reuseFailAlloc_1209_, 1, v_k_1199_);
lean_ctor_set(v_reuseFailAlloc_1209_, 2, v_v_1200_);
lean_ctor_set(v_reuseFailAlloc_1209_, 3, v_l_1197_);
lean_ctor_set(v_reuseFailAlloc_1209_, 4, v___x_1206_);
v___x_1208_ = v_reuseFailAlloc_1209_;
goto v_reusejp_1207_;
}
v_reusejp_1207_:
{
return v___x_1208_;
}
}
}
}
else
{
lean_object* v_r_1214_; 
v_r_1214_ = lean_ctor_get(v_impl_1119_, 4);
lean_inc(v_r_1214_);
if (!lean_is_scalar(v_r_1214_))
{
lean_object* v_k_1215_; lean_object* v_v_1216_; lean_object* v___x_1218_; uint8_t v_isShared_1219_; uint8_t v_isSharedCheck_1239_; 
lean_inc(v_l_1197_);
v_k_1215_ = lean_ctor_get(v_impl_1119_, 1);
v_v_1216_ = lean_ctor_get(v_impl_1119_, 2);
v_isSharedCheck_1239_ = !lean_is_exclusive(v_impl_1119_);
if (v_isSharedCheck_1239_ == 0)
{
lean_object* v_unused_1240_; lean_object* v_unused_1241_; lean_object* v_unused_1242_; 
v_unused_1240_ = lean_ctor_get(v_impl_1119_, 4);
lean_dec(v_unused_1240_);
v_unused_1241_ = lean_ctor_get(v_impl_1119_, 3);
lean_dec(v_unused_1241_);
v_unused_1242_ = lean_ctor_get(v_impl_1119_, 0);
lean_dec(v_unused_1242_);
v___x_1218_ = v_impl_1119_;
v_isShared_1219_ = v_isSharedCheck_1239_;
goto v_resetjp_1217_;
}
else
{
lean_inc(v_v_1216_);
lean_inc(v_k_1215_);
lean_dec(v_impl_1119_);
v___x_1218_ = lean_box(0);
v_isShared_1219_ = v_isSharedCheck_1239_;
goto v_resetjp_1217_;
}
v_resetjp_1217_:
{
lean_object* v_k_1220_; lean_object* v_v_1221_; lean_object* v___x_1223_; uint8_t v_isShared_1224_; uint8_t v_isSharedCheck_1235_; 
v_k_1220_ = lean_ctor_get(v_r_1214_, 1);
v_v_1221_ = lean_ctor_get(v_r_1214_, 2);
v_isSharedCheck_1235_ = !lean_is_exclusive(v_r_1214_);
if (v_isSharedCheck_1235_ == 0)
{
lean_object* v_unused_1236_; lean_object* v_unused_1237_; lean_object* v_unused_1238_; 
v_unused_1236_ = lean_ctor_get(v_r_1214_, 4);
lean_dec(v_unused_1236_);
v_unused_1237_ = lean_ctor_get(v_r_1214_, 3);
lean_dec(v_unused_1237_);
v_unused_1238_ = lean_ctor_get(v_r_1214_, 0);
lean_dec(v_unused_1238_);
v___x_1223_ = v_r_1214_;
v_isShared_1224_ = v_isSharedCheck_1235_;
goto v_resetjp_1222_;
}
else
{
lean_inc(v_v_1221_);
lean_inc(v_k_1220_);
lean_dec(v_r_1214_);
v___x_1223_ = lean_box(0);
v_isShared_1224_ = v_isSharedCheck_1235_;
goto v_resetjp_1222_;
}
v_resetjp_1222_:
{
lean_object* v___x_1225_; lean_object* v___x_1227_; 
v___x_1225_ = lean_unsigned_to_nat(3u);
if (v_isShared_1224_ == 0)
{
lean_ctor_set(v___x_1223_, 4, v_l_1197_);
lean_ctor_set(v___x_1223_, 3, v_l_1197_);
lean_ctor_set(v___x_1223_, 2, v_v_1216_);
lean_ctor_set(v___x_1223_, 1, v_k_1215_);
lean_ctor_set(v___x_1223_, 0, v___x_1120_);
v___x_1227_ = v___x_1223_;
goto v_reusejp_1226_;
}
else
{
lean_object* v_reuseFailAlloc_1234_; 
v_reuseFailAlloc_1234_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1234_, 0, v___x_1120_);
lean_ctor_set(v_reuseFailAlloc_1234_, 1, v_k_1215_);
lean_ctor_set(v_reuseFailAlloc_1234_, 2, v_v_1216_);
lean_ctor_set(v_reuseFailAlloc_1234_, 3, v_l_1197_);
lean_ctor_set(v_reuseFailAlloc_1234_, 4, v_l_1197_);
v___x_1227_ = v_reuseFailAlloc_1234_;
goto v_reusejp_1226_;
}
v_reusejp_1226_:
{
lean_object* v___x_1229_; 
if (v_isShared_1219_ == 0)
{
lean_ctor_set(v___x_1218_, 4, v_l_1197_);
lean_ctor_set(v___x_1218_, 2, v_v_1112_);
lean_ctor_set(v___x_1218_, 1, v_k_1111_);
lean_ctor_set(v___x_1218_, 0, v___x_1120_);
v___x_1229_ = v___x_1218_;
goto v_reusejp_1228_;
}
else
{
lean_object* v_reuseFailAlloc_1233_; 
v_reuseFailAlloc_1233_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1233_, 0, v___x_1120_);
lean_ctor_set(v_reuseFailAlloc_1233_, 1, v_k_1111_);
lean_ctor_set(v_reuseFailAlloc_1233_, 2, v_v_1112_);
lean_ctor_set(v_reuseFailAlloc_1233_, 3, v_l_1197_);
lean_ctor_set(v_reuseFailAlloc_1233_, 4, v_l_1197_);
v___x_1229_ = v_reuseFailAlloc_1233_;
goto v_reusejp_1228_;
}
v_reusejp_1228_:
{
lean_object* v___x_1231_; 
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 4, v___x_1229_);
lean_ctor_set(v___x_1116_, 3, v___x_1227_);
lean_ctor_set(v___x_1116_, 2, v_v_1221_);
lean_ctor_set(v___x_1116_, 1, v_k_1220_);
lean_ctor_set(v___x_1116_, 0, v___x_1225_);
v___x_1231_ = v___x_1116_;
goto v_reusejp_1230_;
}
else
{
lean_object* v_reuseFailAlloc_1232_; 
v_reuseFailAlloc_1232_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1232_, 0, v___x_1225_);
lean_ctor_set(v_reuseFailAlloc_1232_, 1, v_k_1220_);
lean_ctor_set(v_reuseFailAlloc_1232_, 2, v_v_1221_);
lean_ctor_set(v_reuseFailAlloc_1232_, 3, v___x_1227_);
lean_ctor_set(v_reuseFailAlloc_1232_, 4, v___x_1229_);
v___x_1231_ = v_reuseFailAlloc_1232_;
goto v_reusejp_1230_;
}
v_reusejp_1230_:
{
return v___x_1231_;
}
}
}
}
}
}
else
{
lean_object* v___x_1243_; lean_object* v___x_1245_; 
v___x_1243_ = lean_unsigned_to_nat(2u);
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 4, v_r_1214_);
lean_ctor_set(v___x_1116_, 3, v_impl_1119_);
lean_ctor_set(v___x_1116_, 0, v___x_1243_);
v___x_1245_ = v___x_1116_;
goto v_reusejp_1244_;
}
else
{
lean_object* v_reuseFailAlloc_1246_; 
v_reuseFailAlloc_1246_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1246_, 0, v___x_1243_);
lean_ctor_set(v_reuseFailAlloc_1246_, 1, v_k_1111_);
lean_ctor_set(v_reuseFailAlloc_1246_, 2, v_v_1112_);
lean_ctor_set(v_reuseFailAlloc_1246_, 3, v_impl_1119_);
lean_ctor_set(v_reuseFailAlloc_1246_, 4, v_r_1214_);
v___x_1245_ = v_reuseFailAlloc_1246_;
goto v_reusejp_1244_;
}
v_reusejp_1244_:
{
return v___x_1245_;
}
}
}
}
}
case 1:
{
lean_object* v___x_1248_; 
lean_dec(v_v_1112_);
lean_dec(v_k_1111_);
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 2, v_v_1108_);
lean_ctor_set(v___x_1116_, 1, v_k_1107_);
v___x_1248_ = v___x_1116_;
goto v_reusejp_1247_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v_size_1110_);
lean_ctor_set(v_reuseFailAlloc_1249_, 1, v_k_1107_);
lean_ctor_set(v_reuseFailAlloc_1249_, 2, v_v_1108_);
lean_ctor_set(v_reuseFailAlloc_1249_, 3, v_l_1113_);
lean_ctor_set(v_reuseFailAlloc_1249_, 4, v_r_1114_);
v___x_1248_ = v_reuseFailAlloc_1249_;
goto v_reusejp_1247_;
}
v_reusejp_1247_:
{
return v___x_1248_;
}
}
case 2:
{
lean_object* v_impl_1250_; lean_object* v___x_1251_; 
lean_dec(v_size_1110_);
v_impl_1250_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_k_1107_, v_v_1108_, v_r_1114_);
v___x_1251_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_1113_))
{
lean_object* v_size_1252_; lean_object* v_size_1253_; lean_object* v_k_1254_; lean_object* v_v_1255_; lean_object* v_l_1256_; lean_object* v_r_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; uint8_t v___x_1260_; 
v_size_1252_ = lean_ctor_get(v_l_1113_, 0);
v_size_1253_ = lean_ctor_get(v_impl_1250_, 0);
v_k_1254_ = lean_ctor_get(v_impl_1250_, 1);
v_v_1255_ = lean_ctor_get(v_impl_1250_, 2);
v_l_1256_ = lean_ctor_get(v_impl_1250_, 3);
lean_inc(v_l_1256_);
v_r_1257_ = lean_ctor_get(v_impl_1250_, 4);
v___x_1258_ = lean_unsigned_to_nat(3u);
v___x_1259_ = lean_nat_mul(v___x_1258_, v_size_1252_);
v___x_1260_ = lean_nat_dec_lt(v___x_1259_, v_size_1253_);
lean_dec(v___x_1259_);
if (v___x_1260_ == 0)
{
lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1264_; 
lean_dec(v_l_1256_);
v___x_1261_ = lean_nat_add(v___x_1251_, v_size_1252_);
v___x_1262_ = lean_nat_add(v___x_1261_, v_size_1253_);
lean_dec(v___x_1261_);
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 4, v_impl_1250_);
lean_ctor_set(v___x_1116_, 0, v___x_1262_);
v___x_1264_ = v___x_1116_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v___x_1262_);
lean_ctor_set(v_reuseFailAlloc_1265_, 1, v_k_1111_);
lean_ctor_set(v_reuseFailAlloc_1265_, 2, v_v_1112_);
lean_ctor_set(v_reuseFailAlloc_1265_, 3, v_l_1113_);
lean_ctor_set(v_reuseFailAlloc_1265_, 4, v_impl_1250_);
v___x_1264_ = v_reuseFailAlloc_1265_;
goto v_reusejp_1263_;
}
v_reusejp_1263_:
{
return v___x_1264_;
}
}
else
{
lean_object* v___x_1267_; uint8_t v_isShared_1268_; uint8_t v_isSharedCheck_1320_; 
lean_inc(v_r_1257_);
lean_inc(v_v_1255_);
lean_inc(v_k_1254_);
lean_inc(v_size_1253_);
v_isSharedCheck_1320_ = !lean_is_exclusive(v_impl_1250_);
if (v_isSharedCheck_1320_ == 0)
{
lean_object* v_unused_1321_; lean_object* v_unused_1322_; lean_object* v_unused_1323_; lean_object* v_unused_1324_; lean_object* v_unused_1325_; 
v_unused_1321_ = lean_ctor_get(v_impl_1250_, 4);
lean_dec(v_unused_1321_);
v_unused_1322_ = lean_ctor_get(v_impl_1250_, 3);
lean_dec(v_unused_1322_);
v_unused_1323_ = lean_ctor_get(v_impl_1250_, 2);
lean_dec(v_unused_1323_);
v_unused_1324_ = lean_ctor_get(v_impl_1250_, 1);
lean_dec(v_unused_1324_);
v_unused_1325_ = lean_ctor_get(v_impl_1250_, 0);
lean_dec(v_unused_1325_);
v___x_1267_ = v_impl_1250_;
v_isShared_1268_ = v_isSharedCheck_1320_;
goto v_resetjp_1266_;
}
else
{
lean_dec(v_impl_1250_);
v___x_1267_ = lean_box(0);
v_isShared_1268_ = v_isSharedCheck_1320_;
goto v_resetjp_1266_;
}
v_resetjp_1266_:
{
lean_object* v_size_1269_; lean_object* v_k_1270_; lean_object* v_v_1271_; lean_object* v_l_1272_; lean_object* v_r_1273_; lean_object* v_size_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; uint8_t v___x_1277_; 
v_size_1269_ = lean_ctor_get(v_l_1256_, 0);
v_k_1270_ = lean_ctor_get(v_l_1256_, 1);
v_v_1271_ = lean_ctor_get(v_l_1256_, 2);
v_l_1272_ = lean_ctor_get(v_l_1256_, 3);
v_r_1273_ = lean_ctor_get(v_l_1256_, 4);
v_size_1274_ = lean_ctor_get(v_r_1257_, 0);
v___x_1275_ = lean_unsigned_to_nat(2u);
v___x_1276_ = lean_nat_mul(v___x_1275_, v_size_1274_);
v___x_1277_ = lean_nat_dec_lt(v_size_1269_, v___x_1276_);
lean_dec(v___x_1276_);
if (v___x_1277_ == 0)
{
lean_object* v___x_1279_; uint8_t v_isShared_1280_; uint8_t v_isSharedCheck_1305_; 
lean_inc(v_r_1273_);
lean_inc(v_l_1272_);
lean_inc(v_v_1271_);
lean_inc(v_k_1270_);
v_isSharedCheck_1305_ = !lean_is_exclusive(v_l_1256_);
if (v_isSharedCheck_1305_ == 0)
{
lean_object* v_unused_1306_; lean_object* v_unused_1307_; lean_object* v_unused_1308_; lean_object* v_unused_1309_; lean_object* v_unused_1310_; 
v_unused_1306_ = lean_ctor_get(v_l_1256_, 4);
lean_dec(v_unused_1306_);
v_unused_1307_ = lean_ctor_get(v_l_1256_, 3);
lean_dec(v_unused_1307_);
v_unused_1308_ = lean_ctor_get(v_l_1256_, 2);
lean_dec(v_unused_1308_);
v_unused_1309_ = lean_ctor_get(v_l_1256_, 1);
lean_dec(v_unused_1309_);
v_unused_1310_ = lean_ctor_get(v_l_1256_, 0);
lean_dec(v_unused_1310_);
v___x_1279_ = v_l_1256_;
v_isShared_1280_ = v_isSharedCheck_1305_;
goto v_resetjp_1278_;
}
else
{
lean_dec(v_l_1256_);
v___x_1279_ = lean_box(0);
v_isShared_1280_ = v_isSharedCheck_1305_;
goto v_resetjp_1278_;
}
v_resetjp_1278_:
{
lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___y_1284_; lean_object* v___y_1285_; lean_object* v___y_1286_; lean_object* v___y_1295_; 
v___x_1281_ = lean_nat_add(v___x_1251_, v_size_1252_);
v___x_1282_ = lean_nat_add(v___x_1281_, v_size_1253_);
lean_dec(v_size_1253_);
if (!lean_is_scalar(v_l_1272_))
{
lean_object* v_size_1303_; 
v_size_1303_ = lean_ctor_get(v_l_1272_, 0);
lean_inc(v_size_1303_);
v___y_1295_ = v_size_1303_;
goto v___jp_1294_;
}
else
{
lean_object* v___x_1304_; 
v___x_1304_ = lean_unsigned_to_nat(0u);
v___y_1295_ = v___x_1304_;
goto v___jp_1294_;
}
v___jp_1283_:
{
lean_object* v___x_1287_; lean_object* v___x_1289_; 
v___x_1287_ = lean_nat_add(v___y_1284_, v___y_1286_);
lean_dec(v___y_1286_);
lean_dec(v___y_1284_);
if (v_isShared_1280_ == 0)
{
lean_ctor_set(v___x_1279_, 4, v_r_1257_);
lean_ctor_set(v___x_1279_, 3, v_r_1273_);
lean_ctor_set(v___x_1279_, 2, v_v_1255_);
lean_ctor_set(v___x_1279_, 1, v_k_1254_);
lean_ctor_set(v___x_1279_, 0, v___x_1287_);
v___x_1289_ = v___x_1279_;
goto v_reusejp_1288_;
}
else
{
lean_object* v_reuseFailAlloc_1293_; 
v_reuseFailAlloc_1293_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1293_, 0, v___x_1287_);
lean_ctor_set(v_reuseFailAlloc_1293_, 1, v_k_1254_);
lean_ctor_set(v_reuseFailAlloc_1293_, 2, v_v_1255_);
lean_ctor_set(v_reuseFailAlloc_1293_, 3, v_r_1273_);
lean_ctor_set(v_reuseFailAlloc_1293_, 4, v_r_1257_);
v___x_1289_ = v_reuseFailAlloc_1293_;
goto v_reusejp_1288_;
}
v_reusejp_1288_:
{
lean_object* v___x_1291_; 
if (v_isShared_1268_ == 0)
{
lean_ctor_set(v___x_1267_, 4, v___x_1289_);
lean_ctor_set(v___x_1267_, 3, v___y_1285_);
lean_ctor_set(v___x_1267_, 2, v_v_1271_);
lean_ctor_set(v___x_1267_, 1, v_k_1270_);
lean_ctor_set(v___x_1267_, 0, v___x_1282_);
v___x_1291_ = v___x_1267_;
goto v_reusejp_1290_;
}
else
{
lean_object* v_reuseFailAlloc_1292_; 
v_reuseFailAlloc_1292_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1292_, 0, v___x_1282_);
lean_ctor_set(v_reuseFailAlloc_1292_, 1, v_k_1270_);
lean_ctor_set(v_reuseFailAlloc_1292_, 2, v_v_1271_);
lean_ctor_set(v_reuseFailAlloc_1292_, 3, v___y_1285_);
lean_ctor_set(v_reuseFailAlloc_1292_, 4, v___x_1289_);
v___x_1291_ = v_reuseFailAlloc_1292_;
goto v_reusejp_1290_;
}
v_reusejp_1290_:
{
return v___x_1291_;
}
}
}
v___jp_1294_:
{
lean_object* v___x_1296_; lean_object* v___x_1298_; 
v___x_1296_ = lean_nat_add(v___x_1281_, v___y_1295_);
lean_dec(v___y_1295_);
lean_dec(v___x_1281_);
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 4, v_l_1272_);
lean_ctor_set(v___x_1116_, 0, v___x_1296_);
v___x_1298_ = v___x_1116_;
goto v_reusejp_1297_;
}
else
{
lean_object* v_reuseFailAlloc_1302_; 
v_reuseFailAlloc_1302_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1302_, 0, v___x_1296_);
lean_ctor_set(v_reuseFailAlloc_1302_, 1, v_k_1111_);
lean_ctor_set(v_reuseFailAlloc_1302_, 2, v_v_1112_);
lean_ctor_set(v_reuseFailAlloc_1302_, 3, v_l_1113_);
lean_ctor_set(v_reuseFailAlloc_1302_, 4, v_l_1272_);
v___x_1298_ = v_reuseFailAlloc_1302_;
goto v_reusejp_1297_;
}
v_reusejp_1297_:
{
lean_object* v___x_1299_; 
v___x_1299_ = lean_nat_add(v___x_1251_, v_size_1274_);
if (!lean_is_scalar(v_r_1273_))
{
lean_object* v_size_1300_; 
v_size_1300_ = lean_ctor_get(v_r_1273_, 0);
lean_inc(v_size_1300_);
v___y_1284_ = v___x_1299_;
v___y_1285_ = v___x_1298_;
v___y_1286_ = v_size_1300_;
goto v___jp_1283_;
}
else
{
lean_object* v___x_1301_; 
v___x_1301_ = lean_unsigned_to_nat(0u);
v___y_1284_ = v___x_1299_;
v___y_1285_ = v___x_1298_;
v___y_1286_ = v___x_1301_;
goto v___jp_1283_;
}
}
}
}
}
else
{
lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1315_; 
v___x_1311_ = lean_nat_add(v___x_1251_, v_size_1252_);
v___x_1312_ = lean_nat_add(v___x_1311_, v_size_1253_);
lean_dec(v_size_1253_);
v___x_1313_ = lean_nat_add(v___x_1311_, v_size_1269_);
lean_dec(v___x_1311_);
if (v_isShared_1268_ == 0)
{
lean_ctor_set(v___x_1267_, 4, v_l_1256_);
lean_ctor_set(v___x_1267_, 3, v_l_1113_);
lean_ctor_set(v___x_1267_, 2, v_v_1112_);
lean_ctor_set(v___x_1267_, 1, v_k_1111_);
lean_ctor_set(v___x_1267_, 0, v___x_1313_);
v___x_1315_ = v___x_1267_;
goto v_reusejp_1314_;
}
else
{
lean_object* v_reuseFailAlloc_1319_; 
v_reuseFailAlloc_1319_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1319_, 0, v___x_1313_);
lean_ctor_set(v_reuseFailAlloc_1319_, 1, v_k_1111_);
lean_ctor_set(v_reuseFailAlloc_1319_, 2, v_v_1112_);
lean_ctor_set(v_reuseFailAlloc_1319_, 3, v_l_1113_);
lean_ctor_set(v_reuseFailAlloc_1319_, 4, v_l_1256_);
v___x_1315_ = v_reuseFailAlloc_1319_;
goto v_reusejp_1314_;
}
v_reusejp_1314_:
{
lean_object* v___x_1317_; 
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 4, v_r_1257_);
lean_ctor_set(v___x_1116_, 3, v___x_1315_);
lean_ctor_set(v___x_1116_, 2, v_v_1255_);
lean_ctor_set(v___x_1116_, 1, v_k_1254_);
lean_ctor_set(v___x_1116_, 0, v___x_1312_);
v___x_1317_ = v___x_1116_;
goto v_reusejp_1316_;
}
else
{
lean_object* v_reuseFailAlloc_1318_; 
v_reuseFailAlloc_1318_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1318_, 0, v___x_1312_);
lean_ctor_set(v_reuseFailAlloc_1318_, 1, v_k_1254_);
lean_ctor_set(v_reuseFailAlloc_1318_, 2, v_v_1255_);
lean_ctor_set(v_reuseFailAlloc_1318_, 3, v___x_1315_);
lean_ctor_set(v_reuseFailAlloc_1318_, 4, v_r_1257_);
v___x_1317_ = v_reuseFailAlloc_1318_;
goto v_reusejp_1316_;
}
v_reusejp_1316_:
{
return v___x_1317_;
}
}
}
}
}
}
else
{
lean_object* v_l_1326_; 
v_l_1326_ = lean_ctor_get(v_impl_1250_, 3);
lean_inc(v_l_1326_);
if (!lean_is_scalar(v_l_1326_))
{
lean_object* v_r_1327_; lean_object* v_k_1328_; lean_object* v_v_1329_; lean_object* v___x_1331_; uint8_t v_isShared_1332_; uint8_t v_isSharedCheck_1352_; 
v_r_1327_ = lean_ctor_get(v_impl_1250_, 4);
v_k_1328_ = lean_ctor_get(v_impl_1250_, 1);
v_v_1329_ = lean_ctor_get(v_impl_1250_, 2);
v_isSharedCheck_1352_ = !lean_is_exclusive(v_impl_1250_);
if (v_isSharedCheck_1352_ == 0)
{
lean_object* v_unused_1353_; lean_object* v_unused_1354_; 
v_unused_1353_ = lean_ctor_get(v_impl_1250_, 3);
lean_dec(v_unused_1353_);
v_unused_1354_ = lean_ctor_get(v_impl_1250_, 0);
lean_dec(v_unused_1354_);
v___x_1331_ = v_impl_1250_;
v_isShared_1332_ = v_isSharedCheck_1352_;
goto v_resetjp_1330_;
}
else
{
lean_inc(v_r_1327_);
lean_inc(v_v_1329_);
lean_inc(v_k_1328_);
lean_dec(v_impl_1250_);
v___x_1331_ = lean_box(0);
v_isShared_1332_ = v_isSharedCheck_1352_;
goto v_resetjp_1330_;
}
v_resetjp_1330_:
{
lean_object* v_k_1333_; lean_object* v_v_1334_; lean_object* v___x_1336_; uint8_t v_isShared_1337_; uint8_t v_isSharedCheck_1348_; 
v_k_1333_ = lean_ctor_get(v_l_1326_, 1);
v_v_1334_ = lean_ctor_get(v_l_1326_, 2);
v_isSharedCheck_1348_ = !lean_is_exclusive(v_l_1326_);
if (v_isSharedCheck_1348_ == 0)
{
lean_object* v_unused_1349_; lean_object* v_unused_1350_; lean_object* v_unused_1351_; 
v_unused_1349_ = lean_ctor_get(v_l_1326_, 4);
lean_dec(v_unused_1349_);
v_unused_1350_ = lean_ctor_get(v_l_1326_, 3);
lean_dec(v_unused_1350_);
v_unused_1351_ = lean_ctor_get(v_l_1326_, 0);
lean_dec(v_unused_1351_);
v___x_1336_ = v_l_1326_;
v_isShared_1337_ = v_isSharedCheck_1348_;
goto v_resetjp_1335_;
}
else
{
lean_inc(v_v_1334_);
lean_inc(v_k_1333_);
lean_dec(v_l_1326_);
v___x_1336_ = lean_box(0);
v_isShared_1337_ = v_isSharedCheck_1348_;
goto v_resetjp_1335_;
}
v_resetjp_1335_:
{
lean_object* v___x_1338_; lean_object* v___x_1340_; 
v___x_1338_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_1327_, 2);
if (v_isShared_1337_ == 0)
{
lean_ctor_set(v___x_1336_, 4, v_r_1327_);
lean_ctor_set(v___x_1336_, 3, v_r_1327_);
lean_ctor_set(v___x_1336_, 2, v_v_1112_);
lean_ctor_set(v___x_1336_, 1, v_k_1111_);
lean_ctor_set(v___x_1336_, 0, v___x_1251_);
v___x_1340_ = v___x_1336_;
goto v_reusejp_1339_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v___x_1251_);
lean_ctor_set(v_reuseFailAlloc_1347_, 1, v_k_1111_);
lean_ctor_set(v_reuseFailAlloc_1347_, 2, v_v_1112_);
lean_ctor_set(v_reuseFailAlloc_1347_, 3, v_r_1327_);
lean_ctor_set(v_reuseFailAlloc_1347_, 4, v_r_1327_);
v___x_1340_ = v_reuseFailAlloc_1347_;
goto v_reusejp_1339_;
}
v_reusejp_1339_:
{
lean_object* v___x_1342_; 
lean_inc(v_r_1327_);
if (v_isShared_1332_ == 0)
{
lean_ctor_set(v___x_1331_, 3, v_r_1327_);
lean_ctor_set(v___x_1331_, 0, v___x_1251_);
v___x_1342_ = v___x_1331_;
goto v_reusejp_1341_;
}
else
{
lean_object* v_reuseFailAlloc_1346_; 
v_reuseFailAlloc_1346_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1346_, 0, v___x_1251_);
lean_ctor_set(v_reuseFailAlloc_1346_, 1, v_k_1328_);
lean_ctor_set(v_reuseFailAlloc_1346_, 2, v_v_1329_);
lean_ctor_set(v_reuseFailAlloc_1346_, 3, v_r_1327_);
lean_ctor_set(v_reuseFailAlloc_1346_, 4, v_r_1327_);
v___x_1342_ = v_reuseFailAlloc_1346_;
goto v_reusejp_1341_;
}
v_reusejp_1341_:
{
lean_object* v___x_1344_; 
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 4, v___x_1342_);
lean_ctor_set(v___x_1116_, 3, v___x_1340_);
lean_ctor_set(v___x_1116_, 2, v_v_1334_);
lean_ctor_set(v___x_1116_, 1, v_k_1333_);
lean_ctor_set(v___x_1116_, 0, v___x_1338_);
v___x_1344_ = v___x_1116_;
goto v_reusejp_1343_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v___x_1338_);
lean_ctor_set(v_reuseFailAlloc_1345_, 1, v_k_1333_);
lean_ctor_set(v_reuseFailAlloc_1345_, 2, v_v_1334_);
lean_ctor_set(v_reuseFailAlloc_1345_, 3, v___x_1340_);
lean_ctor_set(v_reuseFailAlloc_1345_, 4, v___x_1342_);
v___x_1344_ = v_reuseFailAlloc_1345_;
goto v_reusejp_1343_;
}
v_reusejp_1343_:
{
return v___x_1344_;
}
}
}
}
}
}
else
{
lean_object* v_r_1355_; 
v_r_1355_ = lean_ctor_get(v_impl_1250_, 4);
lean_inc(v_r_1355_);
if (!lean_is_scalar(v_r_1355_))
{
lean_object* v_k_1356_; lean_object* v_v_1357_; lean_object* v___x_1359_; uint8_t v_isShared_1360_; uint8_t v_isSharedCheck_1368_; 
v_k_1356_ = lean_ctor_get(v_impl_1250_, 1);
v_v_1357_ = lean_ctor_get(v_impl_1250_, 2);
v_isSharedCheck_1368_ = !lean_is_exclusive(v_impl_1250_);
if (v_isSharedCheck_1368_ == 0)
{
lean_object* v_unused_1369_; lean_object* v_unused_1370_; lean_object* v_unused_1371_; 
v_unused_1369_ = lean_ctor_get(v_impl_1250_, 4);
lean_dec(v_unused_1369_);
v_unused_1370_ = lean_ctor_get(v_impl_1250_, 3);
lean_dec(v_unused_1370_);
v_unused_1371_ = lean_ctor_get(v_impl_1250_, 0);
lean_dec(v_unused_1371_);
v___x_1359_ = v_impl_1250_;
v_isShared_1360_ = v_isSharedCheck_1368_;
goto v_resetjp_1358_;
}
else
{
lean_inc(v_v_1357_);
lean_inc(v_k_1356_);
lean_dec(v_impl_1250_);
v___x_1359_ = lean_box(0);
v_isShared_1360_ = v_isSharedCheck_1368_;
goto v_resetjp_1358_;
}
v_resetjp_1358_:
{
lean_object* v___x_1361_; lean_object* v___x_1363_; 
v___x_1361_ = lean_unsigned_to_nat(3u);
if (v_isShared_1360_ == 0)
{
lean_ctor_set(v___x_1359_, 4, v_l_1326_);
lean_ctor_set(v___x_1359_, 2, v_v_1112_);
lean_ctor_set(v___x_1359_, 1, v_k_1111_);
lean_ctor_set(v___x_1359_, 0, v___x_1251_);
v___x_1363_ = v___x_1359_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1367_; 
v_reuseFailAlloc_1367_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1367_, 0, v___x_1251_);
lean_ctor_set(v_reuseFailAlloc_1367_, 1, v_k_1111_);
lean_ctor_set(v_reuseFailAlloc_1367_, 2, v_v_1112_);
lean_ctor_set(v_reuseFailAlloc_1367_, 3, v_l_1326_);
lean_ctor_set(v_reuseFailAlloc_1367_, 4, v_l_1326_);
v___x_1363_ = v_reuseFailAlloc_1367_;
goto v_reusejp_1362_;
}
v_reusejp_1362_:
{
lean_object* v___x_1365_; 
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 4, v_r_1355_);
lean_ctor_set(v___x_1116_, 3, v___x_1363_);
lean_ctor_set(v___x_1116_, 2, v_v_1357_);
lean_ctor_set(v___x_1116_, 1, v_k_1356_);
lean_ctor_set(v___x_1116_, 0, v___x_1361_);
v___x_1365_ = v___x_1116_;
goto v_reusejp_1364_;
}
else
{
lean_object* v_reuseFailAlloc_1366_; 
v_reuseFailAlloc_1366_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1366_, 0, v___x_1361_);
lean_ctor_set(v_reuseFailAlloc_1366_, 1, v_k_1356_);
lean_ctor_set(v_reuseFailAlloc_1366_, 2, v_v_1357_);
lean_ctor_set(v_reuseFailAlloc_1366_, 3, v___x_1363_);
lean_ctor_set(v_reuseFailAlloc_1366_, 4, v_r_1355_);
v___x_1365_ = v_reuseFailAlloc_1366_;
goto v_reusejp_1364_;
}
v_reusejp_1364_:
{
return v___x_1365_;
}
}
}
}
else
{
lean_object* v___x_1372_; lean_object* v___x_1374_; 
v___x_1372_ = lean_unsigned_to_nat(2u);
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 4, v_impl_1250_);
lean_ctor_set(v___x_1116_, 3, v_r_1355_);
lean_ctor_set(v___x_1116_, 0, v___x_1372_);
v___x_1374_ = v___x_1116_;
goto v_reusejp_1373_;
}
else
{
lean_object* v_reuseFailAlloc_1375_; 
v_reuseFailAlloc_1375_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1375_, 0, v___x_1372_);
lean_ctor_set(v_reuseFailAlloc_1375_, 1, v_k_1111_);
lean_ctor_set(v_reuseFailAlloc_1375_, 2, v_v_1112_);
lean_ctor_set(v_reuseFailAlloc_1375_, 3, v_r_1355_);
lean_ctor_set(v_reuseFailAlloc_1375_, 4, v_impl_1250_);
v___x_1374_ = v_reuseFailAlloc_1375_;
goto v_reusejp_1373_;
}
v_reusejp_1373_:
{
return v___x_1374_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_1377_; lean_object* v___x_1378_; 
v___x_1377_ = lean_unsigned_to_nat(1u);
v___x_1378_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1378_, 0, v___x_1377_);
lean_ctor_set(v___x_1378_, 1, v_k_1107_);
lean_ctor_set(v___x_1378_, 2, v_v_1108_);
lean_ctor_set(v___x_1378_, 3, v_t_1109_);
lean_ctor_set(v___x_1378_, 4, v_t_1109_);
return v___x_1378_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_insert(lean_object* v_s_1379_, lean_object* v_mvarId_1380_){
_start:
{
uint8_t v___x_1381_; 
v___x_1381_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg(v_mvarId_1380_, v_s_1379_);
if (v___x_1381_ == 0)
{
lean_object* v___x_1382_; lean_object* v___x_1383_; 
v___x_1382_ = lean_box(0);
v___x_1383_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_mvarId_1380_, v___x_1382_, v_s_1379_);
return v___x_1383_;
}
else
{
lean_dec(v_mvarId_1380_);
return v_s_1379_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0(lean_object* v_00_u03b2_1384_, lean_object* v_k_1385_, lean_object* v_t_1386_){
_start:
{
uint8_t v___x_1387_; 
v___x_1387_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg(v_k_1385_, v_t_1386_);
return v___x_1387_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___boxed(lean_object* v_00_u03b2_1388_, lean_object* v_k_1389_, lean_object* v_t_1390_){
_start:
{
uint8_t v_res_1391_; lean_object* v_r_1392_; 
v_res_1391_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0(v_00_u03b2_1388_, v_k_1389_, v_t_1390_);
lean_dec(v_t_1390_);
lean_dec(v_k_1389_);
v_r_1392_ = lean_box(v_res_1391_);
return v_r_1392_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1(lean_object* v_00_u03b2_1393_, lean_object* v_k_1394_, lean_object* v_v_1395_, lean_object* v_t_1396_, lean_object* v_hl_1397_){
_start:
{
lean_object* v___x_1398_; 
v___x_1398_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_k_1394_, v_v_1395_, v_t_1396_);
return v___x_1398_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofList(lean_object* v_l_1399_){
_start:
{
lean_object* v___f_1400_; lean_object* v___x_1401_; 
v___f_1400_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_1401_ = l_Std_TreeSet_ofList___redArg(v_l_1399_, v___f_1400_);
return v___x_1401_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofList___boxed(lean_object* v_l_1402_){
_start:
{
lean_object* v_res_1403_; 
v_res_1403_ = l_Lean_MVarIdSet_ofList(v_l_1402_);
lean_dec(v_l_1402_);
return v_res_1403_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofArray(lean_object* v_l_1404_){
_start:
{
lean_object* v___f_1405_; lean_object* v___x_1406_; 
v___f_1405_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_1406_ = l_Std_TreeSet_ofArray___redArg(v_l_1404_, v___f_1405_);
return v___x_1406_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofArray___boxed(lean_object* v_l_1407_){
_start:
{
lean_object* v_res_1408_; 
v_res_1408_ = l_Lean_MVarIdSet_ofArray(v_l_1407_);
lean_dec_ref(v_l_1407_);
return v_res_1408_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1___redArg(lean_object* v_inst_1409_, lean_object* v_m_1410_, lean_object* v_init_1411_, lean_object* v_f_1412_){
_start:
{
lean_object* v_toApplicative_1413_; lean_object* v_toBind_1414_; lean_object* v_toPure_1415_; lean_object* v___f_1416_; lean_object* v___x_1417_; lean_object* v___f_1418_; lean_object* v___x_1419_; 
v_toApplicative_1413_ = lean_ctor_get(v_inst_1409_, 0);
v_toBind_1414_ = lean_ctor_get(v_inst_1409_, 1);
lean_inc(v_toBind_1414_);
v_toPure_1415_ = lean_ctor_get(v_toApplicative_1413_, 1);
lean_inc(v_toPure_1415_);
v___f_1416_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1416_, 0, v_f_1412_);
v___x_1417_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1409_, v___f_1416_, v_init_1411_, v_m_1410_);
v___f_1418_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1418_, 0, v_toPure_1415_);
v___x_1419_ = lean_apply_4(v_toBind_1414_, lean_box(0), lean_box(0), v___x_1417_, v___f_1418_);
return v___x_1419_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1(lean_object* v_m_1420_, lean_object* v_inst_1421_, lean_object* v_00_u03b2_1422_, lean_object* v_m_1423_, lean_object* v_init_1424_, lean_object* v_f_1425_){
_start:
{
lean_object* v_toApplicative_1426_; lean_object* v_toBind_1427_; lean_object* v_toPure_1428_; lean_object* v___f_1429_; lean_object* v___x_1430_; lean_object* v___f_1431_; lean_object* v___x_1432_; 
v_toApplicative_1426_ = lean_ctor_get(v_inst_1421_, 0);
v_toBind_1427_ = lean_ctor_get(v_inst_1421_, 1);
lean_inc(v_toBind_1427_);
v_toPure_1428_ = lean_ctor_get(v_toApplicative_1426_, 1);
lean_inc(v_toPure_1428_);
v___f_1429_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1429_, 0, v_f_1425_);
v___x_1430_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1421_, v___f_1429_, v_init_1424_, v_m_1423_);
v___f_1431_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1431_, 0, v_toPure_1428_);
v___x_1432_ = lean_apply_4(v_toBind_1427_, lean_box(0), lean_box(0), v___x_1430_, v___f_1431_);
return v___x_1432_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad___redArg(lean_object* v_inst_1433_){
_start:
{
lean_object* v___x_1434_; 
v___x_1434_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_1434_, 0, lean_box(0));
lean_closure_set(v___x_1434_, 1, v_inst_1433_);
return v___x_1434_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad(lean_object* v_m_1435_, lean_object* v_inst_1436_){
_start:
{
lean_object* v___x_1437_; 
v___x_1437_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_1437_, 0, lean_box(0));
lean_closure_set(v___x_1437_, 1, v_inst_1436_);
return v___x_1437_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdMap_insert___redArg(lean_object* v_s_1438_, lean_object* v_mvarId_1439_, lean_object* v_a_1440_){
_start:
{
lean_object* v___x_1441_; 
v___x_1441_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_mvarId_1439_, v_a_1440_, v_s_1438_);
return v___x_1441_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdMap_insert(lean_object* v_00_u03b1_1442_, lean_object* v_s_1443_, lean_object* v_mvarId_1444_, lean_object* v_a_1445_){
_start:
{
lean_object* v___x_1446_; 
v___x_1446_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_mvarId_1444_, v_a_1445_, v_s_1443_);
return v___x_1446_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___aux__1___redArg(){
_start:
{
lean_object* v___x_1448_; 
v___x_1448_ = lean_box(1);
return v___x_1448_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___aux__1___redArg___boxed(lean_object* v___dummy_1449_){
_start:
{
lean_object* v_res_1450_; 
v_res_1450_ = l_Lean_instEmptyCollectionMVarIdMap___aux__1___redArg();
return v_res_1450_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___aux__1(lean_object* v_00_u03b1_1451_){
_start:
{
lean_object* v___x_1452_; 
v___x_1452_ = lean_box(1);
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___redArg(){
_start:
{
lean_object* v___x_1454_; 
v___x_1454_ = lean_box(1);
return v___x_1454_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___redArg___boxed(lean_object* v___dummy_1455_){
_start:
{
lean_object* v_res_1456_; 
v_res_1456_ = l_Lean_instEmptyCollectionMVarIdMap___redArg();
return v_res_1456_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap(lean_object* v_00_u03b1_1457_){
_start:
{
lean_object* v___x_1458_; 
v___x_1458_ = lean_box(1);
return v___x_1458_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg___lam__0(lean_object* v_f_1459_, lean_object* v_a_1460_, lean_object* v_b_1461_, lean_object* v_c_1462_){
_start:
{
lean_object* v___x_1463_; lean_object* v___x_1464_; 
v___x_1463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1463_, 0, v_a_1460_);
lean_ctor_set(v___x_1463_, 1, v_b_1461_);
v___x_1464_ = lean_apply_2(v_f_1459_, v___x_1463_, v_c_1462_);
return v___x_1464_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg(lean_object* v_inst_1465_, lean_object* v_m_1466_, lean_object* v_init_1467_, lean_object* v_f_1468_){
_start:
{
lean_object* v_toApplicative_1469_; lean_object* v_toBind_1470_; lean_object* v_toPure_1471_; lean_object* v___f_1472_; lean_object* v___x_1473_; lean_object* v___f_1474_; lean_object* v___x_1475_; 
v_toApplicative_1469_ = lean_ctor_get(v_inst_1465_, 0);
v_toBind_1470_ = lean_ctor_get(v_inst_1465_, 1);
lean_inc(v_toBind_1470_);
v_toPure_1471_ = lean_ctor_get(v_toApplicative_1469_, 1);
lean_inc(v_toPure_1471_);
v___f_1472_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1472_, 0, v_f_1468_);
v___x_1473_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1465_, v___f_1472_, v_init_1467_, v_m_1466_);
v___f_1474_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1474_, 0, v_toPure_1471_);
v___x_1475_ = lean_apply_4(v_toBind_1470_, lean_box(0), lean_box(0), v___x_1473_, v___f_1474_);
return v___x_1475_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1(lean_object* v_m_1476_, lean_object* v_00_u03b1_1477_, lean_object* v_inst_1478_, lean_object* v_00_u03b2_1479_, lean_object* v_m_1480_, lean_object* v_init_1481_, lean_object* v_f_1482_){
_start:
{
lean_object* v_toApplicative_1483_; lean_object* v_toBind_1484_; lean_object* v_toPure_1485_; lean_object* v___f_1486_; lean_object* v___x_1487_; lean_object* v___f_1488_; lean_object* v___x_1489_; 
v_toApplicative_1483_ = lean_ctor_get(v_inst_1478_, 0);
v_toBind_1484_ = lean_ctor_get(v_inst_1478_, 1);
lean_inc(v_toBind_1484_);
v_toPure_1485_ = lean_ctor_get(v_toApplicative_1483_, 1);
lean_inc(v_toPure_1485_);
v___f_1486_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1486_, 0, v_f_1482_);
v___x_1487_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1478_, v___f_1486_, v_init_1481_, v_m_1480_);
v___f_1488_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1488_, 0, v_toPure_1485_);
v___x_1489_ = lean_apply_4(v_toBind_1484_, lean_box(0), lean_box(0), v___x_1487_, v___f_1488_);
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___redArg(lean_object* v_inst_1490_){
_start:
{
lean_object* v___x_1491_; 
v___x_1491_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_1491_, 0, lean_box(0));
lean_closure_set(v___x_1491_, 1, lean_box(0));
lean_closure_set(v___x_1491_, 2, v_inst_1490_);
return v___x_1491_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad(lean_object* v_m_1492_, lean_object* v_00_u03b1_1493_, lean_object* v_inst_1494_){
_start:
{
lean_object* v___x_1495_; 
v___x_1495_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_1495_, 0, lean_box(0));
lean_closure_set(v___x_1495_, 1, lean_box(0));
lean_closure_set(v___x_1495_, 2, v_inst_1494_);
return v___x_1495_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdMap___redArg(){
_start:
{
lean_object* v___x_1497_; 
v___x_1497_ = lean_box(1);
return v___x_1497_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdMap___redArg___boxed(lean_object* v___dummy_1498_){
_start:
{
lean_object* v_res_1499_; 
v_res_1499_ = l_Lean_instInhabitedMVarIdMap___redArg();
return v_res_1499_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdMap(lean_object* v_00_u03b1_1500_){
_start:
{
lean_object* v___x_1501_; 
v___x_1501_ = lean_box(1);
return v___x_1501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorIdx___impl(lean_object* v_x_1502_){
_start:
{
lean_object* v___x_1503_; 
v___x_1503_ = lean_obj_tag_nat(v_x_1502_);
return v___x_1503_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorIdx___impl___boxed(lean_object* v_x_1504_){
_start:
{
lean_object* v_res_1505_; 
v_res_1505_ = l_Lean_Expr_ctorIdx___impl(v_x_1504_);
lean_dec_ref(v_x_1504_);
return v_res_1505_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorElim___redArg(lean_object* v_t_1506_, lean_object* v_k_1507_){
_start:
{
switch(lean_ptr_tag(v_t_1506_))
{
case 4:
{
lean_object* v_declName_1508_; lean_object* v_us_1509_; lean_object* v___x_1510_; 
v_declName_1508_ = lean_ctor_get(v_t_1506_, 0);
lean_inc(v_declName_1508_);
v_us_1509_ = lean_ctor_get(v_t_1506_, 1);
lean_inc(v_us_1509_);
lean_dec_ref_known(v_t_1506_, 2);
v___x_1510_ = lean_apply_2(v_k_1507_, v_declName_1508_, v_us_1509_);
return v___x_1510_;
}
case 5:
{
lean_object* v_fn_1511_; lean_object* v_arg_1512_; lean_object* v___x_1513_; 
v_fn_1511_ = lean_ctor_get(v_t_1506_, 0);
lean_inc_ref(v_fn_1511_);
v_arg_1512_ = lean_ctor_get(v_t_1506_, 1);
lean_inc_ref(v_arg_1512_);
lean_dec_ref_known(v_t_1506_, 2);
v___x_1513_ = lean_apply_2(v_k_1507_, v_fn_1511_, v_arg_1512_);
return v___x_1513_;
}
case 6:
{
lean_object* v_binderName_1514_; lean_object* v_binderType_1515_; lean_object* v_body_1516_; uint8_t v_binderInfo_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; 
v_binderName_1514_ = lean_ctor_get(v_t_1506_, 0);
lean_inc(v_binderName_1514_);
v_binderType_1515_ = lean_ctor_get(v_t_1506_, 1);
lean_inc_ref(v_binderType_1515_);
v_body_1516_ = lean_ctor_get(v_t_1506_, 2);
lean_inc_ref(v_body_1516_);
v_binderInfo_1517_ = lean_ctor_get_uint8(v_t_1506_, sizeof(void*)*3);
lean_dec_ref_known(v_t_1506_, 3);
v___x_1518_ = lean_box(v_binderInfo_1517_);
v___x_1519_ = lean_apply_4(v_k_1507_, v_binderName_1514_, v_binderType_1515_, v_body_1516_, v___x_1518_);
return v___x_1519_;
}
case 7:
{
lean_object* v_binderName_1520_; lean_object* v_binderType_1521_; lean_object* v_body_1522_; uint8_t v_binderInfo_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; 
v_binderName_1520_ = lean_ctor_get(v_t_1506_, 0);
lean_inc(v_binderName_1520_);
v_binderType_1521_ = lean_ctor_get(v_t_1506_, 1);
lean_inc_ref(v_binderType_1521_);
v_body_1522_ = lean_ctor_get(v_t_1506_, 2);
lean_inc_ref(v_body_1522_);
v_binderInfo_1523_ = lean_ctor_get_uint8(v_t_1506_, sizeof(void*)*3);
lean_dec_ref_known(v_t_1506_, 3);
v___x_1524_ = lean_box(v_binderInfo_1523_);
v___x_1525_ = lean_apply_4(v_k_1507_, v_binderName_1520_, v_binderType_1521_, v_body_1522_, v___x_1524_);
return v___x_1525_;
}
case 8:
{
lean_object* v_declName_1526_; lean_object* v_type_1527_; lean_object* v_value_1528_; lean_object* v_body_1529_; uint8_t v_nondep_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; 
v_declName_1526_ = lean_ctor_get(v_t_1506_, 0);
lean_inc(v_declName_1526_);
v_type_1527_ = lean_ctor_get(v_t_1506_, 1);
lean_inc_ref(v_type_1527_);
v_value_1528_ = lean_ctor_get(v_t_1506_, 2);
lean_inc_ref(v_value_1528_);
v_body_1529_ = lean_ctor_get(v_t_1506_, 3);
lean_inc_ref(v_body_1529_);
v_nondep_1530_ = lean_ctor_get_uint8(v_t_1506_, sizeof(void*)*4);
lean_dec_ref_known(v_t_1506_, 4);
v___x_1531_ = lean_box(v_nondep_1530_);
v___x_1532_ = lean_apply_5(v_k_1507_, v_declName_1526_, v_type_1527_, v_value_1528_, v_body_1529_, v___x_1531_);
return v___x_1532_;
}
case 9:
{
lean_object* v_a_1533_; lean_object* v___x_1534_; 
v_a_1533_ = lean_ctor_get(v_t_1506_, 0);
lean_inc_ref(v_a_1533_);
lean_dec_ref_known(v_t_1506_, 1);
v___x_1534_ = lean_apply_1(v_k_1507_, v_a_1533_);
return v___x_1534_;
}
case 10:
{
lean_object* v_data_1535_; lean_object* v_expr_1536_; lean_object* v___x_1537_; 
v_data_1535_ = lean_ctor_get(v_t_1506_, 0);
lean_inc(v_data_1535_);
v_expr_1536_ = lean_ctor_get(v_t_1506_, 1);
lean_inc_ref(v_expr_1536_);
lean_dec_ref_known(v_t_1506_, 2);
v___x_1537_ = lean_apply_2(v_k_1507_, v_data_1535_, v_expr_1536_);
return v___x_1537_;
}
case 11:
{
lean_object* v_typeName_1538_; lean_object* v_idx_1539_; lean_object* v_struct_1540_; lean_object* v___x_1541_; 
v_typeName_1538_ = lean_ctor_get(v_t_1506_, 0);
lean_inc(v_typeName_1538_);
v_idx_1539_ = lean_ctor_get(v_t_1506_, 1);
lean_inc(v_idx_1539_);
v_struct_1540_ = lean_ctor_get(v_t_1506_, 2);
lean_inc_ref(v_struct_1540_);
lean_dec_ref_known(v_t_1506_, 3);
v___x_1541_ = lean_apply_3(v_k_1507_, v_typeName_1538_, v_idx_1539_, v_struct_1540_);
return v___x_1541_;
}
default: 
{
lean_object* v_deBruijnIndex_1542_; lean_object* v___x_1543_; 
v_deBruijnIndex_1542_ = lean_ctor_get(v_t_1506_, 0);
lean_inc(v_deBruijnIndex_1542_);
lean_dec_ref(v_t_1506_);
v___x_1543_ = lean_apply_1(v_k_1507_, v_deBruijnIndex_1542_);
return v___x_1543_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorElim(lean_object* v_motive_1544_, lean_object* v_ctorIdx_1545_, lean_object* v_t_1546_, lean_object* v_h_1547_, lean_object* v_k_1548_){
_start:
{
lean_object* v___x_1549_; 
v___x_1549_ = l_Lean_Expr_ctorElim___redArg(v_t_1546_, v_k_1548_);
return v___x_1549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorElim___boxed(lean_object* v_motive_1550_, lean_object* v_ctorIdx_1551_, lean_object* v_t_1552_, lean_object* v_h_1553_, lean_object* v_k_1554_){
_start:
{
lean_object* v_res_1555_; 
v_res_1555_ = l_Lean_Expr_ctorElim(v_motive_1550_, v_ctorIdx_1551_, v_t_1552_, v_h_1553_, v_k_1554_);
lean_dec(v_ctorIdx_1551_);
return v_res_1555_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvar_elim___redArg(lean_object* v_t_1556_, lean_object* v_bvar_1557_){
_start:
{
lean_object* v___x_1558_; 
v___x_1558_ = l_Lean_Expr_ctorElim___redArg(v_t_1556_, v_bvar_1557_);
return v___x_1558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvar_elim(lean_object* v_motive_1559_, lean_object* v_t_1560_, lean_object* v_h_1561_, lean_object* v_bvar_1562_){
_start:
{
lean_object* v___x_1563_; 
v___x_1563_ = l_Lean_Expr_ctorElim___redArg(v_t_1560_, v_bvar_1562_);
return v___x_1563_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvar_elim___redArg(lean_object* v_t_1564_, lean_object* v_fvar_1565_){
_start:
{
lean_object* v___x_1566_; 
v___x_1566_ = l_Lean_Expr_ctorElim___redArg(v_t_1564_, v_fvar_1565_);
return v___x_1566_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvar_elim(lean_object* v_motive_1567_, lean_object* v_t_1568_, lean_object* v_h_1569_, lean_object* v_fvar_1570_){
_start:
{
lean_object* v___x_1571_; 
v___x_1571_ = l_Lean_Expr_ctorElim___redArg(v_t_1568_, v_fvar_1570_);
return v___x_1571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvar_elim___redArg(lean_object* v_t_1572_, lean_object* v_mvar_1573_){
_start:
{
lean_object* v___x_1574_; 
v___x_1574_ = l_Lean_Expr_ctorElim___redArg(v_t_1572_, v_mvar_1573_);
return v___x_1574_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvar_elim(lean_object* v_motive_1575_, lean_object* v_t_1576_, lean_object* v_h_1577_, lean_object* v_mvar_1578_){
_start:
{
lean_object* v___x_1579_; 
v___x_1579_ = l_Lean_Expr_ctorElim___redArg(v_t_1576_, v_mvar_1578_);
return v___x_1579_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sort_elim___redArg(lean_object* v_t_1580_, lean_object* v_sort_1581_){
_start:
{
lean_object* v___x_1582_; 
v___x_1582_ = l_Lean_Expr_ctorElim___redArg(v_t_1580_, v_sort_1581_);
return v___x_1582_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sort_elim(lean_object* v_motive_1583_, lean_object* v_t_1584_, lean_object* v_h_1585_, lean_object* v_sort_1586_){
_start:
{
lean_object* v___x_1587_; 
v___x_1587_ = l_Lean_Expr_ctorElim___redArg(v_t_1584_, v_sort_1586_);
return v___x_1587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_const_elim___redArg(lean_object* v_t_1588_, lean_object* v_const_1589_){
_start:
{
lean_object* v___x_1590_; 
v___x_1590_ = l_Lean_Expr_ctorElim___redArg(v_t_1588_, v_const_1589_);
return v___x_1590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_const_elim(lean_object* v_motive_1591_, lean_object* v_t_1592_, lean_object* v_h_1593_, lean_object* v_const_1594_){
_start:
{
lean_object* v___x_1595_; 
v___x_1595_ = l_Lean_Expr_ctorElim___redArg(v_t_1592_, v_const_1594_);
return v___x_1595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app_elim___redArg(lean_object* v_t_1596_, lean_object* v_app_1597_){
_start:
{
lean_object* v___x_1598_; 
v___x_1598_ = l_Lean_Expr_ctorElim___redArg(v_t_1596_, v_app_1597_);
return v___x_1598_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app_elim(lean_object* v_motive_1599_, lean_object* v_t_1600_, lean_object* v_h_1601_, lean_object* v_app_1602_){
_start:
{
lean_object* v___x_1603_; 
v___x_1603_ = l_Lean_Expr_ctorElim___redArg(v_t_1600_, v_app_1602_);
return v___x_1603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lam_elim___redArg(lean_object* v_t_1604_, lean_object* v_lam_1605_){
_start:
{
lean_object* v___x_1606_; 
v___x_1606_ = l_Lean_Expr_ctorElim___redArg(v_t_1604_, v_lam_1605_);
return v___x_1606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lam_elim(lean_object* v_motive_1607_, lean_object* v_t_1608_, lean_object* v_h_1609_, lean_object* v_lam_1610_){
_start:
{
lean_object* v___x_1611_; 
v___x_1611_ = l_Lean_Expr_ctorElim___redArg(v_t_1608_, v_lam_1610_);
return v___x_1611_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallE_elim___redArg(lean_object* v_t_1612_, lean_object* v_forallE_1613_){
_start:
{
lean_object* v___x_1614_; 
v___x_1614_ = l_Lean_Expr_ctorElim___redArg(v_t_1612_, v_forallE_1613_);
return v___x_1614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallE_elim(lean_object* v_motive_1615_, lean_object* v_t_1616_, lean_object* v_h_1617_, lean_object* v_forallE_1618_){
_start:
{
lean_object* v___x_1619_; 
v___x_1619_ = l_Lean_Expr_ctorElim___redArg(v_t_1616_, v_forallE_1618_);
return v___x_1619_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letE_elim___redArg(lean_object* v_t_1620_, lean_object* v_letE_1621_){
_start:
{
lean_object* v___x_1622_; 
v___x_1622_ = l_Lean_Expr_ctorElim___redArg(v_t_1620_, v_letE_1621_);
return v___x_1622_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letE_elim(lean_object* v_motive_1623_, lean_object* v_t_1624_, lean_object* v_h_1625_, lean_object* v_letE_1626_){
_start:
{
lean_object* v___x_1627_; 
v___x_1627_ = l_Lean_Expr_ctorElim___redArg(v_t_1624_, v_letE_1626_);
return v___x_1627_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lit_elim___redArg(lean_object* v_t_1628_, lean_object* v_lit_1629_){
_start:
{
lean_object* v___x_1630_; 
v___x_1630_ = l_Lean_Expr_ctorElim___redArg(v_t_1628_, v_lit_1629_);
return v___x_1630_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lit_elim(lean_object* v_motive_1631_, lean_object* v_t_1632_, lean_object* v_h_1633_, lean_object* v_lit_1634_){
_start:
{
lean_object* v___x_1635_; 
v___x_1635_ = l_Lean_Expr_ctorElim___redArg(v_t_1632_, v_lit_1634_);
return v___x_1635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdata_elim___redArg(lean_object* v_t_1636_, lean_object* v_mdata_1637_){
_start:
{
lean_object* v___x_1638_; 
v___x_1638_ = l_Lean_Expr_ctorElim___redArg(v_t_1636_, v_mdata_1637_);
return v___x_1638_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdata_elim(lean_object* v_motive_1639_, lean_object* v_t_1640_, lean_object* v_h_1641_, lean_object* v_mdata_1642_){
_start:
{
lean_object* v___x_1643_; 
v___x_1643_ = l_Lean_Expr_ctorElim___redArg(v_t_1640_, v_mdata_1642_);
return v___x_1643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_proj_elim___redArg(lean_object* v_t_1644_, lean_object* v_proj_1645_){
_start:
{
lean_object* v___x_1646_; 
v___x_1646_ = l_Lean_Expr_ctorElim___redArg(v_t_1644_, v_proj_1645_);
return v___x_1646_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_proj_elim(lean_object* v_motive_1647_, lean_object* v_t_1648_, lean_object* v_h_1649_, lean_object* v_proj_1650_){
_start:
{
lean_object* v___x_1651_; 
v___x_1651_ = l_Lean_Expr_ctorElim___redArg(v_t_1648_, v_proj_1650_);
return v___x_1651_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_data___boxed(lean_object* v_a_00___x40___internal___hyg_1653_){
_start:
{
uint64_t v_res_1654_; lean_object* v_r_1655_; 
v_res_1654_ = lean_expr_data(v_a_00___x40___internal___hyg_1653_);
lean_dec_ref(v_a_00___x40___internal___hyg_1653_);
v_r_1655_ = lean_box_uint64(v_res_1654_);
return v_r_1655_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_casesOn___override___redArg(lean_object* v_t_1656_, lean_object* v_bvar_1657_, lean_object* v_fvar_1658_, lean_object* v_mvar_1659_, lean_object* v_sort_1660_, lean_object* v_const_1661_, lean_object* v_app_1662_, lean_object* v_lam_1663_, lean_object* v_forallE_1664_, lean_object* v_letE_1665_, lean_object* v_lit_1666_, lean_object* v_mdata_1667_, lean_object* v_proj_1668_){
_start:
{
switch(lean_ptr_tag(v_t_1656_))
{
case 0:
{
lean_object* v_deBruijnIndex_1669_; lean_object* v___x_1670_; 
lean_dec(v_proj_1668_);
lean_dec(v_mdata_1667_);
lean_dec(v_lit_1666_);
lean_dec(v_letE_1665_);
lean_dec(v_forallE_1664_);
lean_dec(v_lam_1663_);
lean_dec(v_app_1662_);
lean_dec(v_const_1661_);
lean_dec(v_sort_1660_);
lean_dec(v_mvar_1659_);
lean_dec(v_fvar_1658_);
v_deBruijnIndex_1669_ = lean_ctor_get(v_t_1656_, 0);
lean_inc(v_deBruijnIndex_1669_);
lean_dec_ref_known(v_t_1656_, 1);
v___x_1670_ = lean_apply_1(v_bvar_1657_, v_deBruijnIndex_1669_);
return v___x_1670_;
}
case 1:
{
lean_object* v_fvarId_1671_; lean_object* v___x_1672_; 
lean_dec(v_proj_1668_);
lean_dec(v_mdata_1667_);
lean_dec(v_lit_1666_);
lean_dec(v_letE_1665_);
lean_dec(v_forallE_1664_);
lean_dec(v_lam_1663_);
lean_dec(v_app_1662_);
lean_dec(v_const_1661_);
lean_dec(v_sort_1660_);
lean_dec(v_mvar_1659_);
lean_dec(v_bvar_1657_);
v_fvarId_1671_ = lean_ctor_get(v_t_1656_, 0);
lean_inc(v_fvarId_1671_);
lean_dec_ref_known(v_t_1656_, 1);
v___x_1672_ = lean_apply_1(v_fvar_1658_, v_fvarId_1671_);
return v___x_1672_;
}
case 2:
{
lean_object* v_mvarId_1673_; lean_object* v___x_1674_; 
lean_dec(v_proj_1668_);
lean_dec(v_mdata_1667_);
lean_dec(v_lit_1666_);
lean_dec(v_letE_1665_);
lean_dec(v_forallE_1664_);
lean_dec(v_lam_1663_);
lean_dec(v_app_1662_);
lean_dec(v_const_1661_);
lean_dec(v_sort_1660_);
lean_dec(v_fvar_1658_);
lean_dec(v_bvar_1657_);
v_mvarId_1673_ = lean_ctor_get(v_t_1656_, 0);
lean_inc(v_mvarId_1673_);
lean_dec_ref_known(v_t_1656_, 1);
v___x_1674_ = lean_apply_1(v_mvar_1659_, v_mvarId_1673_);
return v___x_1674_;
}
case 3:
{
lean_object* v_u_1675_; lean_object* v___x_1676_; 
lean_dec(v_proj_1668_);
lean_dec(v_mdata_1667_);
lean_dec(v_lit_1666_);
lean_dec(v_letE_1665_);
lean_dec(v_forallE_1664_);
lean_dec(v_lam_1663_);
lean_dec(v_app_1662_);
lean_dec(v_const_1661_);
lean_dec(v_mvar_1659_);
lean_dec(v_fvar_1658_);
lean_dec(v_bvar_1657_);
v_u_1675_ = lean_ctor_get(v_t_1656_, 0);
lean_inc(v_u_1675_);
lean_dec_ref_known(v_t_1656_, 1);
v___x_1676_ = lean_apply_1(v_sort_1660_, v_u_1675_);
return v___x_1676_;
}
case 4:
{
lean_object* v_declName_1677_; lean_object* v_us_1678_; lean_object* v___x_1679_; 
lean_dec(v_proj_1668_);
lean_dec(v_mdata_1667_);
lean_dec(v_lit_1666_);
lean_dec(v_letE_1665_);
lean_dec(v_forallE_1664_);
lean_dec(v_lam_1663_);
lean_dec(v_app_1662_);
lean_dec(v_sort_1660_);
lean_dec(v_mvar_1659_);
lean_dec(v_fvar_1658_);
lean_dec(v_bvar_1657_);
v_declName_1677_ = lean_ctor_get(v_t_1656_, 0);
lean_inc(v_declName_1677_);
v_us_1678_ = lean_ctor_get(v_t_1656_, 1);
lean_inc(v_us_1678_);
lean_dec_ref_known(v_t_1656_, 2);
v___x_1679_ = lean_apply_2(v_const_1661_, v_declName_1677_, v_us_1678_);
return v___x_1679_;
}
case 5:
{
lean_object* v_fn_1680_; lean_object* v_arg_1681_; lean_object* v___x_1682_; 
lean_dec(v_proj_1668_);
lean_dec(v_mdata_1667_);
lean_dec(v_lit_1666_);
lean_dec(v_letE_1665_);
lean_dec(v_forallE_1664_);
lean_dec(v_lam_1663_);
lean_dec(v_const_1661_);
lean_dec(v_sort_1660_);
lean_dec(v_mvar_1659_);
lean_dec(v_fvar_1658_);
lean_dec(v_bvar_1657_);
v_fn_1680_ = lean_ctor_get(v_t_1656_, 0);
lean_inc_ref(v_fn_1680_);
v_arg_1681_ = lean_ctor_get(v_t_1656_, 1);
lean_inc_ref(v_arg_1681_);
lean_dec_ref_known(v_t_1656_, 2);
v___x_1682_ = lean_apply_2(v_app_1662_, v_fn_1680_, v_arg_1681_);
return v___x_1682_;
}
case 6:
{
lean_object* v_binderName_1683_; lean_object* v_binderType_1684_; lean_object* v_body_1685_; uint8_t v_binderInfo_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; 
lean_dec(v_proj_1668_);
lean_dec(v_mdata_1667_);
lean_dec(v_lit_1666_);
lean_dec(v_letE_1665_);
lean_dec(v_forallE_1664_);
lean_dec(v_app_1662_);
lean_dec(v_const_1661_);
lean_dec(v_sort_1660_);
lean_dec(v_mvar_1659_);
lean_dec(v_fvar_1658_);
lean_dec(v_bvar_1657_);
v_binderName_1683_ = lean_ctor_get(v_t_1656_, 0);
lean_inc(v_binderName_1683_);
v_binderType_1684_ = lean_ctor_get(v_t_1656_, 1);
lean_inc_ref(v_binderType_1684_);
v_body_1685_ = lean_ctor_get(v_t_1656_, 2);
lean_inc_ref(v_body_1685_);
v_binderInfo_1686_ = lean_ctor_get_uint8(v_t_1656_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_t_1656_, 3);
v___x_1687_ = lean_box(v_binderInfo_1686_);
v___x_1688_ = lean_apply_4(v_lam_1663_, v_binderName_1683_, v_binderType_1684_, v_body_1685_, v___x_1687_);
return v___x_1688_;
}
case 7:
{
lean_object* v_binderName_1689_; lean_object* v_binderType_1690_; lean_object* v_body_1691_; uint8_t v_binderInfo_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; 
lean_dec(v_proj_1668_);
lean_dec(v_mdata_1667_);
lean_dec(v_lit_1666_);
lean_dec(v_letE_1665_);
lean_dec(v_lam_1663_);
lean_dec(v_app_1662_);
lean_dec(v_const_1661_);
lean_dec(v_sort_1660_);
lean_dec(v_mvar_1659_);
lean_dec(v_fvar_1658_);
lean_dec(v_bvar_1657_);
v_binderName_1689_ = lean_ctor_get(v_t_1656_, 0);
lean_inc(v_binderName_1689_);
v_binderType_1690_ = lean_ctor_get(v_t_1656_, 1);
lean_inc_ref(v_binderType_1690_);
v_body_1691_ = lean_ctor_get(v_t_1656_, 2);
lean_inc_ref(v_body_1691_);
v_binderInfo_1692_ = lean_ctor_get_uint8(v_t_1656_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_t_1656_, 3);
v___x_1693_ = lean_box(v_binderInfo_1692_);
v___x_1694_ = lean_apply_4(v_forallE_1664_, v_binderName_1689_, v_binderType_1690_, v_body_1691_, v___x_1693_);
return v___x_1694_;
}
case 8:
{
lean_object* v_declName_1695_; lean_object* v_type_1696_; lean_object* v_value_1697_; lean_object* v_body_1698_; uint8_t v_nondep_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; 
lean_dec(v_proj_1668_);
lean_dec(v_mdata_1667_);
lean_dec(v_lit_1666_);
lean_dec(v_forallE_1664_);
lean_dec(v_lam_1663_);
lean_dec(v_app_1662_);
lean_dec(v_const_1661_);
lean_dec(v_sort_1660_);
lean_dec(v_mvar_1659_);
lean_dec(v_fvar_1658_);
lean_dec(v_bvar_1657_);
v_declName_1695_ = lean_ctor_get(v_t_1656_, 0);
lean_inc(v_declName_1695_);
v_type_1696_ = lean_ctor_get(v_t_1656_, 1);
lean_inc_ref(v_type_1696_);
v_value_1697_ = lean_ctor_get(v_t_1656_, 2);
lean_inc_ref(v_value_1697_);
v_body_1698_ = lean_ctor_get(v_t_1656_, 3);
lean_inc_ref(v_body_1698_);
v_nondep_1699_ = lean_ctor_get_uint8(v_t_1656_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_t_1656_, 4);
v___x_1700_ = lean_box(v_nondep_1699_);
v___x_1701_ = lean_apply_5(v_letE_1665_, v_declName_1695_, v_type_1696_, v_value_1697_, v_body_1698_, v___x_1700_);
return v___x_1701_;
}
case 9:
{
lean_object* v_a_1702_; lean_object* v___x_1703_; 
lean_dec(v_proj_1668_);
lean_dec(v_mdata_1667_);
lean_dec(v_letE_1665_);
lean_dec(v_forallE_1664_);
lean_dec(v_lam_1663_);
lean_dec(v_app_1662_);
lean_dec(v_const_1661_);
lean_dec(v_sort_1660_);
lean_dec(v_mvar_1659_);
lean_dec(v_fvar_1658_);
lean_dec(v_bvar_1657_);
v_a_1702_ = lean_ctor_get(v_t_1656_, 0);
lean_inc_ref(v_a_1702_);
lean_dec_ref_known(v_t_1656_, 1);
v___x_1703_ = lean_apply_1(v_lit_1666_, v_a_1702_);
return v___x_1703_;
}
case 10:
{
lean_object* v_data_1704_; lean_object* v_expr_1705_; lean_object* v___x_1706_; 
lean_dec(v_proj_1668_);
lean_dec(v_lit_1666_);
lean_dec(v_letE_1665_);
lean_dec(v_forallE_1664_);
lean_dec(v_lam_1663_);
lean_dec(v_app_1662_);
lean_dec(v_const_1661_);
lean_dec(v_sort_1660_);
lean_dec(v_mvar_1659_);
lean_dec(v_fvar_1658_);
lean_dec(v_bvar_1657_);
v_data_1704_ = lean_ctor_get(v_t_1656_, 0);
lean_inc(v_data_1704_);
v_expr_1705_ = lean_ctor_get(v_t_1656_, 1);
lean_inc_ref(v_expr_1705_);
lean_dec_ref_known(v_t_1656_, 2);
v___x_1706_ = lean_apply_2(v_mdata_1667_, v_data_1704_, v_expr_1705_);
return v___x_1706_;
}
case 11:
{
lean_object* v_typeName_1707_; lean_object* v_idx_1708_; lean_object* v_struct_1709_; lean_object* v___x_1710_; 
lean_dec(v_mdata_1667_);
lean_dec(v_lit_1666_);
lean_dec(v_letE_1665_);
lean_dec(v_forallE_1664_);
lean_dec(v_lam_1663_);
lean_dec(v_app_1662_);
lean_dec(v_const_1661_);
lean_dec(v_sort_1660_);
lean_dec(v_mvar_1659_);
lean_dec(v_fvar_1658_);
lean_dec(v_bvar_1657_);
v_typeName_1707_ = lean_ctor_get(v_t_1656_, 0);
lean_inc(v_typeName_1707_);
v_idx_1708_ = lean_ctor_get(v_t_1656_, 1);
lean_inc(v_idx_1708_);
v_struct_1709_ = lean_ctor_get(v_t_1656_, 2);
lean_inc_ref(v_struct_1709_);
lean_dec_ref_known(v_t_1656_, 3);
v___x_1710_ = lean_apply_3(v_proj_1668_, v_typeName_1707_, v_idx_1708_, v_struct_1709_);
return v___x_1710_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_casesOn___override(lean_object* v_motive_1711_, lean_object* v_t_1712_, lean_object* v_bvar_1713_, lean_object* v_fvar_1714_, lean_object* v_mvar_1715_, lean_object* v_sort_1716_, lean_object* v_const_1717_, lean_object* v_app_1718_, lean_object* v_lam_1719_, lean_object* v_forallE_1720_, lean_object* v_letE_1721_, lean_object* v_lit_1722_, lean_object* v_mdata_1723_, lean_object* v_proj_1724_){
_start:
{
switch(lean_ptr_tag(v_t_1712_))
{
case 0:
{
lean_object* v_deBruijnIndex_1725_; lean_object* v___x_1726_; 
lean_dec(v_proj_1724_);
lean_dec(v_mdata_1723_);
lean_dec(v_lit_1722_);
lean_dec(v_letE_1721_);
lean_dec(v_forallE_1720_);
lean_dec(v_lam_1719_);
lean_dec(v_app_1718_);
lean_dec(v_const_1717_);
lean_dec(v_sort_1716_);
lean_dec(v_mvar_1715_);
lean_dec(v_fvar_1714_);
v_deBruijnIndex_1725_ = lean_ctor_get(v_t_1712_, 0);
lean_inc(v_deBruijnIndex_1725_);
lean_dec_ref_known(v_t_1712_, 1);
v___x_1726_ = lean_apply_1(v_bvar_1713_, v_deBruijnIndex_1725_);
return v___x_1726_;
}
case 1:
{
lean_object* v_fvarId_1727_; lean_object* v___x_1728_; 
lean_dec(v_proj_1724_);
lean_dec(v_mdata_1723_);
lean_dec(v_lit_1722_);
lean_dec(v_letE_1721_);
lean_dec(v_forallE_1720_);
lean_dec(v_lam_1719_);
lean_dec(v_app_1718_);
lean_dec(v_const_1717_);
lean_dec(v_sort_1716_);
lean_dec(v_mvar_1715_);
lean_dec(v_bvar_1713_);
v_fvarId_1727_ = lean_ctor_get(v_t_1712_, 0);
lean_inc(v_fvarId_1727_);
lean_dec_ref_known(v_t_1712_, 1);
v___x_1728_ = lean_apply_1(v_fvar_1714_, v_fvarId_1727_);
return v___x_1728_;
}
case 2:
{
lean_object* v_mvarId_1729_; lean_object* v___x_1730_; 
lean_dec(v_proj_1724_);
lean_dec(v_mdata_1723_);
lean_dec(v_lit_1722_);
lean_dec(v_letE_1721_);
lean_dec(v_forallE_1720_);
lean_dec(v_lam_1719_);
lean_dec(v_app_1718_);
lean_dec(v_const_1717_);
lean_dec(v_sort_1716_);
lean_dec(v_fvar_1714_);
lean_dec(v_bvar_1713_);
v_mvarId_1729_ = lean_ctor_get(v_t_1712_, 0);
lean_inc(v_mvarId_1729_);
lean_dec_ref_known(v_t_1712_, 1);
v___x_1730_ = lean_apply_1(v_mvar_1715_, v_mvarId_1729_);
return v___x_1730_;
}
case 3:
{
lean_object* v_u_1731_; lean_object* v___x_1732_; 
lean_dec(v_proj_1724_);
lean_dec(v_mdata_1723_);
lean_dec(v_lit_1722_);
lean_dec(v_letE_1721_);
lean_dec(v_forallE_1720_);
lean_dec(v_lam_1719_);
lean_dec(v_app_1718_);
lean_dec(v_const_1717_);
lean_dec(v_mvar_1715_);
lean_dec(v_fvar_1714_);
lean_dec(v_bvar_1713_);
v_u_1731_ = lean_ctor_get(v_t_1712_, 0);
lean_inc(v_u_1731_);
lean_dec_ref_known(v_t_1712_, 1);
v___x_1732_ = lean_apply_1(v_sort_1716_, v_u_1731_);
return v___x_1732_;
}
case 4:
{
lean_object* v_declName_1733_; lean_object* v_us_1734_; lean_object* v___x_1735_; 
lean_dec(v_proj_1724_);
lean_dec(v_mdata_1723_);
lean_dec(v_lit_1722_);
lean_dec(v_letE_1721_);
lean_dec(v_forallE_1720_);
lean_dec(v_lam_1719_);
lean_dec(v_app_1718_);
lean_dec(v_sort_1716_);
lean_dec(v_mvar_1715_);
lean_dec(v_fvar_1714_);
lean_dec(v_bvar_1713_);
v_declName_1733_ = lean_ctor_get(v_t_1712_, 0);
lean_inc(v_declName_1733_);
v_us_1734_ = lean_ctor_get(v_t_1712_, 1);
lean_inc(v_us_1734_);
lean_dec_ref_known(v_t_1712_, 2);
v___x_1735_ = lean_apply_2(v_const_1717_, v_declName_1733_, v_us_1734_);
return v___x_1735_;
}
case 5:
{
lean_object* v_fn_1736_; lean_object* v_arg_1737_; lean_object* v___x_1738_; 
lean_dec(v_proj_1724_);
lean_dec(v_mdata_1723_);
lean_dec(v_lit_1722_);
lean_dec(v_letE_1721_);
lean_dec(v_forallE_1720_);
lean_dec(v_lam_1719_);
lean_dec(v_const_1717_);
lean_dec(v_sort_1716_);
lean_dec(v_mvar_1715_);
lean_dec(v_fvar_1714_);
lean_dec(v_bvar_1713_);
v_fn_1736_ = lean_ctor_get(v_t_1712_, 0);
lean_inc_ref(v_fn_1736_);
v_arg_1737_ = lean_ctor_get(v_t_1712_, 1);
lean_inc_ref(v_arg_1737_);
lean_dec_ref_known(v_t_1712_, 2);
v___x_1738_ = lean_apply_2(v_app_1718_, v_fn_1736_, v_arg_1737_);
return v___x_1738_;
}
case 6:
{
lean_object* v_binderName_1739_; lean_object* v_binderType_1740_; lean_object* v_body_1741_; uint8_t v_binderInfo_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; 
lean_dec(v_proj_1724_);
lean_dec(v_mdata_1723_);
lean_dec(v_lit_1722_);
lean_dec(v_letE_1721_);
lean_dec(v_forallE_1720_);
lean_dec(v_app_1718_);
lean_dec(v_const_1717_);
lean_dec(v_sort_1716_);
lean_dec(v_mvar_1715_);
lean_dec(v_fvar_1714_);
lean_dec(v_bvar_1713_);
v_binderName_1739_ = lean_ctor_get(v_t_1712_, 0);
lean_inc(v_binderName_1739_);
v_binderType_1740_ = lean_ctor_get(v_t_1712_, 1);
lean_inc_ref(v_binderType_1740_);
v_body_1741_ = lean_ctor_get(v_t_1712_, 2);
lean_inc_ref(v_body_1741_);
v_binderInfo_1742_ = lean_ctor_get_uint8(v_t_1712_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_t_1712_, 3);
v___x_1743_ = lean_box(v_binderInfo_1742_);
v___x_1744_ = lean_apply_4(v_lam_1719_, v_binderName_1739_, v_binderType_1740_, v_body_1741_, v___x_1743_);
return v___x_1744_;
}
case 7:
{
lean_object* v_binderName_1745_; lean_object* v_binderType_1746_; lean_object* v_body_1747_; uint8_t v_binderInfo_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; 
lean_dec(v_proj_1724_);
lean_dec(v_mdata_1723_);
lean_dec(v_lit_1722_);
lean_dec(v_letE_1721_);
lean_dec(v_lam_1719_);
lean_dec(v_app_1718_);
lean_dec(v_const_1717_);
lean_dec(v_sort_1716_);
lean_dec(v_mvar_1715_);
lean_dec(v_fvar_1714_);
lean_dec(v_bvar_1713_);
v_binderName_1745_ = lean_ctor_get(v_t_1712_, 0);
lean_inc(v_binderName_1745_);
v_binderType_1746_ = lean_ctor_get(v_t_1712_, 1);
lean_inc_ref(v_binderType_1746_);
v_body_1747_ = lean_ctor_get(v_t_1712_, 2);
lean_inc_ref(v_body_1747_);
v_binderInfo_1748_ = lean_ctor_get_uint8(v_t_1712_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_t_1712_, 3);
v___x_1749_ = lean_box(v_binderInfo_1748_);
v___x_1750_ = lean_apply_4(v_forallE_1720_, v_binderName_1745_, v_binderType_1746_, v_body_1747_, v___x_1749_);
return v___x_1750_;
}
case 8:
{
lean_object* v_declName_1751_; lean_object* v_type_1752_; lean_object* v_value_1753_; lean_object* v_body_1754_; uint8_t v_nondep_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; 
lean_dec(v_proj_1724_);
lean_dec(v_mdata_1723_);
lean_dec(v_lit_1722_);
lean_dec(v_forallE_1720_);
lean_dec(v_lam_1719_);
lean_dec(v_app_1718_);
lean_dec(v_const_1717_);
lean_dec(v_sort_1716_);
lean_dec(v_mvar_1715_);
lean_dec(v_fvar_1714_);
lean_dec(v_bvar_1713_);
v_declName_1751_ = lean_ctor_get(v_t_1712_, 0);
lean_inc(v_declName_1751_);
v_type_1752_ = lean_ctor_get(v_t_1712_, 1);
lean_inc_ref(v_type_1752_);
v_value_1753_ = lean_ctor_get(v_t_1712_, 2);
lean_inc_ref(v_value_1753_);
v_body_1754_ = lean_ctor_get(v_t_1712_, 3);
lean_inc_ref(v_body_1754_);
v_nondep_1755_ = lean_ctor_get_uint8(v_t_1712_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_t_1712_, 4);
v___x_1756_ = lean_box(v_nondep_1755_);
v___x_1757_ = lean_apply_5(v_letE_1721_, v_declName_1751_, v_type_1752_, v_value_1753_, v_body_1754_, v___x_1756_);
return v___x_1757_;
}
case 9:
{
lean_object* v_a_1758_; lean_object* v___x_1759_; 
lean_dec(v_proj_1724_);
lean_dec(v_mdata_1723_);
lean_dec(v_letE_1721_);
lean_dec(v_forallE_1720_);
lean_dec(v_lam_1719_);
lean_dec(v_app_1718_);
lean_dec(v_const_1717_);
lean_dec(v_sort_1716_);
lean_dec(v_mvar_1715_);
lean_dec(v_fvar_1714_);
lean_dec(v_bvar_1713_);
v_a_1758_ = lean_ctor_get(v_t_1712_, 0);
lean_inc_ref(v_a_1758_);
lean_dec_ref_known(v_t_1712_, 1);
v___x_1759_ = lean_apply_1(v_lit_1722_, v_a_1758_);
return v___x_1759_;
}
case 10:
{
lean_object* v_data_1760_; lean_object* v_expr_1761_; lean_object* v___x_1762_; 
lean_dec(v_proj_1724_);
lean_dec(v_lit_1722_);
lean_dec(v_letE_1721_);
lean_dec(v_forallE_1720_);
lean_dec(v_lam_1719_);
lean_dec(v_app_1718_);
lean_dec(v_const_1717_);
lean_dec(v_sort_1716_);
lean_dec(v_mvar_1715_);
lean_dec(v_fvar_1714_);
lean_dec(v_bvar_1713_);
v_data_1760_ = lean_ctor_get(v_t_1712_, 0);
lean_inc(v_data_1760_);
v_expr_1761_ = lean_ctor_get(v_t_1712_, 1);
lean_inc_ref(v_expr_1761_);
lean_dec_ref_known(v_t_1712_, 2);
v___x_1762_ = lean_apply_2(v_mdata_1723_, v_data_1760_, v_expr_1761_);
return v___x_1762_;
}
case 11:
{
lean_object* v_typeName_1763_; lean_object* v_idx_1764_; lean_object* v_struct_1765_; lean_object* v___x_1766_; 
lean_dec(v_mdata_1723_);
lean_dec(v_lit_1722_);
lean_dec(v_letE_1721_);
lean_dec(v_forallE_1720_);
lean_dec(v_lam_1719_);
lean_dec(v_app_1718_);
lean_dec(v_const_1717_);
lean_dec(v_sort_1716_);
lean_dec(v_mvar_1715_);
lean_dec(v_fvar_1714_);
lean_dec(v_bvar_1713_);
v_typeName_1763_ = lean_ctor_get(v_t_1712_, 0);
lean_inc(v_typeName_1763_);
v_idx_1764_ = lean_ctor_get(v_t_1712_, 1);
lean_inc(v_idx_1764_);
v_struct_1765_ = lean_ctor_get(v_t_1712_, 2);
lean_inc_ref(v_struct_1765_);
lean_dec_ref_known(v_t_1712_, 3);
v___x_1766_ = lean_apply_3(v_proj_1724_, v_typeName_1763_, v_idx_1764_, v_struct_1765_);
return v___x_1766_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvar___override(lean_object* v_deBruijnIndex_1767_){
_start:
{
uint64_t v___x_1768_; uint64_t v___x_1769_; uint64_t v___x_1770_; uint32_t v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; uint32_t v___x_1774_; uint8_t v___x_1775_; uint64_t v___x_1776_; lean_object* v___x_1777_; 
v___x_1768_ = 7ULL;
v___x_1769_ = lean_uint64_of_nat(v_deBruijnIndex_1767_);
v___x_1770_ = lean_uint64_mix_hash(v___x_1768_, v___x_1769_);
v___x_1771_ = lean_uint64_to_uint32(v___x_1770_);
v___x_1772_ = lean_unsigned_to_nat(1u);
v___x_1773_ = lean_nat_add(v_deBruijnIndex_1767_, v___x_1772_);
v___x_1774_ = 0;
v___x_1775_ = 0;
v___x_1776_ = lean_expr_mk_data(v___x_1771_, v___x_1773_, v___x_1774_, v___x_1775_, v___x_1775_, v___x_1775_, v___x_1775_);
v___x_1777_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1777_, 0, v_deBruijnIndex_1767_);
lean_ctor_set_uint64(v___x_1777_, sizeof(void*)*1, v___x_1776_);
return v___x_1777_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvar___override(lean_object* v_fvarId_1778_){
_start:
{
uint64_t v___x_1779_; uint64_t v___x_1780_; uint64_t v___x_1781_; uint32_t v___x_1782_; lean_object* v___x_1783_; uint32_t v___x_1784_; uint8_t v___x_1785_; uint8_t v___x_1786_; uint64_t v___x_1787_; lean_object* v___x_1788_; 
v___x_1779_ = 13ULL;
v___x_1780_ = l_Lean_instHashableFVarId_hash(v_fvarId_1778_);
v___x_1781_ = lean_uint64_mix_hash(v___x_1779_, v___x_1780_);
v___x_1782_ = lean_uint64_to_uint32(v___x_1781_);
v___x_1783_ = lean_unsigned_to_nat(0u);
v___x_1784_ = 0;
v___x_1785_ = 1;
v___x_1786_ = 0;
v___x_1787_ = lean_expr_mk_data(v___x_1782_, v___x_1783_, v___x_1784_, v___x_1785_, v___x_1786_, v___x_1786_, v___x_1786_);
v___x_1788_ = lean_alloc_ctor(1, 1, 8);
lean_ctor_set(v___x_1788_, 0, v_fvarId_1778_);
lean_ctor_set_uint64(v___x_1788_, sizeof(void*)*1, v___x_1787_);
return v___x_1788_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvar___override(lean_object* v_mvarId_1789_){
_start:
{
uint64_t v___x_1790_; uint64_t v___x_1791_; uint64_t v___x_1792_; uint32_t v___x_1793_; lean_object* v___x_1794_; uint32_t v___x_1795_; uint8_t v___x_1796_; uint8_t v___x_1797_; uint64_t v___x_1798_; lean_object* v___x_1799_; 
v___x_1790_ = 17ULL;
v___x_1791_ = l_Lean_instHashableMVarId_hash(v_mvarId_1789_);
v___x_1792_ = lean_uint64_mix_hash(v___x_1790_, v___x_1791_);
v___x_1793_ = lean_uint64_to_uint32(v___x_1792_);
v___x_1794_ = lean_unsigned_to_nat(0u);
v___x_1795_ = 0;
v___x_1796_ = 0;
v___x_1797_ = 1;
v___x_1798_ = lean_expr_mk_data(v___x_1793_, v___x_1794_, v___x_1795_, v___x_1796_, v___x_1797_, v___x_1796_, v___x_1796_);
v___x_1799_ = lean_alloc_ctor(2, 1, 8);
lean_ctor_set(v___x_1799_, 0, v_mvarId_1789_);
lean_ctor_set_uint64(v___x_1799_, sizeof(void*)*1, v___x_1798_);
return v___x_1799_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sort___override(lean_object* v_u_1800_){
_start:
{
uint64_t v___x_1801_; uint64_t v___x_1802_; uint64_t v___x_1803_; uint32_t v___x_1804_; lean_object* v___x_1805_; uint32_t v___x_1806_; uint8_t v___x_1807_; uint8_t v___x_1808_; uint8_t v___x_1809_; uint64_t v___x_1810_; lean_object* v___x_1811_; 
v___x_1801_ = 11ULL;
v___x_1802_ = l_Lean_Level_hash(v_u_1800_);
v___x_1803_ = lean_uint64_mix_hash(v___x_1801_, v___x_1802_);
v___x_1804_ = lean_uint64_to_uint32(v___x_1803_);
v___x_1805_ = lean_unsigned_to_nat(0u);
v___x_1806_ = 0;
v___x_1807_ = 0;
v___x_1808_ = l_Lean_Level_hasMVar(v_u_1800_);
v___x_1809_ = l_Lean_Level_hasParam(v_u_1800_);
v___x_1810_ = lean_expr_mk_data(v___x_1804_, v___x_1805_, v___x_1806_, v___x_1807_, v___x_1807_, v___x_1808_, v___x_1809_);
v___x_1811_ = lean_alloc_ctor(3, 1, 8);
lean_ctor_set(v___x_1811_, 0, v_u_1800_);
lean_ctor_set_uint64(v___x_1811_, sizeof(void*)*1, v___x_1810_);
return v___x_1811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app___override(lean_object* v_fn_1812_, lean_object* v_arg_1813_){
_start:
{
uint64_t v___x_1814_; uint64_t v___x_1815_; uint64_t v___x_1816_; lean_object* v___x_1817_; 
v___x_1814_ = lean_expr_data(v_fn_1812_);
v___x_1815_ = lean_expr_data(v_arg_1813_);
v___x_1816_ = lean_expr_mk_app_data(v___x_1814_, v___x_1815_);
v___x_1817_ = lean_alloc_ctor(5, 2, 8);
lean_ctor_set(v___x_1817_, 0, v_fn_1812_);
lean_ctor_set(v___x_1817_, 1, v_arg_1813_);
lean_ctor_set_uint64(v___x_1817_, sizeof(void*)*2, v___x_1816_);
return v___x_1817_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lam___override(lean_object* v_binderName_1818_, lean_object* v_binderType_1819_, lean_object* v_body_1820_, uint8_t v_binderInfo_1821_){
_start:
{
uint32_t v___x_1822_; uint64_t v___x_1823_; uint32_t v___x_1824_; uint32_t v___x_1825_; uint64_t v___x_1826_; uint32_t v___x_1827_; uint32_t v___x_1828_; uint8_t v___y_1830_; uint8_t v___y_1831_; uint32_t v___y_1832_; lean_object* v___y_1833_; uint8_t v___y_1834_; uint8_t v___y_1835_; uint8_t v___y_1839_; uint32_t v___y_1840_; lean_object* v___y_1841_; uint8_t v___y_1842_; uint8_t v___y_1843_; uint32_t v___y_1847_; lean_object* v___y_1848_; uint8_t v___y_1849_; uint8_t v___y_1850_; uint32_t v___y_1854_; lean_object* v___y_1855_; uint8_t v___y_1856_; lean_object* v___y_1860_; uint32_t v___y_1861_; lean_object* v___y_1867_; uint32_t v___x_1873_; lean_object* v___x_1874_; uint32_t v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; uint8_t v___x_1879_; 
v___x_1822_ = 29;
v___x_1823_ = lean_expr_data(v_binderType_1819_);
v___x_1824_ = lean_uint64_to_uint32(v___x_1823_);
v___x_1825_ = lean_uint32_mix_hash(v___x_1822_, v___x_1824_);
v___x_1826_ = lean_expr_data(v_body_1820_);
v___x_1827_ = lean_uint64_to_uint32(v___x_1826_);
v___x_1828_ = lean_uint32_mix_hash(v___x_1825_, v___x_1827_);
v___x_1873_ = l_Lean_Expr_Data_looseBVarRange(v___x_1823_);
v___x_1874_ = lean_uint32_to_nat(v___x_1873_);
v___x_1875_ = l_Lean_Expr_Data_looseBVarRange(v___x_1826_);
v___x_1876_ = lean_uint32_to_nat(v___x_1875_);
v___x_1877_ = lean_unsigned_to_nat(1u);
v___x_1878_ = lean_nat_sub(v___x_1876_, v___x_1877_);
lean_dec(v___x_1876_);
v___x_1879_ = lean_nat_dec_le(v___x_1874_, v___x_1878_);
if (v___x_1879_ == 0)
{
lean_dec(v___x_1878_);
v___y_1867_ = v___x_1874_;
goto v___jp_1866_;
}
else
{
lean_dec(v___x_1874_);
v___y_1867_ = v___x_1878_;
goto v___jp_1866_;
}
v___jp_1829_:
{
uint64_t v___x_1836_; lean_object* v___x_1837_; 
v___x_1836_ = lean_expr_mk_data(v___x_1828_, v___y_1833_, v___y_1832_, v___y_1834_, v___y_1831_, v___y_1830_, v___y_1835_);
v___x_1837_ = lean_alloc_ctor(6, 3, 9);
lean_ctor_set(v___x_1837_, 0, v_binderName_1818_);
lean_ctor_set(v___x_1837_, 1, v_binderType_1819_);
lean_ctor_set(v___x_1837_, 2, v_body_1820_);
lean_ctor_set_uint64(v___x_1837_, sizeof(void*)*3, v___x_1836_);
lean_ctor_set_uint8(v___x_1837_, sizeof(void*)*3 + 8, v_binderInfo_1821_);
return v___x_1837_;
}
v___jp_1838_:
{
uint8_t v___x_1844_; 
v___x_1844_ = l_Lean_Expr_Data_hasLevelParam(v___x_1823_);
if (v___x_1844_ == 0)
{
uint8_t v___x_1845_; 
v___x_1845_ = l_Lean_Expr_Data_hasLevelParam(v___x_1826_);
v___y_1830_ = v___y_1843_;
v___y_1831_ = v___y_1839_;
v___y_1832_ = v___y_1840_;
v___y_1833_ = v___y_1841_;
v___y_1834_ = v___y_1842_;
v___y_1835_ = v___x_1845_;
goto v___jp_1829_;
}
else
{
v___y_1830_ = v___y_1843_;
v___y_1831_ = v___y_1839_;
v___y_1832_ = v___y_1840_;
v___y_1833_ = v___y_1841_;
v___y_1834_ = v___y_1842_;
v___y_1835_ = v___x_1844_;
goto v___jp_1829_;
}
}
v___jp_1846_:
{
uint8_t v___x_1851_; 
v___x_1851_ = l_Lean_Expr_Data_hasLevelMVar(v___x_1823_);
if (v___x_1851_ == 0)
{
uint8_t v___x_1852_; 
v___x_1852_ = l_Lean_Expr_Data_hasLevelMVar(v___x_1826_);
v___y_1839_ = v___y_1850_;
v___y_1840_ = v___y_1847_;
v___y_1841_ = v___y_1848_;
v___y_1842_ = v___y_1849_;
v___y_1843_ = v___x_1852_;
goto v___jp_1838_;
}
else
{
v___y_1839_ = v___y_1850_;
v___y_1840_ = v___y_1847_;
v___y_1841_ = v___y_1848_;
v___y_1842_ = v___y_1849_;
v___y_1843_ = v___x_1851_;
goto v___jp_1838_;
}
}
v___jp_1853_:
{
uint8_t v___x_1857_; 
v___x_1857_ = l_Lean_Expr_Data_hasExprMVar(v___x_1823_);
if (v___x_1857_ == 0)
{
uint8_t v___x_1858_; 
v___x_1858_ = l_Lean_Expr_Data_hasExprMVar(v___x_1826_);
v___y_1847_ = v___y_1854_;
v___y_1848_ = v___y_1855_;
v___y_1849_ = v___y_1856_;
v___y_1850_ = v___x_1858_;
goto v___jp_1846_;
}
else
{
v___y_1847_ = v___y_1854_;
v___y_1848_ = v___y_1855_;
v___y_1849_ = v___y_1856_;
v___y_1850_ = v___x_1857_;
goto v___jp_1846_;
}
}
v___jp_1859_:
{
uint32_t v___x_1862_; uint32_t v___x_1863_; uint8_t v___x_1864_; 
v___x_1862_ = 1;
v___x_1863_ = lean_uint32_add(v___y_1861_, v___x_1862_);
v___x_1864_ = l_Lean_Expr_Data_hasFVar(v___x_1823_);
if (v___x_1864_ == 0)
{
uint8_t v___x_1865_; 
v___x_1865_ = l_Lean_Expr_Data_hasFVar(v___x_1826_);
v___y_1854_ = v___x_1863_;
v___y_1855_ = v___y_1860_;
v___y_1856_ = v___x_1865_;
goto v___jp_1853_;
}
else
{
v___y_1854_ = v___x_1863_;
v___y_1855_ = v___y_1860_;
v___y_1856_ = v___x_1864_;
goto v___jp_1853_;
}
}
v___jp_1866_:
{
uint8_t v___x_1868_; uint32_t v___x_1869_; uint8_t v___x_1870_; uint32_t v___x_1871_; uint8_t v___x_1872_; 
v___x_1868_ = l_Lean_Expr_Data_approxDepth(v___x_1823_);
v___x_1869_ = lean_uint8_to_uint32(v___x_1868_);
v___x_1870_ = l_Lean_Expr_Data_approxDepth(v___x_1826_);
v___x_1871_ = lean_uint8_to_uint32(v___x_1870_);
v___x_1872_ = lean_uint32_dec_le(v___x_1869_, v___x_1871_);
if (v___x_1872_ == 0)
{
v___y_1860_ = v___y_1867_;
v___y_1861_ = v___x_1869_;
goto v___jp_1859_;
}
else
{
v___y_1860_ = v___y_1867_;
v___y_1861_ = v___x_1871_;
goto v___jp_1859_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lam___override___boxed(lean_object* v_binderName_1880_, lean_object* v_binderType_1881_, lean_object* v_body_1882_, lean_object* v_binderInfo_1883_){
_start:
{
uint8_t v_binderInfo_boxed_1884_; lean_object* v_res_1885_; 
v_binderInfo_boxed_1884_ = lean_unbox(v_binderInfo_1883_);
v_res_1885_ = l_Lean_Expr_lam___override(v_binderName_1880_, v_binderType_1881_, v_body_1882_, v_binderInfo_boxed_1884_);
return v_res_1885_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallE___override(lean_object* v_binderName_1886_, lean_object* v_binderType_1887_, lean_object* v_body_1888_, uint8_t v_binderInfo_1889_){
_start:
{
uint32_t v___x_1890_; uint64_t v___x_1891_; uint32_t v___x_1892_; uint32_t v___x_1893_; uint64_t v___x_1894_; uint32_t v___x_1895_; uint32_t v___x_1896_; uint32_t v___y_1898_; uint8_t v___y_1899_; uint8_t v___y_1900_; lean_object* v___y_1901_; uint8_t v___y_1902_; uint8_t v___y_1903_; uint32_t v___y_1907_; uint8_t v___y_1908_; uint8_t v___y_1909_; lean_object* v___y_1910_; uint8_t v___y_1911_; uint32_t v___y_1915_; uint8_t v___y_1916_; lean_object* v___y_1917_; uint8_t v___y_1918_; uint32_t v___y_1922_; lean_object* v___y_1923_; uint8_t v___y_1924_; lean_object* v___y_1928_; uint32_t v___y_1929_; lean_object* v___y_1935_; uint32_t v___x_1941_; lean_object* v___x_1942_; uint32_t v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; uint8_t v___x_1947_; 
v___x_1890_ = 31;
v___x_1891_ = lean_expr_data(v_binderType_1887_);
v___x_1892_ = lean_uint64_to_uint32(v___x_1891_);
v___x_1893_ = lean_uint32_mix_hash(v___x_1890_, v___x_1892_);
v___x_1894_ = lean_expr_data(v_body_1888_);
v___x_1895_ = lean_uint64_to_uint32(v___x_1894_);
v___x_1896_ = lean_uint32_mix_hash(v___x_1893_, v___x_1895_);
v___x_1941_ = l_Lean_Expr_Data_looseBVarRange(v___x_1891_);
v___x_1942_ = lean_uint32_to_nat(v___x_1941_);
v___x_1943_ = l_Lean_Expr_Data_looseBVarRange(v___x_1894_);
v___x_1944_ = lean_uint32_to_nat(v___x_1943_);
v___x_1945_ = lean_unsigned_to_nat(1u);
v___x_1946_ = lean_nat_sub(v___x_1944_, v___x_1945_);
lean_dec(v___x_1944_);
v___x_1947_ = lean_nat_dec_le(v___x_1942_, v___x_1946_);
if (v___x_1947_ == 0)
{
lean_dec(v___x_1946_);
v___y_1935_ = v___x_1942_;
goto v___jp_1934_;
}
else
{
lean_dec(v___x_1942_);
v___y_1935_ = v___x_1946_;
goto v___jp_1934_;
}
v___jp_1897_:
{
uint64_t v___x_1904_; lean_object* v___x_1905_; 
v___x_1904_ = lean_expr_mk_data(v___x_1896_, v___y_1901_, v___y_1898_, v___y_1900_, v___y_1899_, v___y_1902_, v___y_1903_);
v___x_1905_ = lean_alloc_ctor(7, 3, 9);
lean_ctor_set(v___x_1905_, 0, v_binderName_1886_);
lean_ctor_set(v___x_1905_, 1, v_binderType_1887_);
lean_ctor_set(v___x_1905_, 2, v_body_1888_);
lean_ctor_set_uint64(v___x_1905_, sizeof(void*)*3, v___x_1904_);
lean_ctor_set_uint8(v___x_1905_, sizeof(void*)*3 + 8, v_binderInfo_1889_);
return v___x_1905_;
}
v___jp_1906_:
{
uint8_t v___x_1912_; 
v___x_1912_ = l_Lean_Expr_Data_hasLevelParam(v___x_1891_);
if (v___x_1912_ == 0)
{
uint8_t v___x_1913_; 
v___x_1913_ = l_Lean_Expr_Data_hasLevelParam(v___x_1894_);
v___y_1898_ = v___y_1907_;
v___y_1899_ = v___y_1908_;
v___y_1900_ = v___y_1909_;
v___y_1901_ = v___y_1910_;
v___y_1902_ = v___y_1911_;
v___y_1903_ = v___x_1913_;
goto v___jp_1897_;
}
else
{
v___y_1898_ = v___y_1907_;
v___y_1899_ = v___y_1908_;
v___y_1900_ = v___y_1909_;
v___y_1901_ = v___y_1910_;
v___y_1902_ = v___y_1911_;
v___y_1903_ = v___x_1912_;
goto v___jp_1897_;
}
}
v___jp_1914_:
{
uint8_t v___x_1919_; 
v___x_1919_ = l_Lean_Expr_Data_hasLevelMVar(v___x_1891_);
if (v___x_1919_ == 0)
{
uint8_t v___x_1920_; 
v___x_1920_ = l_Lean_Expr_Data_hasLevelMVar(v___x_1894_);
v___y_1907_ = v___y_1915_;
v___y_1908_ = v___y_1918_;
v___y_1909_ = v___y_1916_;
v___y_1910_ = v___y_1917_;
v___y_1911_ = v___x_1920_;
goto v___jp_1906_;
}
else
{
v___y_1907_ = v___y_1915_;
v___y_1908_ = v___y_1918_;
v___y_1909_ = v___y_1916_;
v___y_1910_ = v___y_1917_;
v___y_1911_ = v___x_1919_;
goto v___jp_1906_;
}
}
v___jp_1921_:
{
uint8_t v___x_1925_; 
v___x_1925_ = l_Lean_Expr_Data_hasExprMVar(v___x_1891_);
if (v___x_1925_ == 0)
{
uint8_t v___x_1926_; 
v___x_1926_ = l_Lean_Expr_Data_hasExprMVar(v___x_1894_);
v___y_1915_ = v___y_1922_;
v___y_1916_ = v___y_1924_;
v___y_1917_ = v___y_1923_;
v___y_1918_ = v___x_1926_;
goto v___jp_1914_;
}
else
{
v___y_1915_ = v___y_1922_;
v___y_1916_ = v___y_1924_;
v___y_1917_ = v___y_1923_;
v___y_1918_ = v___x_1925_;
goto v___jp_1914_;
}
}
v___jp_1927_:
{
uint32_t v___x_1930_; uint32_t v___x_1931_; uint8_t v___x_1932_; 
v___x_1930_ = 1;
v___x_1931_ = lean_uint32_add(v___y_1929_, v___x_1930_);
v___x_1932_ = l_Lean_Expr_Data_hasFVar(v___x_1891_);
if (v___x_1932_ == 0)
{
uint8_t v___x_1933_; 
v___x_1933_ = l_Lean_Expr_Data_hasFVar(v___x_1894_);
v___y_1922_ = v___x_1931_;
v___y_1923_ = v___y_1928_;
v___y_1924_ = v___x_1933_;
goto v___jp_1921_;
}
else
{
v___y_1922_ = v___x_1931_;
v___y_1923_ = v___y_1928_;
v___y_1924_ = v___x_1932_;
goto v___jp_1921_;
}
}
v___jp_1934_:
{
uint8_t v___x_1936_; uint32_t v___x_1937_; uint8_t v___x_1938_; uint32_t v___x_1939_; uint8_t v___x_1940_; 
v___x_1936_ = l_Lean_Expr_Data_approxDepth(v___x_1891_);
v___x_1937_ = lean_uint8_to_uint32(v___x_1936_);
v___x_1938_ = l_Lean_Expr_Data_approxDepth(v___x_1894_);
v___x_1939_ = lean_uint8_to_uint32(v___x_1938_);
v___x_1940_ = lean_uint32_dec_le(v___x_1937_, v___x_1939_);
if (v___x_1940_ == 0)
{
v___y_1928_ = v___y_1935_;
v___y_1929_ = v___x_1937_;
goto v___jp_1927_;
}
else
{
v___y_1928_ = v___y_1935_;
v___y_1929_ = v___x_1939_;
goto v___jp_1927_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallE___override___boxed(lean_object* v_binderName_1948_, lean_object* v_binderType_1949_, lean_object* v_body_1950_, lean_object* v_binderInfo_1951_){
_start:
{
uint8_t v_binderInfo_boxed_1952_; lean_object* v_res_1953_; 
v_binderInfo_boxed_1952_ = lean_unbox(v_binderInfo_1951_);
v_res_1953_ = l_Lean_Expr_forallE___override(v_binderName_1948_, v_binderType_1949_, v_body_1950_, v_binderInfo_boxed_1952_);
return v_res_1953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letE___override(lean_object* v_declName_1954_, lean_object* v_type_1955_, lean_object* v_value_1956_, lean_object* v_body_1957_, uint8_t v_nondep_1958_){
_start:
{
uint8_t v___y_1960_; lean_object* v___y_1961_; uint8_t v___y_1962_; uint8_t v___y_1963_; uint32_t v___y_1964_; uint32_t v___y_1965_; uint8_t v___y_1966_; uint8_t v___x_1969_; lean_object* v___y_1971_; uint64_t v___y_1972_; uint64_t v___y_1973_; uint8_t v___y_1974_; uint32_t v___y_1975_; uint8_t v___y_1976_; uint64_t v___y_1977_; uint32_t v___y_1978_; uint8_t v___y_1979_; lean_object* v___y_1984_; uint64_t v___y_1985_; uint64_t v___y_1986_; uint8_t v___y_1987_; uint32_t v___y_1988_; uint32_t v___y_1989_; uint64_t v___y_1990_; uint8_t v___y_1991_; lean_object* v___y_1996_; uint64_t v___y_1997_; uint64_t v___y_1998_; uint32_t v___y_1999_; uint64_t v___y_2000_; uint32_t v___y_2001_; uint8_t v___y_2002_; lean_object* v___y_2007_; uint64_t v___y_2008_; uint64_t v___y_2009_; uint32_t v___y_2010_; uint64_t v___y_2011_; uint32_t v___y_2012_; lean_object* v___y_2019_; uint64_t v___y_2020_; uint64_t v___y_2021_; uint32_t v___y_2022_; uint64_t v___y_2023_; uint32_t v___y_2024_; uint64_t v___y_2029_; uint64_t v___y_2030_; uint32_t v___y_2031_; uint64_t v___y_2032_; lean_object* v___y_2033_; uint64_t v___y_2040_; uint64_t v___y_2041_; uint32_t v___y_2042_; uint64_t v___y_2043_; lean_object* v___y_2044_; uint32_t v___y_2051_; 
v___x_1969_ = 1;
if (v_nondep_1958_ == 0)
{
uint32_t v___x_2066_; 
v___x_2066_ = 37;
v___y_2051_ = v___x_2066_;
goto v___jp_2050_;
}
else
{
uint32_t v___x_2067_; 
v___x_2067_ = 41;
v___y_2051_ = v___x_2067_;
goto v___jp_2050_;
}
v___jp_1959_:
{
uint64_t v___x_1967_; lean_object* v___x_1968_; 
v___x_1967_ = lean_expr_mk_data(v___y_1964_, v___y_1961_, v___y_1965_, v___y_1963_, v___y_1962_, v___y_1960_, v___y_1966_);
v___x_1968_ = lean_alloc_ctor(8, 4, 9);
lean_ctor_set(v___x_1968_, 0, v_declName_1954_);
lean_ctor_set(v___x_1968_, 1, v_type_1955_);
lean_ctor_set(v___x_1968_, 2, v_value_1956_);
lean_ctor_set(v___x_1968_, 3, v_body_1957_);
lean_ctor_set_uint64(v___x_1968_, sizeof(void*)*4, v___x_1967_);
lean_ctor_set_uint8(v___x_1968_, sizeof(void*)*4 + 8, v_nondep_1958_);
return v___x_1968_;
}
v___jp_1970_:
{
uint8_t v___x_1980_; 
v___x_1980_ = l_Lean_Expr_Data_hasLevelParam(v___y_1977_);
if (v___x_1980_ == 0)
{
uint8_t v___x_1981_; 
v___x_1981_ = l_Lean_Expr_Data_hasLevelParam(v___y_1973_);
if (v___x_1981_ == 0)
{
uint8_t v___x_1982_; 
v___x_1982_ = l_Lean_Expr_Data_hasLevelParam(v___y_1972_);
v___y_1960_ = v___y_1979_;
v___y_1961_ = v___y_1971_;
v___y_1962_ = v___y_1974_;
v___y_1963_ = v___y_1976_;
v___y_1964_ = v___y_1975_;
v___y_1965_ = v___y_1978_;
v___y_1966_ = v___x_1982_;
goto v___jp_1959_;
}
else
{
v___y_1960_ = v___y_1979_;
v___y_1961_ = v___y_1971_;
v___y_1962_ = v___y_1974_;
v___y_1963_ = v___y_1976_;
v___y_1964_ = v___y_1975_;
v___y_1965_ = v___y_1978_;
v___y_1966_ = v___x_1969_;
goto v___jp_1959_;
}
}
else
{
v___y_1960_ = v___y_1979_;
v___y_1961_ = v___y_1971_;
v___y_1962_ = v___y_1974_;
v___y_1963_ = v___y_1976_;
v___y_1964_ = v___y_1975_;
v___y_1965_ = v___y_1978_;
v___y_1966_ = v___x_1969_;
goto v___jp_1959_;
}
}
v___jp_1983_:
{
uint8_t v___x_1992_; 
v___x_1992_ = l_Lean_Expr_Data_hasLevelMVar(v___y_1990_);
if (v___x_1992_ == 0)
{
uint8_t v___x_1993_; 
v___x_1993_ = l_Lean_Expr_Data_hasLevelMVar(v___y_1986_);
if (v___x_1993_ == 0)
{
uint8_t v___x_1994_; 
v___x_1994_ = l_Lean_Expr_Data_hasLevelMVar(v___y_1985_);
v___y_1971_ = v___y_1984_;
v___y_1972_ = v___y_1985_;
v___y_1973_ = v___y_1986_;
v___y_1974_ = v___y_1991_;
v___y_1975_ = v___y_1988_;
v___y_1976_ = v___y_1987_;
v___y_1977_ = v___y_1990_;
v___y_1978_ = v___y_1989_;
v___y_1979_ = v___x_1994_;
goto v___jp_1970_;
}
else
{
v___y_1971_ = v___y_1984_;
v___y_1972_ = v___y_1985_;
v___y_1973_ = v___y_1986_;
v___y_1974_ = v___y_1991_;
v___y_1975_ = v___y_1988_;
v___y_1976_ = v___y_1987_;
v___y_1977_ = v___y_1990_;
v___y_1978_ = v___y_1989_;
v___y_1979_ = v___x_1969_;
goto v___jp_1970_;
}
}
else
{
v___y_1971_ = v___y_1984_;
v___y_1972_ = v___y_1985_;
v___y_1973_ = v___y_1986_;
v___y_1974_ = v___y_1991_;
v___y_1975_ = v___y_1988_;
v___y_1976_ = v___y_1987_;
v___y_1977_ = v___y_1990_;
v___y_1978_ = v___y_1989_;
v___y_1979_ = v___x_1969_;
goto v___jp_1970_;
}
}
v___jp_1995_:
{
uint8_t v___x_2003_; 
v___x_2003_ = l_Lean_Expr_Data_hasExprMVar(v___y_2000_);
if (v___x_2003_ == 0)
{
uint8_t v___x_2004_; 
v___x_2004_ = l_Lean_Expr_Data_hasExprMVar(v___y_1998_);
if (v___x_2004_ == 0)
{
uint8_t v___x_2005_; 
v___x_2005_ = l_Lean_Expr_Data_hasExprMVar(v___y_1997_);
v___y_1984_ = v___y_1996_;
v___y_1985_ = v___y_1997_;
v___y_1986_ = v___y_1998_;
v___y_1987_ = v___y_2002_;
v___y_1988_ = v___y_1999_;
v___y_1989_ = v___y_2001_;
v___y_1990_ = v___y_2000_;
v___y_1991_ = v___x_2005_;
goto v___jp_1983_;
}
else
{
v___y_1984_ = v___y_1996_;
v___y_1985_ = v___y_1997_;
v___y_1986_ = v___y_1998_;
v___y_1987_ = v___y_2002_;
v___y_1988_ = v___y_1999_;
v___y_1989_ = v___y_2001_;
v___y_1990_ = v___y_2000_;
v___y_1991_ = v___x_1969_;
goto v___jp_1983_;
}
}
else
{
v___y_1984_ = v___y_1996_;
v___y_1985_ = v___y_1997_;
v___y_1986_ = v___y_1998_;
v___y_1987_ = v___y_2002_;
v___y_1988_ = v___y_1999_;
v___y_1989_ = v___y_2001_;
v___y_1990_ = v___y_2000_;
v___y_1991_ = v___x_1969_;
goto v___jp_1983_;
}
}
v___jp_2006_:
{
uint32_t v___x_2013_; uint32_t v___x_2014_; uint8_t v___x_2015_; 
v___x_2013_ = 1;
v___x_2014_ = lean_uint32_add(v___y_2012_, v___x_2013_);
v___x_2015_ = l_Lean_Expr_Data_hasFVar(v___y_2011_);
if (v___x_2015_ == 0)
{
uint8_t v___x_2016_; 
v___x_2016_ = l_Lean_Expr_Data_hasFVar(v___y_2009_);
if (v___x_2016_ == 0)
{
uint8_t v___x_2017_; 
v___x_2017_ = l_Lean_Expr_Data_hasFVar(v___y_2008_);
v___y_1996_ = v___y_2007_;
v___y_1997_ = v___y_2008_;
v___y_1998_ = v___y_2009_;
v___y_1999_ = v___y_2010_;
v___y_2000_ = v___y_2011_;
v___y_2001_ = v___x_2014_;
v___y_2002_ = v___x_2017_;
goto v___jp_1995_;
}
else
{
v___y_1996_ = v___y_2007_;
v___y_1997_ = v___y_2008_;
v___y_1998_ = v___y_2009_;
v___y_1999_ = v___y_2010_;
v___y_2000_ = v___y_2011_;
v___y_2001_ = v___x_2014_;
v___y_2002_ = v___x_1969_;
goto v___jp_1995_;
}
}
else
{
v___y_1996_ = v___y_2007_;
v___y_1997_ = v___y_2008_;
v___y_1998_ = v___y_2009_;
v___y_1999_ = v___y_2010_;
v___y_2000_ = v___y_2011_;
v___y_2001_ = v___x_2014_;
v___y_2002_ = v___x_1969_;
goto v___jp_1995_;
}
}
v___jp_2018_:
{
uint8_t v___x_2025_; uint32_t v___x_2026_; uint8_t v___x_2027_; 
v___x_2025_ = l_Lean_Expr_Data_approxDepth(v___y_2020_);
v___x_2026_ = lean_uint8_to_uint32(v___x_2025_);
v___x_2027_ = lean_uint32_dec_le(v___y_2024_, v___x_2026_);
if (v___x_2027_ == 0)
{
v___y_2007_ = v___y_2019_;
v___y_2008_ = v___y_2020_;
v___y_2009_ = v___y_2021_;
v___y_2010_ = v___y_2022_;
v___y_2011_ = v___y_2023_;
v___y_2012_ = v___y_2024_;
goto v___jp_2006_;
}
else
{
v___y_2007_ = v___y_2019_;
v___y_2008_ = v___y_2020_;
v___y_2009_ = v___y_2021_;
v___y_2010_ = v___y_2022_;
v___y_2011_ = v___y_2023_;
v___y_2012_ = v___x_2026_;
goto v___jp_2006_;
}
}
v___jp_2028_:
{
uint8_t v___x_2034_; uint32_t v___x_2035_; uint8_t v___x_2036_; uint32_t v___x_2037_; uint8_t v___x_2038_; 
v___x_2034_ = l_Lean_Expr_Data_approxDepth(v___y_2032_);
v___x_2035_ = lean_uint8_to_uint32(v___x_2034_);
v___x_2036_ = l_Lean_Expr_Data_approxDepth(v___y_2030_);
v___x_2037_ = lean_uint8_to_uint32(v___x_2036_);
v___x_2038_ = lean_uint32_dec_le(v___x_2035_, v___x_2037_);
if (v___x_2038_ == 0)
{
v___y_2019_ = v___y_2033_;
v___y_2020_ = v___y_2029_;
v___y_2021_ = v___y_2030_;
v___y_2022_ = v___y_2031_;
v___y_2023_ = v___y_2032_;
v___y_2024_ = v___x_2035_;
goto v___jp_2018_;
}
else
{
v___y_2019_ = v___y_2033_;
v___y_2020_ = v___y_2029_;
v___y_2021_ = v___y_2030_;
v___y_2022_ = v___y_2031_;
v___y_2023_ = v___y_2032_;
v___y_2024_ = v___x_2037_;
goto v___jp_2018_;
}
}
v___jp_2039_:
{
uint32_t v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; uint8_t v___x_2049_; 
v___x_2045_ = l_Lean_Expr_Data_looseBVarRange(v___y_2040_);
v___x_2046_ = lean_uint32_to_nat(v___x_2045_);
v___x_2047_ = lean_unsigned_to_nat(1u);
v___x_2048_ = lean_nat_sub(v___x_2046_, v___x_2047_);
lean_dec(v___x_2046_);
v___x_2049_ = lean_nat_dec_le(v___y_2044_, v___x_2048_);
if (v___x_2049_ == 0)
{
lean_dec(v___x_2048_);
v___y_2029_ = v___y_2040_;
v___y_2030_ = v___y_2041_;
v___y_2031_ = v___y_2042_;
v___y_2032_ = v___y_2043_;
v___y_2033_ = v___y_2044_;
goto v___jp_2028_;
}
else
{
lean_dec(v___y_2044_);
v___y_2029_ = v___y_2040_;
v___y_2030_ = v___y_2041_;
v___y_2031_ = v___y_2042_;
v___y_2032_ = v___y_2043_;
v___y_2033_ = v___x_2048_;
goto v___jp_2028_;
}
}
v___jp_2050_:
{
uint64_t v___x_2052_; uint32_t v___x_2053_; uint32_t v___x_2054_; uint64_t v___x_2055_; uint32_t v___x_2056_; uint32_t v___x_2057_; uint64_t v___x_2058_; uint32_t v___x_2059_; uint32_t v___x_2060_; uint32_t v___x_2061_; lean_object* v___x_2062_; uint32_t v___x_2063_; lean_object* v___x_2064_; uint8_t v___x_2065_; 
v___x_2052_ = lean_expr_data(v_type_1955_);
v___x_2053_ = lean_uint64_to_uint32(v___x_2052_);
v___x_2054_ = lean_uint32_mix_hash(v___y_2051_, v___x_2053_);
v___x_2055_ = lean_expr_data(v_value_1956_);
v___x_2056_ = lean_uint64_to_uint32(v___x_2055_);
v___x_2057_ = lean_uint32_mix_hash(v___x_2054_, v___x_2056_);
v___x_2058_ = lean_expr_data(v_body_1957_);
v___x_2059_ = lean_uint64_to_uint32(v___x_2058_);
v___x_2060_ = lean_uint32_mix_hash(v___x_2057_, v___x_2059_);
v___x_2061_ = l_Lean_Expr_Data_looseBVarRange(v___x_2052_);
v___x_2062_ = lean_uint32_to_nat(v___x_2061_);
v___x_2063_ = l_Lean_Expr_Data_looseBVarRange(v___x_2055_);
v___x_2064_ = lean_uint32_to_nat(v___x_2063_);
v___x_2065_ = lean_nat_dec_le(v___x_2062_, v___x_2064_);
if (v___x_2065_ == 0)
{
lean_dec(v___x_2064_);
v___y_2040_ = v___x_2058_;
v___y_2041_ = v___x_2055_;
v___y_2042_ = v___x_2060_;
v___y_2043_ = v___x_2052_;
v___y_2044_ = v___x_2062_;
goto v___jp_2039_;
}
else
{
lean_dec(v___x_2062_);
v___y_2040_ = v___x_2058_;
v___y_2041_ = v___x_2055_;
v___y_2042_ = v___x_2060_;
v___y_2043_ = v___x_2052_;
v___y_2044_ = v___x_2064_;
goto v___jp_2039_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letE___override___boxed(lean_object* v_declName_2068_, lean_object* v_type_2069_, lean_object* v_value_2070_, lean_object* v_body_2071_, lean_object* v_nondep_2072_){
_start:
{
uint8_t v_nondep_boxed_2073_; lean_object* v_res_2074_; 
v_nondep_boxed_2073_ = lean_unbox(v_nondep_2072_);
v_res_2074_ = l_Lean_Expr_letE___override(v_declName_2068_, v_type_2069_, v_value_2070_, v_body_2071_, v_nondep_boxed_2073_);
return v_res_2074_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lit___override(lean_object* v_a_2075_){
_start:
{
uint64_t v___x_2076_; uint64_t v___x_2077_; uint64_t v___x_2078_; uint32_t v___x_2079_; lean_object* v___x_2080_; uint32_t v___x_2081_; uint8_t v___x_2082_; uint64_t v___x_2083_; lean_object* v___x_2084_; 
v___x_2076_ = 3ULL;
v___x_2077_ = l_Lean_Literal_hash(v_a_2075_);
v___x_2078_ = lean_uint64_mix_hash(v___x_2076_, v___x_2077_);
v___x_2079_ = lean_uint64_to_uint32(v___x_2078_);
v___x_2080_ = lean_unsigned_to_nat(0u);
v___x_2081_ = 0;
v___x_2082_ = 0;
v___x_2083_ = lean_expr_mk_data(v___x_2079_, v___x_2080_, v___x_2081_, v___x_2082_, v___x_2082_, v___x_2082_, v___x_2082_);
v___x_2084_ = lean_alloc_ctor(9, 1, 8);
lean_ctor_set(v___x_2084_, 0, v_a_2075_);
lean_ctor_set_uint64(v___x_2084_, sizeof(void*)*1, v___x_2083_);
return v___x_2084_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdata___override(lean_object* v_data_2085_, lean_object* v_expr_2086_){
_start:
{
uint32_t v___x_2087_; uint64_t v___x_2088_; uint32_t v___x_2089_; uint32_t v___x_2090_; uint32_t v___x_2091_; lean_object* v___x_2092_; uint8_t v___x_2093_; uint32_t v___x_2094_; uint32_t v___x_2095_; uint32_t v___x_2096_; uint8_t v___x_2097_; uint8_t v___x_2098_; uint8_t v___x_2099_; uint8_t v___x_2100_; uint64_t v___x_2101_; lean_object* v___x_2102_; 
v___x_2087_ = 19;
v___x_2088_ = lean_expr_data(v_expr_2086_);
v___x_2089_ = lean_uint64_to_uint32(v___x_2088_);
v___x_2090_ = lean_uint32_mix_hash(v___x_2087_, v___x_2089_);
v___x_2091_ = l_Lean_Expr_Data_looseBVarRange(v___x_2088_);
v___x_2092_ = lean_uint32_to_nat(v___x_2091_);
v___x_2093_ = l_Lean_Expr_Data_approxDepth(v___x_2088_);
v___x_2094_ = lean_uint8_to_uint32(v___x_2093_);
v___x_2095_ = 1;
v___x_2096_ = lean_uint32_add(v___x_2094_, v___x_2095_);
v___x_2097_ = l_Lean_Expr_Data_hasFVar(v___x_2088_);
v___x_2098_ = l_Lean_Expr_Data_hasExprMVar(v___x_2088_);
v___x_2099_ = l_Lean_Expr_Data_hasLevelMVar(v___x_2088_);
v___x_2100_ = l_Lean_Expr_Data_hasLevelParam(v___x_2088_);
v___x_2101_ = lean_expr_mk_data(v___x_2090_, v___x_2092_, v___x_2096_, v___x_2097_, v___x_2098_, v___x_2099_, v___x_2100_);
v___x_2102_ = lean_alloc_ctor(10, 2, 8);
lean_ctor_set(v___x_2102_, 0, v_data_2085_);
lean_ctor_set(v___x_2102_, 1, v_expr_2086_);
lean_ctor_set_uint64(v___x_2102_, sizeof(void*)*2, v___x_2101_);
return v___x_2102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_proj___override(lean_object* v_typeName_2103_, lean_object* v_idx_2104_, lean_object* v_struct_2105_){
_start:
{
uint64_t v___x_2106_; uint64_t v___y_2108_; 
v___x_2106_ = 23ULL;
if (lean_obj_tag(v_typeName_2103_) == 0)
{
uint64_t v___x_2128_; 
v___x_2128_ = 1723ULL;
v___y_2108_ = v___x_2128_;
goto v___jp_2107_;
}
else
{
uint64_t v_hash_2129_; 
v_hash_2129_ = lean_ctor_get_uint64(v_typeName_2103_, sizeof(void*)*2);
v___y_2108_ = v_hash_2129_;
goto v___jp_2107_;
}
v___jp_2107_:
{
uint64_t v___x_2109_; uint64_t v___x_2110_; uint64_t v___x_2111_; uint32_t v___x_2112_; uint64_t v___x_2113_; uint32_t v___x_2114_; uint32_t v___x_2115_; uint32_t v___x_2116_; lean_object* v___x_2117_; uint8_t v___x_2118_; uint32_t v___x_2119_; uint32_t v___x_2120_; uint32_t v___x_2121_; uint8_t v___x_2122_; uint8_t v___x_2123_; uint8_t v___x_2124_; uint8_t v___x_2125_; uint64_t v___x_2126_; lean_object* v___x_2127_; 
v___x_2109_ = lean_uint64_of_nat(v_idx_2104_);
v___x_2110_ = lean_uint64_mix_hash(v___y_2108_, v___x_2109_);
v___x_2111_ = lean_uint64_mix_hash(v___x_2106_, v___x_2110_);
v___x_2112_ = lean_uint64_to_uint32(v___x_2111_);
v___x_2113_ = lean_expr_data(v_struct_2105_);
v___x_2114_ = lean_uint64_to_uint32(v___x_2113_);
v___x_2115_ = lean_uint32_mix_hash(v___x_2112_, v___x_2114_);
v___x_2116_ = l_Lean_Expr_Data_looseBVarRange(v___x_2113_);
v___x_2117_ = lean_uint32_to_nat(v___x_2116_);
v___x_2118_ = l_Lean_Expr_Data_approxDepth(v___x_2113_);
v___x_2119_ = lean_uint8_to_uint32(v___x_2118_);
v___x_2120_ = 1;
v___x_2121_ = lean_uint32_add(v___x_2119_, v___x_2120_);
v___x_2122_ = l_Lean_Expr_Data_hasFVar(v___x_2113_);
v___x_2123_ = l_Lean_Expr_Data_hasExprMVar(v___x_2113_);
v___x_2124_ = l_Lean_Expr_Data_hasLevelMVar(v___x_2113_);
v___x_2125_ = l_Lean_Expr_Data_hasLevelParam(v___x_2113_);
v___x_2126_ = lean_expr_mk_data(v___x_2115_, v___x_2117_, v___x_2121_, v___x_2122_, v___x_2123_, v___x_2124_, v___x_2125_);
v___x_2127_ = lean_alloc_ctor(11, 3, 8);
lean_ctor_set(v___x_2127_, 0, v_typeName_2103_);
lean_ctor_set(v___x_2127_, 1, v_idx_2104_);
lean_ctor_set(v___x_2127_, 2, v_struct_2105_);
lean_ctor_set_uint64(v___x_2127_, sizeof(void*)*3, v___x_2126_);
return v___x_2127_;
}
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Expr_const___override_spec__5(lean_object* v_x_2130_){
_start:
{
if (!lean_is_scalar(v_x_2130_))
{
lean_object* v_head_2132_; lean_object* v_tail_2133_; uint8_t v___x_2134_; 
v_head_2132_ = lean_ctor_get(v_x_2130_, 0);
v_tail_2133_ = lean_ctor_get(v_x_2130_, 1);
v___x_2134_ = l_Lean_Level_hasMVar(v_head_2132_);
if (v___x_2134_ == 0)
{
v_x_2130_ = v_tail_2133_;
goto _start;
}
else
{
return v___x_2134_;
}
}
else
{
uint8_t v___x_2131_; 
v___x_2131_ = 0;
return v___x_2131_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Expr_const___override_spec__5___boxed(lean_object* v_x_2136_){
_start:
{
uint8_t v_res_2137_; lean_object* v_r_2138_; 
v_res_2137_ = l_List_any___at___00Lean_Expr_const___override_spec__5(v_x_2136_);
lean_dec(v_x_2136_);
v_r_2138_ = lean_box(v_res_2137_);
return v_r_2138_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Expr_const___override_spec__6(lean_object* v_x_2139_){
_start:
{
if (!lean_is_scalar(v_x_2139_))
{
lean_object* v_head_2141_; lean_object* v_tail_2142_; uint8_t v___x_2143_; 
v_head_2141_ = lean_ctor_get(v_x_2139_, 0);
v_tail_2142_ = lean_ctor_get(v_x_2139_, 1);
v___x_2143_ = l_Lean_Level_hasParam(v_head_2141_);
if (v___x_2143_ == 0)
{
v_x_2139_ = v_tail_2142_;
goto _start;
}
else
{
return v___x_2143_;
}
}
else
{
uint8_t v___x_2140_; 
v___x_2140_ = 0;
return v___x_2140_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Expr_const___override_spec__6___boxed(lean_object* v_x_2145_){
_start:
{
uint8_t v_res_2146_; lean_object* v_r_2147_; 
v_res_2146_ = l_List_any___at___00Lean_Expr_const___override_spec__6(v_x_2145_);
lean_dec(v_x_2145_);
v_r_2147_ = lean_box(v_res_2146_);
return v_r_2147_;
}
}
LEAN_EXPORT uint64_t l_List_foldl___at___00Lean_Expr_const___override_spec__4(uint64_t v_x_2148_, lean_object* v_x_2149_){
_start:
{
if (!lean_is_scalar(v_x_2149_))
{
lean_object* v_head_2150_; lean_object* v_tail_2151_; uint64_t v___x_2152_; uint64_t v___x_2153_; 
v_head_2150_ = lean_ctor_get(v_x_2149_, 0);
v_tail_2151_ = lean_ctor_get(v_x_2149_, 1);
v___x_2152_ = l_Lean_Level_hash(v_head_2150_);
v___x_2153_ = lean_uint64_mix_hash(v_x_2148_, v___x_2152_);
v_x_2148_ = v___x_2153_;
v_x_2149_ = v_tail_2151_;
goto _start;
}
else
{
return v_x_2148_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Expr_const___override_spec__4___boxed(lean_object* v_x_2155_, lean_object* v_x_2156_){
_start:
{
uint64_t v_x_1721__boxed_2157_; uint64_t v_res_2158_; lean_object* v_r_2159_; 
v_x_1721__boxed_2157_ = lean_unbox_uint64(v_x_2155_);
lean_dec_ref(v_x_2155_);
v_res_2158_ = l_List_foldl___at___00Lean_Expr_const___override_spec__4(v_x_1721__boxed_2157_, v_x_2156_);
lean_dec(v_x_2156_);
v_r_2159_ = lean_box_uint64(v_res_2158_);
return v_r_2159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_const___override(lean_object* v_declName_2160_, lean_object* v_us_2161_){
_start:
{
uint64_t v___x_2162_; uint64_t v___y_2164_; 
v___x_2162_ = 5ULL;
if (lean_obj_tag(v_declName_2160_) == 0)
{
uint64_t v___x_2177_; 
v___x_2177_ = 1723ULL;
v___y_2164_ = v___x_2177_;
goto v___jp_2163_;
}
else
{
uint64_t v_hash_2178_; 
v_hash_2178_ = lean_ctor_get_uint64(v_declName_2160_, sizeof(void*)*2);
v___y_2164_ = v_hash_2178_;
goto v___jp_2163_;
}
v___jp_2163_:
{
uint64_t v___x_2165_; uint64_t v___x_2166_; uint64_t v___x_2167_; uint64_t v___x_2168_; uint32_t v___x_2169_; lean_object* v___x_2170_; uint32_t v___x_2171_; uint8_t v___x_2172_; uint8_t v___x_2173_; uint8_t v___x_2174_; uint64_t v___x_2175_; lean_object* v___x_2176_; 
v___x_2165_ = 7ULL;
v___x_2166_ = l_List_foldl___at___00Lean_Expr_const___override_spec__4(v___x_2165_, v_us_2161_);
v___x_2167_ = lean_uint64_mix_hash(v___y_2164_, v___x_2166_);
v___x_2168_ = lean_uint64_mix_hash(v___x_2162_, v___x_2167_);
v___x_2169_ = lean_uint64_to_uint32(v___x_2168_);
v___x_2170_ = lean_unsigned_to_nat(0u);
v___x_2171_ = 0;
v___x_2172_ = 0;
v___x_2173_ = l_List_any___at___00Lean_Expr_const___override_spec__5(v_us_2161_);
v___x_2174_ = l_List_any___at___00Lean_Expr_const___override_spec__6(v_us_2161_);
v___x_2175_ = lean_expr_mk_data(v___x_2169_, v___x_2170_, v___x_2171_, v___x_2172_, v___x_2172_, v___x_2173_, v___x_2174_);
v___x_2176_ = lean_alloc_ctor(4, 2, 8);
lean_ctor_set(v___x_2176_, 0, v_declName_2160_);
lean_ctor_set(v___x_2176_, 1, v_us_2161_);
lean_ctor_set_uint64(v___x_2176_, sizeof(void*)*2, v___x_2175_);
return v___x_2176_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0___lam__0(lean_object* v___y_2179_){
_start:
{
lean_object* v___x_2180_; lean_object* v___x_2181_; 
v___x_2180_ = lean_unsigned_to_nat(0u);
v___x_2181_ = l_Lean_instReprLevel_repr(v___y_2179_, v___x_2180_);
return v___x_2181_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_2182_, lean_object* v_x_2183_, lean_object* v_x_2184_){
_start:
{
if (!lean_is_scalar(v_x_2184_))
{
lean_object* v_head_2185_; lean_object* v_tail_2186_; lean_object* v___x_2188_; uint8_t v_isShared_2189_; uint8_t v_isSharedCheck_2197_; 
v_head_2185_ = lean_ctor_get(v_x_2184_, 0);
v_tail_2186_ = lean_ctor_get(v_x_2184_, 1);
v_isSharedCheck_2197_ = !lean_is_exclusive(v_x_2184_);
if (v_isSharedCheck_2197_ == 0)
{
v___x_2188_ = v_x_2184_;
v_isShared_2189_ = v_isSharedCheck_2197_;
goto v_resetjp_2187_;
}
else
{
lean_inc(v_tail_2186_);
lean_inc(v_head_2185_);
lean_dec(v_x_2184_);
v___x_2188_ = lean_box(0);
v_isShared_2189_ = v_isSharedCheck_2197_;
goto v_resetjp_2187_;
}
v_resetjp_2187_:
{
lean_object* v___x_2191_; 
lean_inc(v_x_2182_);
if (v_isShared_2189_ == 0)
{
lean_ctor_set_tag(v___x_2188_, 5);
lean_ctor_set(v___x_2188_, 1, v_x_2182_);
lean_ctor_set(v___x_2188_, 0, v_x_2183_);
v___x_2191_ = v___x_2188_;
goto v_reusejp_2190_;
}
else
{
lean_object* v_reuseFailAlloc_2196_; 
v_reuseFailAlloc_2196_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2196_, 0, v_x_2183_);
lean_ctor_set(v_reuseFailAlloc_2196_, 1, v_x_2182_);
v___x_2191_ = v_reuseFailAlloc_2196_;
goto v_reusejp_2190_;
}
v_reusejp_2190_:
{
lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; 
v___x_2192_ = lean_unsigned_to_nat(0u);
v___x_2193_ = l_Lean_instReprLevel_repr(v_head_2185_, v___x_2192_);
v___x_2194_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2194_, 0, v___x_2191_);
lean_ctor_set(v___x_2194_, 1, v___x_2193_);
v_x_2183_ = v___x_2194_;
v_x_2184_ = v_tail_2186_;
goto _start;
}
}
}
else
{
lean_dec(v_x_2182_);
return v_x_2183_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1(lean_object* v_x_2198_, lean_object* v_x_2199_, lean_object* v_x_2200_){
_start:
{
if (!lean_is_scalar(v_x_2200_))
{
lean_object* v_head_2201_; lean_object* v_tail_2202_; lean_object* v___x_2204_; uint8_t v_isShared_2205_; uint8_t v_isSharedCheck_2213_; 
v_head_2201_ = lean_ctor_get(v_x_2200_, 0);
v_tail_2202_ = lean_ctor_get(v_x_2200_, 1);
v_isSharedCheck_2213_ = !lean_is_exclusive(v_x_2200_);
if (v_isSharedCheck_2213_ == 0)
{
v___x_2204_ = v_x_2200_;
v_isShared_2205_ = v_isSharedCheck_2213_;
goto v_resetjp_2203_;
}
else
{
lean_inc(v_tail_2202_);
lean_inc(v_head_2201_);
lean_dec(v_x_2200_);
v___x_2204_ = lean_box(0);
v_isShared_2205_ = v_isSharedCheck_2213_;
goto v_resetjp_2203_;
}
v_resetjp_2203_:
{
lean_object* v___x_2207_; 
lean_inc(v_x_2198_);
if (v_isShared_2205_ == 0)
{
lean_ctor_set_tag(v___x_2204_, 5);
lean_ctor_set(v___x_2204_, 1, v_x_2198_);
lean_ctor_set(v___x_2204_, 0, v_x_2199_);
v___x_2207_ = v___x_2204_;
goto v_reusejp_2206_;
}
else
{
lean_object* v_reuseFailAlloc_2212_; 
v_reuseFailAlloc_2212_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2212_, 0, v_x_2199_);
lean_ctor_set(v_reuseFailAlloc_2212_, 1, v_x_2198_);
v___x_2207_ = v_reuseFailAlloc_2212_;
goto v_reusejp_2206_;
}
v_reusejp_2206_:
{
lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; 
v___x_2208_ = lean_unsigned_to_nat(0u);
v___x_2209_ = l_Lean_instReprLevel_repr(v_head_2201_, v___x_2208_);
v___x_2210_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2210_, 0, v___x_2207_);
lean_ctor_set(v___x_2210_, 1, v___x_2209_);
v___x_2211_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1_spec__3(v_x_2198_, v___x_2210_, v_tail_2202_);
return v___x_2211_;
}
}
}
else
{
lean_dec(v_x_2198_);
return v_x_2199_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0(lean_object* v_x_2214_, lean_object* v_x_2215_){
_start:
{
if (!lean_is_scalar(v_x_2214_))
{
lean_object* v_tail_2217_; 
v_tail_2217_ = lean_ctor_get(v_x_2214_, 1);
if (!lean_is_scalar(v_tail_2217_))
{
lean_object* v_head_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; 
lean_inc_ref(v_tail_2217_);
v_head_2220_ = lean_ctor_get(v_x_2214_, 0);
lean_inc(v_head_2220_);
lean_dec_ref_known(v_x_2214_, 2);
v___x_2221_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0___lam__0(v_head_2220_);
v___x_2222_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1(v_x_2215_, v___x_2221_, v_tail_2217_);
return v___x_2222_;
}
else
{
lean_object* v_head_2218_; lean_object* v___x_2219_; 
lean_dec(v_x_2215_);
v_head_2218_ = lean_ctor_get(v_x_2214_, 0);
lean_inc(v_head_2218_);
lean_dec_ref_known(v_x_2214_, 2);
v___x_2219_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0___lam__0(v_head_2218_);
return v___x_2219_;
}
}
else
{
lean_object* v___x_2216_; 
lean_dec(v_x_2215_);
v___x_2216_ = lean_box(0);
return v___x_2216_;
}
}
}
static lean_object* _init_l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_2234_; lean_object* v___x_2235_; 
v___x_2234_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__2));
v___x_2235_ = lean_string_length(v___x_2234_);
return v___x_2235_;
}
}
static lean_object* _init_l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_2236_; lean_object* v___x_2237_; 
v___x_2236_ = lean_obj_once(&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7, &l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7_once, _init_l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7);
v___x_2237_ = lean_nat_to_int(v___x_2236_);
return v___x_2237_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg(lean_object* v_a_2242_){
_start:
{
if (!lean_is_scalar(v_a_2242_))
{
lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; uint8_t v___x_2252_; lean_object* v___x_2253_; 
v___x_2244_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__5));
v___x_2245_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0(v_a_2242_, v___x_2244_);
v___x_2246_ = lean_obj_once(&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8, &l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8_once, _init_l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8);
v___x_2247_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__9));
v___x_2248_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2248_, 0, v___x_2247_);
lean_ctor_set(v___x_2248_, 1, v___x_2245_);
v___x_2249_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__10));
v___x_2250_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2250_, 0, v___x_2248_);
lean_ctor_set(v___x_2250_, 1, v___x_2249_);
v___x_2251_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2251_, 0, v___x_2246_);
lean_ctor_set(v___x_2251_, 1, v___x_2250_);
v___x_2252_ = 0;
v___x_2253_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2253_, 0, v___x_2251_);
lean_ctor_set_uint8(v___x_2253_, sizeof(void*)*1, v___x_2252_);
return v___x_2253_;
}
else
{
lean_object* v___x_2243_; 
v___x_2243_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__1));
return v___x_2243_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprExpr_repr(lean_object* v_x_2326_, lean_object* v_prec_2327_){
_start:
{
switch(lean_ptr_tag(v_x_2326_))
{
case 0:
{
lean_object* v_deBruijnIndex_2328_; lean_object* v___y_2330_; lean_object* v___x_2339_; uint8_t v___x_2340_; 
v_deBruijnIndex_2328_ = lean_ctor_get(v_x_2326_, 0);
lean_inc(v_deBruijnIndex_2328_);
lean_dec_ref_known(v_x_2326_, 1);
v___x_2339_ = lean_unsigned_to_nat(1024u);
v___x_2340_ = lean_nat_dec_le(v___x_2339_, v_prec_2327_);
if (v___x_2340_ == 0)
{
lean_object* v___x_2341_; 
v___x_2341_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2330_ = v___x_2341_;
goto v___jp_2329_;
}
else
{
lean_object* v___x_2342_; 
v___x_2342_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2330_ = v___x_2342_;
goto v___jp_2329_;
}
v___jp_2329_:
{
lean_object* v___x_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; uint8_t v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; 
v___x_2331_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__2));
v___x_2332_ = l_Nat_reprFast(v_deBruijnIndex_2328_);
lean_dec(v_deBruijnIndex_2328_);
v___x_2333_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2333_, 0, v___x_2332_);
v___x_2334_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2334_, 0, v___x_2331_);
lean_ctor_set(v___x_2334_, 1, v___x_2333_);
lean_inc(v___y_2330_);
v___x_2335_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2335_, 0, v___y_2330_);
lean_ctor_set(v___x_2335_, 1, v___x_2334_);
v___x_2336_ = 0;
v___x_2337_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2337_, 0, v___x_2335_);
lean_ctor_set_uint8(v___x_2337_, sizeof(void*)*1, v___x_2336_);
v___x_2338_ = l_Repr_addAppParen(v___x_2337_, v_prec_2327_);
return v___x_2338_;
}
}
case 1:
{
lean_object* v_fvarId_2343_; lean_object* v___y_2345_; lean_object* v___x_2354_; uint8_t v___x_2355_; 
v_fvarId_2343_ = lean_ctor_get(v_x_2326_, 0);
lean_inc(v_fvarId_2343_);
lean_dec_ref_known(v_x_2326_, 1);
v___x_2354_ = lean_unsigned_to_nat(1024u);
v___x_2355_ = lean_nat_dec_le(v___x_2354_, v_prec_2327_);
if (v___x_2355_ == 0)
{
lean_object* v___x_2356_; 
v___x_2356_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2345_ = v___x_2356_;
goto v___jp_2344_;
}
else
{
lean_object* v___x_2357_; 
v___x_2357_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2345_ = v___x_2357_;
goto v___jp_2344_;
}
v___jp_2344_:
{
lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; uint8_t v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; 
v___x_2346_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__5));
v___x_2347_ = lean_unsigned_to_nat(1024u);
v___x_2348_ = l_Lean_Name_reprPrec(v_fvarId_2343_, v___x_2347_);
v___x_2349_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2349_, 0, v___x_2346_);
lean_ctor_set(v___x_2349_, 1, v___x_2348_);
lean_inc(v___y_2345_);
v___x_2350_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2350_, 0, v___y_2345_);
lean_ctor_set(v___x_2350_, 1, v___x_2349_);
v___x_2351_ = 0;
v___x_2352_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2352_, 0, v___x_2350_);
lean_ctor_set_uint8(v___x_2352_, sizeof(void*)*1, v___x_2351_);
v___x_2353_ = l_Repr_addAppParen(v___x_2352_, v_prec_2327_);
return v___x_2353_;
}
}
case 2:
{
lean_object* v_mvarId_2358_; lean_object* v___y_2360_; lean_object* v___x_2369_; uint8_t v___x_2370_; 
v_mvarId_2358_ = lean_ctor_get(v_x_2326_, 0);
lean_inc(v_mvarId_2358_);
lean_dec_ref_known(v_x_2326_, 1);
v___x_2369_ = lean_unsigned_to_nat(1024u);
v___x_2370_ = lean_nat_dec_le(v___x_2369_, v_prec_2327_);
if (v___x_2370_ == 0)
{
lean_object* v___x_2371_; 
v___x_2371_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2360_ = v___x_2371_;
goto v___jp_2359_;
}
else
{
lean_object* v___x_2372_; 
v___x_2372_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2360_ = v___x_2372_;
goto v___jp_2359_;
}
v___jp_2359_:
{
lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; uint8_t v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; 
v___x_2361_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__8));
v___x_2362_ = lean_unsigned_to_nat(1024u);
v___x_2363_ = l_Lean_Name_reprPrec(v_mvarId_2358_, v___x_2362_);
v___x_2364_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2364_, 0, v___x_2361_);
lean_ctor_set(v___x_2364_, 1, v___x_2363_);
lean_inc(v___y_2360_);
v___x_2365_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2365_, 0, v___y_2360_);
lean_ctor_set(v___x_2365_, 1, v___x_2364_);
v___x_2366_ = 0;
v___x_2367_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2367_, 0, v___x_2365_);
lean_ctor_set_uint8(v___x_2367_, sizeof(void*)*1, v___x_2366_);
v___x_2368_ = l_Repr_addAppParen(v___x_2367_, v_prec_2327_);
return v___x_2368_;
}
}
case 3:
{
lean_object* v_u_2373_; lean_object* v___y_2375_; lean_object* v___x_2384_; uint8_t v___x_2385_; 
v_u_2373_ = lean_ctor_get(v_x_2326_, 0);
lean_inc(v_u_2373_);
lean_dec_ref_known(v_x_2326_, 1);
v___x_2384_ = lean_unsigned_to_nat(1024u);
v___x_2385_ = lean_nat_dec_le(v___x_2384_, v_prec_2327_);
if (v___x_2385_ == 0)
{
lean_object* v___x_2386_; 
v___x_2386_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2375_ = v___x_2386_;
goto v___jp_2374_;
}
else
{
lean_object* v___x_2387_; 
v___x_2387_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2375_ = v___x_2387_;
goto v___jp_2374_;
}
v___jp_2374_:
{
lean_object* v___x_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; uint8_t v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; 
v___x_2376_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__11));
v___x_2377_ = lean_unsigned_to_nat(1024u);
v___x_2378_ = l_Lean_instReprLevel_repr(v_u_2373_, v___x_2377_);
v___x_2379_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2379_, 0, v___x_2376_);
lean_ctor_set(v___x_2379_, 1, v___x_2378_);
lean_inc(v___y_2375_);
v___x_2380_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2380_, 0, v___y_2375_);
lean_ctor_set(v___x_2380_, 1, v___x_2379_);
v___x_2381_ = 0;
v___x_2382_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2382_, 0, v___x_2380_);
lean_ctor_set_uint8(v___x_2382_, sizeof(void*)*1, v___x_2381_);
v___x_2383_ = l_Repr_addAppParen(v___x_2382_, v_prec_2327_);
return v___x_2383_;
}
}
case 4:
{
lean_object* v_declName_2388_; lean_object* v_us_2389_; lean_object* v___y_2391_; lean_object* v___x_2404_; uint8_t v___x_2405_; 
v_declName_2388_ = lean_ctor_get(v_x_2326_, 0);
lean_inc(v_declName_2388_);
v_us_2389_ = lean_ctor_get(v_x_2326_, 1);
lean_inc(v_us_2389_);
lean_dec_ref_known(v_x_2326_, 2);
v___x_2404_ = lean_unsigned_to_nat(1024u);
v___x_2405_ = lean_nat_dec_le(v___x_2404_, v_prec_2327_);
if (v___x_2405_ == 0)
{
lean_object* v___x_2406_; 
v___x_2406_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2391_ = v___x_2406_;
goto v___jp_2390_;
}
else
{
lean_object* v___x_2407_; 
v___x_2407_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2391_ = v___x_2407_;
goto v___jp_2390_;
}
v___jp_2390_:
{
lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; uint8_t v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; 
v___x_2392_ = lean_box(1);
v___x_2393_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__14));
v___x_2394_ = lean_unsigned_to_nat(1024u);
v___x_2395_ = l_Lean_Name_reprPrec(v_declName_2388_, v___x_2394_);
v___x_2396_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2396_, 0, v___x_2393_);
lean_ctor_set(v___x_2396_, 1, v___x_2395_);
v___x_2397_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2397_, 0, v___x_2396_);
lean_ctor_set(v___x_2397_, 1, v___x_2392_);
v___x_2398_ = l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg(v_us_2389_);
v___x_2399_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2399_, 0, v___x_2397_);
lean_ctor_set(v___x_2399_, 1, v___x_2398_);
lean_inc(v___y_2391_);
v___x_2400_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2400_, 0, v___y_2391_);
lean_ctor_set(v___x_2400_, 1, v___x_2399_);
v___x_2401_ = 0;
v___x_2402_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2402_, 0, v___x_2400_);
lean_ctor_set_uint8(v___x_2402_, sizeof(void*)*1, v___x_2401_);
v___x_2403_ = l_Repr_addAppParen(v___x_2402_, v_prec_2327_);
return v___x_2403_;
}
}
case 5:
{
lean_object* v_fn_2408_; lean_object* v_arg_2409_; lean_object* v___x_2410_; lean_object* v___y_2412_; uint8_t v___x_2424_; 
v_fn_2408_ = lean_ctor_get(v_x_2326_, 0);
lean_inc_ref(v_fn_2408_);
v_arg_2409_ = lean_ctor_get(v_x_2326_, 1);
lean_inc_ref(v_arg_2409_);
lean_dec_ref_known(v_x_2326_, 2);
v___x_2410_ = lean_unsigned_to_nat(1024u);
v___x_2424_ = lean_nat_dec_le(v___x_2410_, v_prec_2327_);
if (v___x_2424_ == 0)
{
lean_object* v___x_2425_; 
v___x_2425_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2412_ = v___x_2425_;
goto v___jp_2411_;
}
else
{
lean_object* v___x_2426_; 
v___x_2426_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2412_ = v___x_2426_;
goto v___jp_2411_;
}
v___jp_2411_:
{
lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; uint8_t v___x_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; 
v___x_2413_ = lean_box(1);
v___x_2414_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__17));
v___x_2415_ = l_Lean_instReprExpr_repr(v_fn_2408_, v___x_2410_);
v___x_2416_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2416_, 0, v___x_2414_);
lean_ctor_set(v___x_2416_, 1, v___x_2415_);
v___x_2417_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2417_, 0, v___x_2416_);
lean_ctor_set(v___x_2417_, 1, v___x_2413_);
v___x_2418_ = l_Lean_instReprExpr_repr(v_arg_2409_, v___x_2410_);
v___x_2419_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2419_, 0, v___x_2417_);
lean_ctor_set(v___x_2419_, 1, v___x_2418_);
lean_inc(v___y_2412_);
v___x_2420_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2420_, 0, v___y_2412_);
lean_ctor_set(v___x_2420_, 1, v___x_2419_);
v___x_2421_ = 0;
v___x_2422_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2422_, 0, v___x_2420_);
lean_ctor_set_uint8(v___x_2422_, sizeof(void*)*1, v___x_2421_);
v___x_2423_ = l_Repr_addAppParen(v___x_2422_, v_prec_2327_);
return v___x_2423_;
}
}
case 6:
{
lean_object* v_binderName_2427_; lean_object* v_binderType_2428_; lean_object* v_body_2429_; uint8_t v_binderInfo_2430_; lean_object* v___x_2431_; lean_object* v___y_2433_; uint8_t v___x_2451_; 
v_binderName_2427_ = lean_ctor_get(v_x_2326_, 0);
lean_inc(v_binderName_2427_);
v_binderType_2428_ = lean_ctor_get(v_x_2326_, 1);
lean_inc_ref(v_binderType_2428_);
v_body_2429_ = lean_ctor_get(v_x_2326_, 2);
lean_inc_ref(v_body_2429_);
v_binderInfo_2430_ = lean_ctor_get_uint8(v_x_2326_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_2326_, 3);
v___x_2431_ = lean_unsigned_to_nat(1024u);
v___x_2451_ = lean_nat_dec_le(v___x_2431_, v_prec_2327_);
if (v___x_2451_ == 0)
{
lean_object* v___x_2452_; 
v___x_2452_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2433_ = v___x_2452_;
goto v___jp_2432_;
}
else
{
lean_object* v___x_2453_; 
v___x_2453_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2433_ = v___x_2453_;
goto v___jp_2432_;
}
v___jp_2432_:
{
lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; uint8_t v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; 
v___x_2434_ = lean_box(1);
v___x_2435_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__20));
v___x_2436_ = l_Lean_Name_reprPrec(v_binderName_2427_, v___x_2431_);
v___x_2437_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2437_, 0, v___x_2435_);
lean_ctor_set(v___x_2437_, 1, v___x_2436_);
v___x_2438_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2438_, 0, v___x_2437_);
lean_ctor_set(v___x_2438_, 1, v___x_2434_);
v___x_2439_ = l_Lean_instReprExpr_repr(v_binderType_2428_, v___x_2431_);
v___x_2440_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2440_, 0, v___x_2438_);
lean_ctor_set(v___x_2440_, 1, v___x_2439_);
v___x_2441_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2441_, 0, v___x_2440_);
lean_ctor_set(v___x_2441_, 1, v___x_2434_);
v___x_2442_ = l_Lean_instReprExpr_repr(v_body_2429_, v___x_2431_);
v___x_2443_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2443_, 0, v___x_2441_);
lean_ctor_set(v___x_2443_, 1, v___x_2442_);
v___x_2444_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2444_, 0, v___x_2443_);
lean_ctor_set(v___x_2444_, 1, v___x_2434_);
v___x_2445_ = l_Lean_instReprBinderInfo_repr(v_binderInfo_2430_, v___x_2431_);
v___x_2446_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2446_, 0, v___x_2444_);
lean_ctor_set(v___x_2446_, 1, v___x_2445_);
lean_inc(v___y_2433_);
v___x_2447_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2447_, 0, v___y_2433_);
lean_ctor_set(v___x_2447_, 1, v___x_2446_);
v___x_2448_ = 0;
v___x_2449_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2449_, 0, v___x_2447_);
lean_ctor_set_uint8(v___x_2449_, sizeof(void*)*1, v___x_2448_);
v___x_2450_ = l_Repr_addAppParen(v___x_2449_, v_prec_2327_);
return v___x_2450_;
}
}
case 7:
{
lean_object* v_binderName_2454_; lean_object* v_binderType_2455_; lean_object* v_body_2456_; uint8_t v_binderInfo_2457_; lean_object* v___x_2458_; lean_object* v___y_2460_; uint8_t v___x_2478_; 
v_binderName_2454_ = lean_ctor_get(v_x_2326_, 0);
lean_inc(v_binderName_2454_);
v_binderType_2455_ = lean_ctor_get(v_x_2326_, 1);
lean_inc_ref(v_binderType_2455_);
v_body_2456_ = lean_ctor_get(v_x_2326_, 2);
lean_inc_ref(v_body_2456_);
v_binderInfo_2457_ = lean_ctor_get_uint8(v_x_2326_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_2326_, 3);
v___x_2458_ = lean_unsigned_to_nat(1024u);
v___x_2478_ = lean_nat_dec_le(v___x_2458_, v_prec_2327_);
if (v___x_2478_ == 0)
{
lean_object* v___x_2479_; 
v___x_2479_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2460_ = v___x_2479_;
goto v___jp_2459_;
}
else
{
lean_object* v___x_2480_; 
v___x_2480_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2460_ = v___x_2480_;
goto v___jp_2459_;
}
v___jp_2459_:
{
lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; uint8_t v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; 
v___x_2461_ = lean_box(1);
v___x_2462_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__23));
v___x_2463_ = l_Lean_Name_reprPrec(v_binderName_2454_, v___x_2458_);
v___x_2464_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2464_, 0, v___x_2462_);
lean_ctor_set(v___x_2464_, 1, v___x_2463_);
v___x_2465_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2465_, 0, v___x_2464_);
lean_ctor_set(v___x_2465_, 1, v___x_2461_);
v___x_2466_ = l_Lean_instReprExpr_repr(v_binderType_2455_, v___x_2458_);
v___x_2467_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2467_, 0, v___x_2465_);
lean_ctor_set(v___x_2467_, 1, v___x_2466_);
v___x_2468_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2468_, 0, v___x_2467_);
lean_ctor_set(v___x_2468_, 1, v___x_2461_);
v___x_2469_ = l_Lean_instReprExpr_repr(v_body_2456_, v___x_2458_);
v___x_2470_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2470_, 0, v___x_2468_);
lean_ctor_set(v___x_2470_, 1, v___x_2469_);
v___x_2471_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2471_, 0, v___x_2470_);
lean_ctor_set(v___x_2471_, 1, v___x_2461_);
v___x_2472_ = l_Lean_instReprBinderInfo_repr(v_binderInfo_2457_, v___x_2458_);
v___x_2473_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2473_, 0, v___x_2471_);
lean_ctor_set(v___x_2473_, 1, v___x_2472_);
lean_inc(v___y_2460_);
v___x_2474_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2474_, 0, v___y_2460_);
lean_ctor_set(v___x_2474_, 1, v___x_2473_);
v___x_2475_ = 0;
v___x_2476_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2476_, 0, v___x_2474_);
lean_ctor_set_uint8(v___x_2476_, sizeof(void*)*1, v___x_2475_);
v___x_2477_ = l_Repr_addAppParen(v___x_2476_, v_prec_2327_);
return v___x_2477_;
}
}
case 8:
{
lean_object* v_declName_2481_; lean_object* v_type_2482_; lean_object* v_value_2483_; lean_object* v_body_2484_; uint8_t v_nondep_2485_; lean_object* v___x_2486_; lean_object* v___y_2488_; uint8_t v___x_2509_; 
v_declName_2481_ = lean_ctor_get(v_x_2326_, 0);
lean_inc(v_declName_2481_);
v_type_2482_ = lean_ctor_get(v_x_2326_, 1);
lean_inc_ref(v_type_2482_);
v_value_2483_ = lean_ctor_get(v_x_2326_, 2);
lean_inc_ref(v_value_2483_);
v_body_2484_ = lean_ctor_get(v_x_2326_, 3);
lean_inc_ref(v_body_2484_);
v_nondep_2485_ = lean_ctor_get_uint8(v_x_2326_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_x_2326_, 4);
v___x_2486_ = lean_unsigned_to_nat(1024u);
v___x_2509_ = lean_nat_dec_le(v___x_2486_, v_prec_2327_);
if (v___x_2509_ == 0)
{
lean_object* v___x_2510_; 
v___x_2510_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2488_ = v___x_2510_;
goto v___jp_2487_;
}
else
{
lean_object* v___x_2511_; 
v___x_2511_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2488_ = v___x_2511_;
goto v___jp_2487_;
}
v___jp_2487_:
{
lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; uint8_t v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; 
v___x_2489_ = lean_box(1);
v___x_2490_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__26));
v___x_2491_ = l_Lean_Name_reprPrec(v_declName_2481_, v___x_2486_);
v___x_2492_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2492_, 0, v___x_2490_);
lean_ctor_set(v___x_2492_, 1, v___x_2491_);
v___x_2493_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2493_, 0, v___x_2492_);
lean_ctor_set(v___x_2493_, 1, v___x_2489_);
v___x_2494_ = l_Lean_instReprExpr_repr(v_type_2482_, v___x_2486_);
v___x_2495_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2495_, 0, v___x_2493_);
lean_ctor_set(v___x_2495_, 1, v___x_2494_);
v___x_2496_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2496_, 0, v___x_2495_);
lean_ctor_set(v___x_2496_, 1, v___x_2489_);
v___x_2497_ = l_Lean_instReprExpr_repr(v_value_2483_, v___x_2486_);
v___x_2498_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2498_, 0, v___x_2496_);
lean_ctor_set(v___x_2498_, 1, v___x_2497_);
v___x_2499_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2499_, 0, v___x_2498_);
lean_ctor_set(v___x_2499_, 1, v___x_2489_);
v___x_2500_ = l_Lean_instReprExpr_repr(v_body_2484_, v___x_2486_);
v___x_2501_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2501_, 0, v___x_2499_);
lean_ctor_set(v___x_2501_, 1, v___x_2500_);
v___x_2502_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2502_, 0, v___x_2501_);
lean_ctor_set(v___x_2502_, 1, v___x_2489_);
v___x_2503_ = l_Bool_repr___redArg(v_nondep_2485_);
v___x_2504_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2504_, 0, v___x_2502_);
lean_ctor_set(v___x_2504_, 1, v___x_2503_);
lean_inc(v___y_2488_);
v___x_2505_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2505_, 0, v___y_2488_);
lean_ctor_set(v___x_2505_, 1, v___x_2504_);
v___x_2506_ = 0;
v___x_2507_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2507_, 0, v___x_2505_);
lean_ctor_set_uint8(v___x_2507_, sizeof(void*)*1, v___x_2506_);
v___x_2508_ = l_Repr_addAppParen(v___x_2507_, v_prec_2327_);
return v___x_2508_;
}
}
case 9:
{
lean_object* v_a_2512_; lean_object* v___y_2514_; lean_object* v___x_2523_; uint8_t v___x_2524_; 
v_a_2512_ = lean_ctor_get(v_x_2326_, 0);
lean_inc_ref(v_a_2512_);
lean_dec_ref_known(v_x_2326_, 1);
v___x_2523_ = lean_unsigned_to_nat(1024u);
v___x_2524_ = lean_nat_dec_le(v___x_2523_, v_prec_2327_);
if (v___x_2524_ == 0)
{
lean_object* v___x_2525_; 
v___x_2525_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2514_ = v___x_2525_;
goto v___jp_2513_;
}
else
{
lean_object* v___x_2526_; 
v___x_2526_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2514_ = v___x_2526_;
goto v___jp_2513_;
}
v___jp_2513_:
{
lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; uint8_t v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; 
v___x_2515_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__29));
v___x_2516_ = lean_unsigned_to_nat(1024u);
v___x_2517_ = l_Lean_instReprLiteral_repr(v_a_2512_, v___x_2516_);
v___x_2518_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2518_, 0, v___x_2515_);
lean_ctor_set(v___x_2518_, 1, v___x_2517_);
lean_inc(v___y_2514_);
v___x_2519_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2519_, 0, v___y_2514_);
lean_ctor_set(v___x_2519_, 1, v___x_2518_);
v___x_2520_ = 0;
v___x_2521_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2521_, 0, v___x_2519_);
lean_ctor_set_uint8(v___x_2521_, sizeof(void*)*1, v___x_2520_);
v___x_2522_ = l_Repr_addAppParen(v___x_2521_, v_prec_2327_);
return v___x_2522_;
}
}
case 10:
{
lean_object* v_data_2527_; lean_object* v_expr_2528_; lean_object* v___x_2529_; lean_object* v___y_2531_; uint8_t v___x_2543_; 
v_data_2527_ = lean_ctor_get(v_x_2326_, 0);
lean_inc(v_data_2527_);
v_expr_2528_ = lean_ctor_get(v_x_2326_, 1);
lean_inc_ref(v_expr_2528_);
lean_dec_ref_known(v_x_2326_, 2);
v___x_2529_ = lean_unsigned_to_nat(1024u);
v___x_2543_ = lean_nat_dec_le(v___x_2529_, v_prec_2327_);
if (v___x_2543_ == 0)
{
lean_object* v___x_2544_; 
v___x_2544_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2531_ = v___x_2544_;
goto v___jp_2530_;
}
else
{
lean_object* v___x_2545_; 
v___x_2545_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2531_ = v___x_2545_;
goto v___jp_2530_;
}
v___jp_2530_:
{
lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; uint8_t v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; 
v___x_2532_ = lean_box(1);
v___x_2533_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__32));
v___x_2534_ = l_Lean_instReprKVMap_repr___redArg(v_data_2527_);
v___x_2535_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2535_, 0, v___x_2533_);
lean_ctor_set(v___x_2535_, 1, v___x_2534_);
v___x_2536_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2536_, 0, v___x_2535_);
lean_ctor_set(v___x_2536_, 1, v___x_2532_);
v___x_2537_ = l_Lean_instReprExpr_repr(v_expr_2528_, v___x_2529_);
v___x_2538_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2538_, 0, v___x_2536_);
lean_ctor_set(v___x_2538_, 1, v___x_2537_);
lean_inc(v___y_2531_);
v___x_2539_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2539_, 0, v___y_2531_);
lean_ctor_set(v___x_2539_, 1, v___x_2538_);
v___x_2540_ = 0;
v___x_2541_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2541_, 0, v___x_2539_);
lean_ctor_set_uint8(v___x_2541_, sizeof(void*)*1, v___x_2540_);
v___x_2542_ = l_Repr_addAppParen(v___x_2541_, v_prec_2327_);
return v___x_2542_;
}
}
case 11:
{
lean_object* v_typeName_2546_; lean_object* v_idx_2547_; lean_object* v_struct_2548_; lean_object* v___x_2549_; lean_object* v___y_2551_; uint8_t v___x_2567_; 
v_typeName_2546_ = lean_ctor_get(v_x_2326_, 0);
lean_inc(v_typeName_2546_);
v_idx_2547_ = lean_ctor_get(v_x_2326_, 1);
lean_inc(v_idx_2547_);
v_struct_2548_ = lean_ctor_get(v_x_2326_, 2);
lean_inc_ref(v_struct_2548_);
lean_dec_ref_known(v_x_2326_, 3);
v___x_2549_ = lean_unsigned_to_nat(1024u);
v___x_2567_ = lean_nat_dec_le(v___x_2549_, v_prec_2327_);
if (v___x_2567_ == 0)
{
lean_object* v___x_2568_; 
v___x_2568_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2551_ = v___x_2568_;
goto v___jp_2550_;
}
else
{
lean_object* v___x_2569_; 
v___x_2569_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2551_ = v___x_2569_;
goto v___jp_2550_;
}
v___jp_2550_:
{
lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; uint8_t v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; 
v___x_2552_ = lean_box(1);
v___x_2553_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__35));
v___x_2554_ = l_Lean_Name_reprPrec(v_typeName_2546_, v___x_2549_);
v___x_2555_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2555_, 0, v___x_2553_);
lean_ctor_set(v___x_2555_, 1, v___x_2554_);
v___x_2556_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2556_, 0, v___x_2555_);
lean_ctor_set(v___x_2556_, 1, v___x_2552_);
v___x_2557_ = l_Nat_reprFast(v_idx_2547_);
lean_dec(v_idx_2547_);
v___x_2558_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2558_, 0, v___x_2557_);
v___x_2559_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2559_, 0, v___x_2556_);
lean_ctor_set(v___x_2559_, 1, v___x_2558_);
v___x_2560_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2560_, 0, v___x_2559_);
lean_ctor_set(v___x_2560_, 1, v___x_2552_);
v___x_2561_ = l_Lean_instReprExpr_repr(v_struct_2548_, v___x_2549_);
v___x_2562_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2562_, 0, v___x_2560_);
lean_ctor_set(v___x_2562_, 1, v___x_2561_);
lean_inc(v___y_2551_);
v___x_2563_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2563_, 0, v___y_2551_);
lean_ctor_set(v___x_2563_, 1, v___x_2562_);
v___x_2564_ = 0;
v___x_2565_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2565_, 0, v___x_2563_);
lean_ctor_set_uint8(v___x_2565_, sizeof(void*)*1, v___x_2564_);
v___x_2566_ = l_Repr_addAppParen(v___x_2565_, v_prec_2327_);
return v___x_2566_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprExpr_repr___boxed(lean_object* v_x_2570_, lean_object* v_prec_2571_){
_start:
{
lean_object* v_res_2572_; 
v_res_2572_ = l_Lean_instReprExpr_repr(v_x_2570_, v_prec_2571_);
lean_dec(v_prec_2571_);
return v_res_2572_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__1(lean_object* v_a_2573_){
_start:
{
lean_object* v___x_2574_; 
v___x_2574_ = lean_nat_to_int(v_a_2573_);
return v___x_2574_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0(lean_object* v_a_2575_, lean_object* v_n_2576_){
_start:
{
lean_object* v___x_2577_; 
v___x_2577_ = l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg(v_a_2575_);
return v___x_2577_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___boxed(lean_object* v_a_2578_, lean_object* v_n_2579_){
_start:
{
lean_object* v_res_2580_; 
v_res_2580_ = l_List_repr___at___00Lean_instReprExpr_repr_spec__0(v_a_2578_, v_n_2579_);
lean_dec(v_n_2579_);
return v_res_2580_;
}
}
static lean_object* _init_l_Lean_instInhabitedExpr___closed__2(void){
_start:
{
lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; 
v___x_2586_ = lean_box(0);
v___x_2587_ = ((lean_object*)(l_Lean_instInhabitedExpr___closed__1));
v___x_2588_ = l_Lean_Expr_const___override(v___x_2587_, v___x_2586_);
return v___x_2588_;
}
}
static lean_object* _init_l_Lean_instInhabitedExpr(void){
_start:
{
lean_object* v___x_2589_; 
v___x_2589_ = lean_obj_once(&l_Lean_instInhabitedExpr___closed__2, &l_Lean_instInhabitedExpr___closed__2_once, _init_l_Lean_instInhabitedExpr___closed__2);
return v___x_2589_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorName(lean_object* v_x_2602_){
_start:
{
switch(lean_ptr_tag(v_x_2602_))
{
case 0:
{
lean_object* v___x_2603_; 
v___x_2603_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__0));
return v___x_2603_;
}
case 1:
{
lean_object* v___x_2604_; 
v___x_2604_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__1));
return v___x_2604_;
}
case 2:
{
lean_object* v___x_2605_; 
v___x_2605_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__2));
return v___x_2605_;
}
case 3:
{
lean_object* v___x_2606_; 
v___x_2606_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__3));
return v___x_2606_;
}
case 4:
{
lean_object* v___x_2607_; 
v___x_2607_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__4));
return v___x_2607_;
}
case 5:
{
lean_object* v___x_2608_; 
v___x_2608_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__5));
return v___x_2608_;
}
case 6:
{
lean_object* v___x_2609_; 
v___x_2609_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__6));
return v___x_2609_;
}
case 7:
{
lean_object* v___x_2610_; 
v___x_2610_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__7));
return v___x_2610_;
}
case 8:
{
lean_object* v___x_2611_; 
v___x_2611_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__8));
return v___x_2611_;
}
case 9:
{
lean_object* v___x_2612_; 
v___x_2612_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__9));
return v___x_2612_;
}
case 10:
{
lean_object* v___x_2613_; 
v___x_2613_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__10));
return v___x_2613_;
}
case 11:
{
lean_object* v___x_2614_; 
v___x_2614_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__11));
return v___x_2614_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorName___boxed(lean_object* v_x_2615_){
_start:
{
lean_object* v_res_2616_; 
v_res_2616_ = l_Lean_Expr_ctorName(v_x_2615_);
lean_dec_ref(v_x_2615_);
return v_res_2616_;
}
}
LEAN_EXPORT uint64_t l_Lean_Expr_hash(lean_object* v_e_2617_){
_start:
{
uint64_t v___x_2618_; uint32_t v___x_2619_; uint64_t v___x_2620_; 
v___x_2618_ = lean_expr_data(v_e_2617_);
v___x_2619_ = lean_uint64_to_uint32(v___x_2618_);
v___x_2620_ = lean_uint32_to_uint64(v___x_2619_);
return v___x_2620_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hash___boxed(lean_object* v_e_2621_){
_start:
{
uint64_t v_res_2622_; lean_object* v_r_2623_; 
v_res_2622_ = l_Lean_Expr_hash(v_e_2621_);
lean_dec_ref(v_e_2621_);
v_r_2623_ = lean_box_uint64(v_res_2622_);
return v_r_2623_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasFVar(lean_object* v_e_2626_){
_start:
{
uint64_t v___x_2627_; uint8_t v___x_2628_; 
v___x_2627_ = lean_expr_data(v_e_2626_);
v___x_2628_ = l_Lean_Expr_Data_hasFVar(v___x_2627_);
return v___x_2628_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasFVar___boxed(lean_object* v_e_2629_){
_start:
{
uint8_t v_res_2630_; lean_object* v_r_2631_; 
v_res_2630_ = l_Lean_Expr_hasFVar(v_e_2629_);
lean_dec_ref(v_e_2629_);
v_r_2631_ = lean_box(v_res_2630_);
return v_r_2631_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasExprMVar(lean_object* v_e_2632_){
_start:
{
uint64_t v___x_2633_; uint8_t v___x_2634_; 
v___x_2633_ = lean_expr_data(v_e_2632_);
v___x_2634_ = l_Lean_Expr_Data_hasExprMVar(v___x_2633_);
return v___x_2634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasExprMVar___boxed(lean_object* v_e_2635_){
_start:
{
uint8_t v_res_2636_; lean_object* v_r_2637_; 
v_res_2636_ = l_Lean_Expr_hasExprMVar(v_e_2635_);
lean_dec_ref(v_e_2635_);
v_r_2637_ = lean_box(v_res_2636_);
return v_r_2637_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasLevelMVar(lean_object* v_e_2638_){
_start:
{
uint64_t v___x_2639_; uint8_t v___x_2640_; 
v___x_2639_ = lean_expr_data(v_e_2638_);
v___x_2640_ = l_Lean_Expr_Data_hasLevelMVar(v___x_2639_);
return v___x_2640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelMVar___boxed(lean_object* v_e_2641_){
_start:
{
uint8_t v_res_2642_; lean_object* v_r_2643_; 
v_res_2642_ = l_Lean_Expr_hasLevelMVar(v_e_2641_);
lean_dec_ref(v_e_2641_);
v_r_2643_ = lean_box(v_res_2642_);
return v_r_2643_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasMVar(lean_object* v_e_2644_){
_start:
{
uint64_t v_d_2645_; uint8_t v___x_2646_; 
v_d_2645_ = lean_expr_data(v_e_2644_);
v___x_2646_ = l_Lean_Expr_Data_hasExprMVar(v_d_2645_);
if (v___x_2646_ == 0)
{
uint8_t v___x_2647_; 
v___x_2647_ = l_Lean_Expr_Data_hasLevelMVar(v_d_2645_);
return v___x_2647_;
}
else
{
return v___x_2646_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasMVar___boxed(lean_object* v_e_2648_){
_start:
{
uint8_t v_res_2649_; lean_object* v_r_2650_; 
v_res_2649_ = l_Lean_Expr_hasMVar(v_e_2648_);
lean_dec_ref(v_e_2648_);
v_r_2650_ = lean_box(v_res_2649_);
return v_r_2650_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasLevelParam(lean_object* v_e_2651_){
_start:
{
uint64_t v___x_2652_; uint8_t v___x_2653_; 
v___x_2652_ = lean_expr_data(v_e_2651_);
v___x_2653_ = l_Lean_Expr_Data_hasLevelParam(v___x_2652_);
return v___x_2653_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelParam___boxed(lean_object* v_e_2654_){
_start:
{
uint8_t v_res_2655_; lean_object* v_r_2656_; 
v_res_2655_ = l_Lean_Expr_hasLevelParam(v_e_2654_);
lean_dec_ref(v_e_2654_);
v_r_2656_ = lean_box(v_res_2655_);
return v_r_2656_;
}
}
LEAN_EXPORT uint32_t l_Lean_Expr_approxDepth(lean_object* v_e_2657_){
_start:
{
uint64_t v___x_2658_; uint8_t v___x_2659_; uint32_t v___x_2660_; 
v___x_2658_ = lean_expr_data(v_e_2657_);
v___x_2659_ = l_Lean_Expr_Data_approxDepth(v___x_2658_);
v___x_2660_ = lean_uint8_to_uint32(v___x_2659_);
return v___x_2660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_approxDepth___boxed(lean_object* v_e_2661_){
_start:
{
uint32_t v_res_2662_; lean_object* v_r_2663_; 
v_res_2662_ = l_Lean_Expr_approxDepth(v_e_2661_);
lean_dec_ref(v_e_2661_);
v_r_2663_ = lean_box_uint32(v_res_2662_);
return v_r_2663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarRange(lean_object* v_e_2664_){
_start:
{
uint64_t v___x_2665_; uint32_t v___x_2666_; lean_object* v___x_2667_; 
v___x_2665_ = lean_expr_data(v_e_2664_);
v___x_2666_ = l_Lean_Expr_Data_looseBVarRange(v___x_2665_);
v___x_2667_ = lean_uint32_to_nat(v___x_2666_);
return v___x_2667_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarRange___boxed(lean_object* v_e_2668_){
_start:
{
lean_object* v_res_2669_; 
v_res_2669_ = l_Lean_Expr_looseBVarRange(v_e_2668_);
lean_dec_ref(v_e_2668_);
return v_res_2669_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_binderInfo(lean_object* v_e_2670_){
_start:
{
switch(lean_ptr_tag(v_e_2670_))
{
case 7:
{
uint8_t v_binderInfo_2671_; 
v_binderInfo_2671_ = lean_ctor_get_uint8(v_e_2670_, sizeof(void*)*3 + 8);
return v_binderInfo_2671_;
}
case 6:
{
uint8_t v_binderInfo_2672_; 
v_binderInfo_2672_ = lean_ctor_get_uint8(v_e_2670_, sizeof(void*)*3 + 8);
return v_binderInfo_2672_;
}
default: 
{
uint8_t v___x_2673_; 
v___x_2673_ = 0;
return v___x_2673_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_binderInfo___boxed(lean_object* v_e_2674_){
_start:
{
uint8_t v_res_2675_; lean_object* v_r_2676_; 
v_res_2675_ = l_Lean_Expr_binderInfo(v_e_2674_);
lean_dec_ref(v_e_2674_);
v_r_2676_ = lean_box(v_res_2675_);
return v_r_2676_;
}
}
LEAN_EXPORT uint64_t lean_expr_hash(lean_object* v_a_2677_){
_start:
{
uint64_t v___x_2678_; 
v___x_2678_ = l_Lean_Expr_hash(v_a_2677_);
lean_dec_ref(v_a_2677_);
return v___x_2678_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hashEx___boxed(lean_object* v_a_2679_){
_start:
{
uint64_t v_res_2680_; lean_object* v_r_2681_; 
v_res_2680_ = lean_expr_hash(v_a_2679_);
v_r_2681_ = lean_box_uint64(v_res_2680_);
return v_r_2681_;
}
}
LEAN_EXPORT uint8_t lean_expr_has_fvar(lean_object* v_e_2682_){
_start:
{
uint8_t v___x_2683_; 
v___x_2683_ = l_Lean_Expr_hasFVar(v_e_2682_);
lean_dec_ref(v_e_2682_);
return v___x_2683_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasFVarEx___boxed(lean_object* v_e_2684_){
_start:
{
uint8_t v_res_2685_; lean_object* v_r_2686_; 
v_res_2685_ = lean_expr_has_fvar(v_e_2684_);
v_r_2686_ = lean_box(v_res_2685_);
return v_r_2686_;
}
}
LEAN_EXPORT uint8_t lean_expr_has_expr_mvar(lean_object* v_e_2687_){
_start:
{
uint8_t v___x_2688_; 
v___x_2688_ = l_Lean_Expr_hasExprMVar(v_e_2687_);
lean_dec_ref(v_e_2687_);
return v___x_2688_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasExprMVarEx___boxed(lean_object* v_e_2689_){
_start:
{
uint8_t v_res_2690_; lean_object* v_r_2691_; 
v_res_2690_ = lean_expr_has_expr_mvar(v_e_2689_);
v_r_2691_ = lean_box(v_res_2690_);
return v_r_2691_;
}
}
LEAN_EXPORT uint8_t lean_expr_has_level_mvar(lean_object* v_e_2692_){
_start:
{
uint8_t v___x_2693_; 
v___x_2693_ = l_Lean_Expr_hasLevelMVar(v_e_2692_);
lean_dec_ref(v_e_2692_);
return v___x_2693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelMVarEx___boxed(lean_object* v_e_2694_){
_start:
{
uint8_t v_res_2695_; lean_object* v_r_2696_; 
v_res_2695_ = lean_expr_has_level_mvar(v_e_2694_);
v_r_2696_ = lean_box(v_res_2695_);
return v_r_2696_;
}
}
LEAN_EXPORT uint8_t lean_expr_has_level_param(lean_object* v_e_2697_){
_start:
{
uint8_t v___x_2698_; 
v___x_2698_ = l_Lean_Expr_hasLevelParam(v_e_2697_);
lean_dec_ref(v_e_2697_);
return v___x_2698_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelParamEx___boxed(lean_object* v_e_2699_){
_start:
{
uint8_t v_res_2700_; lean_object* v_r_2701_; 
v_res_2700_ = lean_expr_has_level_param(v_e_2699_);
v_r_2701_ = lean_box(v_res_2700_);
return v_r_2701_;
}
}
LEAN_EXPORT uint32_t lean_expr_loose_bvar_range(lean_object* v_e_2702_){
_start:
{
uint64_t v___x_2703_; uint32_t v___x_2704_; 
v___x_2703_ = lean_expr_data(v_e_2702_);
lean_dec_ref(v_e_2702_);
v___x_2704_ = l_Lean_Expr_Data_looseBVarRange(v___x_2703_);
return v___x_2704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarRangeEx___boxed(lean_object* v_e_2705_){
_start:
{
uint32_t v_res_2706_; lean_object* v_r_2707_; 
v_res_2706_ = lean_expr_loose_bvar_range(v_e_2705_);
v_r_2707_ = lean_box_uint32(v_res_2706_);
return v_r_2707_;
}
}
LEAN_EXPORT uint8_t lean_expr_binder_info(lean_object* v_e_2708_){
_start:
{
uint8_t v___x_2709_; 
v___x_2709_ = l_Lean_Expr_binderInfo(v_e_2708_);
lean_dec_ref(v_e_2708_);
return v___x_2709_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_binderInfoEx___boxed(lean_object* v_e_2710_){
_start:
{
uint8_t v_res_2711_; lean_object* v_r_2712_; 
v_res_2711_ = lean_expr_binder_info(v_e_2710_);
v_r_2712_ = lean_box(v_res_2711_);
return v_r_2712_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkConst(lean_object* v_declName_2713_, lean_object* v_us_2714_){
_start:
{
lean_object* v___x_2715_; 
v___x_2715_ = l_Lean_Expr_const___override(v_declName_2713_, v_us_2714_);
return v___x_2715_;
}
}
static lean_object* _init_l_Lean_Literal_type___closed__2(void){
_start:
{
lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; 
v___x_2719_ = lean_box(0);
v___x_2720_ = ((lean_object*)(l_Lean_Literal_type___closed__1));
v___x_2721_ = l_Lean_Expr_const___override(v___x_2720_, v___x_2719_);
return v___x_2721_;
}
}
static lean_object* _init_l_Lean_Literal_type___closed__5(void){
_start:
{
lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; 
v___x_2725_ = lean_box(0);
v___x_2726_ = ((lean_object*)(l_Lean_Literal_type___closed__4));
v___x_2727_ = l_Lean_Expr_const___override(v___x_2726_, v___x_2725_);
return v___x_2727_;
}
}
static lean_object* _init_l_Lean_Literal_type___closed__8(void){
_start:
{
lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; 
v___x_2731_ = lean_box(0);
v___x_2732_ = ((lean_object*)(l_Lean_Literal_type___closed__7));
v___x_2733_ = l_Lean_Expr_const___override(v___x_2732_, v___x_2731_);
return v___x_2733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_type(lean_object* v_x_2734_){
_start:
{
switch(lean_ptr_tag(v_x_2734_))
{
case 0:
{
lean_object* v___x_2735_; 
v___x_2735_ = lean_obj_once(&l_Lean_Literal_type___closed__2, &l_Lean_Literal_type___closed__2_once, _init_l_Lean_Literal_type___closed__2);
return v___x_2735_;
}
case 1:
{
lean_object* v___x_2736_; 
v___x_2736_ = lean_obj_once(&l_Lean_Literal_type___closed__5, &l_Lean_Literal_type___closed__5_once, _init_l_Lean_Literal_type___closed__5);
return v___x_2736_;
}
case 2:
{
lean_object* v___x_2737_; 
v___x_2737_ = lean_obj_once(&l_Lean_Literal_type___closed__8, &l_Lean_Literal_type___closed__8_once, _init_l_Lean_Literal_type___closed__8);
return v___x_2737_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_type___boxed(lean_object* v_x_2738_){
_start:
{
lean_object* v_res_2739_; 
v_res_2739_ = l_Lean_Literal_type(v_x_2738_);
lean_dec_ref(v_x_2738_);
return v_res_2739_;
}
}
LEAN_EXPORT lean_object* lean_lit_type(lean_object* v_a_2740_){
_start:
{
lean_object* v___x_2741_; 
v___x_2741_ = l_Lean_Literal_type(v_a_2740_);
return v___x_2741_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_typeEx___boxed(lean_object* v_a_2742_){
_start:
{
lean_object* v_res_2743_; 
v_res_2743_ = lean_lit_type(v_a_2742_);
lean_dec_ref(v_a_2742_);
return v_res_2743_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkBVar(lean_object* v_idx_2744_){
_start:
{
lean_object* v___x_2745_; 
v___x_2745_ = l_Lean_Expr_bvar___override(v_idx_2744_);
return v___x_2745_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSort(lean_object* v_u_2746_){
_start:
{
lean_object* v___x_2747_; 
v___x_2747_ = l_Lean_Expr_sort___override(v_u_2746_);
return v___x_2747_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFVar(lean_object* v_fvarId_2748_){
_start:
{
lean_object* v___x_2749_; 
v___x_2749_ = l_Lean_Expr_fvar___override(v_fvarId_2748_);
return v___x_2749_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMVar(lean_object* v_mvarId_2750_){
_start:
{
lean_object* v___x_2751_; 
v___x_2751_ = l_Lean_Expr_mvar___override(v_mvarId_2750_);
return v___x_2751_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMData(lean_object* v_m_2752_, lean_object* v_e_2753_){
_start:
{
lean_object* v___x_2754_; 
v___x_2754_ = l_Lean_Expr_mdata___override(v_m_2752_, v_e_2753_);
return v___x_2754_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkProj(lean_object* v_structName_2755_, lean_object* v_idx_2756_, lean_object* v_struct_2757_){
_start:
{
lean_object* v___x_2758_; 
v___x_2758_ = l_Lean_Expr_proj___override(v_structName_2755_, v_idx_2756_, v_struct_2757_);
return v___x_2758_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp(lean_object* v_f_2759_, lean_object* v_a_2760_){
_start:
{
lean_object* v___x_2761_; 
v___x_2761_ = l_Lean_Expr_app___override(v_f_2759_, v_a_2760_);
return v___x_2761_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLambda(lean_object* v_x_2762_, uint8_t v_bi_2763_, lean_object* v_t_2764_, lean_object* v_b_2765_){
_start:
{
lean_object* v___x_2766_; 
v___x_2766_ = l_Lean_Expr_lam___override(v_x_2762_, v_t_2764_, v_b_2765_, v_bi_2763_);
return v___x_2766_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLambda___boxed(lean_object* v_x_2767_, lean_object* v_bi_2768_, lean_object* v_t_2769_, lean_object* v_b_2770_){
_start:
{
uint8_t v_bi_boxed_2771_; lean_object* v_res_2772_; 
v_bi_boxed_2771_ = lean_unbox(v_bi_2768_);
v_res_2772_ = l_Lean_mkLambda(v_x_2767_, v_bi_boxed_2771_, v_t_2769_, v_b_2770_);
return v_res_2772_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkForall(lean_object* v_x_2773_, uint8_t v_bi_2774_, lean_object* v_t_2775_, lean_object* v_b_2776_){
_start:
{
lean_object* v___x_2777_; 
v___x_2777_ = l_Lean_Expr_forallE___override(v_x_2773_, v_t_2775_, v_b_2776_, v_bi_2774_);
return v___x_2777_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkForall___boxed(lean_object* v_x_2778_, lean_object* v_bi_2779_, lean_object* v_t_2780_, lean_object* v_b_2781_){
_start:
{
uint8_t v_bi_boxed_2782_; lean_object* v_res_2783_; 
v_bi_boxed_2782_ = lean_unbox(v_bi_2779_);
v_res_2783_ = l_Lean_mkForall(v_x_2778_, v_bi_boxed_2782_, v_t_2780_, v_b_2781_);
return v_res_2783_;
}
}
static lean_object* _init_l_Lean_mkSimpleThunkType___closed__4(void){
_start:
{
lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; 
v___x_2790_ = lean_box(0);
v___x_2791_ = ((lean_object*)(l_Lean_mkSimpleThunkType___closed__3));
v___x_2792_ = l_Lean_Expr_const___override(v___x_2791_, v___x_2790_);
return v___x_2792_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSimpleThunkType(lean_object* v_type_2793_){
_start:
{
lean_object* v___x_2794_; uint8_t v___x_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; 
v___x_2794_ = ((lean_object*)(l_Lean_mkSimpleThunkType___closed__1));
v___x_2795_ = 0;
v___x_2796_ = lean_obj_once(&l_Lean_mkSimpleThunkType___closed__4, &l_Lean_mkSimpleThunkType___closed__4_once, _init_l_Lean_mkSimpleThunkType___closed__4);
v___x_2797_ = l_Lean_Expr_forallE___override(v___x_2794_, v___x_2796_, v_type_2793_, v___x_2795_);
return v___x_2797_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSimpleThunk(lean_object* v_type_2798_){
_start:
{
lean_object* v___x_2799_; uint8_t v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; 
v___x_2799_ = ((lean_object*)(l_Lean_mkSimpleThunkType___closed__1));
v___x_2800_ = 0;
v___x_2801_ = lean_obj_once(&l_Lean_mkSimpleThunkType___closed__4, &l_Lean_mkSimpleThunkType___closed__4_once, _init_l_Lean_mkSimpleThunkType___closed__4);
v___x_2802_ = l_Lean_Expr_lam___override(v___x_2799_, v___x_2801_, v_type_2798_, v___x_2800_);
return v___x_2802_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLet(lean_object* v_x_2803_, lean_object* v_t_2804_, lean_object* v_v_2805_, lean_object* v_b_2806_, uint8_t v_nondep_2807_){
_start:
{
lean_object* v___x_2808_; 
v___x_2808_ = l_Lean_Expr_letE___override(v_x_2803_, v_t_2804_, v_v_2805_, v_b_2806_, v_nondep_2807_);
return v___x_2808_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLet___boxed(lean_object* v_x_2809_, lean_object* v_t_2810_, lean_object* v_v_2811_, lean_object* v_b_2812_, lean_object* v_nondep_2813_){
_start:
{
uint8_t v_nondep_boxed_2814_; lean_object* v_res_2815_; 
v_nondep_boxed_2814_ = lean_unbox(v_nondep_2813_);
v_res_2815_ = l_Lean_mkLet(v_x_2809_, v_t_2810_, v_v_2811_, v_b_2812_, v_nondep_boxed_2814_);
return v_res_2815_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkHave(lean_object* v_x_2816_, lean_object* v_t_2817_, lean_object* v_v_2818_, lean_object* v_b_2819_){
_start:
{
uint8_t v___x_2820_; lean_object* v___x_2821_; 
v___x_2820_ = 1;
v___x_2821_ = l_Lean_Expr_letE___override(v_x_2816_, v_t_2817_, v_v_2818_, v_b_2819_, v___x_2820_);
return v___x_2821_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppB(lean_object* v_f_2822_, lean_object* v_a_2823_, lean_object* v_b_2824_){
_start:
{
lean_object* v___x_2825_; lean_object* v___x_2826_; 
v___x_2825_ = l_Lean_Expr_app___override(v_f_2822_, v_a_2823_);
v___x_2826_ = l_Lean_Expr_app___override(v___x_2825_, v_b_2824_);
return v___x_2826_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp2(lean_object* v_f_2827_, lean_object* v_a_2828_, lean_object* v_b_2829_){
_start:
{
lean_object* v___x_2830_; 
v___x_2830_ = l_Lean_mkAppB(v_f_2827_, v_a_2828_, v_b_2829_);
return v___x_2830_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp3(lean_object* v_f_2831_, lean_object* v_a_2832_, lean_object* v_b_2833_, lean_object* v_c_2834_){
_start:
{
lean_object* v___x_2835_; lean_object* v___x_2836_; 
v___x_2835_ = l_Lean_mkAppB(v_f_2831_, v_a_2832_, v_b_2833_);
v___x_2836_ = l_Lean_Expr_app___override(v___x_2835_, v_c_2834_);
return v___x_2836_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp4(lean_object* v_f_2837_, lean_object* v_a_2838_, lean_object* v_b_2839_, lean_object* v_c_2840_, lean_object* v_d_2841_){
_start:
{
lean_object* v___x_2842_; lean_object* v___x_2843_; 
v___x_2842_ = l_Lean_mkAppB(v_f_2837_, v_a_2838_, v_b_2839_);
v___x_2843_ = l_Lean_mkAppB(v___x_2842_, v_c_2840_, v_d_2841_);
return v___x_2843_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp5(lean_object* v_f_2844_, lean_object* v_a_2845_, lean_object* v_b_2846_, lean_object* v_c_2847_, lean_object* v_d_2848_, lean_object* v_e_2849_){
_start:
{
lean_object* v___x_2850_; lean_object* v___x_2851_; 
v___x_2850_ = l_Lean_mkApp4(v_f_2844_, v_a_2845_, v_b_2846_, v_c_2847_, v_d_2848_);
v___x_2851_ = l_Lean_Expr_app___override(v___x_2850_, v_e_2849_);
return v___x_2851_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp6(lean_object* v_f_2852_, lean_object* v_a_2853_, lean_object* v_b_2854_, lean_object* v_c_2855_, lean_object* v_d_2856_, lean_object* v_e_u2081_2857_, lean_object* v_e_u2082_2858_){
_start:
{
lean_object* v___x_2859_; lean_object* v___x_2860_; 
v___x_2859_ = l_Lean_mkApp4(v_f_2852_, v_a_2853_, v_b_2854_, v_c_2855_, v_d_2856_);
v___x_2860_ = l_Lean_mkAppB(v___x_2859_, v_e_u2081_2857_, v_e_u2082_2858_);
return v___x_2860_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp7(lean_object* v_f_2861_, lean_object* v_a_2862_, lean_object* v_b_2863_, lean_object* v_c_2864_, lean_object* v_d_2865_, lean_object* v_e_u2081_2866_, lean_object* v_e_u2082_2867_, lean_object* v_e_u2083_2868_){
_start:
{
lean_object* v___x_2869_; lean_object* v___x_2870_; 
v___x_2869_ = l_Lean_mkApp4(v_f_2861_, v_a_2862_, v_b_2863_, v_c_2864_, v_d_2865_);
v___x_2870_ = l_Lean_mkApp3(v___x_2869_, v_e_u2081_2866_, v_e_u2082_2867_, v_e_u2083_2868_);
return v___x_2870_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp8(lean_object* v_f_2871_, lean_object* v_a_2872_, lean_object* v_b_2873_, lean_object* v_c_2874_, lean_object* v_d_2875_, lean_object* v_e_u2081_2876_, lean_object* v_e_u2082_2877_, lean_object* v_e_u2083_2878_, lean_object* v_e_u2084_2879_){
_start:
{
lean_object* v___x_2880_; lean_object* v___x_2881_; 
v___x_2880_ = l_Lean_mkApp4(v_f_2871_, v_a_2872_, v_b_2873_, v_c_2874_, v_d_2875_);
v___x_2881_ = l_Lean_mkApp4(v___x_2880_, v_e_u2081_2876_, v_e_u2082_2877_, v_e_u2083_2878_, v_e_u2084_2879_);
return v___x_2881_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp9(lean_object* v_f_2882_, lean_object* v_a_2883_, lean_object* v_b_2884_, lean_object* v_c_2885_, lean_object* v_d_2886_, lean_object* v_e_u2081_2887_, lean_object* v_e_u2082_2888_, lean_object* v_e_u2083_2889_, lean_object* v_e_u2084_2890_, lean_object* v_e_u2085_2891_){
_start:
{
lean_object* v___x_2892_; lean_object* v___x_2893_; 
v___x_2892_ = l_Lean_mkApp4(v_f_2882_, v_a_2883_, v_b_2884_, v_c_2885_, v_d_2886_);
v___x_2893_ = l_Lean_mkApp5(v___x_2892_, v_e_u2081_2887_, v_e_u2082_2888_, v_e_u2083_2889_, v_e_u2084_2890_, v_e_u2085_2891_);
return v___x_2893_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp10(lean_object* v_f_2894_, lean_object* v_a_2895_, lean_object* v_b_2896_, lean_object* v_c_2897_, lean_object* v_d_2898_, lean_object* v_e_u2081_2899_, lean_object* v_e_u2082_2900_, lean_object* v_e_u2083_2901_, lean_object* v_e_u2084_2902_, lean_object* v_e_u2085_2903_, lean_object* v_e_u2086_2904_){
_start:
{
lean_object* v___x_2905_; lean_object* v___x_2906_; 
v___x_2905_ = l_Lean_mkApp4(v_f_2894_, v_a_2895_, v_b_2896_, v_c_2897_, v_d_2898_);
v___x_2906_ = l_Lean_mkApp6(v___x_2905_, v_e_u2081_2899_, v_e_u2082_2900_, v_e_u2083_2901_, v_e_u2084_2902_, v_e_u2085_2903_, v_e_u2086_2904_);
return v___x_2906_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLit(lean_object* v_l_2907_){
_start:
{
lean_object* v___x_2908_; 
v___x_2908_ = l_Lean_Expr_lit___override(v_l_2907_);
return v___x_2908_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkRawNatLit(lean_object* v_n_2909_){
_start:
{
lean_object* v___x_2910_; lean_object* v___x_2911_; 
v___x_2910_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2910_, 0, v_n_2909_);
v___x_2911_ = l_Lean_Expr_lit___override(v___x_2910_);
return v___x_2911_;
}
}
static lean_object* _init_l_Lean_mkInstOfNatNat___closed__2(void){
_start:
{
lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; 
v___x_2915_ = lean_box(0);
v___x_2916_ = ((lean_object*)(l_Lean_mkInstOfNatNat___closed__1));
v___x_2917_ = l_Lean_Expr_const___override(v___x_2916_, v___x_2915_);
return v___x_2917_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkInstOfNatNat(lean_object* v_n_2918_){
_start:
{
lean_object* v___x_2919_; lean_object* v___x_2920_; 
v___x_2919_ = lean_obj_once(&l_Lean_mkInstOfNatNat___closed__2, &l_Lean_mkInstOfNatNat___closed__2_once, _init_l_Lean_mkInstOfNatNat___closed__2);
v___x_2920_ = l_Lean_Expr_app___override(v___x_2919_, v_n_2918_);
return v___x_2920_;
}
}
static lean_object* _init_l_Lean_mkNatLitCore___closed__4(void){
_start:
{
lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; 
v___x_2929_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_2930_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__2));
v___x_2931_ = l_Lean_Expr_const___override(v___x_2930_, v___x_2929_);
return v___x_2931_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatLitCore(lean_object* v_n_2932_){
_start:
{
lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; 
v___x_2933_ = lean_obj_once(&l_Lean_mkNatLitCore___closed__4, &l_Lean_mkNatLitCore___closed__4_once, _init_l_Lean_mkNatLitCore___closed__4);
v___x_2934_ = lean_obj_once(&l_Lean_Literal_type___closed__2, &l_Lean_Literal_type___closed__2_once, _init_l_Lean_Literal_type___closed__2);
lean_inc_ref(v_n_2932_);
v___x_2935_ = l_Lean_mkInstOfNatNat(v_n_2932_);
v___x_2936_ = l_Lean_mkApp3(v___x_2933_, v___x_2934_, v_n_2932_, v___x_2935_);
return v___x_2936_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatLit(lean_object* v_n_2937_){
_start:
{
lean_object* v___x_2938_; lean_object* v___x_2939_; 
v___x_2938_ = l_Lean_mkRawNatLit(v_n_2937_);
v___x_2939_ = l_Lean_mkNatLitCore(v___x_2938_);
return v___x_2939_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkStrLit(lean_object* v_s_2940_){
_start:
{
lean_object* v___x_2941_; lean_object* v___x_2942_; 
v___x_2941_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2941_, 0, v_s_2940_);
v___x_2942_ = l_Lean_Expr_lit___override(v___x_2941_);
return v___x_2942_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_bvar(lean_object* v_idx_2943_){
_start:
{
lean_object* v___x_2944_; 
v___x_2944_ = l_Lean_Expr_bvar___override(v_idx_2943_);
return v___x_2944_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_fvar(lean_object* v_fvarId_2945_){
_start:
{
lean_object* v___x_2946_; 
v___x_2946_ = l_Lean_Expr_fvar___override(v_fvarId_2945_);
return v___x_2946_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_sort(lean_object* v_u_2947_){
_start:
{
lean_object* v___x_2948_; 
v___x_2948_ = l_Lean_Expr_sort___override(v_u_2947_);
return v___x_2948_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_const(lean_object* v_c_2949_, lean_object* v_lvls_2950_){
_start:
{
lean_object* v___x_2951_; 
v___x_2951_ = l_Lean_Expr_const___override(v_c_2949_, v_lvls_2950_);
return v___x_2951_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_app(lean_object* v_f_2952_, lean_object* v_a_2953_){
_start:
{
lean_object* v___x_2954_; 
v___x_2954_ = l_Lean_Expr_app___override(v_f_2952_, v_a_2953_);
return v___x_2954_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_lambda(lean_object* v_n_2955_, lean_object* v_d_2956_, lean_object* v_b_2957_, uint8_t v_bi_2958_){
_start:
{
lean_object* v___x_2959_; 
v___x_2959_ = l_Lean_Expr_lam___override(v_n_2955_, v_d_2956_, v_b_2957_, v_bi_2958_);
return v___x_2959_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLambdaEx___boxed(lean_object* v_n_2960_, lean_object* v_d_2961_, lean_object* v_b_2962_, lean_object* v_bi_2963_){
_start:
{
uint8_t v_bi_boxed_2964_; lean_object* v_res_2965_; 
v_bi_boxed_2964_ = lean_unbox(v_bi_2963_);
v_res_2965_ = lean_expr_mk_lambda(v_n_2960_, v_d_2961_, v_b_2962_, v_bi_boxed_2964_);
return v_res_2965_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_forall(lean_object* v_n_2966_, lean_object* v_d_2967_, lean_object* v_b_2968_, uint8_t v_bi_2969_){
_start:
{
lean_object* v___x_2970_; 
v___x_2970_ = l_Lean_Expr_forallE___override(v_n_2966_, v_d_2967_, v_b_2968_, v_bi_2969_);
return v___x_2970_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkForallEx___boxed(lean_object* v_n_2971_, lean_object* v_d_2972_, lean_object* v_b_2973_, lean_object* v_bi_2974_){
_start:
{
uint8_t v_bi_boxed_2975_; lean_object* v_res_2976_; 
v_bi_boxed_2975_ = lean_unbox(v_bi_2974_);
v_res_2976_ = lean_expr_mk_forall(v_n_2971_, v_d_2972_, v_b_2973_, v_bi_boxed_2975_);
return v_res_2976_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_let(lean_object* v_n_2977_, lean_object* v_t_2978_, lean_object* v_v_2979_, lean_object* v_b_2980_, uint8_t v_nondep_2981_){
_start:
{
lean_object* v___x_2982_; 
v___x_2982_ = l_Lean_Expr_letE___override(v_n_2977_, v_t_2978_, v_v_2979_, v_b_2980_, v_nondep_2981_);
return v___x_2982_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLetEx___boxed(lean_object* v_n_2983_, lean_object* v_t_2984_, lean_object* v_v_2985_, lean_object* v_b_2986_, lean_object* v_nondep_2987_){
_start:
{
uint8_t v_nondep_boxed_2988_; lean_object* v_res_2989_; 
v_nondep_boxed_2988_ = lean_unbox(v_nondep_2987_);
v_res_2989_ = lean_expr_mk_let(v_n_2983_, v_t_2984_, v_v_2985_, v_b_2986_, v_nondep_boxed_2988_);
return v_res_2989_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_lit(lean_object* v_l_2990_){
_start:
{
lean_object* v___x_2991_; 
v___x_2991_ = l_Lean_Expr_lit___override(v_l_2990_);
return v___x_2991_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_mdata(lean_object* v_m_2992_, lean_object* v_e_2993_){
_start:
{
lean_object* v___x_2994_; 
v___x_2994_ = l_Lean_Expr_mdata___override(v_m_2992_, v_e_2993_);
return v___x_2994_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_proj(lean_object* v_structName_2995_, lean_object* v_idx_2996_, lean_object* v_struct_2997_){
_start:
{
lean_object* v___x_2998_; 
v___x_2998_ = l_Lean_Expr_proj___override(v_structName_2995_, v_idx_2996_, v_struct_2997_);
return v___x_2998_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0(lean_object* v_as_2999_, size_t v_i_3000_, size_t v_stop_3001_, lean_object* v_b_3002_){
_start:
{
uint8_t v___x_3003_; 
v___x_3003_ = lean_usize_dec_eq(v_i_3000_, v_stop_3001_);
if (v___x_3003_ == 0)
{
lean_object* v___x_3004_; lean_object* v___x_3005_; size_t v___x_3006_; size_t v___x_3007_; 
v___x_3004_ = lean_array_uget_borrowed(v_as_2999_, v_i_3000_);
lean_inc(v___x_3004_);
v___x_3005_ = l_Lean_Expr_app___override(v_b_3002_, v___x_3004_);
v___x_3006_ = ((size_t)1ULL);
v___x_3007_ = lean_usize_add(v_i_3000_, v___x_3006_);
v_i_3000_ = v___x_3007_;
v_b_3002_ = v___x_3005_;
goto _start;
}
else
{
return v_b_3002_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0___boxed(lean_object* v_as_3009_, lean_object* v_i_3010_, lean_object* v_stop_3011_, lean_object* v_b_3012_){
_start:
{
size_t v_i_boxed_3013_; size_t v_stop_boxed_3014_; lean_object* v_res_3015_; 
v_i_boxed_3013_ = lean_unbox_usize(v_i_3010_);
lean_dec(v_i_3010_);
v_stop_boxed_3014_ = lean_unbox_usize(v_stop_3011_);
lean_dec(v_stop_3011_);
v_res_3015_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0(v_as_3009_, v_i_boxed_3013_, v_stop_boxed_3014_, v_b_3012_);
lean_dec_ref(v_as_3009_);
return v_res_3015_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppN(lean_object* v_f_3016_, lean_object* v_args_3017_){
_start:
{
lean_object* v___x_3018_; lean_object* v___x_3019_; uint8_t v___x_3020_; 
v___x_3018_ = lean_unsigned_to_nat(0u);
v___x_3019_ = lean_array_get_size(v_args_3017_);
v___x_3020_ = lean_nat_dec_lt(v___x_3018_, v___x_3019_);
if (v___x_3020_ == 0)
{
return v_f_3016_;
}
else
{
size_t v___x_3021_; size_t v___x_3022_; lean_object* v___x_3023_; 
v___x_3021_ = ((size_t)0ULL);
v___x_3022_ = lean_usize_of_nat(v___x_3019_);
v___x_3023_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0(v_args_3017_, v___x_3021_, v___x_3022_, v_f_3016_);
return v___x_3023_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppN___boxed(lean_object* v_f_3024_, lean_object* v_args_3025_){
_start:
{
lean_object* v_res_3026_; 
v_res_3026_ = l_Lean_mkAppN(v_f_3024_, v_args_3025_);
lean_dec_ref(v_args_3025_);
return v_res_3026_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_mkAppRangeAux(lean_object* v_n_3027_, lean_object* v_args_3028_, lean_object* v_i_3029_, lean_object* v_e_3030_){
_start:
{
uint8_t v___x_3031_; 
v___x_3031_ = lean_nat_dec_lt(v_i_3029_, v_n_3027_);
if (v___x_3031_ == 0)
{
lean_dec(v_i_3029_);
return v_e_3030_;
}
else
{
lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; lean_object* v___x_3036_; 
v___x_3032_ = l_Lean_instInhabitedExpr;
v___x_3033_ = lean_unsigned_to_nat(1u);
v___x_3034_ = lean_nat_add(v_i_3029_, v___x_3033_);
v___x_3035_ = lean_array_get_borrowed(v___x_3032_, v_args_3028_, v_i_3029_);
lean_dec(v_i_3029_);
lean_inc(v___x_3035_);
v___x_3036_ = l_Lean_Expr_app___override(v_e_3030_, v___x_3035_);
v_i_3029_ = v___x_3034_;
v_e_3030_ = v___x_3036_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_mkAppRangeAux___boxed(lean_object* v_n_3038_, lean_object* v_args_3039_, lean_object* v_i_3040_, lean_object* v_e_3041_){
_start:
{
lean_object* v_res_3042_; 
v_res_3042_ = l___private_Lean_Expr_0__Lean_mkAppRangeAux(v_n_3038_, v_args_3039_, v_i_3040_, v_e_3041_);
lean_dec_ref(v_args_3039_);
lean_dec(v_n_3038_);
return v_res_3042_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppRange(lean_object* v_f_3043_, lean_object* v_i_3044_, lean_object* v_j_3045_, lean_object* v_args_3046_){
_start:
{
lean_object* v___x_3047_; 
v___x_3047_ = l___private_Lean_Expr_0__Lean_mkAppRangeAux(v_j_3045_, v_args_3046_, v_i_3044_, v_f_3043_);
return v___x_3047_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppRange___boxed(lean_object* v_f_3048_, lean_object* v_i_3049_, lean_object* v_j_3050_, lean_object* v_args_3051_){
_start:
{
lean_object* v_res_3052_; 
v_res_3052_ = l_Lean_mkAppRange(v_f_3048_, v_i_3049_, v_j_3050_, v_args_3051_);
lean_dec_ref(v_args_3051_);
lean_dec(v_j_3050_);
return v_res_3052_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0(lean_object* v_as_3053_, size_t v_i_3054_, size_t v_stop_3055_, lean_object* v_b_3056_){
_start:
{
uint8_t v___x_3057_; 
v___x_3057_ = lean_usize_dec_eq(v_i_3054_, v_stop_3055_);
if (v___x_3057_ == 0)
{
size_t v___x_3058_; size_t v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; 
v___x_3058_ = ((size_t)1ULL);
v___x_3059_ = lean_usize_sub(v_i_3054_, v___x_3058_);
v___x_3060_ = lean_array_uget_borrowed(v_as_3053_, v___x_3059_);
lean_inc(v___x_3060_);
v___x_3061_ = l_Lean_Expr_app___override(v_b_3056_, v___x_3060_);
v_i_3054_ = v___x_3059_;
v_b_3056_ = v___x_3061_;
goto _start;
}
else
{
return v_b_3056_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0___boxed(lean_object* v_as_3063_, lean_object* v_i_3064_, lean_object* v_stop_3065_, lean_object* v_b_3066_){
_start:
{
size_t v_i_boxed_3067_; size_t v_stop_boxed_3068_; lean_object* v_res_3069_; 
v_i_boxed_3067_ = lean_unbox_usize(v_i_3064_);
lean_dec(v_i_3064_);
v_stop_boxed_3068_ = lean_unbox_usize(v_stop_3065_);
lean_dec(v_stop_3065_);
v_res_3069_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0(v_as_3063_, v_i_boxed_3067_, v_stop_boxed_3068_, v_b_3066_);
lean_dec_ref(v_as_3063_);
return v_res_3069_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppRev(lean_object* v_fn_3070_, lean_object* v_revArgs_3071_){
_start:
{
lean_object* v___x_3072_; lean_object* v___x_3073_; uint8_t v___x_3074_; 
v___x_3072_ = lean_array_get_size(v_revArgs_3071_);
v___x_3073_ = lean_unsigned_to_nat(0u);
v___x_3074_ = lean_nat_dec_lt(v___x_3073_, v___x_3072_);
if (v___x_3074_ == 0)
{
return v_fn_3070_;
}
else
{
size_t v___x_3075_; size_t v___x_3076_; lean_object* v___x_3077_; 
v___x_3075_ = lean_usize_of_nat(v___x_3072_);
v___x_3076_ = ((size_t)0ULL);
v___x_3077_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0(v_revArgs_3071_, v___x_3075_, v___x_3076_, v_fn_3070_);
return v___x_3077_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppRev___boxed(lean_object* v_fn_3078_, lean_object* v_revArgs_3079_){
_start:
{
lean_object* v_res_3080_; 
v_res_3080_ = l_Lean_mkAppRev(v_fn_3078_, v_revArgs_3079_);
lean_dec_ref(v_revArgs_3079_);
return v_res_3080_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_dbgToString___boxed(lean_object* v_e_3082_){
_start:
{
lean_object* v_res_3083_; 
v_res_3083_ = lean_expr_dbg_to_string(v_e_3082_);
lean_dec_ref(v_e_3082_);
return v_res_3083_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_quickLt___boxed(lean_object* v_a_3086_, lean_object* v_b_3087_){
_start:
{
uint8_t v_res_3088_; lean_object* v_r_3089_; 
v_res_3088_ = lean_expr_quick_lt(v_a_3086_, v_b_3087_);
lean_dec_ref(v_b_3087_);
lean_dec_ref(v_a_3086_);
v_r_3089_ = lean_box(v_res_3088_);
return v_r_3089_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lt___boxed(lean_object* v_a_3092_, lean_object* v_b_3093_){
_start:
{
uint8_t v_res_3094_; lean_object* v_r_3095_; 
v_res_3094_ = lean_expr_lt(v_a_3092_, v_b_3093_);
lean_dec_ref(v_b_3093_);
lean_dec_ref(v_a_3092_);
v_r_3095_ = lean_box(v_res_3094_);
return v_r_3095_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_quickComp(lean_object* v_a_3096_, lean_object* v_b_3097_){
_start:
{
uint8_t v___x_3098_; 
v___x_3098_ = lean_expr_quick_lt(v_a_3096_, v_b_3097_);
if (v___x_3098_ == 0)
{
uint8_t v___x_3099_; 
v___x_3099_ = lean_expr_quick_lt(v_b_3097_, v_a_3096_);
if (v___x_3099_ == 0)
{
uint8_t v___x_3100_; 
v___x_3100_ = 1;
return v___x_3100_;
}
else
{
uint8_t v___x_3101_; 
v___x_3101_ = 2;
return v___x_3101_;
}
}
else
{
uint8_t v___x_3102_; 
v___x_3102_ = 0;
return v___x_3102_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_quickComp___boxed(lean_object* v_a_3103_, lean_object* v_b_3104_){
_start:
{
uint8_t v_res_3105_; lean_object* v_r_3106_; 
v_res_3105_ = l_Lean_Expr_quickComp(v_a_3103_, v_b_3104_);
lean_dec_ref(v_b_3104_);
lean_dec_ref(v_a_3103_);
v_r_3106_ = lean_box(v_res_3105_);
return v_r_3106_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_eqv___boxed(lean_object* v_a_3109_, lean_object* v_b_3110_){
_start:
{
uint8_t v_res_3111_; lean_object* v_r_3112_; 
v_res_3111_ = lean_expr_eqv(v_a_3109_, v_b_3110_);
lean_dec_ref(v_b_3110_);
lean_dec_ref(v_a_3109_);
v_r_3112_ = lean_box(v_res_3111_);
return v_r_3112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_equal___boxed(lean_object* v_a_3117_, lean_object* v_b_3118_){
_start:
{
uint8_t v_res_3119_; lean_object* v_r_3120_; 
v_res_3119_ = lean_expr_equal(v_a_3117_, v_b_3118_);
lean_dec_ref(v_b_3118_);
lean_dec_ref(v_a_3117_);
v_r_3120_ = lean_box(v_res_3119_);
return v_r_3120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_eqvBudgeted___boxed(lean_object* v_a_3125_, lean_object* v_b_3126_, lean_object* v_budget_3127_, lean_object* v_a_00___x40___internal___hyg_3128_){
_start:
{
size_t v_budget_boxed_3129_; uint8_t v_res_3130_; lean_object* v_r_3131_; 
v_budget_boxed_3129_ = lean_unbox_usize(v_budget_3127_);
lean_dec(v_budget_3127_);
v_res_3130_ = lean_expr_eqv_budgeted(v_a_3125_, v_b_3126_, v_budget_boxed_3129_);
lean_dec_ref(v_b_3126_);
lean_dec_ref(v_a_3125_);
v_r_3131_ = lean_box(v_res_3130_);
return v_r_3131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_equalBudgeted___boxed(lean_object* v_a_3136_, lean_object* v_b_3137_, lean_object* v_budget_3138_, lean_object* v_a_00___x40___internal___hyg_3139_){
_start:
{
size_t v_budget_boxed_3140_; uint8_t v_res_3141_; lean_object* v_r_3142_; 
v_budget_boxed_3140_ = lean_unbox_usize(v_budget_3138_);
lean_dec(v_budget_3138_);
v_res_3141_ = lean_expr_equal_budgeted(v_a_3136_, v_b_3137_, v_budget_boxed_3140_);
lean_dec_ref(v_b_3137_);
lean_dec_ref(v_a_3136_);
v_r_3142_ = lean_box(v_res_3141_);
return v_r_3142_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isSort(lean_object* v_x_3143_){
_start:
{
if (lean_ptr_tag(v_x_3143_) == 3)
{
uint8_t v___x_3144_; 
v___x_3144_ = 1;
return v___x_3144_;
}
else
{
uint8_t v___x_3145_; 
v___x_3145_ = 0;
return v___x_3145_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isSort___boxed(lean_object* v_x_3146_){
_start:
{
uint8_t v_res_3147_; lean_object* v_r_3148_; 
v_res_3147_ = l_Lean_Expr_isSort(v_x_3146_);
lean_dec_ref(v_x_3146_);
v_r_3148_ = lean_box(v_res_3147_);
return v_r_3148_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isType(lean_object* v_x_3149_){
_start:
{
if (lean_ptr_tag(v_x_3149_) == 3)
{
lean_object* v_u_3150_; 
v_u_3150_ = lean_ctor_get(v_x_3149_, 0);
if (lean_obj_tag(v_u_3150_) == 1)
{
uint8_t v___x_3151_; 
v___x_3151_ = 1;
return v___x_3151_;
}
else
{
uint8_t v___x_3152_; 
v___x_3152_ = 0;
return v___x_3152_;
}
}
else
{
uint8_t v___x_3153_; 
v___x_3153_ = 0;
return v___x_3153_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isType___boxed(lean_object* v_x_3154_){
_start:
{
uint8_t v_res_3155_; lean_object* v_r_3156_; 
v_res_3155_ = l_Lean_Expr_isType(v_x_3154_);
lean_dec_ref(v_x_3154_);
v_r_3156_ = lean_box(v_res_3155_);
return v_r_3156_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isType0(lean_object* v_x_3157_){
_start:
{
if (lean_ptr_tag(v_x_3157_) == 3)
{
lean_object* v_u_3158_; 
v_u_3158_ = lean_ctor_get(v_x_3157_, 0);
if (lean_obj_tag(v_u_3158_) == 1)
{
lean_object* v_a_3159_; 
v_a_3159_ = lean_ctor_get(v_u_3158_, 0);
if (lean_obj_tag(v_a_3159_) == 0)
{
uint8_t v___x_3160_; 
v___x_3160_ = 1;
return v___x_3160_;
}
else
{
uint8_t v___x_3161_; 
v___x_3161_ = 0;
return v___x_3161_;
}
}
else
{
uint8_t v___x_3162_; 
v___x_3162_ = 0;
return v___x_3162_;
}
}
else
{
uint8_t v___x_3163_; 
v___x_3163_ = 0;
return v___x_3163_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isType0___boxed(lean_object* v_x_3164_){
_start:
{
uint8_t v_res_3165_; lean_object* v_r_3166_; 
v_res_3165_ = l_Lean_Expr_isType0(v_x_3164_);
lean_dec_ref(v_x_3164_);
v_r_3166_ = lean_box(v_res_3165_);
return v_r_3166_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isProp(lean_object* v_x_3167_){
_start:
{
if (lean_ptr_tag(v_x_3167_) == 3)
{
lean_object* v_u_3168_; 
v_u_3168_ = lean_ctor_get(v_x_3167_, 0);
if (lean_obj_tag(v_u_3168_) == 0)
{
uint8_t v___x_3169_; 
v___x_3169_ = 1;
return v___x_3169_;
}
else
{
uint8_t v___x_3170_; 
v___x_3170_ = 0;
return v___x_3170_;
}
}
else
{
uint8_t v___x_3171_; 
v___x_3171_ = 0;
return v___x_3171_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isProp___boxed(lean_object* v_x_3172_){
_start:
{
uint8_t v_res_3173_; lean_object* v_r_3174_; 
v_res_3173_ = l_Lean_Expr_isProp(v_x_3172_);
lean_dec_ref(v_x_3172_);
v_r_3174_ = lean_box(v_res_3173_);
return v_r_3174_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isBVar(lean_object* v_x_3175_){
_start:
{
if (lean_ptr_tag(v_x_3175_) == 0)
{
uint8_t v___x_3176_; 
v___x_3176_ = 1;
return v___x_3176_;
}
else
{
uint8_t v___x_3177_; 
v___x_3177_ = 0;
return v___x_3177_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isBVar___boxed(lean_object* v_x_3178_){
_start:
{
uint8_t v_res_3179_; lean_object* v_r_3180_; 
v_res_3179_ = l_Lean_Expr_isBVar(v_x_3178_);
lean_dec_ref(v_x_3178_);
v_r_3180_ = lean_box(v_res_3179_);
return v_r_3180_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isMVar(lean_object* v_x_3181_){
_start:
{
if (lean_ptr_tag(v_x_3181_) == 2)
{
uint8_t v___x_3182_; 
v___x_3182_ = 1;
return v___x_3182_;
}
else
{
uint8_t v___x_3183_; 
v___x_3183_ = 0;
return v___x_3183_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isMVar___boxed(lean_object* v_x_3184_){
_start:
{
uint8_t v_res_3185_; lean_object* v_r_3186_; 
v_res_3185_ = l_Lean_Expr_isMVar(v_x_3184_);
lean_dec_ref(v_x_3184_);
v_r_3186_ = lean_box(v_res_3185_);
return v_r_3186_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isFVar(lean_object* v_x_3187_){
_start:
{
if (lean_ptr_tag(v_x_3187_) == 1)
{
uint8_t v___x_3188_; 
v___x_3188_ = 1;
return v___x_3188_;
}
else
{
uint8_t v___x_3189_; 
v___x_3189_ = 0;
return v___x_3189_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isFVar___boxed(lean_object* v_x_3190_){
_start:
{
uint8_t v_res_3191_; lean_object* v_r_3192_; 
v_res_3191_ = l_Lean_Expr_isFVar(v_x_3190_);
lean_dec_ref(v_x_3190_);
v_r_3192_ = lean_box(v_res_3191_);
return v_r_3192_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isApp(lean_object* v_x_3193_){
_start:
{
if (lean_ptr_tag(v_x_3193_) == 5)
{
uint8_t v___x_3194_; 
v___x_3194_ = 1;
return v___x_3194_;
}
else
{
uint8_t v___x_3195_; 
v___x_3195_ = 0;
return v___x_3195_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isApp___boxed(lean_object* v_x_3196_){
_start:
{
uint8_t v_res_3197_; lean_object* v_r_3198_; 
v_res_3197_ = l_Lean_Expr_isApp(v_x_3196_);
lean_dec_ref(v_x_3196_);
v_r_3198_ = lean_box(v_res_3197_);
return v_r_3198_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isProj(lean_object* v_x_3199_){
_start:
{
if (lean_ptr_tag(v_x_3199_) == 11)
{
uint8_t v___x_3200_; 
v___x_3200_ = 1;
return v___x_3200_;
}
else
{
uint8_t v___x_3201_; 
v___x_3201_ = 0;
return v___x_3201_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isProj___boxed(lean_object* v_x_3202_){
_start:
{
uint8_t v_res_3203_; lean_object* v_r_3204_; 
v_res_3203_ = l_Lean_Expr_isProj(v_x_3202_);
lean_dec_ref(v_x_3202_);
v_r_3204_ = lean_box(v_res_3203_);
return v_r_3204_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isConst(lean_object* v_x_3205_){
_start:
{
if (lean_ptr_tag(v_x_3205_) == 4)
{
uint8_t v___x_3206_; 
v___x_3206_ = 1;
return v___x_3206_;
}
else
{
uint8_t v___x_3207_; 
v___x_3207_ = 0;
return v___x_3207_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isConst___boxed(lean_object* v_x_3208_){
_start:
{
uint8_t v_res_3209_; lean_object* v_r_3210_; 
v_res_3209_ = l_Lean_Expr_isConst(v_x_3208_);
lean_dec_ref(v_x_3208_);
v_r_3210_ = lean_box(v_res_3209_);
return v_r_3210_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isConstOf(lean_object* v_x_3211_, lean_object* v_x_3212_){
_start:
{
if (lean_ptr_tag(v_x_3211_) == 4)
{
lean_object* v_declName_3213_; uint8_t v___x_3214_; 
v_declName_3213_ = lean_ctor_get(v_x_3211_, 0);
v___x_3214_ = lean_name_eq(v_declName_3213_, v_x_3212_);
return v___x_3214_;
}
else
{
uint8_t v___x_3215_; 
v___x_3215_ = 0;
return v___x_3215_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isConstOf___boxed(lean_object* v_x_3216_, lean_object* v_x_3217_){
_start:
{
uint8_t v_res_3218_; lean_object* v_r_3219_; 
v_res_3218_ = l_Lean_Expr_isConstOf(v_x_3216_, v_x_3217_);
lean_dec(v_x_3217_);
lean_dec_ref(v_x_3216_);
v_r_3219_ = lean_box(v_res_3218_);
return v_r_3219_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isFVarOf(lean_object* v_x_3220_, lean_object* v_x_3221_){
_start:
{
if (lean_ptr_tag(v_x_3220_) == 1)
{
lean_object* v_fvarId_3222_; uint8_t v___x_3223_; 
v_fvarId_3222_ = lean_ctor_get(v_x_3220_, 0);
v___x_3223_ = lean_name_eq(v_fvarId_3222_, v_x_3221_);
return v___x_3223_;
}
else
{
uint8_t v___x_3224_; 
v___x_3224_ = 0;
return v___x_3224_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isFVarOf___boxed(lean_object* v_x_3225_, lean_object* v_x_3226_){
_start:
{
uint8_t v_res_3227_; lean_object* v_r_3228_; 
v_res_3227_ = l_Lean_Expr_isFVarOf(v_x_3225_, v_x_3226_);
lean_dec(v_x_3226_);
lean_dec_ref(v_x_3225_);
v_r_3228_ = lean_box(v_res_3227_);
return v_r_3228_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isForall(lean_object* v_x_3229_){
_start:
{
if (lean_ptr_tag(v_x_3229_) == 7)
{
uint8_t v___x_3230_; 
v___x_3230_ = 1;
return v___x_3230_;
}
else
{
uint8_t v___x_3231_; 
v___x_3231_ = 0;
return v___x_3231_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isForall___boxed(lean_object* v_x_3232_){
_start:
{
uint8_t v_res_3233_; lean_object* v_r_3234_; 
v_res_3233_ = l_Lean_Expr_isForall(v_x_3232_);
lean_dec_ref(v_x_3232_);
v_r_3234_ = lean_box(v_res_3233_);
return v_r_3234_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isLambda(lean_object* v_x_3235_){
_start:
{
if (lean_ptr_tag(v_x_3235_) == 6)
{
uint8_t v___x_3236_; 
v___x_3236_ = 1;
return v___x_3236_;
}
else
{
uint8_t v___x_3237_; 
v___x_3237_ = 0;
return v___x_3237_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isLambda___boxed(lean_object* v_x_3238_){
_start:
{
uint8_t v_res_3239_; lean_object* v_r_3240_; 
v_res_3239_ = l_Lean_Expr_isLambda(v_x_3238_);
lean_dec_ref(v_x_3238_);
v_r_3240_ = lean_box(v_res_3239_);
return v_r_3240_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isBinding(lean_object* v_x_3241_){
_start:
{
switch(lean_ptr_tag(v_x_3241_))
{
case 6:
{
uint8_t v___x_3242_; 
v___x_3242_ = 1;
return v___x_3242_;
}
case 7:
{
uint8_t v___x_3243_; 
v___x_3243_ = 1;
return v___x_3243_;
}
default: 
{
uint8_t v___x_3244_; 
v___x_3244_ = 0;
return v___x_3244_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isBinding___boxed(lean_object* v_x_3245_){
_start:
{
uint8_t v_res_3246_; lean_object* v_r_3247_; 
v_res_3246_ = l_Lean_Expr_isBinding(v_x_3245_);
lean_dec_ref(v_x_3245_);
v_r_3247_ = lean_box(v_res_3246_);
return v_r_3247_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isLet(lean_object* v_x_3248_){
_start:
{
if (lean_ptr_tag(v_x_3248_) == 8)
{
uint8_t v___x_3249_; 
v___x_3249_ = 1;
return v___x_3249_;
}
else
{
uint8_t v___x_3250_; 
v___x_3250_ = 0;
return v___x_3250_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isLet___boxed(lean_object* v_x_3251_){
_start:
{
uint8_t v_res_3252_; lean_object* v_r_3253_; 
v_res_3252_ = l_Lean_Expr_isLet(v_x_3251_);
lean_dec_ref(v_x_3251_);
v_r_3253_ = lean_box(v_res_3252_);
return v_r_3253_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isHave(lean_object* v_x_3254_){
_start:
{
if (lean_ptr_tag(v_x_3254_) == 8)
{
uint8_t v_nondep_3255_; 
v_nondep_3255_ = lean_ctor_get_uint8(v_x_3254_, sizeof(void*)*4 + 8);
return v_nondep_3255_;
}
else
{
uint8_t v___x_3256_; 
v___x_3256_ = 0;
return v___x_3256_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isHave___boxed(lean_object* v_x_3257_){
_start:
{
uint8_t v_res_3258_; lean_object* v_r_3259_; 
v_res_3258_ = l_Lean_Expr_isHave(v_x_3257_);
lean_dec_ref(v_x_3257_);
v_r_3259_ = lean_box(v_res_3258_);
return v_r_3259_;
}
}
LEAN_EXPORT uint8_t lean_expr_is_have(lean_object* v_a_3260_){
_start:
{
uint8_t v___x_3261_; 
v___x_3261_ = l_Lean_Expr_isHave(v_a_3260_);
lean_dec_ref(v_a_3260_);
return v___x_3261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isHaveEx___boxed(lean_object* v_a_3262_){
_start:
{
uint8_t v_res_3263_; lean_object* v_r_3264_; 
v_res_3263_ = lean_expr_is_have(v_a_3262_);
v_r_3264_ = lean_box(v_res_3263_);
return v_r_3264_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isMData(lean_object* v_x_3265_){
_start:
{
if (lean_ptr_tag(v_x_3265_) == 10)
{
uint8_t v___x_3266_; 
v___x_3266_ = 1;
return v___x_3266_;
}
else
{
uint8_t v___x_3267_; 
v___x_3267_ = 0;
return v___x_3267_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isMData___boxed(lean_object* v_x_3268_){
_start:
{
uint8_t v_res_3269_; lean_object* v_r_3270_; 
v_res_3269_ = l_Lean_Expr_isMData(v_x_3268_);
lean_dec_ref(v_x_3268_);
v_r_3270_ = lean_box(v_res_3269_);
return v_r_3270_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isLit(lean_object* v_x_3271_){
_start:
{
if (lean_ptr_tag(v_x_3271_) == 9)
{
uint8_t v___x_3272_; 
v___x_3272_ = 1;
return v___x_3272_;
}
else
{
uint8_t v___x_3273_; 
v___x_3273_ = 0;
return v___x_3273_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isLit___boxed(lean_object* v_x_3274_){
_start:
{
uint8_t v_res_3275_; lean_object* v_r_3276_; 
v_res_3275_ = l_Lean_Expr_isLit(v_x_3274_);
lean_dec_ref(v_x_3274_);
v_r_3276_ = lean_box(v_res_3275_);
return v_r_3276_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_appFn_x21_spec__0(lean_object* v_msg_3277_){
_start:
{
lean_object* v___x_3278_; lean_object* v___x_3279_; 
v___x_3278_ = l_Lean_instInhabitedExpr;
v___x_3279_ = lean_panic_fn_borrowed(v___x_3278_, v_msg_3277_);
return v___x_3279_;
}
}
static lean_object* _init_l_Lean_Expr_appFn_x21___closed__3(void){
_start:
{
lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; lean_object* v___x_3288_; 
v___x_3283_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_3284_ = lean_unsigned_to_nat(15u);
v___x_3285_ = lean_unsigned_to_nat(984u);
v___x_3286_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__1));
v___x_3287_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3288_ = l_mkPanicMessageWithDecl(v___x_3287_, v___x_3286_, v___x_3285_, v___x_3284_, v___x_3283_);
return v___x_3288_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21(lean_object* v_x_3289_){
_start:
{
if (lean_ptr_tag(v_x_3289_) == 5)
{
lean_object* v_fn_3290_; 
v_fn_3290_ = lean_ctor_get(v_x_3289_, 0);
lean_inc_ref(v_fn_3290_);
return v_fn_3290_;
}
else
{
lean_object* v___x_3291_; lean_object* v___x_3292_; 
v___x_3291_ = lean_obj_once(&l_Lean_Expr_appFn_x21___closed__3, &l_Lean_Expr_appFn_x21___closed__3_once, _init_l_Lean_Expr_appFn_x21___closed__3);
v___x_3292_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3291_);
return v___x_3292_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21___boxed(lean_object* v_x_3293_){
_start:
{
lean_object* v_res_3294_; 
v_res_3294_ = l_Lean_Expr_appFn_x21(v_x_3293_);
lean_dec_ref(v_x_3293_);
return v_res_3294_;
}
}
static lean_object* _init_l_Lean_Expr_appArg_x21___closed__1(void){
_start:
{
lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; lean_object* v___x_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; 
v___x_3296_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_3297_ = lean_unsigned_to_nat(15u);
v___x_3298_ = lean_unsigned_to_nat(988u);
v___x_3299_ = ((lean_object*)(l_Lean_Expr_appArg_x21___closed__0));
v___x_3300_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3301_ = l_mkPanicMessageWithDecl(v___x_3300_, v___x_3299_, v___x_3298_, v___x_3297_, v___x_3296_);
return v___x_3301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21(lean_object* v_x_3302_){
_start:
{
if (lean_ptr_tag(v_x_3302_) == 5)
{
lean_object* v_arg_3303_; 
v_arg_3303_ = lean_ctor_get(v_x_3302_, 1);
lean_inc_ref(v_arg_3303_);
return v_arg_3303_;
}
else
{
lean_object* v___x_3304_; lean_object* v___x_3305_; 
v___x_3304_ = lean_obj_once(&l_Lean_Expr_appArg_x21___closed__1, &l_Lean_Expr_appArg_x21___closed__1_once, _init_l_Lean_Expr_appArg_x21___closed__1);
v___x_3305_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3304_);
return v___x_3305_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21___boxed(lean_object* v_x_3306_){
_start:
{
lean_object* v_res_3307_; 
v_res_3307_ = l_Lean_Expr_appArg_x21(v_x_3306_);
lean_dec_ref(v_x_3306_);
return v_res_3307_;
}
}
static lean_object* _init_l_Lean_Expr_appFn_x21_x27___closed__1(void){
_start:
{
lean_object* v___x_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; lean_object* v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; 
v___x_3309_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_3310_ = lean_unsigned_to_nat(17u);
v___x_3311_ = lean_unsigned_to_nat(993u);
v___x_3312_ = ((lean_object*)(l_Lean_Expr_appFn_x21_x27___closed__0));
v___x_3313_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3314_ = l_mkPanicMessageWithDecl(v___x_3313_, v___x_3312_, v___x_3311_, v___x_3310_, v___x_3309_);
return v___x_3314_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21_x27(lean_object* v_x_3315_){
_start:
{
switch(lean_ptr_tag(v_x_3315_))
{
case 10:
{
lean_object* v_expr_3316_; 
v_expr_3316_ = lean_ctor_get(v_x_3315_, 1);
v_x_3315_ = v_expr_3316_;
goto _start;
}
case 5:
{
lean_object* v_fn_3318_; 
v_fn_3318_ = lean_ctor_get(v_x_3315_, 0);
lean_inc_ref(v_fn_3318_);
return v_fn_3318_;
}
default: 
{
lean_object* v___x_3319_; lean_object* v___x_3320_; 
v___x_3319_ = lean_obj_once(&l_Lean_Expr_appFn_x21_x27___closed__1, &l_Lean_Expr_appFn_x21_x27___closed__1_once, _init_l_Lean_Expr_appFn_x21_x27___closed__1);
v___x_3320_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3319_);
return v___x_3320_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21_x27___boxed(lean_object* v_x_3321_){
_start:
{
lean_object* v_res_3322_; 
v_res_3322_ = l_Lean_Expr_appFn_x21_x27(v_x_3321_);
lean_dec_ref(v_x_3321_);
return v_res_3322_;
}
}
static lean_object* _init_l_Lean_Expr_appArg_x21_x27___closed__1(void){
_start:
{
lean_object* v___x_3324_; lean_object* v___x_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; 
v___x_3324_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_3325_ = lean_unsigned_to_nat(17u);
v___x_3326_ = lean_unsigned_to_nat(998u);
v___x_3327_ = ((lean_object*)(l_Lean_Expr_appArg_x21_x27___closed__0));
v___x_3328_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3329_ = l_mkPanicMessageWithDecl(v___x_3328_, v___x_3327_, v___x_3326_, v___x_3325_, v___x_3324_);
return v___x_3329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21_x27(lean_object* v_x_3330_){
_start:
{
switch(lean_ptr_tag(v_x_3330_))
{
case 10:
{
lean_object* v_expr_3331_; 
v_expr_3331_ = lean_ctor_get(v_x_3330_, 1);
v_x_3330_ = v_expr_3331_;
goto _start;
}
case 5:
{
lean_object* v_arg_3333_; 
v_arg_3333_ = lean_ctor_get(v_x_3330_, 1);
lean_inc_ref(v_arg_3333_);
return v_arg_3333_;
}
default: 
{
lean_object* v___x_3334_; lean_object* v___x_3335_; 
v___x_3334_ = lean_obj_once(&l_Lean_Expr_appArg_x21_x27___closed__1, &l_Lean_Expr_appArg_x21_x27___closed__1_once, _init_l_Lean_Expr_appArg_x21_x27___closed__1);
v___x_3335_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3334_);
return v___x_3335_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21_x27___boxed(lean_object* v_x_3336_){
_start:
{
lean_object* v_res_3337_; 
v_res_3337_ = l_Lean_Expr_appArg_x21_x27(v_x_3336_);
lean_dec_ref(v_x_3336_);
return v_res_3337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg___redArg(lean_object* v_e_3338_){
_start:
{
lean_object* v_arg_3339_; 
v_arg_3339_ = lean_ctor_get(v_e_3338_, 1);
lean_inc_ref(v_arg_3339_);
return v_arg_3339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg___redArg___boxed(lean_object* v_e_3340_){
_start:
{
lean_object* v_res_3341_; 
v_res_3341_ = l_Lean_Expr_appArg___redArg(v_e_3340_);
lean_dec_ref(v_e_3340_);
return v_res_3341_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg(lean_object* v_e_3342_, lean_object* v_h_3343_){
_start:
{
lean_object* v_arg_3344_; 
v_arg_3344_ = lean_ctor_get(v_e_3342_, 1);
lean_inc_ref(v_arg_3344_);
return v_arg_3344_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg___boxed(lean_object* v_e_3345_, lean_object* v_h_3346_){
_start:
{
lean_object* v_res_3347_; 
v_res_3347_ = l_Lean_Expr_appArg(v_e_3345_, v_h_3346_);
lean_dec_ref(v_e_3345_);
return v_res_3347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn___redArg(lean_object* v_e_3348_){
_start:
{
lean_object* v_fn_3349_; 
v_fn_3349_ = lean_ctor_get(v_e_3348_, 0);
lean_inc_ref(v_fn_3349_);
return v_fn_3349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn___redArg___boxed(lean_object* v_e_3350_){
_start:
{
lean_object* v_res_3351_; 
v_res_3351_ = l_Lean_Expr_appFn___redArg(v_e_3350_);
lean_dec_ref(v_e_3350_);
return v_res_3351_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn(lean_object* v_e_3352_, lean_object* v_h_3353_){
_start:
{
lean_object* v_fn_3354_; 
v_fn_3354_ = lean_ctor_get(v_e_3352_, 0);
lean_inc_ref(v_fn_3354_);
return v_fn_3354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn___boxed(lean_object* v_e_3355_, lean_object* v_h_3356_){
_start:
{
lean_object* v_res_3357_; 
v_res_3357_ = l_Lean_Expr_appFn(v_e_3355_, v_h_3356_);
lean_dec_ref(v_e_3355_);
return v_res_3357_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_sortLevel_x21_spec__0(lean_object* v_msg_3358_){
_start:
{
lean_object* v___x_3359_; lean_object* v___x_3360_; 
v___x_3359_ = lean_box(0);
v___x_3360_ = lean_panic_fn_borrowed(v___x_3359_, v_msg_3358_);
return v___x_3360_;
}
}
static lean_object* _init_l_Lean_Expr_sortLevel_x21___closed__2(void){
_start:
{
lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; lean_object* v___x_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; 
v___x_3363_ = ((lean_object*)(l_Lean_Expr_sortLevel_x21___closed__1));
v___x_3364_ = lean_unsigned_to_nat(14u);
v___x_3365_ = lean_unsigned_to_nat(1010u);
v___x_3366_ = ((lean_object*)(l_Lean_Expr_sortLevel_x21___closed__0));
v___x_3367_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3368_ = l_mkPanicMessageWithDecl(v___x_3367_, v___x_3366_, v___x_3365_, v___x_3364_, v___x_3363_);
return v___x_3368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sortLevel_x21(lean_object* v_x_3369_){
_start:
{
if (lean_ptr_tag(v_x_3369_) == 3)
{
lean_object* v_u_3370_; 
v_u_3370_ = lean_ctor_get(v_x_3369_, 0);
lean_inc(v_u_3370_);
return v_u_3370_;
}
else
{
lean_object* v___x_3371_; lean_object* v___x_3372_; 
v___x_3371_ = lean_obj_once(&l_Lean_Expr_sortLevel_x21___closed__2, &l_Lean_Expr_sortLevel_x21___closed__2_once, _init_l_Lean_Expr_sortLevel_x21___closed__2);
v___x_3372_ = l_panic___at___00Lean_Expr_sortLevel_x21_spec__0(v___x_3371_);
return v___x_3372_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sortLevel_x21___boxed(lean_object* v_x_3373_){
_start:
{
lean_object* v_res_3374_; 
v_res_3374_ = l_Lean_Expr_sortLevel_x21(v_x_3373_);
lean_dec_ref(v_x_3373_);
return v_res_3374_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_litValue_x21_spec__0(lean_object* v_msg_3375_){
_start:
{
lean_object* v___x_3376_; lean_object* v___x_3377_; 
v___x_3376_ = ((lean_object*)(l_Lean_instInhabitedLiteral_default));
v___x_3377_ = lean_panic_fn_borrowed(v___x_3376_, v_msg_3375_);
return v___x_3377_;
}
}
static lean_object* _init_l_Lean_Expr_litValue_x21___closed__2(void){
_start:
{
lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; 
v___x_3380_ = ((lean_object*)(l_Lean_Expr_litValue_x21___closed__1));
v___x_3381_ = lean_unsigned_to_nat(13u);
v___x_3382_ = lean_unsigned_to_nat(1014u);
v___x_3383_ = ((lean_object*)(l_Lean_Expr_litValue_x21___closed__0));
v___x_3384_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3385_ = l_mkPanicMessageWithDecl(v___x_3384_, v___x_3383_, v___x_3382_, v___x_3381_, v___x_3380_);
return v___x_3385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_litValue_x21(lean_object* v_x_3386_){
_start:
{
if (lean_ptr_tag(v_x_3386_) == 9)
{
lean_object* v_a_3387_; 
v_a_3387_ = lean_ctor_get(v_x_3386_, 0);
lean_inc_ref(v_a_3387_);
return v_a_3387_;
}
else
{
lean_object* v___x_3388_; lean_object* v___x_3389_; 
v___x_3388_ = lean_obj_once(&l_Lean_Expr_litValue_x21___closed__2, &l_Lean_Expr_litValue_x21___closed__2_once, _init_l_Lean_Expr_litValue_x21___closed__2);
v___x_3389_ = l_panic___at___00Lean_Expr_litValue_x21_spec__0(v___x_3388_);
return v___x_3389_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_litValue_x21___boxed(lean_object* v_x_3390_){
_start:
{
lean_object* v_res_3391_; 
v_res_3391_ = l_Lean_Expr_litValue_x21(v_x_3390_);
lean_dec_ref(v_x_3390_);
return v_res_3391_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isRawNatLit(lean_object* v_x_3392_){
_start:
{
if (lean_ptr_tag(v_x_3392_) == 9)
{
lean_object* v_a_3393_; 
v_a_3393_ = lean_ctor_get(v_x_3392_, 0);
if (lean_ptr_tag(v_a_3393_) == 0)
{
uint8_t v___x_3394_; 
v___x_3394_ = 1;
return v___x_3394_;
}
else
{
uint8_t v___x_3395_; 
v___x_3395_ = 0;
return v___x_3395_;
}
}
else
{
uint8_t v___x_3396_; 
v___x_3396_ = 0;
return v___x_3396_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isRawNatLit___boxed(lean_object* v_x_3397_){
_start:
{
uint8_t v_res_3398_; lean_object* v_r_3399_; 
v_res_3398_ = l_Lean_Expr_isRawNatLit(v_x_3397_);
lean_dec_ref(v_x_3397_);
v_r_3399_ = lean_box(v_res_3398_);
return v_r_3399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_rawNatLit_x3f(lean_object* v_x_3400_){
_start:
{
if (lean_ptr_tag(v_x_3400_) == 9)
{
lean_object* v_a_3401_; 
v_a_3401_ = lean_ctor_get(v_x_3400_, 0);
lean_inc_ref(v_a_3401_);
lean_dec_ref_known(v_x_3400_, 1);
if (lean_ptr_tag(v_a_3401_) == 0)
{
lean_object* v_val_3402_; lean_object* v___x_3404_; uint8_t v_isShared_3405_; uint8_t v_isSharedCheck_3409_; 
v_val_3402_ = lean_ctor_get(v_a_3401_, 0);
v_isSharedCheck_3409_ = !lean_is_exclusive(v_a_3401_);
if (v_isSharedCheck_3409_ == 0)
{
v___x_3404_ = v_a_3401_;
v_isShared_3405_ = v_isSharedCheck_3409_;
goto v_resetjp_3403_;
}
else
{
lean_inc(v_val_3402_);
lean_dec(v_a_3401_);
v___x_3404_ = lean_box(0);
v_isShared_3405_ = v_isSharedCheck_3409_;
goto v_resetjp_3403_;
}
v_resetjp_3403_:
{
lean_object* v___x_3407_; 
if (v_isShared_3405_ == 0)
{
lean_ctor_set_tag(v___x_3404_, 1);
v___x_3407_ = v___x_3404_;
goto v_reusejp_3406_;
}
else
{
lean_object* v_reuseFailAlloc_3408_; 
v_reuseFailAlloc_3408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3408_, 0, v_val_3402_);
v___x_3407_ = v_reuseFailAlloc_3408_;
goto v_reusejp_3406_;
}
v_reusejp_3406_:
{
return v___x_3407_;
}
}
}
else
{
lean_object* v___x_3410_; 
lean_dec_ref(v_a_3401_);
v___x_3410_ = lean_box(0);
return v___x_3410_;
}
}
else
{
lean_object* v___x_3411_; 
lean_dec_ref(v_x_3400_);
v___x_3411_ = lean_box(0);
return v___x_3411_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isStringLit(lean_object* v_x_3412_){
_start:
{
if (lean_ptr_tag(v_x_3412_) == 9)
{
lean_object* v_a_3413_; 
v_a_3413_ = lean_ctor_get(v_x_3412_, 0);
if (lean_ptr_tag(v_a_3413_) == 1)
{
uint8_t v___x_3414_; 
v___x_3414_ = 1;
return v___x_3414_;
}
else
{
uint8_t v___x_3415_; 
v___x_3415_ = 0;
return v___x_3415_;
}
}
else
{
uint8_t v___x_3416_; 
v___x_3416_ = 0;
return v___x_3416_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isStringLit___boxed(lean_object* v_x_3417_){
_start:
{
uint8_t v_res_3418_; lean_object* v_r_3419_; 
v_res_3418_ = l_Lean_Expr_isStringLit(v_x_3417_);
lean_dec_ref(v_x_3417_);
v_r_3419_ = lean_box(v_res_3418_);
return v_r_3419_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isByteArrayLit(lean_object* v_x_3420_){
_start:
{
if (lean_ptr_tag(v_x_3420_) == 9)
{
lean_object* v_a_3421_; 
v_a_3421_ = lean_ctor_get(v_x_3420_, 0);
if (lean_ptr_tag(v_a_3421_) == 2)
{
uint8_t v___x_3422_; 
v___x_3422_ = 1;
return v___x_3422_;
}
else
{
uint8_t v___x_3423_; 
v___x_3423_ = 0;
return v___x_3423_;
}
}
else
{
uint8_t v___x_3424_; 
v___x_3424_ = 0;
return v___x_3424_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isByteArrayLit___boxed(lean_object* v_x_3425_){
_start:
{
uint8_t v_res_3426_; lean_object* v_r_3427_; 
v_res_3426_ = l_Lean_Expr_isByteArrayLit(v_x_3425_);
lean_dec_ref(v_x_3425_);
v_r_3427_ = lean_box(v_res_3426_);
return v_r_3427_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isCharLit(lean_object* v_x_3432_){
_start:
{
if (lean_ptr_tag(v_x_3432_) == 5)
{
lean_object* v_fn_3433_; 
v_fn_3433_ = lean_ctor_get(v_x_3432_, 0);
if (lean_ptr_tag(v_fn_3433_) == 4)
{
lean_object* v_arg_3434_; lean_object* v_declName_3435_; lean_object* v___x_3436_; uint8_t v___x_3437_; 
v_arg_3434_ = lean_ctor_get(v_x_3432_, 1);
v_declName_3435_ = lean_ctor_get(v_fn_3433_, 0);
v___x_3436_ = ((lean_object*)(l_Lean_Expr_isCharLit___closed__1));
v___x_3437_ = lean_name_eq(v_declName_3435_, v___x_3436_);
if (v___x_3437_ == 0)
{
return v___x_3437_;
}
else
{
uint8_t v___x_3438_; 
v___x_3438_ = l_Lean_Expr_isRawNatLit(v_arg_3434_);
return v___x_3438_;
}
}
else
{
uint8_t v___x_3439_; 
v___x_3439_ = 0;
return v___x_3439_;
}
}
else
{
uint8_t v___x_3440_; 
v___x_3440_ = 0;
return v___x_3440_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isCharLit___boxed(lean_object* v_x_3441_){
_start:
{
uint8_t v_res_3442_; lean_object* v_r_3443_; 
v_res_3442_ = l_Lean_Expr_isCharLit(v_x_3441_);
lean_dec_ref(v_x_3441_);
v_r_3443_ = lean_box(v_res_3442_);
return v_r_3443_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_constName_x21_spec__0(lean_object* v_msg_3444_){
_start:
{
lean_object* v___x_3445_; lean_object* v___x_3446_; 
v___x_3445_ = lean_box(0);
v___x_3446_ = lean_panic_fn_borrowed(v___x_3445_, v_msg_3444_);
return v___x_3446_;
}
}
static lean_object* _init_l_Lean_Expr_constName_x21___closed__2(void){
_start:
{
lean_object* v___x_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; lean_object* v___x_3452_; lean_object* v___x_3453_; lean_object* v___x_3454_; 
v___x_3449_ = ((lean_object*)(l_Lean_Expr_constName_x21___closed__1));
v___x_3450_ = lean_unsigned_to_nat(17u);
v___x_3451_ = lean_unsigned_to_nat(1042u);
v___x_3452_ = ((lean_object*)(l_Lean_Expr_constName_x21___closed__0));
v___x_3453_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3454_ = l_mkPanicMessageWithDecl(v___x_3453_, v___x_3452_, v___x_3451_, v___x_3450_, v___x_3449_);
return v___x_3454_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x21(lean_object* v_x_3455_){
_start:
{
if (lean_ptr_tag(v_x_3455_) == 4)
{
lean_object* v_declName_3456_; 
v_declName_3456_ = lean_ctor_get(v_x_3455_, 0);
lean_inc(v_declName_3456_);
return v_declName_3456_;
}
else
{
lean_object* v___x_3457_; lean_object* v___x_3458_; 
v___x_3457_ = lean_obj_once(&l_Lean_Expr_constName_x21___closed__2, &l_Lean_Expr_constName_x21___closed__2_once, _init_l_Lean_Expr_constName_x21___closed__2);
v___x_3458_ = l_panic___at___00Lean_Expr_constName_x21_spec__0(v___x_3457_);
return v___x_3458_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x21___boxed(lean_object* v_x_3459_){
_start:
{
lean_object* v_res_3460_; 
v_res_3460_ = l_Lean_Expr_constName_x21(v_x_3459_);
lean_dec_ref(v_x_3459_);
return v_res_3460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x3f(lean_object* v_x_3461_){
_start:
{
if (lean_ptr_tag(v_x_3461_) == 4)
{
lean_object* v_declName_3462_; lean_object* v___x_3463_; 
v_declName_3462_ = lean_ctor_get(v_x_3461_, 0);
lean_inc(v_declName_3462_);
v___x_3463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3463_, 0, v_declName_3462_);
return v___x_3463_;
}
else
{
lean_object* v___x_3464_; 
v___x_3464_ = lean_box(0);
return v___x_3464_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x3f___boxed(lean_object* v_x_3465_){
_start:
{
lean_object* v_res_3466_; 
v_res_3466_ = l_Lean_Expr_constName_x3f(v_x_3465_);
lean_dec_ref(v_x_3465_);
return v_res_3466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName(lean_object* v_e_3467_){
_start:
{
lean_object* v___x_3468_; 
v___x_3468_ = l_Lean_Expr_constName_x3f(v_e_3467_);
if (!lean_is_scalar(v___x_3468_))
{
lean_object* v_val_3470_; 
v_val_3470_ = lean_ctor_get(v___x_3468_, 0);
lean_inc(v_val_3470_);
lean_dec_ref_known(v___x_3468_, 1);
return v_val_3470_;
}
else
{
lean_object* v___x_3469_; 
v___x_3469_ = lean_box(0);
return v___x_3469_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName___boxed(lean_object* v_e_3471_){
_start:
{
lean_object* v_res_3472_; 
v_res_3472_ = l_Lean_Expr_constName(v_e_3471_);
lean_dec_ref(v_e_3471_);
return v_res_3472_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_constLevels_x21_spec__0(lean_object* v_msg_3473_){
_start:
{
lean_object* v___x_3474_; lean_object* v___x_3475_; 
v___x_3474_ = lean_box(0);
v___x_3475_ = lean_panic_fn_borrowed(v___x_3474_, v_msg_3473_);
return v___x_3475_;
}
}
static lean_object* _init_l_Lean_Expr_constLevels_x21___closed__1(void){
_start:
{
lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; lean_object* v___x_3481_; lean_object* v___x_3482_; 
v___x_3477_ = ((lean_object*)(l_Lean_Expr_constName_x21___closed__1));
v___x_3478_ = lean_unsigned_to_nat(18u);
v___x_3479_ = lean_unsigned_to_nat(1062u);
v___x_3480_ = ((lean_object*)(l_Lean_Expr_constLevels_x21___closed__0));
v___x_3481_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3482_ = l_mkPanicMessageWithDecl(v___x_3481_, v___x_3480_, v___x_3479_, v___x_3478_, v___x_3477_);
return v___x_3482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constLevels_x21(lean_object* v_x_3483_){
_start:
{
if (lean_ptr_tag(v_x_3483_) == 4)
{
lean_object* v_us_3484_; 
v_us_3484_ = lean_ctor_get(v_x_3483_, 1);
lean_inc(v_us_3484_);
return v_us_3484_;
}
else
{
lean_object* v___x_3485_; lean_object* v___x_3486_; 
v___x_3485_ = lean_obj_once(&l_Lean_Expr_constLevels_x21___closed__1, &l_Lean_Expr_constLevels_x21___closed__1_once, _init_l_Lean_Expr_constLevels_x21___closed__1);
v___x_3486_ = l_panic___at___00Lean_Expr_constLevels_x21_spec__0(v___x_3485_);
return v___x_3486_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constLevels_x21___boxed(lean_object* v_x_3487_){
_start:
{
lean_object* v_res_3488_; 
v_res_3488_ = l_Lean_Expr_constLevels_x21(v_x_3487_);
lean_dec_ref(v_x_3487_);
return v_res_3488_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_bvarIdx_x21_spec__0(lean_object* v_msg_3489_){
_start:
{
lean_object* v___x_3490_; lean_object* v___x_3491_; 
v___x_3490_ = lean_unsigned_to_nat(0u);
v___x_3491_ = lean_panic_fn_borrowed(v___x_3490_, v_msg_3489_);
return v___x_3491_;
}
}
static lean_object* _init_l_Lean_Expr_bvarIdx_x21___closed__2(void){
_start:
{
lean_object* v___x_3494_; lean_object* v___x_3495_; lean_object* v___x_3496_; lean_object* v___x_3497_; lean_object* v___x_3498_; lean_object* v___x_3499_; 
v___x_3494_ = ((lean_object*)(l_Lean_Expr_bvarIdx_x21___closed__1));
v___x_3495_ = lean_unsigned_to_nat(16u);
v___x_3496_ = lean_unsigned_to_nat(1066u);
v___x_3497_ = ((lean_object*)(l_Lean_Expr_bvarIdx_x21___closed__0));
v___x_3498_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3499_ = l_mkPanicMessageWithDecl(v___x_3498_, v___x_3497_, v___x_3496_, v___x_3495_, v___x_3494_);
return v___x_3499_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvarIdx_x21(lean_object* v_x_3500_){
_start:
{
if (lean_ptr_tag(v_x_3500_) == 0)
{
lean_object* v_deBruijnIndex_3501_; 
v_deBruijnIndex_3501_ = lean_ctor_get(v_x_3500_, 0);
lean_inc(v_deBruijnIndex_3501_);
return v_deBruijnIndex_3501_;
}
else
{
lean_object* v___x_3502_; lean_object* v___x_3503_; 
v___x_3502_ = lean_obj_once(&l_Lean_Expr_bvarIdx_x21___closed__2, &l_Lean_Expr_bvarIdx_x21___closed__2_once, _init_l_Lean_Expr_bvarIdx_x21___closed__2);
v___x_3503_ = l_panic___at___00Lean_Expr_bvarIdx_x21_spec__0(v___x_3502_);
return v___x_3503_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvarIdx_x21___boxed(lean_object* v_x_3504_){
_start:
{
lean_object* v_res_3505_; 
v_res_3505_ = l_Lean_Expr_bvarIdx_x21(v_x_3504_);
lean_dec_ref(v_x_3504_);
return v_res_3505_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_fvarId_x21_spec__0(lean_object* v_msg_3506_){
_start:
{
lean_object* v___x_3507_; lean_object* v___x_3508_; 
v___x_3507_ = lean_box(0);
v___x_3508_ = lean_panic_fn_borrowed(v___x_3507_, v_msg_3506_);
return v___x_3508_;
}
}
static lean_object* _init_l_Lean_Expr_fvarId_x21___closed__2(void){
_start:
{
lean_object* v___x_3511_; lean_object* v___x_3512_; lean_object* v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3515_; lean_object* v___x_3516_; 
v___x_3511_ = ((lean_object*)(l_Lean_Expr_fvarId_x21___closed__1));
v___x_3512_ = lean_unsigned_to_nat(14u);
v___x_3513_ = lean_unsigned_to_nat(1070u);
v___x_3514_ = ((lean_object*)(l_Lean_Expr_fvarId_x21___closed__0));
v___x_3515_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3516_ = l_mkPanicMessageWithDecl(v___x_3515_, v___x_3514_, v___x_3513_, v___x_3512_, v___x_3511_);
return v___x_3516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x21(lean_object* v_x_3517_){
_start:
{
if (lean_ptr_tag(v_x_3517_) == 1)
{
lean_object* v_fvarId_3518_; 
v_fvarId_3518_ = lean_ctor_get(v_x_3517_, 0);
lean_inc(v_fvarId_3518_);
return v_fvarId_3518_;
}
else
{
lean_object* v___x_3519_; lean_object* v___x_3520_; 
v___x_3519_ = lean_obj_once(&l_Lean_Expr_fvarId_x21___closed__2, &l_Lean_Expr_fvarId_x21___closed__2_once, _init_l_Lean_Expr_fvarId_x21___closed__2);
v___x_3520_ = l_panic___at___00Lean_Expr_fvarId_x21_spec__0(v___x_3519_);
return v___x_3520_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x21___boxed(lean_object* v_x_3521_){
_start:
{
lean_object* v_res_3522_; 
v_res_3522_ = l_Lean_Expr_fvarId_x21(v_x_3521_);
lean_dec_ref(v_x_3521_);
return v_res_3522_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x3f(lean_object* v_x_3523_){
_start:
{
if (lean_ptr_tag(v_x_3523_) == 1)
{
lean_object* v_fvarId_3524_; lean_object* v___x_3525_; 
v_fvarId_3524_ = lean_ctor_get(v_x_3523_, 0);
lean_inc(v_fvarId_3524_);
v___x_3525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3525_, 0, v_fvarId_3524_);
return v___x_3525_;
}
else
{
lean_object* v___x_3526_; 
v___x_3526_ = lean_box(0);
return v___x_3526_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x3f___boxed(lean_object* v_x_3527_){
_start:
{
lean_object* v_res_3528_; 
v_res_3528_ = l_Lean_Expr_fvarId_x3f(v_x_3527_);
lean_dec_ref(v_x_3527_);
return v_res_3528_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_mvarId_x21_spec__0(lean_object* v_msg_3529_){
_start:
{
lean_object* v___x_3530_; lean_object* v___x_3531_; 
v___x_3530_ = lean_box(0);
v___x_3531_ = lean_panic_fn_borrowed(v___x_3530_, v_msg_3529_);
return v___x_3531_;
}
}
static lean_object* _init_l_Lean_Expr_mvarId_x21___closed__2(void){
_start:
{
lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; 
v___x_3534_ = ((lean_object*)(l_Lean_Expr_mvarId_x21___closed__1));
v___x_3535_ = lean_unsigned_to_nat(14u);
v___x_3536_ = lean_unsigned_to_nat(1078u);
v___x_3537_ = ((lean_object*)(l_Lean_Expr_mvarId_x21___closed__0));
v___x_3538_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3539_ = l_mkPanicMessageWithDecl(v___x_3538_, v___x_3537_, v___x_3536_, v___x_3535_, v___x_3534_);
return v___x_3539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvarId_x21(lean_object* v_x_3540_){
_start:
{
if (lean_ptr_tag(v_x_3540_) == 2)
{
lean_object* v_mvarId_3541_; 
v_mvarId_3541_ = lean_ctor_get(v_x_3540_, 0);
lean_inc(v_mvarId_3541_);
return v_mvarId_3541_;
}
else
{
lean_object* v___x_3542_; lean_object* v___x_3543_; 
v___x_3542_ = lean_obj_once(&l_Lean_Expr_mvarId_x21___closed__2, &l_Lean_Expr_mvarId_x21___closed__2_once, _init_l_Lean_Expr_mvarId_x21___closed__2);
v___x_3543_ = l_panic___at___00Lean_Expr_mvarId_x21_spec__0(v___x_3542_);
return v___x_3543_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvarId_x21___boxed(lean_object* v_x_3544_){
_start:
{
lean_object* v_res_3545_; 
v_res_3545_ = l_Lean_Expr_mvarId_x21(v_x_3544_);
lean_dec_ref(v_x_3544_);
return v_res_3545_;
}
}
static lean_object* _init_l_Lean_Expr_bindingName_x21___closed__2(void){
_start:
{
lean_object* v___x_3548_; lean_object* v___x_3549_; lean_object* v___x_3550_; lean_object* v___x_3551_; lean_object* v___x_3552_; lean_object* v___x_3553_; 
v___x_3548_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__1));
v___x_3549_ = lean_unsigned_to_nat(23u);
v___x_3550_ = lean_unsigned_to_nat(1083u);
v___x_3551_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__0));
v___x_3552_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3553_ = l_mkPanicMessageWithDecl(v___x_3552_, v___x_3551_, v___x_3550_, v___x_3549_, v___x_3548_);
return v___x_3553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingName_x21(lean_object* v_x_3554_){
_start:
{
switch(lean_ptr_tag(v_x_3554_))
{
case 7:
{
lean_object* v_binderName_3555_; 
v_binderName_3555_ = lean_ctor_get(v_x_3554_, 0);
lean_inc(v_binderName_3555_);
return v_binderName_3555_;
}
case 6:
{
lean_object* v_binderName_3556_; 
v_binderName_3556_ = lean_ctor_get(v_x_3554_, 0);
lean_inc(v_binderName_3556_);
return v_binderName_3556_;
}
default: 
{
lean_object* v___x_3557_; lean_object* v___x_3558_; 
v___x_3557_ = lean_obj_once(&l_Lean_Expr_bindingName_x21___closed__2, &l_Lean_Expr_bindingName_x21___closed__2_once, _init_l_Lean_Expr_bindingName_x21___closed__2);
v___x_3558_ = l_panic___at___00Lean_Expr_constName_x21_spec__0(v___x_3557_);
return v___x_3558_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingName_x21___boxed(lean_object* v_x_3559_){
_start:
{
lean_object* v_res_3560_; 
v_res_3560_ = l_Lean_Expr_bindingName_x21(v_x_3559_);
lean_dec_ref(v_x_3559_);
return v_res_3560_;
}
}
static lean_object* _init_l_Lean_Expr_bindingDomain_x21___closed__1(void){
_start:
{
lean_object* v___x_3562_; lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; lean_object* v___x_3567_; 
v___x_3562_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__1));
v___x_3563_ = lean_unsigned_to_nat(23u);
v___x_3564_ = lean_unsigned_to_nat(1088u);
v___x_3565_ = ((lean_object*)(l_Lean_Expr_bindingDomain_x21___closed__0));
v___x_3566_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3567_ = l_mkPanicMessageWithDecl(v___x_3566_, v___x_3565_, v___x_3564_, v___x_3563_, v___x_3562_);
return v___x_3567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingDomain_x21(lean_object* v_x_3568_){
_start:
{
switch(lean_ptr_tag(v_x_3568_))
{
case 7:
{
lean_object* v_binderType_3569_; 
v_binderType_3569_ = lean_ctor_get(v_x_3568_, 1);
lean_inc_ref(v_binderType_3569_);
return v_binderType_3569_;
}
case 6:
{
lean_object* v_binderType_3570_; 
v_binderType_3570_ = lean_ctor_get(v_x_3568_, 1);
lean_inc_ref(v_binderType_3570_);
return v_binderType_3570_;
}
default: 
{
lean_object* v___x_3571_; lean_object* v___x_3572_; 
v___x_3571_ = lean_obj_once(&l_Lean_Expr_bindingDomain_x21___closed__1, &l_Lean_Expr_bindingDomain_x21___closed__1_once, _init_l_Lean_Expr_bindingDomain_x21___closed__1);
v___x_3572_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3571_);
return v___x_3572_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingDomain_x21___boxed(lean_object* v_x_3573_){
_start:
{
lean_object* v_res_3574_; 
v_res_3574_ = l_Lean_Expr_bindingDomain_x21(v_x_3573_);
lean_dec_ref(v_x_3573_);
return v_res_3574_;
}
}
static lean_object* _init_l_Lean_Expr_bindingBody_x21___closed__1(void){
_start:
{
lean_object* v___x_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; lean_object* v___x_3579_; lean_object* v___x_3580_; lean_object* v___x_3581_; 
v___x_3576_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__1));
v___x_3577_ = lean_unsigned_to_nat(23u);
v___x_3578_ = lean_unsigned_to_nat(1093u);
v___x_3579_ = ((lean_object*)(l_Lean_Expr_bindingBody_x21___closed__0));
v___x_3580_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3581_ = l_mkPanicMessageWithDecl(v___x_3580_, v___x_3579_, v___x_3578_, v___x_3577_, v___x_3576_);
return v___x_3581_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingBody_x21(lean_object* v_x_3582_){
_start:
{
switch(lean_ptr_tag(v_x_3582_))
{
case 7:
{
lean_object* v_body_3583_; 
v_body_3583_ = lean_ctor_get(v_x_3582_, 2);
lean_inc_ref(v_body_3583_);
return v_body_3583_;
}
case 6:
{
lean_object* v_body_3584_; 
v_body_3584_ = lean_ctor_get(v_x_3582_, 2);
lean_inc_ref(v_body_3584_);
return v_body_3584_;
}
default: 
{
lean_object* v___x_3585_; lean_object* v___x_3586_; 
v___x_3585_ = lean_obj_once(&l_Lean_Expr_bindingBody_x21___closed__1, &l_Lean_Expr_bindingBody_x21___closed__1_once, _init_l_Lean_Expr_bindingBody_x21___closed__1);
v___x_3586_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3585_);
return v___x_3586_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingBody_x21___boxed(lean_object* v_x_3587_){
_start:
{
lean_object* v_res_3588_; 
v_res_3588_ = l_Lean_Expr_bindingBody_x21(v_x_3587_);
lean_dec_ref(v_x_3587_);
return v_res_3588_;
}
}
LEAN_EXPORT uint8_t l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0(lean_object* v_msg_3589_){
_start:
{
uint8_t v___x_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; uint8_t v___x_3593_; 
v___x_3590_ = 0;
v___x_3591_ = lean_box(v___x_3590_);
v___x_3592_ = lean_panic_fn_borrowed(v___x_3591_, v_msg_3589_);
lean_dec(v___x_3591_);
v___x_3593_ = lean_unbox(v___x_3592_);
lean_dec(v___x_3592_);
return v___x_3593_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0___boxed(lean_object* v_msg_3594_){
_start:
{
uint8_t v_res_3595_; lean_object* v_r_3596_; 
v_res_3595_ = l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0(v_msg_3594_);
v_r_3596_ = lean_box(v_res_3595_);
return v_r_3596_;
}
}
static lean_object* _init_l_Lean_Expr_bindingInfo_x21___closed__1(void){
_start:
{
lean_object* v___x_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; lean_object* v___x_3603_; 
v___x_3598_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__1));
v___x_3599_ = lean_unsigned_to_nat(24u);
v___x_3600_ = lean_unsigned_to_nat(1098u);
v___x_3601_ = ((lean_object*)(l_Lean_Expr_bindingInfo_x21___closed__0));
v___x_3602_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3603_ = l_mkPanicMessageWithDecl(v___x_3602_, v___x_3601_, v___x_3600_, v___x_3599_, v___x_3598_);
return v___x_3603_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_bindingInfo_x21(lean_object* v_x_3604_){
_start:
{
switch(lean_ptr_tag(v_x_3604_))
{
case 7:
{
uint8_t v_binderInfo_3605_; 
v_binderInfo_3605_ = lean_ctor_get_uint8(v_x_3604_, sizeof(void*)*3 + 8);
return v_binderInfo_3605_;
}
case 6:
{
uint8_t v_binderInfo_3606_; 
v_binderInfo_3606_ = lean_ctor_get_uint8(v_x_3604_, sizeof(void*)*3 + 8);
return v_binderInfo_3606_;
}
default: 
{
lean_object* v___x_3607_; uint8_t v___x_3608_; 
v___x_3607_ = lean_obj_once(&l_Lean_Expr_bindingInfo_x21___closed__1, &l_Lean_Expr_bindingInfo_x21___closed__1_once, _init_l_Lean_Expr_bindingInfo_x21___closed__1);
v___x_3608_ = l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0(v___x_3607_);
return v___x_3608_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingInfo_x21___boxed(lean_object* v_x_3609_){
_start:
{
uint8_t v_res_3610_; lean_object* v_r_3611_; 
v_res_3610_ = l_Lean_Expr_bindingInfo_x21(v_x_3609_);
lean_dec_ref(v_x_3609_);
v_r_3611_ = lean_box(v_res_3610_);
return v_r_3611_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallName___redArg(lean_object* v_x_3612_){
_start:
{
lean_object* v_binderName_3613_; 
v_binderName_3613_ = lean_ctor_get(v_x_3612_, 0);
lean_inc(v_binderName_3613_);
return v_binderName_3613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallName___redArg___boxed(lean_object* v_x_3614_){
_start:
{
lean_object* v_res_3615_; 
v_res_3615_ = l_Lean_Expr_forallName___redArg(v_x_3614_);
lean_dec_ref(v_x_3614_);
return v_res_3615_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallName(lean_object* v_x_3616_, lean_object* v_x_3617_){
_start:
{
lean_object* v_binderName_3618_; 
v_binderName_3618_ = lean_ctor_get(v_x_3616_, 0);
lean_inc(v_binderName_3618_);
return v_binderName_3618_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallName___boxed(lean_object* v_x_3619_, lean_object* v_x_3620_){
_start:
{
lean_object* v_res_3621_; 
v_res_3621_ = l_Lean_Expr_forallName(v_x_3619_, v_x_3620_);
lean_dec_ref(v_x_3619_);
return v_res_3621_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain___redArg(lean_object* v_x_3622_){
_start:
{
lean_object* v_binderType_3623_; 
v_binderType_3623_ = lean_ctor_get(v_x_3622_, 1);
lean_inc_ref(v_binderType_3623_);
return v_binderType_3623_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain___redArg___boxed(lean_object* v_x_3624_){
_start:
{
lean_object* v_res_3625_; 
v_res_3625_ = l_Lean_Expr_forallDomain___redArg(v_x_3624_);
lean_dec_ref(v_x_3624_);
return v_res_3625_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain(lean_object* v_x_3626_, lean_object* v_x_3627_){
_start:
{
lean_object* v_binderType_3628_; 
v_binderType_3628_ = lean_ctor_get(v_x_3626_, 1);
lean_inc_ref(v_binderType_3628_);
return v_binderType_3628_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain___boxed(lean_object* v_x_3629_, lean_object* v_x_3630_){
_start:
{
lean_object* v_res_3631_; 
v_res_3631_ = l_Lean_Expr_forallDomain(v_x_3629_, v_x_3630_);
lean_dec_ref(v_x_3629_);
return v_res_3631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody___redArg(lean_object* v_x_3632_){
_start:
{
lean_object* v_body_3633_; 
v_body_3633_ = lean_ctor_get(v_x_3632_, 2);
lean_inc_ref(v_body_3633_);
return v_body_3633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody___redArg___boxed(lean_object* v_x_3634_){
_start:
{
lean_object* v_res_3635_; 
v_res_3635_ = l_Lean_Expr_forallBody___redArg(v_x_3634_);
lean_dec_ref(v_x_3634_);
return v_res_3635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody(lean_object* v_x_3636_, lean_object* v_x_3637_){
_start:
{
lean_object* v_body_3638_; 
v_body_3638_ = lean_ctor_get(v_x_3636_, 2);
lean_inc_ref(v_body_3638_);
return v_body_3638_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody___boxed(lean_object* v_x_3639_, lean_object* v_x_3640_){
_start:
{
lean_object* v_res_3641_; 
v_res_3641_ = l_Lean_Expr_forallBody(v_x_3639_, v_x_3640_);
lean_dec_ref(v_x_3639_);
return v_res_3641_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_forallInfo___redArg(lean_object* v_x_3642_){
_start:
{
uint8_t v_binderInfo_3643_; 
v_binderInfo_3643_ = lean_ctor_get_uint8(v_x_3642_, sizeof(void*)*3 + 8);
return v_binderInfo_3643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallInfo___redArg___boxed(lean_object* v_x_3644_){
_start:
{
uint8_t v_res_3645_; lean_object* v_r_3646_; 
v_res_3645_ = l_Lean_Expr_forallInfo___redArg(v_x_3644_);
lean_dec_ref(v_x_3644_);
v_r_3646_ = lean_box(v_res_3645_);
return v_r_3646_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_forallInfo(lean_object* v_x_3647_, lean_object* v_x_3648_){
_start:
{
uint8_t v_binderInfo_3649_; 
v_binderInfo_3649_ = lean_ctor_get_uint8(v_x_3647_, sizeof(void*)*3 + 8);
return v_binderInfo_3649_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallInfo___boxed(lean_object* v_x_3650_, lean_object* v_x_3651_){
_start:
{
uint8_t v_res_3652_; lean_object* v_r_3653_; 
v_res_3652_ = l_Lean_Expr_forallInfo(v_x_3650_, v_x_3651_);
lean_dec_ref(v_x_3650_);
v_r_3653_ = lean_box(v_res_3652_);
return v_r_3653_;
}
}
static lean_object* _init_l_Lean_Expr_letName_x21___closed__2(void){
_start:
{
lean_object* v___x_3656_; lean_object* v___x_3657_; lean_object* v___x_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; 
v___x_3656_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3657_ = lean_unsigned_to_nat(17u);
v___x_3658_ = lean_unsigned_to_nat(1114u);
v___x_3659_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__0));
v___x_3660_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3661_ = l_mkPanicMessageWithDecl(v___x_3660_, v___x_3659_, v___x_3658_, v___x_3657_, v___x_3656_);
return v___x_3661_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letName_x21(lean_object* v_x_3662_){
_start:
{
if (lean_ptr_tag(v_x_3662_) == 8)
{
lean_object* v_declName_3663_; 
v_declName_3663_ = lean_ctor_get(v_x_3662_, 0);
lean_inc(v_declName_3663_);
return v_declName_3663_;
}
else
{
lean_object* v___x_3664_; lean_object* v___x_3665_; 
v___x_3664_ = lean_obj_once(&l_Lean_Expr_letName_x21___closed__2, &l_Lean_Expr_letName_x21___closed__2_once, _init_l_Lean_Expr_letName_x21___closed__2);
v___x_3665_ = l_panic___at___00Lean_Expr_constName_x21_spec__0(v___x_3664_);
return v___x_3665_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letName_x21___boxed(lean_object* v_x_3666_){
_start:
{
lean_object* v_res_3667_; 
v_res_3667_ = l_Lean_Expr_letName_x21(v_x_3666_);
lean_dec_ref(v_x_3666_);
return v_res_3667_;
}
}
static lean_object* _init_l_Lean_Expr_letType_x21___closed__1(void){
_start:
{
lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; lean_object* v___x_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; 
v___x_3669_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3670_ = lean_unsigned_to_nat(19u);
v___x_3671_ = lean_unsigned_to_nat(1118u);
v___x_3672_ = ((lean_object*)(l_Lean_Expr_letType_x21___closed__0));
v___x_3673_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3674_ = l_mkPanicMessageWithDecl(v___x_3673_, v___x_3672_, v___x_3671_, v___x_3670_, v___x_3669_);
return v___x_3674_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letType_x21(lean_object* v_x_3675_){
_start:
{
if (lean_ptr_tag(v_x_3675_) == 8)
{
lean_object* v_type_3676_; 
v_type_3676_ = lean_ctor_get(v_x_3675_, 1);
lean_inc_ref(v_type_3676_);
return v_type_3676_;
}
else
{
lean_object* v___x_3677_; lean_object* v___x_3678_; 
v___x_3677_ = lean_obj_once(&l_Lean_Expr_letType_x21___closed__1, &l_Lean_Expr_letType_x21___closed__1_once, _init_l_Lean_Expr_letType_x21___closed__1);
v___x_3678_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3677_);
return v___x_3678_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letType_x21___boxed(lean_object* v_x_3679_){
_start:
{
lean_object* v_res_3680_; 
v_res_3680_ = l_Lean_Expr_letType_x21(v_x_3679_);
lean_dec_ref(v_x_3679_);
return v_res_3680_;
}
}
static lean_object* _init_l_Lean_Expr_letValue_x21___closed__1(void){
_start:
{
lean_object* v___x_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; 
v___x_3682_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3683_ = lean_unsigned_to_nat(21u);
v___x_3684_ = lean_unsigned_to_nat(1122u);
v___x_3685_ = ((lean_object*)(l_Lean_Expr_letValue_x21___closed__0));
v___x_3686_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3687_ = l_mkPanicMessageWithDecl(v___x_3686_, v___x_3685_, v___x_3684_, v___x_3683_, v___x_3682_);
return v___x_3687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letValue_x21(lean_object* v_x_3688_){
_start:
{
if (lean_ptr_tag(v_x_3688_) == 8)
{
lean_object* v_value_3689_; 
v_value_3689_ = lean_ctor_get(v_x_3688_, 2);
lean_inc_ref(v_value_3689_);
return v_value_3689_;
}
else
{
lean_object* v___x_3690_; lean_object* v___x_3691_; 
v___x_3690_ = lean_obj_once(&l_Lean_Expr_letValue_x21___closed__1, &l_Lean_Expr_letValue_x21___closed__1_once, _init_l_Lean_Expr_letValue_x21___closed__1);
v___x_3691_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3690_);
return v___x_3691_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letValue_x21___boxed(lean_object* v_x_3692_){
_start:
{
lean_object* v_res_3693_; 
v_res_3693_ = l_Lean_Expr_letValue_x21(v_x_3692_);
lean_dec_ref(v_x_3692_);
return v_res_3693_;
}
}
static lean_object* _init_l_Lean_Expr_letBody_x21___closed__1(void){
_start:
{
lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; lean_object* v___x_3699_; lean_object* v___x_3700_; 
v___x_3695_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3696_ = lean_unsigned_to_nat(23u);
v___x_3697_ = lean_unsigned_to_nat(1126u);
v___x_3698_ = ((lean_object*)(l_Lean_Expr_letBody_x21___closed__0));
v___x_3699_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3700_ = l_mkPanicMessageWithDecl(v___x_3699_, v___x_3698_, v___x_3697_, v___x_3696_, v___x_3695_);
return v___x_3700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letBody_x21(lean_object* v_x_3701_){
_start:
{
if (lean_ptr_tag(v_x_3701_) == 8)
{
lean_object* v_body_3702_; 
v_body_3702_ = lean_ctor_get(v_x_3701_, 3);
lean_inc_ref(v_body_3702_);
return v_body_3702_;
}
else
{
lean_object* v___x_3703_; lean_object* v___x_3704_; 
v___x_3703_ = lean_obj_once(&l_Lean_Expr_letBody_x21___closed__1, &l_Lean_Expr_letBody_x21___closed__1_once, _init_l_Lean_Expr_letBody_x21___closed__1);
v___x_3704_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3703_);
return v___x_3704_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letBody_x21___boxed(lean_object* v_x_3705_){
_start:
{
lean_object* v_res_3706_; 
v_res_3706_ = l_Lean_Expr_letBody_x21(v_x_3705_);
lean_dec_ref(v_x_3705_);
return v_res_3706_;
}
}
LEAN_EXPORT uint8_t l_panic___at___00Lean_Expr_letNondep_x21_spec__0(lean_object* v_msg_3707_){
_start:
{
uint8_t v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; uint8_t v___x_3711_; 
v___x_3708_ = 0;
v___x_3709_ = lean_box(v___x_3708_);
v___x_3710_ = lean_panic_fn_borrowed(v___x_3709_, v_msg_3707_);
lean_dec(v___x_3709_);
v___x_3711_ = lean_unbox(v___x_3710_);
lean_dec(v___x_3710_);
return v___x_3711_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_letNondep_x21_spec__0___boxed(lean_object* v_msg_3712_){
_start:
{
uint8_t v_res_3713_; lean_object* v_r_3714_; 
v_res_3713_ = l_panic___at___00Lean_Expr_letNondep_x21_spec__0(v_msg_3712_);
v_r_3714_ = lean_box(v_res_3713_);
return v_r_3714_;
}
}
static lean_object* _init_l_Lean_Expr_letNondep_x21___closed__1(void){
_start:
{
lean_object* v___x_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; 
v___x_3716_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3717_ = lean_unsigned_to_nat(27u);
v___x_3718_ = lean_unsigned_to_nat(1130u);
v___x_3719_ = ((lean_object*)(l_Lean_Expr_letNondep_x21___closed__0));
v___x_3720_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3721_ = l_mkPanicMessageWithDecl(v___x_3720_, v___x_3719_, v___x_3718_, v___x_3717_, v___x_3716_);
return v___x_3721_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_letNondep_x21(lean_object* v_x_3722_){
_start:
{
if (lean_ptr_tag(v_x_3722_) == 8)
{
uint8_t v_nondep_3723_; 
v_nondep_3723_ = lean_ctor_get_uint8(v_x_3722_, sizeof(void*)*4 + 8);
return v_nondep_3723_;
}
else
{
lean_object* v___x_3724_; uint8_t v___x_3725_; 
v___x_3724_ = lean_obj_once(&l_Lean_Expr_letNondep_x21___closed__1, &l_Lean_Expr_letNondep_x21___closed__1_once, _init_l_Lean_Expr_letNondep_x21___closed__1);
v___x_3725_ = l_panic___at___00Lean_Expr_letNondep_x21_spec__0(v___x_3724_);
return v___x_3725_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letNondep_x21___boxed(lean_object* v_x_3726_){
_start:
{
uint8_t v_res_3727_; lean_object* v_r_3728_; 
v_res_3727_ = l_Lean_Expr_letNondep_x21(v_x_3726_);
lean_dec_ref(v_x_3726_);
v_r_3728_ = lean_box(v_res_3727_);
return v_r_3728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_consumeMData(lean_object* v_x_3729_){
_start:
{
if (lean_ptr_tag(v_x_3729_) == 10)
{
lean_object* v_expr_3730_; 
v_expr_3730_ = lean_ctor_get(v_x_3729_, 1);
v_x_3729_ = v_expr_3730_;
goto _start;
}
else
{
lean_inc_ref(v_x_3729_);
return v_x_3729_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_consumeMData___boxed(lean_object* v_x_3732_){
_start:
{
lean_object* v_res_3733_; 
v_res_3733_ = l_Lean_Expr_consumeMData(v_x_3732_);
lean_dec_ref(v_x_3732_);
return v_res_3733_;
}
}
static lean_object* _init_l_Lean_Expr_mdataExpr_x21___closed__2(void){
_start:
{
lean_object* v___x_3736_; lean_object* v___x_3737_; lean_object* v___x_3738_; lean_object* v___x_3739_; lean_object* v___x_3740_; lean_object* v___x_3741_; 
v___x_3736_ = ((lean_object*)(l_Lean_Expr_mdataExpr_x21___closed__1));
v___x_3737_ = lean_unsigned_to_nat(17u);
v___x_3738_ = lean_unsigned_to_nat(1138u);
v___x_3739_ = ((lean_object*)(l_Lean_Expr_mdataExpr_x21___closed__0));
v___x_3740_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3741_ = l_mkPanicMessageWithDecl(v___x_3740_, v___x_3739_, v___x_3738_, v___x_3737_, v___x_3736_);
return v___x_3741_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdataExpr_x21(lean_object* v_x_3742_){
_start:
{
if (lean_ptr_tag(v_x_3742_) == 10)
{
lean_object* v_expr_3743_; 
v_expr_3743_ = lean_ctor_get(v_x_3742_, 1);
lean_inc_ref(v_expr_3743_);
return v_expr_3743_;
}
else
{
lean_object* v___x_3744_; lean_object* v___x_3745_; 
v___x_3744_ = lean_obj_once(&l_Lean_Expr_mdataExpr_x21___closed__2, &l_Lean_Expr_mdataExpr_x21___closed__2_once, _init_l_Lean_Expr_mdataExpr_x21___closed__2);
v___x_3745_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3744_);
return v___x_3745_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdataExpr_x21___boxed(lean_object* v_x_3746_){
_start:
{
lean_object* v_res_3747_; 
v_res_3747_ = l_Lean_Expr_mdataExpr_x21(v_x_3746_);
lean_dec_ref(v_x_3746_);
return v_res_3747_;
}
}
static lean_object* _init_l_Lean_Expr_projExpr_x21___closed__2(void){
_start:
{
lean_object* v___x_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; lean_object* v___x_3755_; 
v___x_3750_ = ((lean_object*)(l_Lean_Expr_projExpr_x21___closed__1));
v___x_3751_ = lean_unsigned_to_nat(18u);
v___x_3752_ = lean_unsigned_to_nat(1142u);
v___x_3753_ = ((lean_object*)(l_Lean_Expr_projExpr_x21___closed__0));
v___x_3754_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3755_ = l_mkPanicMessageWithDecl(v___x_3754_, v___x_3753_, v___x_3752_, v___x_3751_, v___x_3750_);
return v___x_3755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_projExpr_x21(lean_object* v_x_3756_){
_start:
{
if (lean_ptr_tag(v_x_3756_) == 11)
{
lean_object* v_struct_3757_; 
v_struct_3757_ = lean_ctor_get(v_x_3756_, 2);
lean_inc_ref(v_struct_3757_);
return v_struct_3757_;
}
else
{
lean_object* v___x_3758_; lean_object* v___x_3759_; 
v___x_3758_ = lean_obj_once(&l_Lean_Expr_projExpr_x21___closed__2, &l_Lean_Expr_projExpr_x21___closed__2_once, _init_l_Lean_Expr_projExpr_x21___closed__2);
v___x_3759_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3758_);
return v___x_3759_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_projExpr_x21___boxed(lean_object* v_x_3760_){
_start:
{
lean_object* v_res_3761_; 
v_res_3761_ = l_Lean_Expr_projExpr_x21(v_x_3760_);
lean_dec_ref(v_x_3760_);
return v_res_3761_;
}
}
static lean_object* _init_l_Lean_Expr_projIdx_x21___closed__1(void){
_start:
{
lean_object* v___x_3763_; lean_object* v___x_3764_; lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; 
v___x_3763_ = ((lean_object*)(l_Lean_Expr_projExpr_x21___closed__1));
v___x_3764_ = lean_unsigned_to_nat(18u);
v___x_3765_ = lean_unsigned_to_nat(1146u);
v___x_3766_ = ((lean_object*)(l_Lean_Expr_projIdx_x21___closed__0));
v___x_3767_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3768_ = l_mkPanicMessageWithDecl(v___x_3767_, v___x_3766_, v___x_3765_, v___x_3764_, v___x_3763_);
return v___x_3768_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_projIdx_x21(lean_object* v_x_3769_){
_start:
{
if (lean_ptr_tag(v_x_3769_) == 11)
{
lean_object* v_idx_3770_; 
v_idx_3770_ = lean_ctor_get(v_x_3769_, 1);
lean_inc(v_idx_3770_);
return v_idx_3770_;
}
else
{
lean_object* v___x_3771_; lean_object* v___x_3772_; 
v___x_3771_ = lean_obj_once(&l_Lean_Expr_projIdx_x21___closed__1, &l_Lean_Expr_projIdx_x21___closed__1_once, _init_l_Lean_Expr_projIdx_x21___closed__1);
v___x_3772_ = l_panic___at___00Lean_Expr_bvarIdx_x21_spec__0(v___x_3771_);
return v___x_3772_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_projIdx_x21___boxed(lean_object* v_x_3773_){
_start:
{
lean_object* v_res_3774_; 
v_res_3774_ = l_Lean_Expr_projIdx_x21(v_x_3773_);
lean_dec_ref(v_x_3773_);
return v_res_3774_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBody(lean_object* v_x_3775_){
_start:
{
if (lean_ptr_tag(v_x_3775_) == 7)
{
lean_object* v_body_3776_; 
v_body_3776_ = lean_ctor_get(v_x_3775_, 2);
v_x_3775_ = v_body_3776_;
goto _start;
}
else
{
lean_inc_ref(v_x_3775_);
return v_x_3775_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBody___boxed(lean_object* v_x_3778_){
_start:
{
lean_object* v_res_3779_; 
v_res_3779_ = l_Lean_Expr_getForallBody(v_x_3778_);
lean_dec_ref(v_x_3778_);
return v_res_3779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBodyMaxDepth(lean_object* v_x_3780_, lean_object* v_x_3781_){
_start:
{
lean_object* v_zero_3782_; uint8_t v_isZero_3783_; 
v_zero_3782_ = lean_unsigned_to_nat(0u);
v_isZero_3783_ = lean_nat_dec_eq(v_x_3780_, v_zero_3782_);
if (v_isZero_3783_ == 1)
{
lean_dec(v_x_3780_);
lean_inc_ref(v_x_3781_);
return v_x_3781_;
}
else
{
if (lean_ptr_tag(v_x_3781_) == 7)
{
lean_object* v_body_3784_; lean_object* v_one_3785_; lean_object* v_n_3786_; 
v_body_3784_ = lean_ctor_get(v_x_3781_, 2);
v_one_3785_ = lean_unsigned_to_nat(1u);
v_n_3786_ = lean_nat_sub(v_x_3780_, v_one_3785_);
lean_dec(v_x_3780_);
v_x_3780_ = v_n_3786_;
v_x_3781_ = v_body_3784_;
goto _start;
}
else
{
lean_dec(v_x_3780_);
lean_inc_ref(v_x_3781_);
return v_x_3781_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBodyMaxDepth___boxed(lean_object* v_x_3788_, lean_object* v_x_3789_){
_start:
{
lean_object* v_res_3790_; 
v_res_3790_ = l_Lean_Expr_getForallBodyMaxDepth(v_x_3788_, v_x_3789_);
lean_dec_ref(v_x_3789_);
return v_res_3790_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBinderNames(lean_object* v_x_3791_){
_start:
{
if (lean_ptr_tag(v_x_3791_) == 7)
{
lean_object* v_binderName_3792_; lean_object* v_body_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; 
v_binderName_3792_ = lean_ctor_get(v_x_3791_, 0);
v_body_3793_ = lean_ctor_get(v_x_3791_, 2);
v___x_3794_ = l_Lean_Expr_getForallBinderNames(v_body_3793_);
lean_inc(v_binderName_3792_);
v___x_3795_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3795_, 0, v_binderName_3792_);
lean_ctor_set(v___x_3795_, 1, v___x_3794_);
return v___x_3795_;
}
else
{
lean_object* v___x_3796_; 
v___x_3796_ = lean_box(0);
return v___x_3796_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBinderNames___boxed(lean_object* v_x_3797_){
_start:
{
lean_object* v_res_3798_; 
v_res_3798_ = l_Lean_Expr_getForallBinderNames(v_x_3797_);
lean_dec_ref(v_x_3797_);
return v_res_3798_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadForalls(lean_object* v_x_3799_){
_start:
{
switch(lean_ptr_tag(v_x_3799_))
{
case 10:
{
lean_object* v_expr_3800_; 
v_expr_3800_ = lean_ctor_get(v_x_3799_, 1);
v_x_3799_ = v_expr_3800_;
goto _start;
}
case 7:
{
lean_object* v_body_3802_; lean_object* v___x_3803_; lean_object* v___x_3804_; lean_object* v___x_3805_; 
v_body_3802_ = lean_ctor_get(v_x_3799_, 2);
v___x_3803_ = l_Lean_Expr_getNumHeadForalls(v_body_3802_);
v___x_3804_ = lean_unsigned_to_nat(1u);
v___x_3805_ = lean_nat_add(v___x_3803_, v___x_3804_);
lean_dec(v___x_3803_);
return v___x_3805_;
}
default: 
{
lean_object* v___x_3806_; 
v___x_3806_ = lean_unsigned_to_nat(0u);
return v___x_3806_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadForalls___boxed(lean_object* v_x_3807_){
_start:
{
lean_object* v_res_3808_; 
v_res_3808_ = l_Lean_Expr_getNumHeadForalls(v_x_3807_);
lean_dec_ref(v_x_3807_);
return v_res_3808_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn(lean_object* v_x_3809_){
_start:
{
if (lean_ptr_tag(v_x_3809_) == 5)
{
lean_object* v_fn_3810_; 
v_fn_3810_ = lean_ctor_get(v_x_3809_, 0);
v_x_3809_ = v_fn_3810_;
goto _start;
}
else
{
lean_inc_ref(v_x_3809_);
return v_x_3809_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn___boxed(lean_object* v_x_3812_){
_start:
{
lean_object* v_res_3813_; 
v_res_3813_ = l_Lean_Expr_getAppFn(v_x_3812_);
lean_dec_ref(v_x_3812_);
return v_res_3813_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn_x27(lean_object* v_x_3814_){
_start:
{
switch(lean_ptr_tag(v_x_3814_))
{
case 5:
{
lean_object* v_fn_3815_; 
v_fn_3815_ = lean_ctor_get(v_x_3814_, 0);
v_x_3814_ = v_fn_3815_;
goto _start;
}
case 10:
{
lean_object* v_expr_3817_; 
v_expr_3817_ = lean_ctor_get(v_x_3814_, 1);
v_x_3814_ = v_expr_3817_;
goto _start;
}
default: 
{
lean_inc_ref(v_x_3814_);
return v_x_3814_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn_x27___boxed(lean_object* v_x_3819_){
_start:
{
lean_object* v_res_3820_; 
v_res_3820_ = l_Lean_Expr_getAppFn_x27(v_x_3819_);
lean_dec_ref(v_x_3819_);
return v_res_3820_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAppOf(lean_object* v_e_3821_, lean_object* v_n_3822_){
_start:
{
lean_object* v___x_3823_; 
v___x_3823_ = l_Lean_Expr_getAppFn(v_e_3821_);
if (lean_ptr_tag(v___x_3823_) == 4)
{
lean_object* v_declName_3824_; uint8_t v___x_3825_; 
v_declName_3824_ = lean_ctor_get(v___x_3823_, 0);
lean_inc(v_declName_3824_);
lean_dec_ref_known(v___x_3823_, 2);
v___x_3825_ = lean_name_eq(v_declName_3824_, v_n_3822_);
lean_dec(v_declName_3824_);
return v___x_3825_;
}
else
{
uint8_t v___x_3826_; 
lean_dec_ref(v___x_3823_);
v___x_3826_ = 0;
return v___x_3826_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAppOf___boxed(lean_object* v_e_3827_, lean_object* v_n_3828_){
_start:
{
uint8_t v_res_3829_; lean_object* v_r_3830_; 
v_res_3829_ = l_Lean_Expr_isAppOf(v_e_3827_, v_n_3828_);
lean_dec(v_n_3828_);
lean_dec_ref(v_e_3827_);
v_r_3830_ = lean_box(v_res_3829_);
return v_r_3830_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAppOfArity(lean_object* v_x_3831_, lean_object* v_x_3832_, lean_object* v_x_3833_){
_start:
{
switch(lean_ptr_tag(v_x_3831_))
{
case 4:
{
lean_object* v_declName_3834_; lean_object* v___x_3835_; uint8_t v___x_3836_; 
v_declName_3834_ = lean_ctor_get(v_x_3831_, 0);
v___x_3835_ = lean_unsigned_to_nat(0u);
v___x_3836_ = lean_nat_dec_eq(v_x_3833_, v___x_3835_);
lean_dec(v_x_3833_);
if (v___x_3836_ == 0)
{
return v___x_3836_;
}
else
{
uint8_t v___x_3837_; 
v___x_3837_ = lean_name_eq(v_declName_3834_, v_x_3832_);
return v___x_3837_;
}
}
case 5:
{
lean_object* v_fn_3838_; lean_object* v_zero_3839_; uint8_t v_isZero_3840_; 
v_fn_3838_ = lean_ctor_get(v_x_3831_, 0);
v_zero_3839_ = lean_unsigned_to_nat(0u);
v_isZero_3840_ = lean_nat_dec_eq(v_x_3833_, v_zero_3839_);
if (v_isZero_3840_ == 0)
{
lean_object* v_one_3841_; lean_object* v_n_3842_; 
v_one_3841_ = lean_unsigned_to_nat(1u);
v_n_3842_ = lean_nat_sub(v_x_3833_, v_one_3841_);
lean_dec(v_x_3833_);
v_x_3831_ = v_fn_3838_;
v_x_3833_ = v_n_3842_;
goto _start;
}
else
{
uint8_t v___x_3844_; 
lean_dec(v_x_3833_);
v___x_3844_ = 0;
return v___x_3844_;
}
}
default: 
{
uint8_t v___x_3845_; 
lean_dec(v_x_3833_);
v___x_3845_ = 0;
return v___x_3845_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAppOfArity___boxed(lean_object* v_x_3846_, lean_object* v_x_3847_, lean_object* v_x_3848_){
_start:
{
uint8_t v_res_3849_; lean_object* v_r_3850_; 
v_res_3849_ = l_Lean_Expr_isAppOfArity(v_x_3846_, v_x_3847_, v_x_3848_);
lean_dec(v_x_3847_);
lean_dec_ref(v_x_3846_);
v_r_3850_ = lean_box(v_res_3849_);
return v_r_3850_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAppOfArity_x27(lean_object* v_x_3851_, lean_object* v_x_3852_, lean_object* v_x_3853_){
_start:
{
switch(lean_ptr_tag(v_x_3851_))
{
case 10:
{
lean_object* v_expr_3854_; 
v_expr_3854_ = lean_ctor_get(v_x_3851_, 1);
v_x_3851_ = v_expr_3854_;
goto _start;
}
case 4:
{
lean_object* v_declName_3856_; lean_object* v___x_3857_; uint8_t v___x_3858_; 
v_declName_3856_ = lean_ctor_get(v_x_3851_, 0);
v___x_3857_ = lean_unsigned_to_nat(0u);
v___x_3858_ = lean_nat_dec_eq(v_x_3853_, v___x_3857_);
lean_dec(v_x_3853_);
if (v___x_3858_ == 0)
{
return v___x_3858_;
}
else
{
uint8_t v___x_3859_; 
v___x_3859_ = lean_name_eq(v_declName_3856_, v_x_3852_);
return v___x_3859_;
}
}
case 5:
{
lean_object* v_fn_3860_; lean_object* v_zero_3861_; uint8_t v_isZero_3862_; 
v_fn_3860_ = lean_ctor_get(v_x_3851_, 0);
v_zero_3861_ = lean_unsigned_to_nat(0u);
v_isZero_3862_ = lean_nat_dec_eq(v_x_3853_, v_zero_3861_);
if (v_isZero_3862_ == 0)
{
lean_object* v_one_3863_; lean_object* v_n_3864_; 
v_one_3863_ = lean_unsigned_to_nat(1u);
v_n_3864_ = lean_nat_sub(v_x_3853_, v_one_3863_);
lean_dec(v_x_3853_);
v_x_3851_ = v_fn_3860_;
v_x_3853_ = v_n_3864_;
goto _start;
}
else
{
uint8_t v___x_3866_; 
lean_dec(v_x_3853_);
v___x_3866_ = 0;
return v___x_3866_;
}
}
default: 
{
uint8_t v___x_3867_; 
lean_dec(v_x_3853_);
v___x_3867_ = 0;
return v___x_3867_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAppOfArity_x27___boxed(lean_object* v_x_3868_, lean_object* v_x_3869_, lean_object* v_x_3870_){
_start:
{
uint8_t v_res_3871_; lean_object* v_r_3872_; 
v_res_3871_ = l_Lean_Expr_isAppOfArity_x27(v_x_3868_, v_x_3869_, v_x_3870_);
lean_dec(v_x_3869_);
lean_dec_ref(v_x_3868_);
v_r_3872_ = lean_box(v_res_3871_);
return v_r_3872_;
}
}
LEAN_EXPORT uint64_t l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux(lean_object* v_x_3873_, uint64_t v_x_3874_){
_start:
{
if (lean_ptr_tag(v_x_3873_) == 5)
{
lean_object* v_fn_3875_; uint64_t v___x_3876_; uint64_t v___x_3877_; 
v_fn_3875_ = lean_ctor_get(v_x_3873_, 0);
v___x_3876_ = 1ULL;
v___x_3877_ = lean_uint64_add(v_x_3874_, v___x_3876_);
v_x_3873_ = v_fn_3875_;
v_x_3874_ = v___x_3877_;
goto _start;
}
else
{
return v_x_3874_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux___boxed(lean_object* v_x_3879_, lean_object* v_x_3880_){
_start:
{
uint64_t v_x_38__boxed_3881_; uint64_t v_res_3882_; lean_object* v_r_3883_; 
v_x_38__boxed_3881_ = lean_unbox_uint64(v_x_3880_);
lean_dec_ref(v_x_3880_);
v_res_3882_ = l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux(v_x_3879_, v_x_38__boxed_3881_);
lean_dec_ref(v_x_3879_);
v_r_3883_ = lean_box_uint64(v_res_3882_);
return v_r_3883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs(lean_object* v_e_3884_){
_start:
{
uint64_t v___x_3885_; uint64_t v___x_3886_; lean_object* v___x_3887_; 
v___x_3885_ = 0ULL;
v___x_3886_ = l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux(v_e_3884_, v___x_3885_);
v___x_3887_ = lean_uint64_to_nat(v___x_3886_);
return v___x_3887_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs___boxed(lean_object* v_e_3888_){
_start:
{
lean_object* v_res_3889_; 
v_res_3889_ = l_Lean_Expr_getAppNumArgs(v_e_3888_);
lean_dec_ref(v_e_3888_);
return v_res_3889_;
}
}
LEAN_EXPORT uint64_t l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go(lean_object* v_a_3890_, uint64_t v_a_3891_){
_start:
{
switch(lean_ptr_tag(v_a_3890_))
{
case 10:
{
lean_object* v_expr_3892_; 
v_expr_3892_ = lean_ctor_get(v_a_3890_, 1);
v_a_3890_ = v_expr_3892_;
goto _start;
}
case 5:
{
lean_object* v_fn_3894_; uint64_t v___x_3895_; uint64_t v___x_3896_; 
v_fn_3894_ = lean_ctor_get(v_a_3890_, 0);
v___x_3895_ = 1ULL;
v___x_3896_ = lean_uint64_add(v_a_3891_, v___x_3895_);
v_a_3890_ = v_fn_3894_;
v_a_3891_ = v___x_3896_;
goto _start;
}
default: 
{
return v_a_3891_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go___boxed(lean_object* v_a_3898_, lean_object* v_a_3899_){
_start:
{
uint64_t v_a_46__boxed_3900_; uint64_t v_res_3901_; lean_object* v_r_3902_; 
v_a_46__boxed_3900_ = lean_unbox_uint64(v_a_3899_);
lean_dec_ref(v_a_3899_);
v_res_3901_ = l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go(v_a_3898_, v_a_46__boxed_3900_);
lean_dec_ref(v_a_3898_);
v_r_3902_ = lean_box_uint64(v_res_3901_);
return v_r_3902_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs_x27(lean_object* v_e_3903_){
_start:
{
uint64_t v___x_3904_; uint64_t v___x_3905_; lean_object* v___x_3906_; 
v___x_3904_ = 0ULL;
v___x_3905_ = l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go(v_e_3903_, v___x_3904_);
v___x_3906_ = lean_uint64_to_nat(v___x_3905_);
return v___x_3906_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs_x27___boxed(lean_object* v_e_3907_){
_start:
{
lean_object* v_res_3908_; 
v_res_3908_ = l_Lean_Expr_getAppNumArgs_x27(v_e_3907_);
lean_dec_ref(v_e_3907_);
return v_res_3908_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppFn(lean_object* v_x_3909_, lean_object* v_x_3910_){
_start:
{
lean_object* v_zero_3911_; uint8_t v_isZero_3912_; 
v_zero_3911_ = lean_unsigned_to_nat(0u);
v_isZero_3912_ = lean_nat_dec_eq(v_x_3909_, v_zero_3911_);
if (v_isZero_3912_ == 0)
{
if (lean_ptr_tag(v_x_3910_) == 5)
{
lean_object* v_fn_3913_; lean_object* v_one_3914_; lean_object* v_n_3915_; 
v_fn_3913_ = lean_ctor_get(v_x_3910_, 0);
v_one_3914_ = lean_unsigned_to_nat(1u);
v_n_3915_ = lean_nat_sub(v_x_3909_, v_one_3914_);
lean_dec(v_x_3909_);
v_x_3909_ = v_n_3915_;
v_x_3910_ = v_fn_3913_;
goto _start;
}
else
{
lean_dec(v_x_3909_);
lean_inc_ref(v_x_3910_);
return v_x_3910_;
}
}
else
{
lean_dec(v_x_3909_);
lean_inc_ref(v_x_3910_);
return v_x_3910_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppFn___boxed(lean_object* v_x_3917_, lean_object* v_x_3918_){
_start:
{
lean_object* v_res_3919_; 
v_res_3919_ = l_Lean_Expr_getBoundedAppFn(v_x_3917_, v_x_3918_);
lean_dec_ref(v_x_3918_);
return v_res_3919_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object* v_cap_3920_, lean_object* v_x_3921_){
_start:
{
if (lean_ptr_tag(v_x_3921_) == 5)
{
lean_object* v_fn_3922_; lean_object* v_arg_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; 
v_fn_3922_ = lean_ctor_get(v_x_3921_, 0);
v_arg_3923_ = lean_ctor_get(v_x_3921_, 1);
v___x_3924_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_cap_3920_, v_fn_3922_);
lean_inc_ref(v_arg_3923_);
v___x_3925_ = lean_array_push(v___x_3924_, v_arg_3923_);
return v___x_3925_;
}
else
{
lean_object* v___x_3926_; 
v___x_3926_ = lean_mk_empty_array_with_capacity(v_cap_3920_);
return v___x_3926_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux___boxed(lean_object* v_cap_3927_, lean_object* v_x_3928_){
_start:
{
lean_object* v_res_3929_; 
v_res_3929_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_cap_3927_, v_x_3928_);
lean_dec_ref(v_x_3928_);
lean_dec(v_cap_3927_);
return v_res_3929_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgs(lean_object* v_e_3932_){
_start:
{
uint8_t v___x_3933_; 
v___x_3933_ = l_Lean_Expr_isApp(v_e_3932_);
if (v___x_3933_ == 0)
{
lean_object* v___x_3934_; 
v___x_3934_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
return v___x_3934_;
}
else
{
lean_object* v___x_3935_; lean_object* v___x_3936_; 
v___x_3935_ = l_Lean_Expr_getAppNumArgs(v_e_3932_);
v___x_3936_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3935_, v_e_3932_);
lean_dec(v___x_3935_);
return v___x_3936_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgs___boxed(lean_object* v_e_3937_){
_start:
{
lean_object* v_res_3938_; 
v_res_3938_ = l_Lean_Expr_getAppArgs(v_e_3937_);
lean_dec_ref(v_e_3937_);
return v_res_3938_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(lean_object* v_x_3939_, lean_object* v_x_3940_){
_start:
{
if (lean_ptr_tag(v_x_3939_) == 5)
{
lean_object* v_fn_3941_; lean_object* v_arg_3942_; lean_object* v___x_3943_; 
v_fn_3941_ = lean_ctor_get(v_x_3939_, 0);
v_arg_3942_ = lean_ctor_get(v_x_3939_, 1);
lean_inc_ref(v_arg_3942_);
v___x_3943_ = lean_array_push(v_x_3940_, v_arg_3942_);
v_x_3939_ = v_fn_3941_;
v_x_3940_ = v___x_3943_;
goto _start;
}
else
{
return v_x_3940_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux___boxed(lean_object* v_x_3945_, lean_object* v_x_3946_){
_start:
{
lean_object* v_res_3947_; 
v_res_3947_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_x_3945_, v_x_3946_);
lean_dec_ref(v_x_3945_);
return v_res_3947_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppRevArgs(lean_object* v_e_3948_){
_start:
{
uint8_t v___x_3949_; 
v___x_3949_ = l_Lean_Expr_isApp(v_e_3948_);
if (v___x_3949_ == 0)
{
lean_object* v___x_3950_; 
v___x_3950_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
return v___x_3950_;
}
else
{
lean_object* v___x_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; 
v___x_3951_ = l_Lean_Expr_getAppNumArgs(v_e_3948_);
v___x_3952_ = lean_mk_empty_array_with_capacity(v___x_3951_);
lean_dec(v___x_3951_);
v___x_3953_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_e_3948_, v___x_3952_);
return v___x_3953_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppRevArgs___boxed(lean_object* v_e_3954_){
_start:
{
lean_object* v_res_3955_; 
v_res_3955_ = l_Lean_Expr_getAppRevArgs(v_e_3954_);
lean_dec_ref(v_e_3954_);
return v_res_3955_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withApp___redArg(lean_object* v_e_3956_, lean_object* v_k_3957_){
_start:
{
lean_object* v___x_3958_; uint8_t v___x_3959_; 
v___x_3958_ = l_Lean_Expr_getAppFn(v_e_3956_);
v___x_3959_ = l_Lean_Expr_isApp(v_e_3956_);
if (v___x_3959_ == 0)
{
lean_object* v___x_3960_; lean_object* v___x_3961_; 
v___x_3960_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v___x_3961_ = lean_apply_2(v_k_3957_, v___x_3958_, v___x_3960_);
return v___x_3961_;
}
else
{
lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; 
v___x_3962_ = l_Lean_Expr_getAppNumArgs(v_e_3956_);
v___x_3963_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3962_, v_e_3956_);
lean_dec(v___x_3962_);
v___x_3964_ = lean_apply_2(v_k_3957_, v___x_3958_, v___x_3963_);
return v___x_3964_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withApp___redArg___boxed(lean_object* v_e_3965_, lean_object* v_k_3966_){
_start:
{
lean_object* v_res_3967_; 
v_res_3967_ = l_Lean_Expr_withApp___redArg(v_e_3965_, v_k_3966_);
lean_dec_ref(v_e_3965_);
return v_res_3967_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withApp(lean_object* v_00_u03b1_3968_, lean_object* v_e_3969_, lean_object* v_k_3970_){
_start:
{
lean_object* v___x_3971_; uint8_t v___x_3972_; 
v___x_3971_ = l_Lean_Expr_getAppFn(v_e_3969_);
v___x_3972_ = l_Lean_Expr_isApp(v_e_3969_);
if (v___x_3972_ == 0)
{
lean_object* v___x_3973_; lean_object* v___x_3974_; 
v___x_3973_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v___x_3974_ = lean_apply_2(v_k_3970_, v___x_3971_, v___x_3973_);
return v___x_3974_;
}
else
{
lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; 
v___x_3975_ = l_Lean_Expr_getAppNumArgs(v_e_3969_);
v___x_3976_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3975_, v_e_3969_);
lean_dec(v___x_3975_);
v___x_3977_ = lean_apply_2(v_k_3970_, v___x_3971_, v___x_3976_);
return v___x_3977_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withApp___boxed(lean_object* v_00_u03b1_3978_, lean_object* v_e_3979_, lean_object* v_k_3980_){
_start:
{
lean_object* v_res_3981_; 
v_res_3981_ = l_Lean_Expr_withApp(v_00_u03b1_3978_, v_e_3979_, v_k_3980_);
lean_dec_ref(v_e_3979_);
return v_res_3981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFnArgs(lean_object* v_e_3982_){
_start:
{
lean_object* v_e_3984_; lean_object* v_a_3985_; lean_object* v___x_3988_; uint8_t v___x_3989_; 
v___x_3988_ = l_Lean_Expr_getAppFn(v_e_3982_);
v___x_3989_ = l_Lean_Expr_isApp(v_e_3982_);
if (v___x_3989_ == 0)
{
lean_object* v___x_3990_; 
v___x_3990_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v_e_3984_ = v___x_3988_;
v_a_3985_ = v___x_3990_;
goto v___jp_3983_;
}
else
{
lean_object* v___x_3991_; lean_object* v___x_3992_; 
v___x_3991_ = l_Lean_Expr_getAppNumArgs(v_e_3982_);
v___x_3992_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3991_, v_e_3982_);
lean_dec(v___x_3991_);
v_e_3984_ = v___x_3988_;
v_a_3985_ = v___x_3992_;
goto v___jp_3983_;
}
v___jp_3983_:
{
lean_object* v___x_3986_; lean_object* v___x_3987_; 
v___x_3986_ = l_Lean_Expr_constName(v_e_3984_);
lean_dec_ref(v_e_3984_);
v___x_3987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3987_, 0, v___x_3986_);
lean_ctor_set(v___x_3987_, 1, v_a_3985_);
return v___x_3987_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFnArgs___boxed(lean_object* v_e_3993_){
_start:
{
lean_object* v_res_3994_; 
v_res_3994_ = l_Lean_Expr_getAppFnArgs(v_e_3993_);
lean_dec_ref(v_e_3993_);
return v_res_3994_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3995_; 
v___x_3995_ = l_Array_instInhabited___redArg();
return v___x_3995_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0(lean_object* v_msg_3996_){
_start:
{
lean_object* v___x_3997_; lean_object* v___x_3998_; 
v___x_3997_ = lean_obj_once(&l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0, &l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0);
v___x_3998_ = lean_panic_fn_borrowed(v___x_3997_, v_msg_3996_);
return v___x_3998_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2(void){
_start:
{
lean_object* v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; 
v___x_4001_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__1));
v___x_4002_ = lean_unsigned_to_nat(20u);
v___x_4003_ = lean_unsigned_to_nat(1297u);
v___x_4004_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__0));
v___x_4005_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_4006_ = l_mkPanicMessageWithDecl(v___x_4005_, v___x_4004_, v___x_4003_, v___x_4002_, v___x_4001_);
return v___x_4006_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(uint64_t v_cap_4007_, uint64_t v_i_4008_, lean_object* v_e_4009_){
_start:
{
uint64_t v___x_4010_; uint8_t v___x_4011_; 
v___x_4010_ = 0ULL;
v___x_4011_ = lean_uint64_dec_eq(v_i_4008_, v___x_4010_);
if (v___x_4011_ == 0)
{
if (lean_ptr_tag(v_e_4009_) == 5)
{
lean_object* v_fn_4012_; lean_object* v_arg_4013_; uint64_t v___x_4014_; uint64_t v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; 
v_fn_4012_ = lean_ctor_get(v_e_4009_, 0);
v_arg_4013_ = lean_ctor_get(v_e_4009_, 1);
v___x_4014_ = 1ULL;
v___x_4015_ = lean_uint64_sub(v_i_4008_, v___x_4014_);
v___x_4016_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(v_cap_4007_, v___x_4015_, v_fn_4012_);
lean_inc_ref(v_arg_4013_);
v___x_4017_ = lean_array_push(v___x_4016_, v_arg_4013_);
return v___x_4017_;
}
else
{
lean_object* v___x_4018_; lean_object* v___x_4019_; 
v___x_4018_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2, &l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2);
v___x_4019_ = l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0(v___x_4018_);
return v___x_4019_;
}
}
else
{
lean_object* v___x_4020_; lean_object* v___x_4021_; 
v___x_4020_ = lean_uint64_to_nat(v_cap_4007_);
v___x_4021_ = lean_mk_empty_array_with_capacity(v___x_4020_);
lean_dec(v___x_4020_);
return v___x_4021_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___boxed(lean_object* v_cap_4022_, lean_object* v_i_4023_, lean_object* v_e_4024_){
_start:
{
uint64_t v_cap_boxed_4025_; uint64_t v_i_boxed_4026_; lean_object* v_res_4027_; 
v_cap_boxed_4025_ = lean_unbox_uint64(v_cap_4022_);
lean_dec_ref(v_cap_4022_);
v_i_boxed_4026_ = lean_unbox_uint64(v_i_4023_);
lean_dec_ref(v_i_4023_);
v_res_4027_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(v_cap_boxed_4025_, v_i_boxed_4026_, v_e_4024_);
lean_dec_ref(v_e_4024_);
return v_res_4027_;
}
}
static lean_object* _init_l_Lean_Expr_getAppArgsN___closed__0(void){
_start:
{
lean_object* v___x_4028_; 
v___x_4028_ = lean_cstr_to_nat("18446744073709551616");
return v___x_4028_;
}
}
static lean_object* _init_l_Lean_Expr_getAppArgsN___closed__2(void){
_start:
{
lean_object* v___x_4030_; lean_object* v___x_4031_; lean_object* v___x_4032_; lean_object* v___x_4033_; lean_object* v___x_4034_; lean_object* v___x_4035_; 
v___x_4030_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__1));
v___x_4031_ = lean_unsigned_to_nat(4u);
v___x_4032_ = lean_unsigned_to_nat(1290u);
v___x_4033_ = ((lean_object*)(l_Lean_Expr_getAppArgsN___closed__1));
v___x_4034_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_4035_ = l_mkPanicMessageWithDecl(v___x_4034_, v___x_4033_, v___x_4032_, v___x_4031_, v___x_4030_);
return v___x_4035_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgsN(lean_object* v_e_4036_, lean_object* v_n_4037_){
_start:
{
lean_object* v___x_4038_; uint8_t v___x_4039_; 
v___x_4038_ = lean_unsigned_to_nat(0u);
v___x_4039_ = lean_nat_dec_eq(v_n_4037_, v___x_4038_);
if (v___x_4039_ == 0)
{
lean_object* v___x_4040_; uint8_t v___x_4041_; 
v___x_4040_ = lean_obj_once(&l_Lean_Expr_getAppArgsN___closed__0, &l_Lean_Expr_getAppArgsN___closed__0_once, _init_l_Lean_Expr_getAppArgsN___closed__0);
v___x_4041_ = lean_nat_dec_lt(v_n_4037_, v___x_4040_);
if (v___x_4041_ == 0)
{
lean_object* v___x_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; 
v___x_4042_ = lean_obj_once(&l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0, &l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0);
v___x_4043_ = lean_obj_once(&l_Lean_Expr_getAppArgsN___closed__2, &l_Lean_Expr_getAppArgsN___closed__2_once, _init_l_Lean_Expr_getAppArgsN___closed__2);
v___x_4044_ = l_panic___redArg(v___x_4042_, v___x_4043_);
return v___x_4044_;
}
else
{
uint64_t v_n_4045_; lean_object* v___x_4046_; 
v_n_4045_ = lean_uint64_of_nat(v_n_4037_);
v___x_4046_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(v_n_4045_, v_n_4045_, v_e_4036_);
return v___x_4046_;
}
}
else
{
lean_object* v___x_4047_; 
v___x_4047_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
return v___x_4047_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgsN___boxed(lean_object* v_e_4048_, lean_object* v_n_4049_){
_start:
{
lean_object* v_res_4050_; 
v_res_4050_ = l_Lean_Expr_getAppArgsN(v_e_4048_, v_n_4049_);
lean_dec(v_n_4049_);
lean_dec_ref(v_e_4048_);
return v_res_4050_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppArgs(lean_object* v_maxArgs_4051_, lean_object* v_e_4052_){
_start:
{
lean_object* v___y_4054_; lean_object* v___x_4065_; uint8_t v___x_4066_; 
v___x_4065_ = l_Lean_Expr_getAppNumArgs(v_e_4052_);
v___x_4066_ = lean_nat_dec_le(v_maxArgs_4051_, v___x_4065_);
if (v___x_4066_ == 0)
{
lean_dec(v_maxArgs_4051_);
v___y_4054_ = v___x_4065_;
goto v___jp_4053_;
}
else
{
lean_dec(v___x_4065_);
v___y_4054_ = v_maxArgs_4051_;
goto v___jp_4053_;
}
v___jp_4053_:
{
lean_object* v___x_4055_; uint8_t v___x_4056_; 
v___x_4055_ = lean_unsigned_to_nat(0u);
v___x_4056_ = lean_nat_dec_eq(v___y_4054_, v___x_4055_);
if (v___x_4056_ == 0)
{
lean_object* v___x_4057_; uint8_t v___x_4058_; 
v___x_4057_ = lean_obj_once(&l_Lean_Expr_getAppArgsN___closed__0, &l_Lean_Expr_getAppArgsN___closed__0_once, _init_l_Lean_Expr_getAppArgsN___closed__0);
v___x_4058_ = lean_nat_dec_lt(v___y_4054_, v___x_4057_);
if (v___x_4058_ == 0)
{
lean_object* v___x_4059_; lean_object* v___x_4060_; lean_object* v___x_4061_; 
lean_dec(v___y_4054_);
v___x_4059_ = lean_obj_once(&l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0, &l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0);
v___x_4060_ = lean_obj_once(&l_Lean_Expr_getAppArgsN___closed__2, &l_Lean_Expr_getAppArgsN___closed__2_once, _init_l_Lean_Expr_getAppArgsN___closed__2);
v___x_4061_ = l_panic___redArg(v___x_4059_, v___x_4060_);
return v___x_4061_;
}
else
{
uint64_t v_n_4062_; lean_object* v___x_4063_; 
v_n_4062_ = lean_uint64_of_nat(v___y_4054_);
lean_dec(v___y_4054_);
v___x_4063_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(v_n_4062_, v_n_4062_, v_e_4052_);
return v___x_4063_;
}
}
else
{
lean_object* v___x_4064_; 
lean_dec(v___y_4054_);
v___x_4064_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
return v___x_4064_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppArgs___boxed(lean_object* v_maxArgs_4067_, lean_object* v_e_4068_){
_start:
{
lean_object* v_res_4069_; 
v_res_4069_ = l_Lean_Expr_getBoundedAppArgs(v_maxArgs_4067_, v_e_4068_);
lean_dec_ref(v_e_4068_);
return v_res_4069_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_stripArgsN(lean_object* v_e_4070_, lean_object* v_n_4071_){
_start:
{
lean_object* v_zero_4072_; uint8_t v_isZero_4073_; 
v_zero_4072_ = lean_unsigned_to_nat(0u);
v_isZero_4073_ = lean_nat_dec_eq(v_n_4071_, v_zero_4072_);
if (v_isZero_4073_ == 1)
{
lean_dec(v_n_4071_);
lean_inc_ref(v_e_4070_);
return v_e_4070_;
}
else
{
if (lean_ptr_tag(v_e_4070_) == 5)
{
lean_object* v_fn_4074_; lean_object* v_one_4075_; lean_object* v_n_4076_; 
v_fn_4074_ = lean_ctor_get(v_e_4070_, 0);
v_one_4075_ = lean_unsigned_to_nat(1u);
v_n_4076_ = lean_nat_sub(v_n_4071_, v_one_4075_);
lean_dec(v_n_4071_);
v_e_4070_ = v_fn_4074_;
v_n_4071_ = v_n_4076_;
goto _start;
}
else
{
lean_dec(v_n_4071_);
lean_inc_ref(v_e_4070_);
return v_e_4070_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_stripArgsN___boxed(lean_object* v_e_4078_, lean_object* v_n_4079_){
_start:
{
lean_object* v_res_4080_; 
v_res_4080_ = l_Lean_Expr_stripArgsN(v_e_4078_, v_n_4079_);
lean_dec_ref(v_e_4078_);
return v_res_4080_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppPrefix(lean_object* v_e_4081_, lean_object* v_n_4082_){
_start:
{
lean_object* v___x_4083_; lean_object* v___x_4084_; lean_object* v___x_4085_; 
v___x_4083_ = l_Lean_Expr_getAppNumArgs(v_e_4081_);
v___x_4084_ = lean_nat_sub(v___x_4083_, v_n_4082_);
lean_dec(v___x_4083_);
v___x_4085_ = l_Lean_Expr_stripArgsN(v_e_4081_, v___x_4084_);
return v___x_4085_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppPrefix___boxed(lean_object* v_e_4086_, lean_object* v_n_4087_){
_start:
{
lean_object* v_res_4088_; 
v_res_4088_ = l_Lean_Expr_getAppPrefix(v_e_4086_, v_n_4087_);
lean_dec(v_n_4087_);
lean_dec_ref(v_e_4086_);
return v_res_4088_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg___lam__0(lean_object* v_args_4089_, lean_object* v_inst_4090_, lean_object* v_f_4091_, lean_object* v_x_4092_){
_start:
{
size_t v_sz_4093_; size_t v___x_4094_; lean_object* v___x_4095_; 
v_sz_4093_ = lean_array_size(v_args_4089_);
v___x_4094_ = ((size_t)0ULL);
v___x_4095_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_4090_, v_f_4091_, v_sz_4093_, v___x_4094_, v_args_4089_);
return v___x_4095_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg(lean_object* v_inst_4097_, lean_object* v_f_4098_, lean_object* v_e_4099_){
_start:
{
lean_object* v_toApplicative_4100_; lean_object* v_toFunctor_4101_; lean_object* v_toSeq_4102_; lean_object* v_fn_4104_; lean_object* v_args_4105_; lean_object* v___x_4112_; uint8_t v___x_4113_; 
v_toApplicative_4100_ = lean_ctor_get(v_inst_4097_, 0);
v_toFunctor_4101_ = lean_ctor_get(v_toApplicative_4100_, 0);
v_toSeq_4102_ = lean_ctor_get(v_toApplicative_4100_, 2);
lean_inc(v_toSeq_4102_);
v___x_4112_ = l_Lean_Expr_getAppFn(v_e_4099_);
v___x_4113_ = l_Lean_Expr_isApp(v_e_4099_);
if (v___x_4113_ == 0)
{
lean_object* v___x_4114_; 
v___x_4114_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v_fn_4104_ = v___x_4112_;
v_args_4105_ = v___x_4114_;
goto v___jp_4103_;
}
else
{
lean_object* v___x_4115_; lean_object* v___x_4116_; 
v___x_4115_ = l_Lean_Expr_getAppNumArgs(v_e_4099_);
v___x_4116_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4115_, v_e_4099_);
lean_dec(v___x_4115_);
v_fn_4104_ = v___x_4112_;
v_args_4105_ = v___x_4116_;
goto v___jp_4103_;
}
v___jp_4103_:
{
lean_object* v_map_4106_; lean_object* v___f_4107_; lean_object* v___x_4108_; lean_object* v___x_4109_; lean_object* v___x_4110_; lean_object* v___x_4111_; 
v_map_4106_ = lean_ctor_get(v_toFunctor_4101_, 0);
lean_inc(v_map_4106_);
lean_inc(v_f_4098_);
v___f_4107_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseApp___redArg___lam__0), 4, 3);
lean_closure_set(v___f_4107_, 0, v_args_4105_);
lean_closure_set(v___f_4107_, 1, v_inst_4097_);
lean_closure_set(v___f_4107_, 2, v_f_4098_);
v___x_4108_ = ((lean_object*)(l_Lean_Expr_traverseApp___redArg___closed__0));
v___x_4109_ = lean_apply_1(v_f_4098_, v_fn_4104_);
v___x_4110_ = lean_apply_4(v_map_4106_, lean_box(0), lean_box(0), v___x_4108_, v___x_4109_);
v___x_4111_ = lean_apply_4(v_toSeq_4102_, lean_box(0), lean_box(0), v___x_4110_, v___f_4107_);
return v___x_4111_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg___boxed(lean_object* v_inst_4117_, lean_object* v_f_4118_, lean_object* v_e_4119_){
_start:
{
lean_object* v_res_4120_; 
v_res_4120_ = l_Lean_Expr_traverseApp___redArg(v_inst_4117_, v_f_4118_, v_e_4119_);
lean_dec_ref(v_e_4119_);
return v_res_4120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp(lean_object* v_M_4121_, lean_object* v_inst_4122_, lean_object* v_f_4123_, lean_object* v_e_4124_){
_start:
{
lean_object* v___x_4125_; 
v___x_4125_ = l_Lean_Expr_traverseApp___redArg(v_inst_4122_, v_f_4123_, v_e_4124_);
return v___x_4125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___boxed(lean_object* v_M_4126_, lean_object* v_inst_4127_, lean_object* v_f_4128_, lean_object* v_e_4129_){
_start:
{
lean_object* v_res_4130_; 
v_res_4130_ = l_Lean_Expr_traverseApp(v_M_4126_, v_inst_4127_, v_f_4128_, v_e_4129_);
lean_dec_ref(v_e_4129_);
return v_res_4130_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(lean_object* v_k_4131_, lean_object* v_x_4132_, lean_object* v_x_4133_){
_start:
{
if (lean_ptr_tag(v_x_4132_) == 5)
{
lean_object* v_fn_4134_; lean_object* v_arg_4135_; lean_object* v___x_4136_; 
v_fn_4134_ = lean_ctor_get(v_x_4132_, 0);
v_arg_4135_ = lean_ctor_get(v_x_4132_, 1);
lean_inc_ref(v_arg_4135_);
v___x_4136_ = lean_array_push(v_x_4133_, v_arg_4135_);
v_x_4132_ = v_fn_4134_;
v_x_4133_ = v___x_4136_;
goto _start;
}
else
{
lean_object* v___x_4138_; 
lean_inc_ref(v_x_4132_);
v___x_4138_ = lean_apply_2(v_k_4131_, v_x_4132_, v_x_4133_);
return v___x_4138_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg___boxed(lean_object* v_k_4139_, lean_object* v_x_4140_, lean_object* v_x_4141_){
_start:
{
lean_object* v_res_4142_; 
v_res_4142_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(v_k_4139_, v_x_4140_, v_x_4141_);
lean_dec_ref(v_x_4140_);
return v_res_4142_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux(lean_object* v_00_u03b1_4143_, lean_object* v_k_4144_, lean_object* v_x_4145_, lean_object* v_x_4146_){
_start:
{
lean_object* v___x_4147_; 
v___x_4147_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(v_k_4144_, v_x_4145_, v_x_4146_);
return v___x_4147_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___boxed(lean_object* v_00_u03b1_4148_, lean_object* v_k_4149_, lean_object* v_x_4150_, lean_object* v_x_4151_){
_start:
{
lean_object* v_res_4152_; 
v_res_4152_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux(v_00_u03b1_4148_, v_k_4149_, v_x_4150_, v_x_4151_);
lean_dec_ref(v_x_4150_);
return v_res_4152_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppRev___redArg(lean_object* v_e_4153_, lean_object* v_k_4154_){
_start:
{
uint8_t v___x_4155_; 
v___x_4155_ = l_Lean_Expr_isApp(v_e_4153_);
if (v___x_4155_ == 0)
{
lean_object* v___x_4156_; lean_object* v___x_4157_; 
v___x_4156_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v___x_4157_ = lean_apply_2(v_k_4154_, v_e_4153_, v___x_4156_);
return v___x_4157_;
}
else
{
lean_object* v___x_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; 
v___x_4158_ = l_Lean_Expr_getAppNumArgs(v_e_4153_);
v___x_4159_ = lean_mk_empty_array_with_capacity(v___x_4158_);
lean_dec(v___x_4158_);
v___x_4160_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(v_k_4154_, v_e_4153_, v___x_4159_);
lean_dec_ref(v_e_4153_);
return v___x_4160_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppRev(lean_object* v_00_u03b1_4161_, lean_object* v_e_4162_, lean_object* v_k_4163_){
_start:
{
uint8_t v___x_4164_; 
v___x_4164_ = l_Lean_Expr_isApp(v_e_4162_);
if (v___x_4164_ == 0)
{
lean_object* v___x_4165_; lean_object* v___x_4166_; 
v___x_4165_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v___x_4166_ = lean_apply_2(v_k_4163_, v_e_4162_, v___x_4165_);
return v___x_4166_;
}
else
{
lean_object* v___x_4167_; lean_object* v___x_4168_; lean_object* v___x_4169_; 
v___x_4167_ = l_Lean_Expr_getAppNumArgs(v_e_4162_);
v___x_4168_ = lean_mk_empty_array_with_capacity(v___x_4167_);
lean_dec(v___x_4167_);
v___x_4169_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(v_k_4163_, v_e_4162_, v___x_4168_);
lean_dec_ref(v_e_4162_);
return v___x_4169_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArgD(lean_object* v_x_4170_, lean_object* v_x_4171_, lean_object* v_x_4172_){
_start:
{
if (lean_ptr_tag(v_x_4170_) == 5)
{
lean_object* v_fn_4173_; lean_object* v_arg_4174_; lean_object* v_zero_4175_; uint8_t v_isZero_4176_; 
v_fn_4173_ = lean_ctor_get(v_x_4170_, 0);
v_arg_4174_ = lean_ctor_get(v_x_4170_, 1);
v_zero_4175_ = lean_unsigned_to_nat(0u);
v_isZero_4176_ = lean_nat_dec_eq(v_x_4171_, v_zero_4175_);
if (v_isZero_4176_ == 1)
{
lean_dec(v_x_4171_);
lean_inc_ref(v_arg_4174_);
return v_arg_4174_;
}
else
{
lean_object* v_one_4177_; lean_object* v_n_4178_; 
v_one_4177_ = lean_unsigned_to_nat(1u);
v_n_4178_ = lean_nat_sub(v_x_4171_, v_one_4177_);
lean_dec(v_x_4171_);
v_x_4170_ = v_fn_4173_;
v_x_4171_ = v_n_4178_;
goto _start;
}
}
else
{
lean_dec(v_x_4171_);
lean_inc_ref(v_x_4172_);
return v_x_4172_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArgD___boxed(lean_object* v_x_4180_, lean_object* v_x_4181_, lean_object* v_x_4182_){
_start:
{
lean_object* v_res_4183_; 
v_res_4183_ = l_Lean_Expr_getRevArgD(v_x_4180_, v_x_4181_, v_x_4182_);
lean_dec_ref(v_x_4182_);
lean_dec_ref(v_x_4180_);
return v_res_4183_;
}
}
static lean_object* _init_l_Lean_Expr_getRevArg_x21___closed__2(void){
_start:
{
lean_object* v___x_4186_; lean_object* v___x_4187_; lean_object* v___x_4188_; lean_object* v___x_4189_; lean_object* v___x_4190_; lean_object* v___x_4191_; 
v___x_4186_ = ((lean_object*)(l_Lean_Expr_getRevArg_x21___closed__1));
v___x_4187_ = lean_unsigned_to_nat(20u);
v___x_4188_ = lean_unsigned_to_nat(1347u);
v___x_4189_ = ((lean_object*)(l_Lean_Expr_getRevArg_x21___closed__0));
v___x_4190_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_4191_ = l_mkPanicMessageWithDecl(v___x_4190_, v___x_4189_, v___x_4188_, v___x_4187_, v___x_4186_);
return v___x_4191_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21(lean_object* v_x_4192_, lean_object* v_x_4193_){
_start:
{
if (lean_ptr_tag(v_x_4192_) == 5)
{
lean_object* v_fn_4194_; lean_object* v_arg_4195_; lean_object* v_zero_4196_; uint8_t v_isZero_4197_; 
v_fn_4194_ = lean_ctor_get(v_x_4192_, 0);
v_arg_4195_ = lean_ctor_get(v_x_4192_, 1);
v_zero_4196_ = lean_unsigned_to_nat(0u);
v_isZero_4197_ = lean_nat_dec_eq(v_x_4193_, v_zero_4196_);
if (v_isZero_4197_ == 1)
{
lean_dec(v_x_4193_);
lean_inc_ref(v_arg_4195_);
return v_arg_4195_;
}
else
{
lean_object* v_one_4198_; lean_object* v_n_4199_; 
v_one_4198_ = lean_unsigned_to_nat(1u);
v_n_4199_ = lean_nat_sub(v_x_4193_, v_one_4198_);
lean_dec(v_x_4193_);
v_x_4192_ = v_fn_4194_;
v_x_4193_ = v_n_4199_;
goto _start;
}
}
else
{
lean_object* v___x_4201_; lean_object* v___x_4202_; 
lean_dec(v_x_4193_);
v___x_4201_ = lean_obj_once(&l_Lean_Expr_getRevArg_x21___closed__2, &l_Lean_Expr_getRevArg_x21___closed__2_once, _init_l_Lean_Expr_getRevArg_x21___closed__2);
v___x_4202_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_4201_);
return v___x_4202_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21___boxed(lean_object* v_x_4203_, lean_object* v_x_4204_){
_start:
{
lean_object* v_res_4205_; 
v_res_4205_ = l_Lean_Expr_getRevArg_x21(v_x_4203_, v_x_4204_);
lean_dec_ref(v_x_4203_);
return v_res_4205_;
}
}
static lean_object* _init_l_Lean_Expr_getRevArg_x21_x27___closed__1(void){
_start:
{
lean_object* v___x_4207_; lean_object* v___x_4208_; lean_object* v___x_4209_; lean_object* v___x_4210_; lean_object* v___x_4211_; lean_object* v___x_4212_; 
v___x_4207_ = ((lean_object*)(l_Lean_Expr_getRevArg_x21___closed__1));
v___x_4208_ = lean_unsigned_to_nat(20u);
v___x_4209_ = lean_unsigned_to_nat(1354u);
v___x_4210_ = ((lean_object*)(l_Lean_Expr_getRevArg_x21_x27___closed__0));
v___x_4211_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_4212_ = l_mkPanicMessageWithDecl(v___x_4211_, v___x_4210_, v___x_4209_, v___x_4208_, v___x_4207_);
return v___x_4212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21_x27(lean_object* v_x_4213_, lean_object* v_x_4214_){
_start:
{
switch(lean_ptr_tag(v_x_4213_))
{
case 10:
{
lean_object* v_expr_4215_; 
v_expr_4215_ = lean_ctor_get(v_x_4213_, 1);
v_x_4213_ = v_expr_4215_;
goto _start;
}
case 5:
{
lean_object* v_fn_4217_; lean_object* v_arg_4218_; lean_object* v_zero_4219_; uint8_t v_isZero_4220_; 
v_fn_4217_ = lean_ctor_get(v_x_4213_, 0);
v_arg_4218_ = lean_ctor_get(v_x_4213_, 1);
v_zero_4219_ = lean_unsigned_to_nat(0u);
v_isZero_4220_ = lean_nat_dec_eq(v_x_4214_, v_zero_4219_);
if (v_isZero_4220_ == 1)
{
lean_dec(v_x_4214_);
lean_inc_ref(v_arg_4218_);
return v_arg_4218_;
}
else
{
lean_object* v_one_4221_; lean_object* v_n_4222_; 
v_one_4221_ = lean_unsigned_to_nat(1u);
v_n_4222_ = lean_nat_sub(v_x_4214_, v_one_4221_);
lean_dec(v_x_4214_);
v_x_4213_ = v_fn_4217_;
v_x_4214_ = v_n_4222_;
goto _start;
}
}
default: 
{
lean_object* v___x_4224_; lean_object* v___x_4225_; 
lean_dec(v_x_4214_);
v___x_4224_ = lean_obj_once(&l_Lean_Expr_getRevArg_x21_x27___closed__1, &l_Lean_Expr_getRevArg_x21_x27___closed__1_once, _init_l_Lean_Expr_getRevArg_x21_x27___closed__1);
v___x_4225_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_4224_);
return v___x_4225_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21_x27___boxed(lean_object* v_x_4226_, lean_object* v_x_4227_){
_start:
{
lean_object* v_res_4228_; 
v_res_4228_ = l_Lean_Expr_getRevArg_x21_x27(v_x_4226_, v_x_4227_);
lean_dec_ref(v_x_4226_);
return v_res_4228_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21(lean_object* v_e_4229_, lean_object* v_i_4230_, lean_object* v_n_4231_){
_start:
{
lean_object* v___x_4232_; lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; 
v___x_4232_ = lean_nat_sub(v_n_4231_, v_i_4230_);
v___x_4233_ = lean_unsigned_to_nat(1u);
v___x_4234_ = lean_nat_sub(v___x_4232_, v___x_4233_);
lean_dec(v___x_4232_);
v___x_4235_ = l_Lean_Expr_getRevArg_x21(v_e_4229_, v___x_4234_);
return v___x_4235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21___boxed(lean_object* v_e_4236_, lean_object* v_i_4237_, lean_object* v_n_4238_){
_start:
{
lean_object* v_res_4239_; 
v_res_4239_ = l_Lean_Expr_getArg_x21(v_e_4236_, v_i_4237_, v_n_4238_);
lean_dec(v_n_4238_);
lean_dec(v_i_4237_);
lean_dec_ref(v_e_4236_);
return v_res_4239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21_x27(lean_object* v_e_4240_, lean_object* v_i_4241_, lean_object* v_n_4242_){
_start:
{
lean_object* v___x_4243_; lean_object* v___x_4244_; lean_object* v___x_4245_; lean_object* v___x_4246_; 
v___x_4243_ = lean_nat_sub(v_n_4242_, v_i_4241_);
v___x_4244_ = lean_unsigned_to_nat(1u);
v___x_4245_ = lean_nat_sub(v___x_4243_, v___x_4244_);
lean_dec(v___x_4243_);
v___x_4246_ = l_Lean_Expr_getRevArg_x21_x27(v_e_4240_, v___x_4245_);
return v___x_4246_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21_x27___boxed(lean_object* v_e_4247_, lean_object* v_i_4248_, lean_object* v_n_4249_){
_start:
{
lean_object* v_res_4250_; 
v_res_4250_ = l_Lean_Expr_getArg_x21_x27(v_e_4247_, v_i_4248_, v_n_4249_);
lean_dec(v_n_4249_);
lean_dec(v_i_4248_);
lean_dec_ref(v_e_4247_);
return v_res_4250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArgD(lean_object* v_e_4251_, lean_object* v_i_4252_, lean_object* v_v_u2080_4253_, lean_object* v_n_4254_){
_start:
{
lean_object* v___x_4255_; lean_object* v___x_4256_; lean_object* v___x_4257_; lean_object* v___x_4258_; 
v___x_4255_ = lean_nat_sub(v_n_4254_, v_i_4252_);
v___x_4256_ = lean_unsigned_to_nat(1u);
v___x_4257_ = lean_nat_sub(v___x_4255_, v___x_4256_);
lean_dec(v___x_4255_);
v___x_4258_ = l_Lean_Expr_getRevArgD(v_e_4251_, v___x_4257_, v_v_u2080_4253_);
return v___x_4258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArgD___boxed(lean_object* v_e_4259_, lean_object* v_i_4260_, lean_object* v_v_u2080_4261_, lean_object* v_n_4262_){
_start:
{
lean_object* v_res_4263_; 
v_res_4263_ = l_Lean_Expr_getArgD(v_e_4259_, v_i_4260_, v_v_u2080_4261_, v_n_4262_);
lean_dec(v_n_4262_);
lean_dec_ref(v_v_u2080_4261_);
lean_dec(v_i_4260_);
lean_dec_ref(v_e_4259_);
return v_res_4263_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasLooseBVars(lean_object* v_e_4264_){
_start:
{
lean_object* v___x_4265_; lean_object* v___x_4266_; uint8_t v___x_4267_; 
v___x_4265_ = lean_unsigned_to_nat(0u);
v___x_4266_ = l_Lean_Expr_looseBVarRange(v_e_4264_);
v___x_4267_ = lean_nat_dec_lt(v___x_4265_, v___x_4266_);
lean_dec(v___x_4266_);
return v___x_4267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLooseBVars___boxed(lean_object* v_e_4268_){
_start:
{
uint8_t v_res_4269_; lean_object* v_r_4270_; 
v_res_4269_ = l_Lean_Expr_hasLooseBVars(v_e_4268_);
lean_dec_ref(v_e_4268_);
v_r_4270_ = lean_box(v_res_4269_);
return v_r_4270_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isArrow(lean_object* v_e_4271_){
_start:
{
if (lean_ptr_tag(v_e_4271_) == 7)
{
lean_object* v_body_4272_; uint8_t v___x_4273_; 
v_body_4272_ = lean_ctor_get(v_e_4271_, 2);
v___x_4273_ = l_Lean_Expr_hasLooseBVars(v_body_4272_);
if (v___x_4273_ == 0)
{
uint8_t v___x_4274_; 
v___x_4274_ = 1;
return v___x_4274_;
}
else
{
uint8_t v___x_4275_; 
v___x_4275_ = 0;
return v___x_4275_;
}
}
else
{
uint8_t v___x_4276_; 
v___x_4276_ = 0;
return v___x_4276_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isArrow___boxed(lean_object* v_e_4277_){
_start:
{
uint8_t v_res_4278_; lean_object* v_r_4279_; 
v_res_4278_ = l_Lean_Expr_isArrow(v_e_4277_);
lean_dec_ref(v_e_4277_);
v_r_4279_ = lean_box(v_res_4278_);
return v_r_4279_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLooseBVar___boxed(lean_object* v_e_4282_, lean_object* v_bvarIdx_4283_){
_start:
{
uint8_t v_res_4284_; lean_object* v_r_4285_; 
v_res_4284_ = lean_expr_has_loose_bvar(v_e_4282_, v_bvarIdx_4283_);
lean_dec(v_bvarIdx_4283_);
lean_dec_ref(v_e_4282_);
v_r_4285_ = lean_box(v_res_4284_);
return v_r_4285_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasLooseBVarInExplicitDomain(lean_object* v_e_4286_, lean_object* v_bvarIdx_4287_, uint8_t v_considerRange_4288_){
_start:
{
if (lean_ptr_tag(v_e_4286_) == 7)
{
lean_object* v_binderType_4289_; lean_object* v_body_4290_; uint8_t v_binderInfo_4291_; uint8_t v___x_4296_; 
v_binderType_4289_ = lean_ctor_get(v_e_4286_, 1);
v_body_4290_ = lean_ctor_get(v_e_4286_, 2);
v_binderInfo_4291_ = lean_ctor_get_uint8(v_e_4286_, sizeof(void*)*3 + 8);
v___x_4296_ = lean_expr_has_loose_bvar(v_binderType_4289_, v_bvarIdx_4287_);
if (v___x_4296_ == 0)
{
goto v___jp_4292_;
}
else
{
uint8_t v___x_4297_; 
v___x_4297_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_4291_);
if (v___x_4297_ == 0)
{
lean_object* v___x_4298_; uint8_t v___x_4299_; 
v___x_4298_ = lean_unsigned_to_nat(0u);
v___x_4299_ = l_Lean_Expr_hasLooseBVarInExplicitDomain(v_body_4290_, v___x_4298_, v_considerRange_4288_);
if (v___x_4299_ == 0)
{
goto v___jp_4292_;
}
else
{
lean_dec(v_bvarIdx_4287_);
return v___x_4299_;
}
}
else
{
lean_dec(v_bvarIdx_4287_);
return v___x_4297_;
}
}
v___jp_4292_:
{
lean_object* v___x_4293_; lean_object* v___x_4294_; 
v___x_4293_ = lean_unsigned_to_nat(1u);
v___x_4294_ = lean_nat_add(v_bvarIdx_4287_, v___x_4293_);
lean_dec(v_bvarIdx_4287_);
v_e_4286_ = v_body_4290_;
v_bvarIdx_4287_ = v___x_4294_;
goto _start;
}
}
else
{
if (v_considerRange_4288_ == 0)
{
lean_dec(v_bvarIdx_4287_);
return v_considerRange_4288_;
}
else
{
uint8_t v___x_4300_; 
v___x_4300_ = lean_expr_has_loose_bvar(v_e_4286_, v_bvarIdx_4287_);
lean_dec(v_bvarIdx_4287_);
return v___x_4300_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLooseBVarInExplicitDomain___boxed(lean_object* v_e_4301_, lean_object* v_bvarIdx_4302_, lean_object* v_considerRange_4303_){
_start:
{
uint8_t v_considerRange_boxed_4304_; uint8_t v_res_4305_; lean_object* v_r_4306_; 
v_considerRange_boxed_4304_ = lean_unbox(v_considerRange_4303_);
v_res_4305_ = l_Lean_Expr_hasLooseBVarInExplicitDomain(v_e_4301_, v_bvarIdx_4302_, v_considerRange_boxed_4304_);
lean_dec_ref(v_e_4301_);
v_r_4306_ = lean_box(v_res_4305_);
return v_r_4306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lowerLooseBVars___boxed(lean_object* v_e_4310_, lean_object* v_s_4311_, lean_object* v_d_4312_){
_start:
{
lean_object* v_res_4313_; 
v_res_4313_ = lean_expr_lower_loose_bvars(v_e_4310_, v_s_4311_, v_d_4312_);
lean_dec(v_d_4312_);
lean_dec(v_s_4311_);
lean_dec_ref(v_e_4310_);
return v_res_4313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_liftLooseBVars___boxed(lean_object* v_e_4317_, lean_object* v_s_4318_, lean_object* v_d_4319_){
_start:
{
lean_object* v_res_4320_; 
v_res_4320_ = lean_expr_lift_loose_bvars(v_e_4317_, v_s_4318_, v_d_4319_);
lean_dec(v_d_4319_);
lean_dec(v_s_4318_);
lean_dec_ref(v_e_4317_);
return v_res_4320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_inferImplicit(lean_object* v_e_4321_, lean_object* v_numParams_4322_, uint8_t v_considerRange_4323_){
_start:
{
if (lean_ptr_tag(v_e_4321_) == 7)
{
lean_object* v_binderName_4324_; lean_object* v_binderType_4325_; lean_object* v_body_4326_; uint8_t v_binderInfo_4327_; lean_object* v_zero_4328_; uint8_t v_isZero_4329_; 
v_binderName_4324_ = lean_ctor_get(v_e_4321_, 0);
v_binderType_4325_ = lean_ctor_get(v_e_4321_, 1);
v_body_4326_ = lean_ctor_get(v_e_4321_, 2);
v_binderInfo_4327_ = lean_ctor_get_uint8(v_e_4321_, sizeof(void*)*3 + 8);
v_zero_4328_ = lean_unsigned_to_nat(0u);
v_isZero_4329_ = lean_nat_dec_eq(v_numParams_4322_, v_zero_4328_);
if (v_isZero_4329_ == 0)
{
lean_object* v_one_4330_; lean_object* v_n_4331_; lean_object* v_b_4332_; uint8_t v___x_4333_; 
lean_inc_ref(v_body_4326_);
lean_inc_ref(v_binderType_4325_);
lean_inc(v_binderName_4324_);
lean_dec_ref_known(v_e_4321_, 3);
v_one_4330_ = lean_unsigned_to_nat(1u);
v_n_4331_ = lean_nat_sub(v_numParams_4322_, v_one_4330_);
v_b_4332_ = l_Lean_Expr_inferImplicit(v_body_4326_, v_n_4331_, v_considerRange_4323_);
lean_dec(v_n_4331_);
v___x_4333_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_4327_);
if (v___x_4333_ == 0)
{
lean_object* v___x_4334_; 
v___x_4334_ = l_Lean_Expr_forallE___override(v_binderName_4324_, v_binderType_4325_, v_b_4332_, v_binderInfo_4327_);
return v___x_4334_;
}
else
{
uint8_t v___x_4335_; 
v___x_4335_ = l_Lean_Expr_hasLooseBVarInExplicitDomain(v_b_4332_, v_zero_4328_, v_considerRange_4323_);
if (v___x_4335_ == 0)
{
lean_object* v___x_4336_; 
v___x_4336_ = l_Lean_Expr_forallE___override(v_binderName_4324_, v_binderType_4325_, v_b_4332_, v_binderInfo_4327_);
return v___x_4336_;
}
else
{
uint8_t v___x_4337_; lean_object* v___x_4338_; 
v___x_4337_ = 1;
v___x_4338_ = l_Lean_Expr_forallE___override(v_binderName_4324_, v_binderType_4325_, v_b_4332_, v___x_4337_);
return v___x_4338_;
}
}
}
else
{
return v_e_4321_;
}
}
else
{
return v_e_4321_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_inferImplicit___boxed(lean_object* v_e_4339_, lean_object* v_numParams_4340_, lean_object* v_considerRange_4341_){
_start:
{
uint8_t v_considerRange_boxed_4342_; lean_object* v_res_4343_; 
v_considerRange_boxed_4342_ = lean_unbox(v_considerRange_4341_);
v_res_4343_ = l_Lean_Expr_inferImplicit(v_e_4339_, v_numParams_4340_, v_considerRange_boxed_4342_);
lean_dec(v_numParams_4340_);
return v_res_4343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_explicitToImplicit(lean_object* v_x_4344_){
_start:
{
switch(lean_ptr_tag(v_x_4344_))
{
case 7:
{
lean_object* v_binderName_4345_; lean_object* v_binderType_4346_; lean_object* v_body_4347_; uint8_t v_binderInfo_4348_; lean_object* v___x_4349_; uint8_t v___x_4350_; 
v_binderName_4345_ = lean_ctor_get(v_x_4344_, 0);
lean_inc(v_binderName_4345_);
v_binderType_4346_ = lean_ctor_get(v_x_4344_, 1);
lean_inc_ref(v_binderType_4346_);
v_body_4347_ = lean_ctor_get(v_x_4344_, 2);
lean_inc_ref(v_body_4347_);
v_binderInfo_4348_ = lean_ctor_get_uint8(v_x_4344_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_4344_, 3);
v___x_4349_ = l_Lean_Expr_explicitToImplicit(v_body_4347_);
v___x_4350_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_4348_);
if (v___x_4350_ == 0)
{
lean_object* v___x_4351_; 
v___x_4351_ = l_Lean_Expr_forallE___override(v_binderName_4345_, v_binderType_4346_, v___x_4349_, v_binderInfo_4348_);
return v___x_4351_;
}
else
{
uint8_t v___x_4352_; lean_object* v___x_4353_; 
v___x_4352_ = 1;
v___x_4353_ = l_Lean_Expr_forallE___override(v_binderName_4345_, v_binderType_4346_, v___x_4349_, v___x_4352_);
return v___x_4353_;
}
}
case 6:
{
lean_object* v_binderName_4354_; lean_object* v_binderType_4355_; lean_object* v_body_4356_; uint8_t v_binderInfo_4357_; lean_object* v___x_4358_; uint8_t v___x_4359_; 
v_binderName_4354_ = lean_ctor_get(v_x_4344_, 0);
lean_inc(v_binderName_4354_);
v_binderType_4355_ = lean_ctor_get(v_x_4344_, 1);
lean_inc_ref(v_binderType_4355_);
v_body_4356_ = lean_ctor_get(v_x_4344_, 2);
lean_inc_ref(v_body_4356_);
v_binderInfo_4357_ = lean_ctor_get_uint8(v_x_4344_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_4344_, 3);
v___x_4358_ = l_Lean_Expr_explicitToImplicit(v_body_4356_);
v___x_4359_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_4357_);
if (v___x_4359_ == 0)
{
lean_object* v___x_4360_; 
v___x_4360_ = l_Lean_Expr_lam___override(v_binderName_4354_, v_binderType_4355_, v___x_4358_, v_binderInfo_4357_);
return v___x_4360_;
}
else
{
uint8_t v___x_4361_; lean_object* v___x_4362_; 
v___x_4361_ = 1;
v___x_4362_ = l_Lean_Expr_lam___override(v_binderName_4354_, v_binderType_4355_, v___x_4358_, v___x_4361_);
return v___x_4362_;
}
}
default: 
{
return v_x_4344_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallBinderInfos(lean_object* v_e_4363_, lean_object* v_binderInfos_x3f_4364_){
_start:
{
if (lean_ptr_tag(v_e_4363_) == 7)
{
if (lean_obj_tag(v_binderInfos_x3f_4364_) == 1)
{
lean_object* v_binderName_4365_; lean_object* v_binderType_4366_; lean_object* v_body_4367_; uint8_t v_binderInfo_4368_; lean_object* v_head_4369_; lean_object* v_tail_4370_; lean_object* v_b_4371_; 
v_binderName_4365_ = lean_ctor_get(v_e_4363_, 0);
lean_inc(v_binderName_4365_);
v_binderType_4366_ = lean_ctor_get(v_e_4363_, 1);
lean_inc_ref(v_binderType_4366_);
v_body_4367_ = lean_ctor_get(v_e_4363_, 2);
lean_inc_ref(v_body_4367_);
v_binderInfo_4368_ = lean_ctor_get_uint8(v_e_4363_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_4363_, 3);
v_head_4369_ = lean_ctor_get(v_binderInfos_x3f_4364_, 0);
v_tail_4370_ = lean_ctor_get(v_binderInfos_x3f_4364_, 1);
v_b_4371_ = l_Lean_Expr_updateForallBinderInfos(v_body_4367_, v_tail_4370_);
if (!lean_is_scalar(v_head_4369_))
{
lean_object* v_val_4373_; uint8_t v___x_4374_; lean_object* v___x_4375_; 
v_val_4373_ = lean_ctor_get(v_head_4369_, 0);
v___x_4374_ = lean_unbox(v_val_4373_);
v___x_4375_ = l_Lean_Expr_forallE___override(v_binderName_4365_, v_binderType_4366_, v_b_4371_, v___x_4374_);
return v___x_4375_;
}
else
{
lean_object* v___x_4372_; 
v___x_4372_ = l_Lean_Expr_forallE___override(v_binderName_4365_, v_binderType_4366_, v_b_4371_, v_binderInfo_4368_);
return v___x_4372_;
}
}
else
{
return v_e_4363_;
}
}
else
{
return v_e_4363_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallBinderInfos___boxed(lean_object* v_e_4376_, lean_object* v_binderInfos_x3f_4377_){
_start:
{
lean_object* v_res_4378_; 
v_res_4378_ = l_Lean_Expr_updateForallBinderInfos(v_e_4376_, v_binderInfos_x3f_4377_);
lean_dec(v_binderInfos_x3f_4377_);
return v_res_4378_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateBinderNames(lean_object* v_e_4379_, lean_object* v_binderNames_x3f_4380_){
_start:
{
switch(lean_ptr_tag(v_e_4379_))
{
case 7:
{
if (lean_obj_tag(v_binderNames_x3f_4380_) == 1)
{
lean_object* v_binderName_4381_; lean_object* v_binderType_4382_; lean_object* v_body_4383_; uint8_t v_binderInfo_4384_; lean_object* v_head_4385_; lean_object* v_tail_4386_; lean_object* v_b_4387_; 
v_binderName_4381_ = lean_ctor_get(v_e_4379_, 0);
lean_inc(v_binderName_4381_);
v_binderType_4382_ = lean_ctor_get(v_e_4379_, 1);
lean_inc_ref(v_binderType_4382_);
v_body_4383_ = lean_ctor_get(v_e_4379_, 2);
lean_inc_ref(v_body_4383_);
v_binderInfo_4384_ = lean_ctor_get_uint8(v_e_4379_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_4379_, 3);
v_head_4385_ = lean_ctor_get(v_binderNames_x3f_4380_, 0);
lean_inc(v_head_4385_);
v_tail_4386_ = lean_ctor_get(v_binderNames_x3f_4380_, 1);
lean_inc(v_tail_4386_);
lean_dec_ref_known(v_binderNames_x3f_4380_, 2);
v_b_4387_ = l_Lean_Expr_updateBinderNames(v_body_4383_, v_tail_4386_);
if (!lean_is_scalar(v_head_4385_))
{
lean_object* v_val_4389_; lean_object* v___x_4390_; 
lean_dec(v_binderName_4381_);
v_val_4389_ = lean_ctor_get(v_head_4385_, 0);
lean_inc(v_val_4389_);
lean_dec_ref_known(v_head_4385_, 1);
v___x_4390_ = l_Lean_Expr_forallE___override(v_val_4389_, v_binderType_4382_, v_b_4387_, v_binderInfo_4384_);
return v___x_4390_;
}
else
{
lean_object* v___x_4388_; 
v___x_4388_ = l_Lean_Expr_forallE___override(v_binderName_4381_, v_binderType_4382_, v_b_4387_, v_binderInfo_4384_);
return v___x_4388_;
}
}
else
{
lean_dec(v_binderNames_x3f_4380_);
return v_e_4379_;
}
}
case 6:
{
if (lean_obj_tag(v_binderNames_x3f_4380_) == 1)
{
lean_object* v_binderName_4391_; lean_object* v_binderType_4392_; lean_object* v_body_4393_; uint8_t v_binderInfo_4394_; lean_object* v_head_4395_; lean_object* v_tail_4396_; lean_object* v_b_4397_; 
v_binderName_4391_ = lean_ctor_get(v_e_4379_, 0);
lean_inc(v_binderName_4391_);
v_binderType_4392_ = lean_ctor_get(v_e_4379_, 1);
lean_inc_ref(v_binderType_4392_);
v_body_4393_ = lean_ctor_get(v_e_4379_, 2);
lean_inc_ref(v_body_4393_);
v_binderInfo_4394_ = lean_ctor_get_uint8(v_e_4379_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_4379_, 3);
v_head_4395_ = lean_ctor_get(v_binderNames_x3f_4380_, 0);
lean_inc(v_head_4395_);
v_tail_4396_ = lean_ctor_get(v_binderNames_x3f_4380_, 1);
lean_inc(v_tail_4396_);
lean_dec_ref_known(v_binderNames_x3f_4380_, 2);
v_b_4397_ = l_Lean_Expr_updateBinderNames(v_body_4393_, v_tail_4396_);
if (!lean_is_scalar(v_head_4395_))
{
lean_object* v_val_4399_; lean_object* v___x_4400_; 
lean_dec(v_binderName_4391_);
v_val_4399_ = lean_ctor_get(v_head_4395_, 0);
lean_inc(v_val_4399_);
lean_dec_ref_known(v_head_4395_, 1);
v___x_4400_ = l_Lean_Expr_lam___override(v_val_4399_, v_binderType_4392_, v_b_4397_, v_binderInfo_4394_);
return v___x_4400_;
}
else
{
lean_object* v___x_4398_; 
v___x_4398_ = l_Lean_Expr_lam___override(v_binderName_4391_, v_binderType_4392_, v_b_4397_, v_binderInfo_4394_);
return v___x_4398_;
}
}
else
{
lean_dec(v_binderNames_x3f_4380_);
return v_e_4379_;
}
}
default: 
{
lean_dec(v_binderNames_x3f_4380_);
return v_e_4379_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiate___boxed(lean_object* v_e_4403_, lean_object* v_subst_4404_){
_start:
{
lean_object* v_res_4405_; 
v_res_4405_ = lean_expr_instantiate(v_e_4403_, v_subst_4404_);
lean_dec_ref(v_subst_4404_);
lean_dec_ref(v_e_4403_);
return v_res_4405_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiate1___boxed(lean_object* v_e_4408_, lean_object* v_subst_4409_){
_start:
{
lean_object* v_res_4410_; 
v_res_4410_ = lean_expr_instantiate1(v_e_4408_, v_subst_4409_);
lean_dec_ref(v_subst_4409_);
lean_dec_ref(v_e_4408_);
return v_res_4410_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateRev___boxed(lean_object* v_e_4413_, lean_object* v_subst_4414_){
_start:
{
lean_object* v_res_4415_; 
v_res_4415_ = lean_expr_instantiate_rev(v_e_4413_, v_subst_4414_);
lean_dec_ref(v_subst_4414_);
lean_dec_ref(v_e_4413_);
return v_res_4415_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateRange___boxed(lean_object* v_e_4420_, lean_object* v_beginIdx_4421_, lean_object* v_endIdx_4422_, lean_object* v_subst_4423_){
_start:
{
lean_object* v_res_4424_; 
v_res_4424_ = lean_expr_instantiate_range(v_e_4420_, v_beginIdx_4421_, v_endIdx_4422_, v_subst_4423_);
lean_dec_ref(v_subst_4423_);
lean_dec(v_endIdx_4422_);
lean_dec(v_beginIdx_4421_);
lean_dec_ref(v_e_4420_);
return v_res_4424_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateRevRange___boxed(lean_object* v_e_4429_, lean_object* v_beginIdx_4430_, lean_object* v_endIdx_4431_, lean_object* v_subst_4432_){
_start:
{
lean_object* v_res_4433_; 
v_res_4433_ = lean_expr_instantiate_rev_range(v_e_4429_, v_beginIdx_4430_, v_endIdx_4431_, v_subst_4432_);
lean_dec_ref(v_subst_4432_);
lean_dec(v_endIdx_4431_);
lean_dec(v_beginIdx_4430_);
lean_dec_ref(v_e_4429_);
return v_res_4433_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_abstract___boxed(lean_object* v_e_4436_, lean_object* v_xs_4437_){
_start:
{
lean_object* v_res_4438_; 
v_res_4438_ = lean_expr_abstract(v_e_4436_, v_xs_4437_);
lean_dec_ref(v_xs_4437_);
lean_dec_ref(v_e_4436_);
return v_res_4438_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_abstractRange___boxed(lean_object* v_e_4442_, lean_object* v_n_4443_, lean_object* v_xs_4444_){
_start:
{
lean_object* v_res_4445_; 
v_res_4445_ = lean_expr_abstract_range(v_e_4442_, v_n_4443_, v_xs_4444_);
lean_dec_ref(v_xs_4444_);
lean_dec(v_n_4443_);
lean_dec_ref(v_e_4442_);
return v_res_4445_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVar(lean_object* v_e_4446_, lean_object* v_fvar_4447_, lean_object* v_v_4448_){
_start:
{
lean_object* v___x_4449_; lean_object* v___x_4450_; lean_object* v___x_4451_; lean_object* v___x_4452_; lean_object* v___x_4453_; 
v___x_4449_ = lean_unsigned_to_nat(1u);
v___x_4450_ = lean_mk_empty_array_with_capacity(v___x_4449_);
v___x_4451_ = lean_array_push(v___x_4450_, v_fvar_4447_);
v___x_4452_ = lean_expr_abstract(v_e_4446_, v___x_4451_);
lean_dec_ref(v___x_4451_);
v___x_4453_ = lean_expr_instantiate1(v___x_4452_, v_v_4448_);
lean_dec_ref(v___x_4452_);
return v___x_4453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVar___boxed(lean_object* v_e_4454_, lean_object* v_fvar_4455_, lean_object* v_v_4456_){
_start:
{
lean_object* v_res_4457_; 
v_res_4457_ = l_Lean_Expr_replaceFVar(v_e_4454_, v_fvar_4455_, v_v_4456_);
lean_dec_ref(v_v_4456_);
lean_dec_ref(v_e_4454_);
return v_res_4457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVarId(lean_object* v_e_4458_, lean_object* v_fvarId_4459_, lean_object* v_v_4460_){
_start:
{
lean_object* v___x_4461_; lean_object* v___x_4462_; 
v___x_4461_ = l_Lean_Expr_fvar___override(v_fvarId_4459_);
v___x_4462_ = l_Lean_Expr_replaceFVar(v_e_4458_, v___x_4461_, v_v_4460_);
return v___x_4462_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVarId___boxed(lean_object* v_e_4463_, lean_object* v_fvarId_4464_, lean_object* v_v_4465_){
_start:
{
lean_object* v_res_4466_; 
v_res_4466_ = l_Lean_Expr_replaceFVarId(v_e_4463_, v_fvarId_4464_, v_v_4465_);
lean_dec_ref(v_v_4465_);
lean_dec_ref(v_e_4463_);
return v_res_4466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVars(lean_object* v_e_4467_, lean_object* v_fvars_4468_, lean_object* v_vs_4469_){
_start:
{
lean_object* v___x_4470_; lean_object* v___x_4471_; 
v___x_4470_ = lean_expr_abstract(v_e_4467_, v_fvars_4468_);
v___x_4471_ = lean_expr_instantiate_rev(v___x_4470_, v_vs_4469_);
lean_dec_ref(v___x_4470_);
return v___x_4471_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVars___boxed(lean_object* v_e_4472_, lean_object* v_fvars_4473_, lean_object* v_vs_4474_){
_start:
{
lean_object* v_res_4475_; 
v_res_4475_ = l_Lean_Expr_replaceFVars(v_e_4472_, v_fvars_4473_, v_vs_4474_);
lean_dec_ref(v_vs_4474_);
lean_dec_ref(v_fvars_4473_);
lean_dec_ref(v_e_4472_);
return v_res_4475_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAtomic(lean_object* v_x_4478_){
_start:
{
switch(lean_ptr_tag(v_x_4478_))
{
case 4:
{
uint8_t v___x_4479_; 
v___x_4479_ = 1;
return v___x_4479_;
}
case 3:
{
uint8_t v___x_4480_; 
v___x_4480_ = 1;
return v___x_4480_;
}
case 0:
{
uint8_t v___x_4481_; 
v___x_4481_ = 1;
return v___x_4481_;
}
case 9:
{
uint8_t v___x_4482_; 
v___x_4482_ = 1;
return v___x_4482_;
}
case 2:
{
uint8_t v___x_4483_; 
v___x_4483_ = 1;
return v___x_4483_;
}
case 1:
{
uint8_t v___x_4484_; 
v___x_4484_ = 1;
return v___x_4484_;
}
default: 
{
uint8_t v___x_4485_; 
v___x_4485_ = 0;
return v___x_4485_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAtomic___boxed(lean_object* v_x_4486_){
_start:
{
uint8_t v_res_4487_; lean_object* v_r_4488_; 
v_res_4487_ = l_Lean_Expr_isAtomic(v_x_4486_);
lean_dec_ref(v_x_4486_);
v_r_4488_ = lean_box(v_res_4487_);
return v_r_4488_;
}
}
static lean_object* _init_l_Lean_mkDecIsTrue___closed__3(void){
_start:
{
lean_object* v___x_4494_; lean_object* v___x_4495_; lean_object* v___x_4496_; 
v___x_4494_ = lean_box(0);
v___x_4495_ = ((lean_object*)(l_Lean_mkDecIsTrue___closed__2));
v___x_4496_ = l_Lean_Expr_const___override(v___x_4495_, v___x_4494_);
return v___x_4496_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDecIsTrue(lean_object* v_pred_4497_, lean_object* v_proof_4498_){
_start:
{
lean_object* v___x_4499_; lean_object* v___x_4500_; 
v___x_4499_ = lean_obj_once(&l_Lean_mkDecIsTrue___closed__3, &l_Lean_mkDecIsTrue___closed__3_once, _init_l_Lean_mkDecIsTrue___closed__3);
v___x_4500_ = l_Lean_mkAppB(v___x_4499_, v_pred_4497_, v_proof_4498_);
return v___x_4500_;
}
}
static lean_object* _init_l_Lean_mkDecIsFalse___closed__2(void){
_start:
{
lean_object* v___x_4505_; lean_object* v___x_4506_; lean_object* v___x_4507_; 
v___x_4505_ = lean_box(0);
v___x_4506_ = ((lean_object*)(l_Lean_mkDecIsFalse___closed__1));
v___x_4507_ = l_Lean_Expr_const___override(v___x_4506_, v___x_4505_);
return v___x_4507_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDecIsFalse(lean_object* v_pred_4508_, lean_object* v_proof_4509_){
_start:
{
lean_object* v___x_4510_; lean_object* v___x_4511_; 
v___x_4510_ = lean_obj_once(&l_Lean_mkDecIsFalse___closed__2, &l_Lean_mkDecIsFalse___closed__2_once, _init_l_Lean_mkDecIsFalse___closed__2);
v___x_4511_ = l_Lean_mkAppB(v___x_4510_, v_pred_4508_, v_proof_4509_);
return v___x_4511_;
}
}
static lean_object* _init_l_Lean_instInhabitedExprStructEq_default(void){
_start:
{
lean_object* v___x_4512_; 
v___x_4512_ = lean_obj_once(&l_Lean_instInhabitedExpr___closed__2, &l_Lean_instInhabitedExpr___closed__2_once, _init_l_Lean_instInhabitedExpr___closed__2);
return v___x_4512_;
}
}
static lean_object* _init_l_Lean_instInhabitedExprStructEq(void){
_start:
{
lean_object* v___x_4513_; 
v___x_4513_ = l_Lean_instInhabitedExprStructEq_default;
return v___x_4513_;
}
}
LEAN_EXPORT lean_object* l_Lean_instCoeExprExprStructEq___lam__0(lean_object* v_val_4514_){
_start:
{
lean_inc_ref(v_val_4514_);
return v_val_4514_;
}
}
LEAN_EXPORT lean_object* l_Lean_instCoeExprExprStructEq___lam__0___boxed(lean_object* v_val_4515_){
_start:
{
lean_object* v_res_4516_; 
v_res_4516_ = l_Lean_instCoeExprExprStructEq___lam__0(v_val_4515_);
lean_dec_ref(v_val_4515_);
return v_res_4516_;
}
}
LEAN_EXPORT uint8_t l_Lean_ExprStructEq_beq(lean_object* v_x_4519_, lean_object* v_x_4520_){
_start:
{
uint8_t v___x_4521_; 
v___x_4521_ = lean_expr_equal(v_x_4519_, v_x_4520_);
return v___x_4521_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExprStructEq_beq___boxed(lean_object* v_x_4522_, lean_object* v_x_4523_){
_start:
{
uint8_t v_res_4524_; lean_object* v_r_4525_; 
v_res_4524_ = l_Lean_ExprStructEq_beq(v_x_4522_, v_x_4523_);
lean_dec_ref(v_x_4523_);
lean_dec_ref(v_x_4522_);
v_r_4525_ = lean_box(v_res_4524_);
return v_r_4525_;
}
}
LEAN_EXPORT uint64_t l_Lean_ExprStructEq_hash(lean_object* v_x_4526_){
_start:
{
uint64_t v___x_4527_; 
v___x_4527_ = l_Lean_Expr_hash(v_x_4526_);
return v___x_4527_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExprStructEq_hash___boxed(lean_object* v_x_4528_){
_start:
{
uint64_t v_res_4529_; lean_object* v_r_4530_; 
v_res_4529_ = l_Lean_ExprStructEq_hash(v_x_4528_);
lean_dec_ref(v_x_4528_);
v_r_4530_ = lean_box_uint64(v_res_4529_);
return v_r_4530_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux(lean_object* v_revArgs_4537_, lean_object* v_start_4538_, lean_object* v_b_4539_, lean_object* v_i_4540_){
_start:
{
uint8_t v___x_4541_; 
v___x_4541_ = lean_nat_dec_le(v_i_4540_, v_start_4538_);
if (v___x_4541_ == 0)
{
lean_object* v___x_4542_; lean_object* v___x_4543_; lean_object* v_i_4544_; lean_object* v___x_4545_; lean_object* v___x_4546_; 
v___x_4542_ = l_Lean_instInhabitedExpr;
v___x_4543_ = lean_unsigned_to_nat(1u);
v_i_4544_ = lean_nat_sub(v_i_4540_, v___x_4543_);
lean_dec(v_i_4540_);
v___x_4545_ = lean_array_get_borrowed(v___x_4542_, v_revArgs_4537_, v_i_4544_);
lean_inc(v___x_4545_);
v___x_4546_ = l_Lean_Expr_app___override(v_b_4539_, v___x_4545_);
v_b_4539_ = v___x_4546_;
v_i_4540_ = v_i_4544_;
goto _start;
}
else
{
lean_dec(v_i_4540_);
return v_b_4539_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux___boxed(lean_object* v_revArgs_4548_, lean_object* v_start_4549_, lean_object* v_b_4550_, lean_object* v_i_4551_){
_start:
{
lean_object* v_res_4552_; 
v_res_4552_ = l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux(v_revArgs_4548_, v_start_4549_, v_b_4550_, v_i_4551_);
lean_dec(v_start_4549_);
lean_dec_ref(v_revArgs_4548_);
return v_res_4552_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkAppRevRange(lean_object* v_f_4553_, lean_object* v_beginIdx_4554_, lean_object* v_endIdx_4555_, lean_object* v_revArgs_4556_){
_start:
{
lean_object* v___x_4557_; 
v___x_4557_ = l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux(v_revArgs_4556_, v_beginIdx_4554_, v_f_4553_, v_endIdx_4555_);
return v___x_4557_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkAppRevRange___boxed(lean_object* v_f_4558_, lean_object* v_beginIdx_4559_, lean_object* v_endIdx_4560_, lean_object* v_revArgs_4561_){
_start:
{
lean_object* v_res_4562_; 
v_res_4562_ = l_Lean_Expr_mkAppRevRange(v_f_4558_, v_beginIdx_4559_, v_endIdx_4560_, v_revArgs_4561_);
lean_dec_ref(v_revArgs_4561_);
lean_dec(v_beginIdx_4559_);
return v_res_4562_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_betaRev_go(lean_object* v_revArgs_4563_, uint8_t v_useZeta_4564_, uint8_t v_preserveMData_4565_, lean_object* v_sz_4566_, lean_object* v_e_4567_, lean_object* v_i_4568_){
_start:
{
switch(lean_ptr_tag(v_e_4567_))
{
case 6:
{
lean_object* v_body_4574_; lean_object* v___x_4575_; lean_object* v___x_4576_; uint8_t v___x_4577_; 
v_body_4574_ = lean_ctor_get(v_e_4567_, 2);
lean_inc_ref(v_body_4574_);
lean_dec_ref_known(v_e_4567_, 3);
v___x_4575_ = lean_unsigned_to_nat(1u);
v___x_4576_ = lean_nat_add(v_i_4568_, v___x_4575_);
lean_dec(v_i_4568_);
v___x_4577_ = lean_nat_dec_lt(v___x_4576_, v_sz_4566_);
if (v___x_4577_ == 0)
{
lean_object* v___x_4578_; 
lean_dec(v___x_4576_);
v___x_4578_ = lean_expr_instantiate(v_body_4574_, v_revArgs_4563_);
lean_dec_ref(v_body_4574_);
return v___x_4578_;
}
else
{
v_e_4567_ = v_body_4574_;
v_i_4568_ = v___x_4576_;
goto _start;
}
}
case 8:
{
if (v_useZeta_4564_ == 0)
{
goto v___jp_4569_;
}
else
{
lean_object* v_value_4580_; lean_object* v_body_4581_; uint8_t v___x_4582_; 
v_value_4580_ = lean_ctor_get(v_e_4567_, 2);
v_body_4581_ = lean_ctor_get(v_e_4567_, 3);
v___x_4582_ = lean_nat_dec_lt(v_i_4568_, v_sz_4566_);
if (v___x_4582_ == 0)
{
goto v___jp_4569_;
}
else
{
lean_object* v___x_4583_; 
lean_inc_ref(v_body_4581_);
lean_inc_ref(v_value_4580_);
lean_dec_ref_known(v_e_4567_, 4);
v___x_4583_ = lean_expr_instantiate1(v_body_4581_, v_value_4580_);
lean_dec_ref(v_value_4580_);
lean_dec_ref(v_body_4581_);
v_e_4567_ = v___x_4583_;
goto _start;
}
}
}
case 10:
{
if (v_preserveMData_4565_ == 0)
{
lean_object* v_expr_4585_; 
v_expr_4585_ = lean_ctor_get(v_e_4567_, 1);
lean_inc_ref(v_expr_4585_);
lean_dec_ref_known(v_e_4567_, 2);
v_e_4567_ = v_expr_4585_;
goto _start;
}
else
{
goto v___jp_4569_;
}
}
default: 
{
goto v___jp_4569_;
}
}
v___jp_4569_:
{
lean_object* v_n_4570_; lean_object* v___x_4571_; lean_object* v___x_4572_; lean_object* v___x_4573_; 
v_n_4570_ = lean_nat_sub(v_sz_4566_, v_i_4568_);
lean_dec(v_i_4568_);
v___x_4571_ = lean_expr_instantiate_range(v_e_4567_, v_n_4570_, v_sz_4566_, v_revArgs_4563_);
lean_dec_ref(v_e_4567_);
v___x_4572_ = lean_unsigned_to_nat(0u);
v___x_4573_ = l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux(v_revArgs_4563_, v___x_4572_, v___x_4571_, v_n_4570_);
return v___x_4573_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_betaRev_go___boxed(lean_object* v_revArgs_4587_, lean_object* v_useZeta_4588_, lean_object* v_preserveMData_4589_, lean_object* v_sz_4590_, lean_object* v_e_4591_, lean_object* v_i_4592_){
_start:
{
uint8_t v_useZeta_boxed_4593_; uint8_t v_preserveMData_boxed_4594_; lean_object* v_res_4595_; 
v_useZeta_boxed_4593_ = lean_unbox(v_useZeta_4588_);
v_preserveMData_boxed_4594_ = lean_unbox(v_preserveMData_4589_);
v_res_4595_ = l___private_Lean_Expr_0__Lean_Expr_betaRev_go(v_revArgs_4587_, v_useZeta_boxed_4593_, v_preserveMData_boxed_4594_, v_sz_4590_, v_e_4591_, v_i_4592_);
lean_dec(v_sz_4590_);
lean_dec_ref(v_revArgs_4587_);
return v_res_4595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_betaRev(lean_object* v_f_4596_, lean_object* v_revArgs_4597_, uint8_t v_useZeta_4598_, uint8_t v_preserveMData_4599_){
_start:
{
lean_object* v_sz_4600_; lean_object* v___x_4601_; uint8_t v___x_4602_; 
v_sz_4600_ = lean_array_get_size(v_revArgs_4597_);
v___x_4601_ = lean_unsigned_to_nat(0u);
v___x_4602_ = lean_nat_dec_eq(v_sz_4600_, v___x_4601_);
if (v___x_4602_ == 0)
{
lean_object* v___x_4603_; 
v___x_4603_ = l___private_Lean_Expr_0__Lean_Expr_betaRev_go(v_revArgs_4597_, v_useZeta_4598_, v_preserveMData_4599_, v_sz_4600_, v_f_4596_, v___x_4601_);
return v___x_4603_;
}
else
{
return v_f_4596_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_betaRev___boxed(lean_object* v_f_4604_, lean_object* v_revArgs_4605_, lean_object* v_useZeta_4606_, lean_object* v_preserveMData_4607_){
_start:
{
uint8_t v_useZeta_boxed_4608_; uint8_t v_preserveMData_boxed_4609_; lean_object* v_res_4610_; 
v_useZeta_boxed_4608_ = lean_unbox(v_useZeta_4606_);
v_preserveMData_boxed_4609_ = lean_unbox(v_preserveMData_4607_);
v_res_4610_ = l_Lean_Expr_betaRev(v_f_4604_, v_revArgs_4605_, v_useZeta_boxed_4608_, v_preserveMData_boxed_4609_);
lean_dec_ref(v_revArgs_4605_);
return v_res_4610_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_beta(lean_object* v_f_4611_, lean_object* v_args_4612_){
_start:
{
lean_object* v___x_4613_; uint8_t v___x_4614_; lean_object* v___x_4615_; 
v___x_4613_ = l_Array_reverse___redArg(v_args_4612_);
v___x_4614_ = 0;
v___x_4615_ = l_Lean_Expr_betaRev(v_f_4611_, v___x_4613_, v___x_4614_, v___x_4614_);
lean_dec_ref(v___x_4613_);
return v___x_4615_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadLambdas(lean_object* v_x_4616_){
_start:
{
switch(lean_ptr_tag(v_x_4616_))
{
case 6:
{
lean_object* v_body_4617_; lean_object* v___x_4618_; lean_object* v___x_4619_; lean_object* v___x_4620_; 
v_body_4617_ = lean_ctor_get(v_x_4616_, 2);
v___x_4618_ = l_Lean_Expr_getNumHeadLambdas(v_body_4617_);
v___x_4619_ = lean_unsigned_to_nat(1u);
v___x_4620_ = lean_nat_add(v___x_4618_, v___x_4619_);
lean_dec(v___x_4618_);
return v___x_4620_;
}
case 10:
{
lean_object* v_expr_4621_; 
v_expr_4621_ = lean_ctor_get(v_x_4616_, 1);
v_x_4616_ = v_expr_4621_;
goto _start;
}
default: 
{
lean_object* v___x_4623_; 
v___x_4623_ = lean_unsigned_to_nat(0u);
return v___x_4623_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadLambdas___boxed(lean_object* v_x_4624_){
_start:
{
lean_object* v_res_4625_; 
v_res_4625_ = l_Lean_Expr_getNumHeadLambdas(v_x_4624_);
lean_dec_ref(v_x_4624_);
return v_res_4625_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getLambdaBody(lean_object* v_x_4626_){
_start:
{
switch(lean_ptr_tag(v_x_4626_))
{
case 6:
{
lean_object* v_body_4627_; 
v_body_4627_ = lean_ctor_get(v_x_4626_, 2);
v_x_4626_ = v_body_4627_;
goto _start;
}
case 10:
{
lean_object* v_expr_4629_; 
v_expr_4629_ = lean_ctor_get(v_x_4626_, 1);
v_x_4626_ = v_expr_4629_;
goto _start;
}
default: 
{
lean_inc_ref(v_x_4626_);
return v_x_4626_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getLambdaBody___boxed(lean_object* v_x_4631_){
_start:
{
lean_object* v_res_4632_; 
v_res_4632_ = l_Lean_Expr_getLambdaBody(v_x_4631_);
lean_dec_ref(v_x_4631_);
return v_res_4632_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isHeadBetaTargetFn(uint8_t v_useZeta_4633_, lean_object* v_x_4634_){
_start:
{
switch(lean_ptr_tag(v_x_4634_))
{
case 6:
{
uint8_t v___x_4635_; 
v___x_4635_ = 1;
return v___x_4635_;
}
case 8:
{
if (v_useZeta_4633_ == 0)
{
return v_useZeta_4633_;
}
else
{
lean_object* v_body_4636_; 
v_body_4636_ = lean_ctor_get(v_x_4634_, 3);
v_x_4634_ = v_body_4636_;
goto _start;
}
}
case 10:
{
lean_object* v_expr_4638_; 
v_expr_4638_ = lean_ctor_get(v_x_4634_, 1);
v_x_4634_ = v_expr_4638_;
goto _start;
}
default: 
{
uint8_t v___x_4640_; 
v___x_4640_ = 0;
return v___x_4640_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isHeadBetaTargetFn___boxed(lean_object* v_useZeta_4641_, lean_object* v_x_4642_){
_start:
{
uint8_t v_useZeta_boxed_4643_; uint8_t v_res_4644_; lean_object* v_r_4645_; 
v_useZeta_boxed_4643_ = lean_unbox(v_useZeta_4641_);
v_res_4644_ = l_Lean_Expr_isHeadBetaTargetFn(v_useZeta_boxed_4643_, v_x_4642_);
lean_dec_ref(v_x_4642_);
v_r_4645_ = lean_box(v_res_4644_);
return v_r_4645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_headBeta(lean_object* v_e_4646_){
_start:
{
lean_object* v_f_4647_; uint8_t v___x_4648_; uint8_t v___x_4649_; 
v_f_4647_ = l_Lean_Expr_getAppFn(v_e_4646_);
v___x_4648_ = 0;
v___x_4649_ = l_Lean_Expr_isHeadBetaTargetFn(v___x_4648_, v_f_4647_);
if (v___x_4649_ == 0)
{
lean_dec_ref(v_f_4647_);
lean_inc_ref(v_e_4646_);
return v_e_4646_;
}
else
{
uint8_t v___x_4650_; 
v___x_4650_ = l_Lean_Expr_isApp(v_e_4646_);
if (v___x_4650_ == 0)
{
lean_object* v___x_4651_; lean_object* v___x_4652_; 
v___x_4651_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v___x_4652_ = l_Lean_Expr_betaRev(v_f_4647_, v___x_4651_, v___x_4648_, v___x_4648_);
return v___x_4652_;
}
else
{
lean_object* v___x_4653_; lean_object* v___x_4654_; lean_object* v___x_4655_; lean_object* v___x_4656_; 
v___x_4653_ = l_Lean_Expr_getAppNumArgs(v_e_4646_);
v___x_4654_ = lean_mk_empty_array_with_capacity(v___x_4653_);
lean_dec(v___x_4653_);
v___x_4655_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_e_4646_, v___x_4654_);
v___x_4656_ = l_Lean_Expr_betaRev(v_f_4647_, v___x_4655_, v___x_4648_, v___x_4648_);
lean_dec_ref(v___x_4655_);
return v___x_4656_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_headBeta___boxed(lean_object* v_e_4657_){
_start:
{
lean_object* v_res_4658_; 
v_res_4658_ = l_Lean_Expr_headBeta(v_e_4657_);
lean_dec_ref(v_e_4657_);
return v_res_4658_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isHeadBetaTarget(lean_object* v_e_4659_, uint8_t v_useZeta_4660_){
_start:
{
uint8_t v___x_4661_; 
v___x_4661_ = l_Lean_Expr_isApp(v_e_4659_);
if (v___x_4661_ == 0)
{
return v___x_4661_;
}
else
{
lean_object* v___x_4662_; uint8_t v___x_4663_; 
v___x_4662_ = l_Lean_Expr_getAppFn(v_e_4659_);
v___x_4663_ = l_Lean_Expr_isHeadBetaTargetFn(v_useZeta_4660_, v___x_4662_);
lean_dec_ref(v___x_4662_);
return v___x_4663_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isHeadBetaTarget___boxed(lean_object* v_e_4664_, lean_object* v_useZeta_4665_){
_start:
{
uint8_t v_useZeta_boxed_4666_; uint8_t v_res_4667_; lean_object* v_r_4668_; 
v_useZeta_boxed_4666_ = lean_unbox(v_useZeta_4665_);
v_res_4667_ = l_Lean_Expr_isHeadBetaTarget(v_e_4664_, v_useZeta_boxed_4666_);
lean_dec_ref(v_e_4664_);
v_r_4668_ = lean_box(v_res_4667_);
return v_r_4668_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_etaExpandedBody(lean_object* v_x_4669_, lean_object* v_x_4670_, lean_object* v_x_4671_){
_start:
{
lean_object* v_f_4673_; 
if (lean_ptr_tag(v_x_4669_) == 5)
{
lean_object* v_arg_4677_; 
v_arg_4677_ = lean_ctor_get(v_x_4669_, 1);
if (lean_ptr_tag(v_arg_4677_) == 0)
{
lean_object* v_fn_4678_; lean_object* v_deBruijnIndex_4679_; lean_object* v_zero_4680_; uint8_t v_isZero_4681_; 
v_fn_4678_ = lean_ctor_get(v_x_4669_, 0);
v_deBruijnIndex_4679_ = lean_ctor_get(v_arg_4677_, 0);
v_zero_4680_ = lean_unsigned_to_nat(0u);
v_isZero_4681_ = lean_nat_dec_eq(v_x_4670_, v_zero_4680_);
if (v_isZero_4681_ == 1)
{
lean_dec(v_x_4671_);
lean_dec(v_x_4670_);
v_f_4673_ = v_x_4669_;
goto v___jp_4672_;
}
else
{
uint8_t v___x_4682_; 
lean_inc(v_deBruijnIndex_4679_);
lean_inc_ref(v_fn_4678_);
lean_dec_ref_known(v_x_4669_, 2);
v___x_4682_ = lean_nat_dec_eq(v_deBruijnIndex_4679_, v_x_4671_);
lean_dec(v_deBruijnIndex_4679_);
if (v___x_4682_ == 0)
{
lean_object* v___x_4683_; 
lean_dec_ref(v_fn_4678_);
lean_dec(v_x_4671_);
lean_dec(v_x_4670_);
v___x_4683_ = lean_box(0);
return v___x_4683_;
}
else
{
lean_object* v_one_4684_; lean_object* v_n_4685_; lean_object* v___x_4686_; 
v_one_4684_ = lean_unsigned_to_nat(1u);
v_n_4685_ = lean_nat_sub(v_x_4670_, v_one_4684_);
lean_dec(v_x_4670_);
v___x_4686_ = lean_nat_add(v_x_4671_, v_one_4684_);
lean_dec(v_x_4671_);
v_x_4669_ = v_fn_4678_;
v_x_4670_ = v_n_4685_;
v_x_4671_ = v___x_4686_;
goto _start;
}
}
}
else
{
lean_object* v_zero_4688_; uint8_t v_isZero_4689_; 
lean_dec(v_x_4671_);
v_zero_4688_ = lean_unsigned_to_nat(0u);
v_isZero_4689_ = lean_nat_dec_eq(v_x_4670_, v_zero_4688_);
lean_dec(v_x_4670_);
if (v_isZero_4689_ == 1)
{
v_f_4673_ = v_x_4669_;
goto v___jp_4672_;
}
else
{
lean_object* v___x_4690_; 
lean_dec_ref_known(v_x_4669_, 2);
v___x_4690_ = lean_box(0);
return v___x_4690_;
}
}
}
else
{
lean_object* v_zero_4691_; uint8_t v_isZero_4692_; 
lean_dec(v_x_4671_);
v_zero_4691_ = lean_unsigned_to_nat(0u);
v_isZero_4692_ = lean_nat_dec_eq(v_x_4670_, v_zero_4691_);
lean_dec(v_x_4670_);
if (v_isZero_4692_ == 1)
{
v_f_4673_ = v_x_4669_;
goto v___jp_4672_;
}
else
{
lean_object* v___x_4693_; 
lean_dec_ref(v_x_4669_);
v___x_4693_ = lean_box(0);
return v___x_4693_;
}
}
v___jp_4672_:
{
uint8_t v___x_4674_; 
v___x_4674_ = l_Lean_Expr_hasLooseBVars(v_f_4673_);
if (v___x_4674_ == 0)
{
lean_object* v___x_4675_; 
v___x_4675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4675_, 0, v_f_4673_);
return v___x_4675_;
}
else
{
lean_object* v___x_4676_; 
lean_dec_ref(v_f_4673_);
v___x_4676_ = lean_box(0);
return v___x_4676_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_etaExpandedAux(lean_object* v_x_4694_, lean_object* v_x_4695_){
_start:
{
if (lean_ptr_tag(v_x_4694_) == 6)
{
lean_object* v_body_4696_; lean_object* v___x_4697_; lean_object* v___x_4698_; 
v_body_4696_ = lean_ctor_get(v_x_4694_, 2);
lean_inc_ref(v_body_4696_);
lean_dec_ref_known(v_x_4694_, 3);
v___x_4697_ = lean_unsigned_to_nat(1u);
v___x_4698_ = lean_nat_add(v_x_4695_, v___x_4697_);
lean_dec(v_x_4695_);
v_x_4694_ = v_body_4696_;
v_x_4695_ = v___x_4698_;
goto _start;
}
else
{
lean_object* v___x_4700_; lean_object* v___x_4701_; 
v___x_4700_ = lean_unsigned_to_nat(0u);
v___x_4701_ = l___private_Lean_Expr_0__Lean_Expr_etaExpandedBody(v_x_4694_, v_x_4695_, v___x_4700_);
return v___x_4701_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_etaExpanded_x3f(lean_object* v_e_4702_){
_start:
{
lean_object* v___x_4703_; lean_object* v___x_4704_; 
v___x_4703_ = lean_unsigned_to_nat(0u);
v___x_4704_ = l___private_Lean_Expr_0__Lean_Expr_etaExpandedAux(v_e_4702_, v___x_4703_);
return v___x_4704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_etaExpandedStrict_x3f(lean_object* v_x_4705_){
_start:
{
if (lean_ptr_tag(v_x_4705_) == 6)
{
lean_object* v_body_4706_; lean_object* v___x_4707_; lean_object* v___x_4708_; 
v_body_4706_ = lean_ctor_get(v_x_4705_, 2);
lean_inc_ref(v_body_4706_);
lean_dec_ref_known(v_x_4705_, 3);
v___x_4707_ = lean_unsigned_to_nat(1u);
v___x_4708_ = l___private_Lean_Expr_0__Lean_Expr_etaExpandedAux(v_body_4706_, v___x_4707_);
return v___x_4708_;
}
else
{
lean_object* v___x_4709_; 
lean_dec_ref(v_x_4705_);
v___x_4709_ = lean_box(0);
return v___x_4709_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getOptParamDefault_x3f(lean_object* v_e_4713_){
_start:
{
lean_object* v___x_4714_; lean_object* v___x_4715_; uint8_t v___x_4716_; 
v___x_4714_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4715_ = lean_unsigned_to_nat(2u);
v___x_4716_ = l_Lean_Expr_isAppOfArity(v_e_4713_, v___x_4714_, v___x_4715_);
if (v___x_4716_ == 0)
{
lean_object* v___x_4717_; 
v___x_4717_ = lean_box(0);
return v___x_4717_;
}
else
{
lean_object* v___x_4718_; lean_object* v___x_4719_; 
v___x_4718_ = l_Lean_Expr_appArg_x21(v_e_4713_);
v___x_4719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4719_, 0, v___x_4718_);
return v___x_4719_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getOptParamDefault_x3f___boxed(lean_object* v_e_4720_){
_start:
{
lean_object* v_res_4721_; 
v_res_4721_ = l_Lean_Expr_getOptParamDefault_x3f(v_e_4720_);
lean_dec_ref(v_e_4720_);
return v_res_4721_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAutoParamTactic_x3f(lean_object* v_e_4725_){
_start:
{
lean_object* v___x_4726_; lean_object* v___x_4727_; uint8_t v___x_4728_; 
v___x_4726_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4727_ = lean_unsigned_to_nat(2u);
v___x_4728_ = l_Lean_Expr_isAppOfArity(v_e_4725_, v___x_4726_, v___x_4727_);
if (v___x_4728_ == 0)
{
lean_object* v___x_4729_; 
v___x_4729_ = lean_box(0);
return v___x_4729_;
}
else
{
lean_object* v___x_4730_; lean_object* v___x_4731_; 
v___x_4730_ = l_Lean_Expr_appArg_x21(v_e_4725_);
v___x_4731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4731_, 0, v___x_4730_);
return v___x_4731_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAutoParamTactic_x3f___boxed(lean_object* v_e_4732_){
_start:
{
lean_object* v_res_4733_; 
v_res_4733_ = l_Lean_Expr_getAutoParamTactic_x3f(v_e_4732_);
lean_dec_ref(v_e_4732_);
return v_res_4733_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isOutParam(lean_object* v_e_4737_){
_start:
{
lean_object* v___x_4738_; lean_object* v___x_4739_; uint8_t v___x_4740_; 
v___x_4738_ = ((lean_object*)(l_Lean_Expr_isOutParam___closed__1));
v___x_4739_ = lean_unsigned_to_nat(1u);
v___x_4740_ = l_Lean_Expr_isAppOfArity(v_e_4737_, v___x_4738_, v___x_4739_);
return v___x_4740_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isOutParam___boxed(lean_object* v_e_4741_){
_start:
{
uint8_t v_res_4742_; lean_object* v_r_4743_; 
v_res_4742_ = l_Lean_Expr_isOutParam(v_e_4741_);
lean_dec_ref(v_e_4741_);
v_r_4743_ = lean_box(v_res_4742_);
return v_r_4743_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isSemiOutParam(lean_object* v_e_4747_){
_start:
{
lean_object* v___x_4748_; lean_object* v___x_4749_; uint8_t v___x_4750_; 
v___x_4748_ = ((lean_object*)(l_Lean_Expr_isSemiOutParam___closed__1));
v___x_4749_ = lean_unsigned_to_nat(1u);
v___x_4750_ = l_Lean_Expr_isAppOfArity(v_e_4747_, v___x_4748_, v___x_4749_);
return v___x_4750_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isSemiOutParam___boxed(lean_object* v_e_4751_){
_start:
{
uint8_t v_res_4752_; lean_object* v_r_4753_; 
v_res_4752_ = l_Lean_Expr_isSemiOutParam(v_e_4751_);
lean_dec_ref(v_e_4751_);
v_r_4753_ = lean_box(v_res_4752_);
return v_r_4753_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isOptParam(lean_object* v_e_4754_){
_start:
{
lean_object* v___x_4755_; lean_object* v___x_4756_; uint8_t v___x_4757_; 
v___x_4755_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4756_ = lean_unsigned_to_nat(2u);
v___x_4757_ = l_Lean_Expr_isAppOfArity(v_e_4754_, v___x_4755_, v___x_4756_);
return v___x_4757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isOptParam___boxed(lean_object* v_e_4758_){
_start:
{
uint8_t v_res_4759_; lean_object* v_r_4760_; 
v_res_4759_ = l_Lean_Expr_isOptParam(v_e_4758_);
lean_dec_ref(v_e_4758_);
v_r_4760_ = lean_box(v_res_4759_);
return v_r_4760_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAutoParam(lean_object* v_e_4761_){
_start:
{
lean_object* v___x_4762_; lean_object* v___x_4763_; uint8_t v___x_4764_; 
v___x_4762_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4763_ = lean_unsigned_to_nat(2u);
v___x_4764_ = l_Lean_Expr_isAppOfArity(v_e_4761_, v___x_4762_, v___x_4763_);
return v___x_4764_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAutoParam___boxed(lean_object* v_e_4765_){
_start:
{
uint8_t v_res_4766_; lean_object* v_r_4767_; 
v_res_4766_ = l_Lean_Expr_isAutoParam(v_e_4765_);
lean_dec_ref(v_e_4765_);
v_r_4767_ = lean_box(v_res_4766_);
return v_r_4767_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isTypeAnnotation(lean_object* v_e_4768_){
_start:
{
lean_object* v___x_4769_; 
v___x_4769_ = l_Lean_Expr_getAppFn(v_e_4768_);
if (lean_ptr_tag(v___x_4769_) == 4)
{
lean_object* v_declName_4770_; lean_object* v___x_4771_; uint8_t v___x_4772_; 
v_declName_4770_ = lean_ctor_get(v___x_4769_, 0);
lean_inc(v_declName_4770_);
lean_dec_ref_known(v___x_4769_, 2);
v___x_4771_ = ((lean_object*)(l_Lean_Expr_isOutParam___closed__1));
v___x_4772_ = lean_name_eq(v_declName_4770_, v___x_4771_);
if (v___x_4772_ == 0)
{
lean_object* v___x_4773_; uint8_t v___x_4774_; 
v___x_4773_ = ((lean_object*)(l_Lean_Expr_isSemiOutParam___closed__1));
v___x_4774_ = lean_name_eq(v_declName_4770_, v___x_4773_);
if (v___x_4774_ == 0)
{
lean_object* v___x_4775_; uint8_t v___x_4776_; 
v___x_4775_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4776_ = lean_name_eq(v_declName_4770_, v___x_4775_);
if (v___x_4776_ == 0)
{
lean_object* v___x_4777_; uint8_t v___x_4778_; 
v___x_4777_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4778_ = lean_name_eq(v_declName_4770_, v___x_4777_);
lean_dec(v_declName_4770_);
return v___x_4778_;
}
else
{
lean_dec(v_declName_4770_);
return v___x_4776_;
}
}
else
{
lean_dec(v_declName_4770_);
return v___x_4774_;
}
}
else
{
lean_dec(v_declName_4770_);
return v___x_4772_;
}
}
else
{
uint8_t v___x_4779_; 
lean_dec_ref(v___x_4769_);
v___x_4779_ = 0;
return v___x_4779_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isTypeAnnotation___boxed(lean_object* v_e_4780_){
_start:
{
uint8_t v_res_4781_; lean_object* v_r_4782_; 
v_res_4781_ = l_Lean_Expr_isTypeAnnotation(v_e_4780_);
lean_dec_ref(v_e_4780_);
v_r_4782_ = lean_box(v_res_4781_);
return v_r_4782_;
}
}
LEAN_EXPORT lean_object* lean_expr_consume_type_annotations(lean_object* v_e_4783_){
_start:
{
if (lean_ptr_tag(v_e_4783_) == 5)
{
lean_object* v_fn_4784_; 
v_fn_4784_ = lean_ctor_get(v_e_4783_, 0);
switch(lean_ptr_tag(v_fn_4784_))
{
case 4:
{
lean_object* v_arg_4785_; lean_object* v_declName_4786_; lean_object* v___x_4787_; uint8_t v___x_4788_; 
v_arg_4785_ = lean_ctor_get(v_e_4783_, 1);
v_declName_4786_ = lean_ctor_get(v_fn_4784_, 0);
v___x_4787_ = ((lean_object*)(l_Lean_Expr_isOutParam___closed__1));
v___x_4788_ = lean_name_eq(v_declName_4786_, v___x_4787_);
if (v___x_4788_ == 0)
{
lean_object* v___x_4789_; uint8_t v___x_4790_; 
v___x_4789_ = ((lean_object*)(l_Lean_Expr_isSemiOutParam___closed__1));
v___x_4790_ = lean_name_eq(v_declName_4786_, v___x_4789_);
if (v___x_4790_ == 0)
{
return v_e_4783_;
}
else
{
lean_inc_ref(v_arg_4785_);
lean_dec_ref_known(v_e_4783_, 2);
v_e_4783_ = v_arg_4785_;
goto _start;
}
}
else
{
lean_inc_ref(v_arg_4785_);
lean_dec_ref_known(v_e_4783_, 2);
v_e_4783_ = v_arg_4785_;
goto _start;
}
}
case 5:
{
lean_object* v_fn_4793_; 
v_fn_4793_ = lean_ctor_get(v_fn_4784_, 0);
if (lean_ptr_tag(v_fn_4793_) == 4)
{
lean_object* v_arg_4794_; lean_object* v_declName_4795_; lean_object* v___x_4796_; uint8_t v___x_4797_; 
v_arg_4794_ = lean_ctor_get(v_fn_4784_, 1);
v_declName_4795_ = lean_ctor_get(v_fn_4793_, 0);
v___x_4796_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4797_ = lean_name_eq(v_declName_4795_, v___x_4796_);
if (v___x_4797_ == 0)
{
lean_object* v___x_4798_; uint8_t v___x_4799_; 
v___x_4798_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4799_ = lean_name_eq(v_declName_4795_, v___x_4798_);
if (v___x_4799_ == 0)
{
return v_e_4783_;
}
else
{
lean_inc_ref(v_arg_4794_);
lean_dec_ref_known(v_e_4783_, 2);
v_e_4783_ = v_arg_4794_;
goto _start;
}
}
else
{
lean_inc_ref(v_arg_4794_);
lean_dec_ref_known(v_e_4783_, 2);
v_e_4783_ = v_arg_4794_;
goto _start;
}
}
else
{
return v_e_4783_;
}
}
default: 
{
return v_e_4783_;
}
}
}
else
{
return v_e_4783_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_cleanupAnnotations(lean_object* v_e_4802_){
_start:
{
switch(lean_ptr_tag(v_e_4802_))
{
case 10:
{
lean_object* v_expr_4803_; 
v_expr_4803_ = lean_ctor_get(v_e_4802_, 1);
v_e_4802_ = v_expr_4803_;
goto _start;
}
case 5:
{
lean_object* v_fn_4805_; 
v_fn_4805_ = lean_ctor_get(v_e_4802_, 0);
switch(lean_ptr_tag(v_fn_4805_))
{
case 4:
{
lean_object* v_arg_4806_; lean_object* v_declName_4807_; lean_object* v___x_4808_; uint8_t v___x_4809_; 
v_arg_4806_ = lean_ctor_get(v_e_4802_, 1);
v_declName_4807_ = lean_ctor_get(v_fn_4805_, 0);
v___x_4808_ = ((lean_object*)(l_Lean_Expr_isOutParam___closed__1));
v___x_4809_ = lean_name_eq(v_declName_4807_, v___x_4808_);
if (v___x_4809_ == 0)
{
lean_object* v___x_4810_; uint8_t v___x_4811_; 
v___x_4810_ = ((lean_object*)(l_Lean_Expr_isSemiOutParam___closed__1));
v___x_4811_ = lean_name_eq(v_declName_4807_, v___x_4810_);
if (v___x_4811_ == 0)
{
lean_inc_ref(v_e_4802_);
return v_e_4802_;
}
else
{
v_e_4802_ = v_arg_4806_;
goto _start;
}
}
else
{
v_e_4802_ = v_arg_4806_;
goto _start;
}
}
case 5:
{
lean_object* v_fn_4814_; 
v_fn_4814_ = lean_ctor_get(v_fn_4805_, 0);
if (lean_ptr_tag(v_fn_4814_) == 4)
{
lean_object* v_arg_4815_; lean_object* v_declName_4816_; lean_object* v___x_4817_; uint8_t v___x_4818_; 
v_arg_4815_ = lean_ctor_get(v_fn_4805_, 1);
v_declName_4816_ = lean_ctor_get(v_fn_4814_, 0);
v___x_4817_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4818_ = lean_name_eq(v_declName_4816_, v___x_4817_);
if (v___x_4818_ == 0)
{
lean_object* v___x_4819_; uint8_t v___x_4820_; 
v___x_4819_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4820_ = lean_name_eq(v_declName_4816_, v___x_4819_);
if (v___x_4820_ == 0)
{
lean_inc_ref(v_e_4802_);
return v_e_4802_;
}
else
{
v_e_4802_ = v_arg_4815_;
goto _start;
}
}
else
{
v_e_4802_ = v_arg_4815_;
goto _start;
}
}
else
{
lean_inc_ref(v_e_4802_);
return v_e_4802_;
}
}
default: 
{
lean_inc_ref(v_e_4802_);
return v_e_4802_;
}
}
}
default: 
{
lean_inc_ref(v_e_4802_);
return v_e_4802_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_cleanupAnnotations___boxed(lean_object* v_e_4823_){
_start:
{
lean_object* v_res_4824_; 
v_res_4824_ = l_Lean_Expr_cleanupAnnotations(v_e_4823_);
lean_dec_ref(v_e_4823_);
return v_res_4824_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object* v_e_4825_){
_start:
{
lean_object* v_fn_4826_; lean_object* v___x_4827_; 
v_fn_4826_ = lean_ctor_get(v_e_4825_, 0);
v___x_4827_ = l_Lean_Expr_cleanupAnnotations(v_fn_4826_);
return v___x_4827_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup___redArg___boxed(lean_object* v_e_4828_){
_start:
{
lean_object* v_res_4829_; 
v_res_4829_ = l_Lean_Expr_appFnCleanup___redArg(v_e_4828_);
lean_dec_ref(v_e_4828_);
return v_res_4829_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup(lean_object* v_e_4830_, lean_object* v_h_4831_){
_start:
{
lean_object* v___x_4832_; 
v___x_4832_ = l_Lean_Expr_appFnCleanup___redArg(v_e_4830_);
return v___x_4832_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup___boxed(lean_object* v_e_4833_, lean_object* v_h_4834_){
_start:
{
lean_object* v_res_4835_; 
v_res_4835_ = l_Lean_Expr_appFnCleanup(v_e_4833_, v_h_4834_);
lean_dec_ref(v_e_4833_);
return v_res_4835_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isFalse(lean_object* v_e_4839_){
_start:
{
lean_object* v___x_4840_; lean_object* v___x_4841_; uint8_t v___x_4842_; 
v___x_4840_ = l_Lean_Expr_cleanupAnnotations(v_e_4839_);
v___x_4841_ = ((lean_object*)(l_Lean_Expr_isFalse___closed__1));
v___x_4842_ = l_Lean_Expr_isConstOf(v___x_4840_, v___x_4841_);
lean_dec_ref(v___x_4840_);
return v___x_4842_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isFalse___boxed(lean_object* v_e_4843_){
_start:
{
uint8_t v_res_4844_; lean_object* v_r_4845_; 
v_res_4844_ = l_Lean_Expr_isFalse(v_e_4843_);
lean_dec_ref(v_e_4843_);
v_r_4845_ = lean_box(v_res_4844_);
return v_r_4845_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isTrue(lean_object* v_e_4849_){
_start:
{
lean_object* v___x_4850_; lean_object* v___x_4851_; uint8_t v___x_4852_; 
v___x_4850_ = l_Lean_Expr_cleanupAnnotations(v_e_4849_);
v___x_4851_ = ((lean_object*)(l_Lean_Expr_isTrue___closed__1));
v___x_4852_ = l_Lean_Expr_isConstOf(v___x_4850_, v___x_4851_);
lean_dec_ref(v___x_4850_);
return v___x_4852_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isTrue___boxed(lean_object* v_e_4853_){
_start:
{
uint8_t v_res_4854_; lean_object* v_r_4855_; 
v_res_4854_ = l_Lean_Expr_isTrue(v_e_4853_);
lean_dec_ref(v_e_4853_);
v_r_4855_ = lean_box(v_res_4854_);
return v_r_4855_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isBoolFalse(lean_object* v_e_4861_){
_start:
{
lean_object* v___x_4862_; lean_object* v___x_4863_; uint8_t v___x_4864_; 
v___x_4862_ = l_Lean_Expr_cleanupAnnotations(v_e_4861_);
v___x_4863_ = ((lean_object*)(l_Lean_Expr_isBoolFalse___closed__2));
v___x_4864_ = l_Lean_Expr_isConstOf(v___x_4862_, v___x_4863_);
lean_dec_ref(v___x_4862_);
return v___x_4864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isBoolFalse___boxed(lean_object* v_e_4865_){
_start:
{
uint8_t v_res_4866_; lean_object* v_r_4867_; 
v_res_4866_ = l_Lean_Expr_isBoolFalse(v_e_4865_);
lean_dec_ref(v_e_4865_);
v_r_4867_ = lean_box(v_res_4866_);
return v_r_4867_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isBoolTrue(lean_object* v_e_4871_){
_start:
{
lean_object* v___x_4872_; lean_object* v___x_4873_; uint8_t v___x_4874_; 
v___x_4872_ = l_Lean_Expr_cleanupAnnotations(v_e_4871_);
v___x_4873_ = ((lean_object*)(l_Lean_Expr_isBoolTrue___closed__0));
v___x_4874_ = l_Lean_Expr_isConstOf(v___x_4872_, v___x_4873_);
lean_dec_ref(v___x_4872_);
return v___x_4874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isBoolTrue___boxed(lean_object* v_e_4875_){
_start:
{
uint8_t v_res_4876_; lean_object* v_r_4877_; 
v_res_4876_ = l_Lean_Expr_isBoolTrue(v_e_4875_);
lean_dec_ref(v_e_4875_);
v_r_4877_ = lean_box(v_res_4876_);
return v_r_4877_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallArity(lean_object* v_x_4878_){
_start:
{
switch(lean_ptr_tag(v_x_4878_))
{
case 10:
{
lean_object* v_expr_4879_; 
v_expr_4879_ = lean_ctor_get(v_x_4878_, 1);
lean_inc_ref(v_expr_4879_);
lean_dec_ref_known(v_x_4878_, 2);
v_x_4878_ = v_expr_4879_;
goto _start;
}
case 7:
{
lean_object* v_body_4881_; lean_object* v___x_4882_; lean_object* v___x_4883_; lean_object* v___x_4884_; 
v_body_4881_ = lean_ctor_get(v_x_4878_, 2);
lean_inc_ref(v_body_4881_);
lean_dec_ref_known(v_x_4878_, 3);
v___x_4882_ = l_Lean_Expr_getForallArity(v_body_4881_);
v___x_4883_ = lean_unsigned_to_nat(1u);
v___x_4884_ = lean_nat_add(v___x_4882_, v___x_4883_);
lean_dec(v___x_4882_);
return v___x_4884_;
}
default: 
{
uint8_t v___x_4885_; uint8_t v___x_4886_; 
v___x_4885_ = 0;
v___x_4886_ = l_Lean_Expr_isHeadBetaTarget(v_x_4878_, v___x_4885_);
if (v___x_4886_ == 0)
{
lean_object* v_e_x27_4887_; uint8_t v___x_4888_; 
v_e_x27_4887_ = l_Lean_Expr_cleanupAnnotations(v_x_4878_);
v___x_4888_ = lean_expr_eqv(v_x_4878_, v_e_x27_4887_);
lean_dec_ref(v_x_4878_);
if (v___x_4888_ == 0)
{
v_x_4878_ = v_e_x27_4887_;
goto _start;
}
else
{
lean_object* v___x_4890_; 
lean_dec_ref(v_e_x27_4887_);
v___x_4890_ = lean_unsigned_to_nat(0u);
return v___x_4890_;
}
}
else
{
lean_object* v___x_4891_; 
v___x_4891_ = l_Lean_Expr_headBeta(v_x_4878_);
lean_dec_ref(v_x_4878_);
v_x_4878_ = v___x_4891_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_nat_x3f(lean_object* v_e_4893_){
_start:
{
lean_object* v___x_4894_; uint8_t v___x_4895_; 
v___x_4894_ = l_Lean_Expr_cleanupAnnotations(v_e_4893_);
v___x_4895_ = l_Lean_Expr_isApp(v___x_4894_);
if (v___x_4895_ == 0)
{
lean_object* v___x_4896_; 
lean_dec_ref(v___x_4894_);
v___x_4896_ = lean_box(0);
return v___x_4896_;
}
else
{
lean_object* v___x_4897_; uint8_t v___x_4898_; 
v___x_4897_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4894_);
lean_dec_ref(v___x_4894_);
v___x_4898_ = l_Lean_Expr_isApp(v___x_4897_);
if (v___x_4898_ == 0)
{
lean_object* v___x_4899_; 
lean_dec_ref(v___x_4897_);
v___x_4899_ = lean_box(0);
return v___x_4899_;
}
else
{
lean_object* v_arg_4900_; lean_object* v___x_4901_; uint8_t v___x_4902_; 
v_arg_4900_ = lean_ctor_get(v___x_4897_, 1);
lean_inc_ref(v_arg_4900_);
v___x_4901_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4897_);
lean_dec_ref(v___x_4897_);
v___x_4902_ = l_Lean_Expr_isApp(v___x_4901_);
if (v___x_4902_ == 0)
{
lean_object* v___x_4903_; 
lean_dec_ref(v___x_4901_);
lean_dec_ref(v_arg_4900_);
v___x_4903_ = lean_box(0);
return v___x_4903_;
}
else
{
lean_object* v___x_4904_; lean_object* v___x_4905_; uint8_t v___x_4906_; 
v___x_4904_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4901_);
lean_dec_ref(v___x_4901_);
v___x_4905_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__2));
v___x_4906_ = l_Lean_Expr_isConstOf(v___x_4904_, v___x_4905_);
lean_dec_ref(v___x_4904_);
if (v___x_4906_ == 0)
{
lean_object* v___x_4907_; 
lean_dec_ref(v_arg_4900_);
v___x_4907_ = lean_box(0);
return v___x_4907_;
}
else
{
if (lean_ptr_tag(v_arg_4900_) == 9)
{
lean_object* v_a_4908_; 
v_a_4908_ = lean_ctor_get(v_arg_4900_, 0);
lean_inc_ref(v_a_4908_);
lean_dec_ref_known(v_arg_4900_, 1);
if (lean_ptr_tag(v_a_4908_) == 0)
{
lean_object* v_val_4909_; lean_object* v___x_4911_; uint8_t v_isShared_4912_; uint8_t v_isSharedCheck_4916_; 
v_val_4909_ = lean_ctor_get(v_a_4908_, 0);
v_isSharedCheck_4916_ = !lean_is_exclusive(v_a_4908_);
if (v_isSharedCheck_4916_ == 0)
{
v___x_4911_ = v_a_4908_;
v_isShared_4912_ = v_isSharedCheck_4916_;
goto v_resetjp_4910_;
}
else
{
lean_inc(v_val_4909_);
lean_dec(v_a_4908_);
v___x_4911_ = lean_box(0);
v_isShared_4912_ = v_isSharedCheck_4916_;
goto v_resetjp_4910_;
}
v_resetjp_4910_:
{
lean_object* v___x_4914_; 
if (v_isShared_4912_ == 0)
{
lean_ctor_set_tag(v___x_4911_, 1);
v___x_4914_ = v___x_4911_;
goto v_reusejp_4913_;
}
else
{
lean_object* v_reuseFailAlloc_4915_; 
v_reuseFailAlloc_4915_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4915_, 0, v_val_4909_);
v___x_4914_ = v_reuseFailAlloc_4915_;
goto v_reusejp_4913_;
}
v_reusejp_4913_:
{
return v___x_4914_;
}
}
}
else
{
lean_object* v___x_4917_; 
lean_dec_ref(v_a_4908_);
v___x_4917_ = lean_box(0);
return v___x_4917_;
}
}
else
{
lean_object* v___x_4918_; 
lean_dec_ref(v_arg_4900_);
v___x_4918_ = lean_box(0);
return v___x_4918_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_nat_x3f___boxed(lean_object* v_e_4919_){
_start:
{
lean_object* v_res_4920_; 
v_res_4920_ = l_Lean_Expr_nat_x3f(v_e_4919_);
lean_dec_ref(v_e_4919_);
return v_res_4920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_int_x3f(lean_object* v_e_4926_){
_start:
{
lean_object* v___x_4939_; uint8_t v___x_4940_; 
v___x_4939_ = l_Lean_Expr_cleanupAnnotations(v_e_4926_);
v___x_4940_ = l_Lean_Expr_isApp(v___x_4939_);
if (v___x_4940_ == 0)
{
lean_dec_ref(v___x_4939_);
goto v___jp_4927_;
}
else
{
lean_object* v_arg_4941_; lean_object* v___x_4942_; uint8_t v___x_4943_; 
v_arg_4941_ = lean_ctor_get(v___x_4939_, 1);
lean_inc_ref(v_arg_4941_);
v___x_4942_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4939_);
lean_dec_ref(v___x_4939_);
v___x_4943_ = l_Lean_Expr_isApp(v___x_4942_);
if (v___x_4943_ == 0)
{
lean_dec_ref(v___x_4942_);
lean_dec_ref(v_arg_4941_);
goto v___jp_4927_;
}
else
{
lean_object* v___x_4944_; uint8_t v___x_4945_; 
v___x_4944_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4942_);
lean_dec_ref(v___x_4942_);
v___x_4945_ = l_Lean_Expr_isApp(v___x_4944_);
if (v___x_4945_ == 0)
{
lean_dec_ref(v___x_4944_);
lean_dec_ref(v_arg_4941_);
goto v___jp_4927_;
}
else
{
lean_object* v___x_4946_; lean_object* v___x_4947_; uint8_t v___x_4948_; 
v___x_4946_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4944_);
lean_dec_ref(v___x_4944_);
v___x_4947_ = ((lean_object*)(l_Lean_Expr_int_x3f___closed__2));
v___x_4948_ = l_Lean_Expr_isConstOf(v___x_4946_, v___x_4947_);
lean_dec_ref(v___x_4946_);
if (v___x_4948_ == 0)
{
lean_dec_ref(v_arg_4941_);
goto v___jp_4927_;
}
else
{
lean_object* v___x_4949_; 
v___x_4949_ = l_Lean_Expr_nat_x3f(v_arg_4941_);
lean_dec_ref(v_arg_4941_);
if (!lean_is_scalar(v___x_4949_))
{
lean_object* v_val_4951_; lean_object* v___x_4953_; uint8_t v_isShared_4954_; uint8_t v_isSharedCheck_4963_; 
v_val_4951_ = lean_ctor_get(v___x_4949_, 0);
v_isSharedCheck_4963_ = !lean_is_exclusive(v___x_4949_);
if (v_isSharedCheck_4963_ == 0)
{
v___x_4953_ = v___x_4949_;
v_isShared_4954_ = v_isSharedCheck_4963_;
goto v_resetjp_4952_;
}
else
{
lean_inc(v_val_4951_);
lean_dec(v___x_4949_);
v___x_4953_ = lean_box(0);
v_isShared_4954_ = v_isSharedCheck_4963_;
goto v_resetjp_4952_;
}
v_resetjp_4952_:
{
lean_object* v___x_4955_; uint8_t v___x_4956_; 
v___x_4955_ = lean_unsigned_to_nat(0u);
v___x_4956_ = lean_nat_dec_eq(v_val_4951_, v___x_4955_);
if (v___x_4956_ == 0)
{
lean_object* v___x_4957_; lean_object* v___x_4958_; lean_object* v___x_4960_; 
v___x_4957_ = lean_nat_to_int(v_val_4951_);
v___x_4958_ = lean_int_neg(v___x_4957_);
lean_dec(v___x_4957_);
if (v_isShared_4954_ == 0)
{
lean_ctor_set(v___x_4953_, 0, v___x_4958_);
v___x_4960_ = v___x_4953_;
goto v_reusejp_4959_;
}
else
{
lean_object* v_reuseFailAlloc_4961_; 
v_reuseFailAlloc_4961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4961_, 0, v___x_4958_);
v___x_4960_ = v_reuseFailAlloc_4961_;
goto v_reusejp_4959_;
}
v_reusejp_4959_:
{
return v___x_4960_;
}
}
else
{
lean_object* v___x_4962_; 
lean_del_object(v___x_4953_);
lean_dec(v_val_4951_);
v___x_4962_ = lean_box(0);
return v___x_4962_;
}
}
}
else
{
lean_object* v___x_4950_; 
v___x_4950_ = lean_box(0);
return v___x_4950_;
}
}
}
}
}
v___jp_4927_:
{
lean_object* v___x_4928_; 
v___x_4928_ = l_Lean_Expr_nat_x3f(v_e_4926_);
if (!lean_is_scalar(v___x_4928_))
{
lean_object* v_val_4930_; lean_object* v___x_4932_; uint8_t v_isShared_4933_; uint8_t v_isSharedCheck_4938_; 
v_val_4930_ = lean_ctor_get(v___x_4928_, 0);
v_isSharedCheck_4938_ = !lean_is_exclusive(v___x_4928_);
if (v_isSharedCheck_4938_ == 0)
{
v___x_4932_ = v___x_4928_;
v_isShared_4933_ = v_isSharedCheck_4938_;
goto v_resetjp_4931_;
}
else
{
lean_inc(v_val_4930_);
lean_dec(v___x_4928_);
v___x_4932_ = lean_box(0);
v_isShared_4933_ = v_isSharedCheck_4938_;
goto v_resetjp_4931_;
}
v_resetjp_4931_:
{
lean_object* v___x_4934_; lean_object* v___x_4936_; 
v___x_4934_ = lean_nat_to_int(v_val_4930_);
if (v_isShared_4933_ == 0)
{
lean_ctor_set(v___x_4932_, 0, v___x_4934_);
v___x_4936_ = v___x_4932_;
goto v_reusejp_4935_;
}
else
{
lean_object* v_reuseFailAlloc_4937_; 
v_reuseFailAlloc_4937_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4937_, 0, v___x_4934_);
v___x_4936_ = v_reuseFailAlloc_4937_;
goto v_reusejp_4935_;
}
v_reusejp_4935_:
{
return v___x_4936_;
}
}
}
else
{
lean_object* v___x_4929_; 
v___x_4929_ = lean_box(0);
return v___x_4929_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_int_x3f___boxed(lean_object* v_e_4964_){
_start:
{
lean_object* v_res_4965_; 
v_res_4965_ = l_Lean_Expr_int_x3f(v_e_4964_);
lean_dec_ref(v_e_4964_);
return v_res_4965_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_findImpl_x3f___boxed(lean_object* v_p_4968_, lean_object* v_e_4969_){
_start:
{
lean_object* v_res_4970_; 
v_res_4970_ = lean_find_expr(v_p_4968_, v_e_4969_);
lean_dec_ref(v_e_4969_);
lean_dec_ref(v_p_4968_);
return v_res_4970_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_find_x3f(lean_object* v_p_4971_, lean_object* v_e_4972_){
_start:
{
lean_object* v___x_4973_; 
v___x_4973_ = lean_find_expr(v_p_4971_, v_e_4972_);
return v___x_4973_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_find_x3f___boxed(lean_object* v_p_4974_, lean_object* v_e_4975_){
_start:
{
lean_object* v_res_4976_; 
v_res_4976_ = l_Lean_Expr_find_x3f(v_p_4974_, v_e_4975_);
lean_dec_ref(v_e_4975_);
lean_dec_ref(v_p_4974_);
return v_res_4976_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_ctorIdx___impl(uint8_t v_x_4977_){
_start:
{
lean_object* v___x_4978_; lean_object* v___x_4979_; 
v___x_4978_ = lean_box(v_x_4977_);
v___x_4979_ = lean_obj_tag_nat(v___x_4978_);
lean_dec(v___x_4978_);
return v___x_4979_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_ctorIdx___impl___boxed(lean_object* v_x_4980_){
_start:
{
uint8_t v_x_4__boxed_4981_; lean_object* v_res_4982_; 
v_x_4__boxed_4981_ = lean_unbox(v_x_4980_);
v_res_4982_ = l_Lean_Expr_FindStep_ctorIdx___impl(v_x_4__boxed_4981_);
return v_res_4982_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_ctorElim___redArg(lean_object* v_k_4983_){
_start:
{
lean_inc(v_k_4983_);
return v_k_4983_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_ctorElim___redArg___boxed(lean_object* v_k_4984_){
_start:
{
lean_object* v_res_4985_; 
v_res_4985_ = l_Lean_Expr_FindStep_ctorElim___redArg(v_k_4984_);
lean_dec(v_k_4984_);
return v_res_4985_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_ctorElim(lean_object* v_motive_4986_, lean_object* v_ctorIdx_4987_, uint8_t v_t_4988_, lean_object* v_h_4989_, lean_object* v_k_4990_){
_start:
{
lean_inc(v_k_4990_);
return v_k_4990_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_ctorElim___boxed(lean_object* v_motive_4991_, lean_object* v_ctorIdx_4992_, lean_object* v_t_4993_, lean_object* v_h_4994_, lean_object* v_k_4995_){
_start:
{
uint8_t v_t_boxed_4996_; lean_object* v_res_4997_; 
v_t_boxed_4996_ = lean_unbox(v_t_4993_);
v_res_4997_ = l_Lean_Expr_FindStep_ctorElim(v_motive_4991_, v_ctorIdx_4992_, v_t_boxed_4996_, v_h_4994_, v_k_4995_);
lean_dec(v_k_4995_);
lean_dec(v_ctorIdx_4992_);
return v_res_4997_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_found_elim___redArg(lean_object* v_found_4998_){
_start:
{
lean_inc(v_found_4998_);
return v_found_4998_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_found_elim___redArg___boxed(lean_object* v_found_4999_){
_start:
{
lean_object* v_res_5000_; 
v_res_5000_ = l_Lean_Expr_FindStep_found_elim___redArg(v_found_4999_);
lean_dec(v_found_4999_);
return v_res_5000_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_found_elim(lean_object* v_motive_5001_, uint8_t v_t_5002_, lean_object* v_h_5003_, lean_object* v_found_5004_){
_start:
{
lean_inc(v_found_5004_);
return v_found_5004_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_found_elim___boxed(lean_object* v_motive_5005_, lean_object* v_t_5006_, lean_object* v_h_5007_, lean_object* v_found_5008_){
_start:
{
uint8_t v_t_boxed_5009_; lean_object* v_res_5010_; 
v_t_boxed_5009_ = lean_unbox(v_t_5006_);
v_res_5010_ = l_Lean_Expr_FindStep_found_elim(v_motive_5005_, v_t_boxed_5009_, v_h_5007_, v_found_5008_);
lean_dec(v_found_5008_);
return v_res_5010_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_visit_elim___redArg(lean_object* v_visit_5011_){
_start:
{
lean_inc(v_visit_5011_);
return v_visit_5011_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_visit_elim___redArg___boxed(lean_object* v_visit_5012_){
_start:
{
lean_object* v_res_5013_; 
v_res_5013_ = l_Lean_Expr_FindStep_visit_elim___redArg(v_visit_5012_);
lean_dec(v_visit_5012_);
return v_res_5013_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_visit_elim(lean_object* v_motive_5014_, uint8_t v_t_5015_, lean_object* v_h_5016_, lean_object* v_visit_5017_){
_start:
{
lean_inc(v_visit_5017_);
return v_visit_5017_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_visit_elim___boxed(lean_object* v_motive_5018_, lean_object* v_t_5019_, lean_object* v_h_5020_, lean_object* v_visit_5021_){
_start:
{
uint8_t v_t_boxed_5022_; lean_object* v_res_5023_; 
v_t_boxed_5022_ = lean_unbox(v_t_5019_);
v_res_5023_ = l_Lean_Expr_FindStep_visit_elim(v_motive_5018_, v_t_boxed_5022_, v_h_5020_, v_visit_5021_);
lean_dec(v_visit_5021_);
return v_res_5023_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_done_elim___redArg(lean_object* v_done_5024_){
_start:
{
lean_inc(v_done_5024_);
return v_done_5024_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_done_elim___redArg___boxed(lean_object* v_done_5025_){
_start:
{
lean_object* v_res_5026_; 
v_res_5026_ = l_Lean_Expr_FindStep_done_elim___redArg(v_done_5025_);
lean_dec(v_done_5025_);
return v_res_5026_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_done_elim(lean_object* v_motive_5027_, uint8_t v_t_5028_, lean_object* v_h_5029_, lean_object* v_done_5030_){
_start:
{
lean_inc(v_done_5030_);
return v_done_5030_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_done_elim___boxed(lean_object* v_motive_5031_, lean_object* v_t_5032_, lean_object* v_h_5033_, lean_object* v_done_5034_){
_start:
{
uint8_t v_t_boxed_5035_; lean_object* v_res_5036_; 
v_t_boxed_5035_ = lean_unbox(v_t_5032_);
v_res_5036_ = l_Lean_Expr_FindStep_done_elim(v_motive_5031_, v_t_boxed_5035_, v_h_5033_, v_done_5034_);
lean_dec(v_done_5034_);
return v_res_5036_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_findExtImpl_x3f___boxed(lean_object* v_p_5039_, lean_object* v_e_5040_){
_start:
{
lean_object* v_res_5041_; 
v_res_5041_ = lean_find_ext_expr(v_p_5039_, v_e_5040_);
lean_dec_ref(v_e_5040_);
lean_dec_ref(v_p_5039_);
return v_res_5041_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_findExt_x3f(lean_object* v_p_5042_, lean_object* v_e_5043_){
_start:
{
lean_object* v___x_5044_; 
v___x_5044_ = lean_find_ext_expr(v_p_5042_, v_e_5043_);
return v___x_5044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_findExt_x3f___boxed(lean_object* v_p_5045_, lean_object* v_e_5046_){
_start:
{
lean_object* v_res_5047_; 
v_res_5047_ = l_Lean_Expr_findExt_x3f(v_p_5045_, v_e_5046_);
lean_dec_ref(v_e_5046_);
lean_dec_ref(v_p_5045_);
return v_res_5047_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_occurs___lam__0(lean_object* v_e_5048_, lean_object* v_s_5049_){
_start:
{
uint8_t v___x_5050_; 
v___x_5050_ = lean_expr_eqv(v_s_5049_, v_e_5048_);
return v___x_5050_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_occurs___lam__0___boxed(lean_object* v_e_5051_, lean_object* v_s_5052_){
_start:
{
uint8_t v_res_5053_; lean_object* v_r_5054_; 
v_res_5053_ = l_Lean_Expr_occurs___lam__0(v_e_5051_, v_s_5052_);
lean_dec_ref(v_s_5052_);
lean_dec_ref(v_e_5051_);
v_r_5054_ = lean_box(v_res_5053_);
return v_r_5054_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_occurs(lean_object* v_e_5055_, lean_object* v_t_5056_){
_start:
{
lean_object* v___f_5057_; lean_object* v___x_5058_; 
v___f_5057_ = lean_alloc_closure((void*)(l_Lean_Expr_occurs___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5057_, 0, v_e_5055_);
v___x_5058_ = lean_find_expr(v___f_5057_, v_t_5056_);
lean_dec_ref(v___f_5057_);
if (!lean_is_scalar(v___x_5058_))
{
uint8_t v___x_5060_; 
lean_dec_ref_known(v___x_5058_, 1);
v___x_5060_ = 1;
return v___x_5060_;
}
else
{
uint8_t v___x_5059_; 
v___x_5059_ = 0;
return v___x_5059_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_occurs___boxed(lean_object* v_e_5061_, lean_object* v_t_5062_){
_start:
{
uint8_t v_res_5063_; lean_object* v_r_5064_; 
v_res_5063_ = l_Lean_Expr_occurs(v_e_5061_, v_t_5062_);
lean_dec_ref(v_t_5062_);
v_r_5064_ = lean_box(v_res_5063_);
return v_r_5064_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(lean_object* v_hasVar_5065_, lean_object* v_test_5066_, lean_object* v_e_5067_){
_start:
{
lean_object* v___x_5068_; lean_object* v_d_5070_; lean_object* v_b_5071_; uint8_t v___x_5075_; 
lean_inc_ref(v_hasVar_5065_);
lean_inc_ref(v_e_5067_);
v___x_5068_ = lean_apply_1(v_hasVar_5065_, v_e_5067_);
v___x_5075_ = lean_unbox(v___x_5068_);
if (v___x_5075_ == 0)
{
uint8_t v___x_5076_; 
lean_dec_ref(v_e_5067_);
lean_dec_ref(v_test_5066_);
lean_dec_ref(v_hasVar_5065_);
v___x_5076_ = lean_unbox(v___x_5068_);
return v___x_5076_;
}
else
{
switch(lean_ptr_tag(v_e_5067_))
{
case 7:
{
lean_object* v_binderType_5077_; lean_object* v_body_5078_; 
v_binderType_5077_ = lean_ctor_get(v_e_5067_, 1);
lean_inc_ref(v_binderType_5077_);
v_body_5078_ = lean_ctor_get(v_e_5067_, 2);
lean_inc_ref(v_body_5078_);
lean_dec_ref_known(v_e_5067_, 3);
v_d_5070_ = v_binderType_5077_;
v_b_5071_ = v_body_5078_;
goto v___jp_5069_;
}
case 6:
{
lean_object* v_binderType_5079_; lean_object* v_body_5080_; 
v_binderType_5079_ = lean_ctor_get(v_e_5067_, 1);
lean_inc_ref(v_binderType_5079_);
v_body_5080_ = lean_ctor_get(v_e_5067_, 2);
lean_inc_ref(v_body_5080_);
lean_dec_ref_known(v_e_5067_, 3);
v_d_5070_ = v_binderType_5079_;
v_b_5071_ = v_body_5080_;
goto v___jp_5069_;
}
case 10:
{
lean_object* v_expr_5081_; 
v_expr_5081_ = lean_ctor_get(v_e_5067_, 1);
lean_inc_ref(v_expr_5081_);
lean_dec_ref_known(v_e_5067_, 2);
v_e_5067_ = v_expr_5081_;
goto _start;
}
case 11:
{
lean_object* v_struct_5083_; 
v_struct_5083_ = lean_ctor_get(v_e_5067_, 2);
lean_inc_ref(v_struct_5083_);
lean_dec_ref_known(v_e_5067_, 3);
v_e_5067_ = v_struct_5083_;
goto _start;
}
case 8:
{
lean_object* v_type_5085_; lean_object* v_value_5086_; lean_object* v_body_5087_; uint8_t v___x_5088_; 
v_type_5085_ = lean_ctor_get(v_e_5067_, 1);
lean_inc_ref(v_type_5085_);
v_value_5086_ = lean_ctor_get(v_e_5067_, 2);
lean_inc_ref(v_value_5086_);
v_body_5087_ = lean_ctor_get(v_e_5067_, 3);
lean_inc_ref(v_body_5087_);
lean_dec_ref_known(v_e_5067_, 4);
lean_inc_ref(v_test_5066_);
lean_inc_ref(v_hasVar_5065_);
v___x_5088_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(v_hasVar_5065_, v_test_5066_, v_type_5085_);
if (v___x_5088_ == 0)
{
uint8_t v___x_5089_; 
lean_inc_ref(v_test_5066_);
lean_inc_ref(v_hasVar_5065_);
v___x_5089_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(v_hasVar_5065_, v_test_5066_, v_value_5086_);
if (v___x_5089_ == 0)
{
v_e_5067_ = v_body_5087_;
goto _start;
}
else
{
uint8_t v___x_5091_; 
lean_dec_ref(v_body_5087_);
lean_dec_ref(v_test_5066_);
lean_dec_ref(v_hasVar_5065_);
v___x_5091_ = lean_unbox(v___x_5068_);
return v___x_5091_;
}
}
else
{
uint8_t v___x_5092_; 
lean_dec_ref(v_body_5087_);
lean_dec_ref(v_value_5086_);
lean_dec_ref(v_test_5066_);
lean_dec_ref(v_hasVar_5065_);
v___x_5092_ = lean_unbox(v___x_5068_);
return v___x_5092_;
}
}
case 5:
{
lean_object* v_fn_5093_; lean_object* v_arg_5094_; uint8_t v___x_5095_; 
v_fn_5093_ = lean_ctor_get(v_e_5067_, 0);
lean_inc_ref(v_fn_5093_);
v_arg_5094_ = lean_ctor_get(v_e_5067_, 1);
lean_inc_ref(v_arg_5094_);
lean_dec_ref_known(v_e_5067_, 2);
lean_inc_ref(v_test_5066_);
lean_inc_ref(v_hasVar_5065_);
v___x_5095_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(v_hasVar_5065_, v_test_5066_, v_fn_5093_);
if (v___x_5095_ == 0)
{
v_e_5067_ = v_arg_5094_;
goto _start;
}
else
{
uint8_t v___x_5097_; 
lean_dec_ref(v_arg_5094_);
lean_dec_ref(v_test_5066_);
lean_dec_ref(v_hasVar_5065_);
v___x_5097_ = lean_unbox(v___x_5068_);
return v___x_5097_;
}
}
default: 
{
lean_object* v___x_5098_; uint8_t v___x_5099_; 
lean_dec_ref(v_hasVar_5065_);
v___x_5098_ = lean_apply_1(v_test_5066_, v_e_5067_);
v___x_5099_ = lean_unbox(v___x_5098_);
return v___x_5099_;
}
}
}
v___jp_5069_:
{
uint8_t v___x_5072_; 
lean_inc_ref(v_test_5066_);
lean_inc_ref(v_hasVar_5065_);
v___x_5072_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(v_hasVar_5065_, v_test_5066_, v_d_5070_);
if (v___x_5072_ == 0)
{
v_e_5067_ = v_b_5071_;
goto _start;
}
else
{
uint8_t v___x_5074_; 
lean_dec_ref(v_b_5071_);
lean_dec_ref(v_test_5066_);
lean_dec_ref(v_hasVar_5065_);
v___x_5074_ = lean_unbox(v___x_5068_);
return v___x_5074_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___boxed(lean_object* v_hasVar_5100_, lean_object* v_test_5101_, lean_object* v_e_5102_){
_start:
{
uint8_t v_res_5103_; lean_object* v_r_5104_; 
v_res_5103_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(v_hasVar_5100_, v_test_5101_, v_e_5102_);
v_r_5104_ = lean_box(v_res_5103_);
return v_r_5104_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar___lam__0(lean_object* v_hasVar_5105_, lean_object* v_test_5106_, lean_object* v_e_5107_){
_start:
{
lean_object* v___x_5108_; uint8_t v___x_5109_; 
lean_inc_ref(v_e_5107_);
v___x_5108_ = lean_apply_1(v_hasVar_5105_, v_e_5107_);
v___x_5109_ = lean_unbox(v___x_5108_);
if (v___x_5109_ == 0)
{
uint8_t v___x_5110_; 
lean_dec_ref(v_e_5107_);
lean_dec_ref(v_test_5106_);
v___x_5110_ = 2;
return v___x_5110_;
}
else
{
lean_object* v___x_5111_; uint8_t v___x_5112_; 
v___x_5111_ = lean_apply_1(v_test_5106_, v_e_5107_);
v___x_5112_ = lean_unbox(v___x_5111_);
if (v___x_5112_ == 0)
{
uint8_t v___x_5113_; 
v___x_5113_ = 1;
return v___x_5113_;
}
else
{
uint8_t v___x_5114_; 
v___x_5114_ = 0;
return v___x_5114_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar___lam__0___boxed(lean_object* v_hasVar_5115_, lean_object* v_test_5116_, lean_object* v_e_5117_){
_start:
{
uint8_t v_res_5118_; lean_object* v_r_5119_; 
v_res_5118_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar___lam__0(v_hasVar_5115_, v_test_5116_, v_e_5117_);
v_r_5119_ = lean_box(v_res_5118_);
return v_r_5119_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar(lean_object* v_e_5120_, lean_object* v_hasVar_5121_, lean_object* v_test_5122_){
_start:
{
lean_object* v___x_5123_; uint8_t v___x_5124_; 
lean_inc_ref(v_hasVar_5121_);
lean_inc_ref(v_e_5120_);
v___x_5123_ = lean_apply_1(v_hasVar_5121_, v_e_5120_);
v___x_5124_ = lean_unbox(v___x_5123_);
if (v___x_5124_ == 0)
{
uint8_t v___x_5125_; 
lean_dec_ref(v_test_5122_);
lean_dec_ref(v_hasVar_5121_);
lean_dec_ref(v_e_5120_);
v___x_5125_ = lean_unbox(v___x_5123_);
return v___x_5125_;
}
else
{
uint32_t v___x_5126_; uint32_t v___x_5127_; uint8_t v___x_5128_; 
v___x_5126_ = l_Lean_Expr_approxDepth(v_e_5120_);
v___x_5127_ = 6;
v___x_5128_ = lean_uint32_dec_lt(v___x_5126_, v___x_5127_);
if (v___x_5128_ == 0)
{
lean_object* v___f_5129_; lean_object* v___x_5130_; 
v___f_5129_ = lean_alloc_closure((void*)(l___private_Lean_Expr_0__Lean_Expr_hasAnyVar___lam__0___boxed), 3, 2);
lean_closure_set(v___f_5129_, 0, v_hasVar_5121_);
lean_closure_set(v___f_5129_, 1, v_test_5122_);
v___x_5130_ = lean_find_ext_expr(v___f_5129_, v_e_5120_);
lean_dec_ref(v_e_5120_);
lean_dec_ref(v___f_5129_);
if (!lean_is_scalar(v___x_5130_))
{
uint8_t v___x_5131_; 
lean_dec_ref_known(v___x_5130_, 1);
v___x_5131_ = lean_unbox(v___x_5123_);
return v___x_5131_;
}
else
{
return v___x_5128_;
}
}
else
{
uint8_t v___x_5132_; 
v___x_5132_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(v_hasVar_5121_, v_test_5122_, v_e_5120_);
return v___x_5132_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar___boxed(lean_object* v_e_5133_, lean_object* v_hasVar_5134_, lean_object* v_test_5135_){
_start:
{
uint8_t v_res_5136_; lean_object* v_r_5137_; 
v_res_5136_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar(v_e_5133_, v_hasVar_5134_, v_test_5135_);
v_r_5137_ = lean_box(v_res_5136_);
return v_r_5137_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyFVar___lam__0(lean_object* v_p_5138_, lean_object* v_x_5139_){
_start:
{
if (lean_ptr_tag(v_x_5139_) == 1)
{
lean_object* v_fvarId_5140_; lean_object* v___x_5141_; uint8_t v___x_5142_; 
v_fvarId_5140_ = lean_ctor_get(v_x_5139_, 0);
lean_inc(v_fvarId_5140_);
lean_dec_ref_known(v_x_5139_, 1);
v___x_5141_ = lean_apply_1(v_p_5138_, v_fvarId_5140_);
v___x_5142_ = lean_unbox(v___x_5141_);
return v___x_5142_;
}
else
{
uint8_t v___x_5143_; 
lean_dec_ref(v_x_5139_);
lean_dec_ref(v_p_5138_);
v___x_5143_ = 0;
return v___x_5143_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyFVar___lam__0___boxed(lean_object* v_p_5144_, lean_object* v_x_5145_){
_start:
{
uint8_t v_res_5146_; lean_object* v_r_5147_; 
v_res_5146_ = l_Lean_Expr_hasAnyFVar___lam__0(v_p_5144_, v_x_5145_);
v_r_5147_ = lean_box(v_res_5146_);
return v_r_5147_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyFVar___lam__1(lean_object* v___f_5148_, lean_object* v_e_5149_){
_start:
{
uint8_t v___x_5150_; 
v___x_5150_ = l_Lean_Expr_hasFVar(v_e_5149_);
if (v___x_5150_ == 0)
{
uint8_t v___x_5151_; 
lean_dec_ref(v_e_5149_);
lean_dec_ref(v___f_5148_);
v___x_5151_ = 2;
return v___x_5151_;
}
else
{
lean_object* v___x_5152_; uint8_t v___x_5153_; 
v___x_5152_ = lean_apply_1(v___f_5148_, v_e_5149_);
v___x_5153_ = lean_unbox(v___x_5152_);
if (v___x_5153_ == 0)
{
uint8_t v___x_5154_; 
v___x_5154_ = 1;
return v___x_5154_;
}
else
{
uint8_t v___x_5155_; 
v___x_5155_ = 0;
return v___x_5155_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyFVar___lam__1___boxed(lean_object* v___f_5156_, lean_object* v_e_5157_){
_start:
{
uint8_t v_res_5158_; lean_object* v_r_5159_; 
v_res_5158_ = l_Lean_Expr_hasAnyFVar___lam__1(v___f_5156_, v_e_5157_);
v_r_5159_ = lean_box(v_res_5158_);
return v_r_5159_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyFVar(lean_object* v_e_5161_, lean_object* v_p_5162_){
_start:
{
uint8_t v___x_5163_; 
v___x_5163_ = l_Lean_Expr_hasFVar(v_e_5161_);
if (v___x_5163_ == 0)
{
lean_dec_ref(v_p_5162_);
lean_dec_ref(v_e_5161_);
return v___x_5163_;
}
else
{
lean_object* v___f_5164_; uint32_t v___x_5165_; uint32_t v___x_5166_; uint8_t v___x_5167_; 
v___f_5164_ = lean_alloc_closure((void*)(l_Lean_Expr_hasAnyFVar___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5164_, 0, v_p_5162_);
v___x_5165_ = l_Lean_Expr_approxDepth(v_e_5161_);
v___x_5166_ = 6;
v___x_5167_ = lean_uint32_dec_lt(v___x_5165_, v___x_5166_);
if (v___x_5167_ == 0)
{
lean_object* v___f_5168_; lean_object* v___x_5169_; 
v___f_5168_ = lean_alloc_closure((void*)(l_Lean_Expr_hasAnyFVar___lam__1___boxed), 2, 1);
lean_closure_set(v___f_5168_, 0, v___f_5164_);
v___x_5169_ = lean_find_ext_expr(v___f_5168_, v_e_5161_);
lean_dec_ref(v_e_5161_);
lean_dec_ref(v___f_5168_);
if (!lean_is_scalar(v___x_5169_))
{
lean_dec_ref_known(v___x_5169_, 1);
return v___x_5163_;
}
else
{
return v___x_5167_;
}
}
else
{
lean_object* v___x_5170_; uint8_t v___x_5171_; 
v___x_5170_ = ((lean_object*)(l_Lean_Expr_hasAnyFVar___closed__0));
v___x_5171_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(v___x_5170_, v___f_5164_, v_e_5161_);
return v___x_5171_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyFVar___boxed(lean_object* v_e_5172_, lean_object* v_p_5173_){
_start:
{
uint8_t v_res_5174_; lean_object* v_r_5175_; 
v_res_5174_ = l_Lean_Expr_hasAnyFVar(v_e_5172_, v_p_5173_);
v_r_5175_ = lean_box(v_res_5174_);
return v_r_5175_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_containsFVar___lam__0(lean_object* v_fvarId_5176_, lean_object* v_e_5177_){
_start:
{
uint8_t v___x_5178_; 
v___x_5178_ = l_Lean_Expr_hasFVar(v_e_5177_);
if (v___x_5178_ == 0)
{
uint8_t v___x_5179_; 
v___x_5179_ = 2;
return v___x_5179_;
}
else
{
if (lean_ptr_tag(v_e_5177_) == 1)
{
lean_object* v_fvarId_5180_; uint8_t v___x_5181_; 
v_fvarId_5180_ = lean_ctor_get(v_e_5177_, 0);
v___x_5181_ = lean_name_eq(v_fvarId_5180_, v_fvarId_5176_);
if (v___x_5181_ == 0)
{
uint8_t v___x_5182_; 
v___x_5182_ = 1;
return v___x_5182_;
}
else
{
uint8_t v___x_5183_; 
v___x_5183_ = 0;
return v___x_5183_;
}
}
else
{
uint8_t v___x_5184_; 
v___x_5184_ = 1;
return v___x_5184_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_containsFVar___lam__0___boxed(lean_object* v_fvarId_5185_, lean_object* v_e_5186_){
_start:
{
uint8_t v_res_5187_; lean_object* v_r_5188_; 
v_res_5187_ = l_Lean_Expr_containsFVar___lam__0(v_fvarId_5185_, v_e_5186_);
lean_dec_ref(v_e_5186_);
lean_dec(v_fvarId_5185_);
v_r_5188_ = lean_box(v_res_5187_);
return v_r_5188_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsFVar_spec__0(lean_object* v_fvarId_5189_, lean_object* v_e_5190_){
_start:
{
uint8_t v___x_5191_; lean_object* v_d_5193_; lean_object* v_b_5194_; 
v___x_5191_ = l_Lean_Expr_hasFVar(v_e_5190_);
if (v___x_5191_ == 0)
{
return v___x_5191_;
}
else
{
switch(lean_ptr_tag(v_e_5190_))
{
case 7:
{
lean_object* v_binderType_5197_; lean_object* v_body_5198_; 
v_binderType_5197_ = lean_ctor_get(v_e_5190_, 1);
v_body_5198_ = lean_ctor_get(v_e_5190_, 2);
v_d_5193_ = v_binderType_5197_;
v_b_5194_ = v_body_5198_;
goto v___jp_5192_;
}
case 6:
{
lean_object* v_binderType_5199_; lean_object* v_body_5200_; 
v_binderType_5199_ = lean_ctor_get(v_e_5190_, 1);
v_body_5200_ = lean_ctor_get(v_e_5190_, 2);
v_d_5193_ = v_binderType_5199_;
v_b_5194_ = v_body_5200_;
goto v___jp_5192_;
}
case 10:
{
lean_object* v_expr_5201_; 
v_expr_5201_ = lean_ctor_get(v_e_5190_, 1);
v_e_5190_ = v_expr_5201_;
goto _start;
}
case 11:
{
lean_object* v_struct_5203_; 
v_struct_5203_ = lean_ctor_get(v_e_5190_, 2);
v_e_5190_ = v_struct_5203_;
goto _start;
}
case 8:
{
lean_object* v_type_5205_; lean_object* v_value_5206_; lean_object* v_body_5207_; uint8_t v___x_5208_; 
v_type_5205_ = lean_ctor_get(v_e_5190_, 1);
v_value_5206_ = lean_ctor_get(v_e_5190_, 2);
v_body_5207_ = lean_ctor_get(v_e_5190_, 3);
v___x_5208_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5189_, v_type_5205_);
if (v___x_5208_ == 0)
{
uint8_t v___x_5209_; 
v___x_5209_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5189_, v_value_5206_);
if (v___x_5209_ == 0)
{
v_e_5190_ = v_body_5207_;
goto _start;
}
else
{
return v___x_5191_;
}
}
else
{
return v___x_5191_;
}
}
case 5:
{
lean_object* v_fn_5211_; lean_object* v_arg_5212_; uint8_t v___x_5213_; 
v_fn_5211_ = lean_ctor_get(v_e_5190_, 0);
v_arg_5212_ = lean_ctor_get(v_e_5190_, 1);
v___x_5213_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5189_, v_fn_5211_);
if (v___x_5213_ == 0)
{
v_e_5190_ = v_arg_5212_;
goto _start;
}
else
{
return v___x_5191_;
}
}
default: 
{
if (lean_ptr_tag(v_e_5190_) == 1)
{
lean_object* v_fvarId_5215_; uint8_t v___x_5216_; 
v_fvarId_5215_ = lean_ctor_get(v_e_5190_, 0);
v___x_5216_ = lean_name_eq(v_fvarId_5215_, v_fvarId_5189_);
return v___x_5216_;
}
else
{
uint8_t v___x_5217_; 
v___x_5217_ = 0;
return v___x_5217_;
}
}
}
}
v___jp_5192_:
{
uint8_t v___x_5195_; 
v___x_5195_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5189_, v_d_5193_);
if (v___x_5195_ == 0)
{
v_e_5190_ = v_b_5194_;
goto _start;
}
else
{
return v___x_5191_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsFVar_spec__0___boxed(lean_object* v_fvarId_5218_, lean_object* v_e_5219_){
_start:
{
uint8_t v_res_5220_; lean_object* v_r_5221_; 
v_res_5220_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5218_, v_e_5219_);
lean_dec_ref(v_e_5219_);
lean_dec(v_fvarId_5218_);
v_r_5221_ = lean_box(v_res_5220_);
return v_r_5221_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_containsFVar(lean_object* v_e_5222_, lean_object* v_fvarId_5223_){
_start:
{
uint8_t v___x_5224_; 
v___x_5224_ = l_Lean_Expr_hasFVar(v_e_5222_);
if (v___x_5224_ == 0)
{
lean_dec(v_fvarId_5223_);
return v___x_5224_;
}
else
{
uint32_t v___x_5225_; uint32_t v___x_5226_; uint8_t v___x_5227_; 
v___x_5225_ = l_Lean_Expr_approxDepth(v_e_5222_);
v___x_5226_ = 6;
v___x_5227_ = lean_uint32_dec_lt(v___x_5225_, v___x_5226_);
if (v___x_5227_ == 0)
{
lean_object* v___f_5228_; lean_object* v___x_5229_; 
v___f_5228_ = lean_alloc_closure((void*)(l_Lean_Expr_containsFVar___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5228_, 0, v_fvarId_5223_);
v___x_5229_ = lean_find_ext_expr(v___f_5228_, v_e_5222_);
lean_dec_ref(v___f_5228_);
if (!lean_is_scalar(v___x_5229_))
{
lean_dec_ref_known(v___x_5229_, 1);
return v___x_5224_;
}
else
{
return v___x_5227_;
}
}
else
{
uint8_t v___x_5230_; 
v___x_5230_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5223_, v_e_5222_);
lean_dec(v_fvarId_5223_);
return v___x_5230_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_containsFVar___boxed(lean_object* v_e_5231_, lean_object* v_fvarId_5232_){
_start:
{
uint8_t v_res_5233_; lean_object* v_r_5234_; 
v_res_5233_ = l_Lean_Expr_containsFVar(v_e_5231_, v_fvarId_5232_);
lean_dec_ref(v_e_5231_);
v_r_5234_ = lean_box(v_res_5233_);
return v_r_5234_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyMVar___lam__0(lean_object* v_p_5235_, lean_object* v_x_5236_){
_start:
{
if (lean_ptr_tag(v_x_5236_) == 2)
{
lean_object* v_mvarId_5237_; lean_object* v___x_5238_; uint8_t v___x_5239_; 
v_mvarId_5237_ = lean_ctor_get(v_x_5236_, 0);
lean_inc(v_mvarId_5237_);
lean_dec_ref_known(v_x_5236_, 1);
v___x_5238_ = lean_apply_1(v_p_5235_, v_mvarId_5237_);
v___x_5239_ = lean_unbox(v___x_5238_);
return v___x_5239_;
}
else
{
uint8_t v___x_5240_; 
lean_dec_ref(v_x_5236_);
lean_dec_ref(v_p_5235_);
v___x_5240_ = 0;
return v___x_5240_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyMVar___lam__0___boxed(lean_object* v_p_5241_, lean_object* v_x_5242_){
_start:
{
uint8_t v_res_5243_; lean_object* v_r_5244_; 
v_res_5243_ = l_Lean_Expr_hasAnyMVar___lam__0(v_p_5241_, v_x_5242_);
v_r_5244_ = lean_box(v_res_5243_);
return v_r_5244_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyMVar___lam__1(lean_object* v___f_5245_, lean_object* v_e_5246_){
_start:
{
uint8_t v___x_5247_; 
v___x_5247_ = l_Lean_Expr_hasExprMVar(v_e_5246_);
if (v___x_5247_ == 0)
{
uint8_t v___x_5248_; 
lean_dec_ref(v_e_5246_);
lean_dec_ref(v___f_5245_);
v___x_5248_ = 2;
return v___x_5248_;
}
else
{
lean_object* v___x_5249_; uint8_t v___x_5250_; 
v___x_5249_ = lean_apply_1(v___f_5245_, v_e_5246_);
v___x_5250_ = lean_unbox(v___x_5249_);
if (v___x_5250_ == 0)
{
uint8_t v___x_5251_; 
v___x_5251_ = 1;
return v___x_5251_;
}
else
{
uint8_t v___x_5252_; 
v___x_5252_ = 0;
return v___x_5252_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyMVar___lam__1___boxed(lean_object* v___f_5253_, lean_object* v_e_5254_){
_start:
{
uint8_t v_res_5255_; lean_object* v_r_5256_; 
v_res_5255_ = l_Lean_Expr_hasAnyMVar___lam__1(v___f_5253_, v_e_5254_);
v_r_5256_ = lean_box(v_res_5255_);
return v_r_5256_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyMVar(lean_object* v_e_5258_, lean_object* v_p_5259_){
_start:
{
uint8_t v___x_5260_; 
v___x_5260_ = l_Lean_Expr_hasExprMVar(v_e_5258_);
if (v___x_5260_ == 0)
{
lean_dec_ref(v_p_5259_);
lean_dec_ref(v_e_5258_);
return v___x_5260_;
}
else
{
lean_object* v___f_5261_; uint32_t v___x_5262_; uint32_t v___x_5263_; uint8_t v___x_5264_; 
v___f_5261_ = lean_alloc_closure((void*)(l_Lean_Expr_hasAnyMVar___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5261_, 0, v_p_5259_);
v___x_5262_ = l_Lean_Expr_approxDepth(v_e_5258_);
v___x_5263_ = 6;
v___x_5264_ = lean_uint32_dec_lt(v___x_5262_, v___x_5263_);
if (v___x_5264_ == 0)
{
lean_object* v___f_5265_; lean_object* v___x_5266_; 
v___f_5265_ = lean_alloc_closure((void*)(l_Lean_Expr_hasAnyMVar___lam__1___boxed), 2, 1);
lean_closure_set(v___f_5265_, 0, v___f_5261_);
v___x_5266_ = lean_find_ext_expr(v___f_5265_, v_e_5258_);
lean_dec_ref(v_e_5258_);
lean_dec_ref(v___f_5265_);
if (!lean_is_scalar(v___x_5266_))
{
lean_dec_ref_known(v___x_5266_, 1);
return v___x_5260_;
}
else
{
return v___x_5264_;
}
}
else
{
lean_object* v___x_5267_; uint8_t v___x_5268_; 
v___x_5267_ = ((lean_object*)(l_Lean_Expr_hasAnyMVar___closed__0));
v___x_5268_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(v___x_5267_, v___f_5261_, v_e_5258_);
return v___x_5268_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyMVar___boxed(lean_object* v_e_5269_, lean_object* v_p_5270_){
_start:
{
uint8_t v_res_5271_; lean_object* v_r_5272_; 
v_res_5271_ = l_Lean_Expr_hasAnyMVar(v_e_5269_, v_p_5270_);
v_r_5272_ = lean_box(v_res_5271_);
return v_r_5272_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_containsMVar___lam__0(lean_object* v_mvarId_5273_, lean_object* v_e_5274_){
_start:
{
uint8_t v___x_5275_; 
v___x_5275_ = l_Lean_Expr_hasExprMVar(v_e_5274_);
if (v___x_5275_ == 0)
{
uint8_t v___x_5276_; 
v___x_5276_ = 2;
return v___x_5276_;
}
else
{
if (lean_ptr_tag(v_e_5274_) == 2)
{
lean_object* v_mvarId_5277_; uint8_t v___x_5278_; 
v_mvarId_5277_ = lean_ctor_get(v_e_5274_, 0);
v___x_5278_ = lean_name_eq(v_mvarId_5277_, v_mvarId_5273_);
if (v___x_5278_ == 0)
{
uint8_t v___x_5279_; 
v___x_5279_ = 1;
return v___x_5279_;
}
else
{
uint8_t v___x_5280_; 
v___x_5280_ = 0;
return v___x_5280_;
}
}
else
{
uint8_t v___x_5281_; 
v___x_5281_ = 1;
return v___x_5281_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_containsMVar___lam__0___boxed(lean_object* v_mvarId_5282_, lean_object* v_e_5283_){
_start:
{
uint8_t v_res_5284_; lean_object* v_r_5285_; 
v_res_5284_ = l_Lean_Expr_containsMVar___lam__0(v_mvarId_5282_, v_e_5283_);
lean_dec_ref(v_e_5283_);
lean_dec(v_mvarId_5282_);
v_r_5285_ = lean_box(v_res_5284_);
return v_r_5285_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsMVar_spec__0(lean_object* v_mvarId_5286_, lean_object* v_e_5287_){
_start:
{
uint8_t v___x_5288_; lean_object* v_d_5290_; lean_object* v_b_5291_; 
v___x_5288_ = l_Lean_Expr_hasExprMVar(v_e_5287_);
if (v___x_5288_ == 0)
{
return v___x_5288_;
}
else
{
switch(lean_ptr_tag(v_e_5287_))
{
case 7:
{
lean_object* v_binderType_5294_; lean_object* v_body_5295_; 
v_binderType_5294_ = lean_ctor_get(v_e_5287_, 1);
v_body_5295_ = lean_ctor_get(v_e_5287_, 2);
v_d_5290_ = v_binderType_5294_;
v_b_5291_ = v_body_5295_;
goto v___jp_5289_;
}
case 6:
{
lean_object* v_binderType_5296_; lean_object* v_body_5297_; 
v_binderType_5296_ = lean_ctor_get(v_e_5287_, 1);
v_body_5297_ = lean_ctor_get(v_e_5287_, 2);
v_d_5290_ = v_binderType_5296_;
v_b_5291_ = v_body_5297_;
goto v___jp_5289_;
}
case 10:
{
lean_object* v_expr_5298_; 
v_expr_5298_ = lean_ctor_get(v_e_5287_, 1);
v_e_5287_ = v_expr_5298_;
goto _start;
}
case 11:
{
lean_object* v_struct_5300_; 
v_struct_5300_ = lean_ctor_get(v_e_5287_, 2);
v_e_5287_ = v_struct_5300_;
goto _start;
}
case 8:
{
lean_object* v_type_5302_; lean_object* v_value_5303_; lean_object* v_body_5304_; uint8_t v___x_5305_; 
v_type_5302_ = lean_ctor_get(v_e_5287_, 1);
v_value_5303_ = lean_ctor_get(v_e_5287_, 2);
v_body_5304_ = lean_ctor_get(v_e_5287_, 3);
v___x_5305_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5286_, v_type_5302_);
if (v___x_5305_ == 0)
{
uint8_t v___x_5306_; 
v___x_5306_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5286_, v_value_5303_);
if (v___x_5306_ == 0)
{
v_e_5287_ = v_body_5304_;
goto _start;
}
else
{
return v___x_5288_;
}
}
else
{
return v___x_5288_;
}
}
case 5:
{
lean_object* v_fn_5308_; lean_object* v_arg_5309_; uint8_t v___x_5310_; 
v_fn_5308_ = lean_ctor_get(v_e_5287_, 0);
v_arg_5309_ = lean_ctor_get(v_e_5287_, 1);
v___x_5310_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5286_, v_fn_5308_);
if (v___x_5310_ == 0)
{
v_e_5287_ = v_arg_5309_;
goto _start;
}
else
{
return v___x_5288_;
}
}
default: 
{
if (lean_ptr_tag(v_e_5287_) == 2)
{
lean_object* v_mvarId_5312_; uint8_t v___x_5313_; 
v_mvarId_5312_ = lean_ctor_get(v_e_5287_, 0);
v___x_5313_ = lean_name_eq(v_mvarId_5312_, v_mvarId_5286_);
return v___x_5313_;
}
else
{
uint8_t v___x_5314_; 
v___x_5314_ = 0;
return v___x_5314_;
}
}
}
}
v___jp_5289_:
{
uint8_t v___x_5292_; 
v___x_5292_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5286_, v_d_5290_);
if (v___x_5292_ == 0)
{
v_e_5287_ = v_b_5291_;
goto _start;
}
else
{
return v___x_5288_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsMVar_spec__0___boxed(lean_object* v_mvarId_5315_, lean_object* v_e_5316_){
_start:
{
uint8_t v_res_5317_; lean_object* v_r_5318_; 
v_res_5317_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5315_, v_e_5316_);
lean_dec_ref(v_e_5316_);
lean_dec(v_mvarId_5315_);
v_r_5318_ = lean_box(v_res_5317_);
return v_r_5318_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_containsMVar(lean_object* v_e_5319_, lean_object* v_mvarId_5320_){
_start:
{
uint8_t v___x_5321_; 
v___x_5321_ = l_Lean_Expr_hasExprMVar(v_e_5319_);
if (v___x_5321_ == 0)
{
lean_dec(v_mvarId_5320_);
return v___x_5321_;
}
else
{
uint32_t v___x_5322_; uint32_t v___x_5323_; uint8_t v___x_5324_; 
v___x_5322_ = l_Lean_Expr_approxDepth(v_e_5319_);
v___x_5323_ = 6;
v___x_5324_ = lean_uint32_dec_lt(v___x_5322_, v___x_5323_);
if (v___x_5324_ == 0)
{
lean_object* v___f_5325_; lean_object* v___x_5326_; 
v___f_5325_ = lean_alloc_closure((void*)(l_Lean_Expr_containsMVar___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5325_, 0, v_mvarId_5320_);
v___x_5326_ = lean_find_ext_expr(v___f_5325_, v_e_5319_);
lean_dec_ref(v___f_5325_);
if (!lean_is_scalar(v___x_5326_))
{
lean_dec_ref_known(v___x_5326_, 1);
return v___x_5321_;
}
else
{
return v___x_5324_;
}
}
else
{
uint8_t v___x_5327_; 
v___x_5327_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5320_, v_e_5319_);
lean_dec(v_mvarId_5320_);
return v___x_5327_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_containsMVar___boxed(lean_object* v_e_5328_, lean_object* v_mvarId_5329_){
_start:
{
uint8_t v_res_5330_; lean_object* v_r_5331_; 
v_res_5330_ = l_Lean_Expr_containsMVar(v_e_5328_, v_mvarId_5329_);
lean_dec_ref(v_e_5328_);
v_r_5331_ = lean_box(v_res_5330_);
return v_r_5331_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1(void){
_start:
{
lean_object* v___x_5333_; lean_object* v___x_5334_; lean_object* v___x_5335_; lean_object* v___x_5336_; lean_object* v___x_5337_; lean_object* v___x_5338_; 
v___x_5333_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_5334_ = lean_unsigned_to_nat(18u);
v___x_5335_ = lean_unsigned_to_nat(1968u);
v___x_5336_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__0));
v___x_5337_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5338_ = l_mkPanicMessageWithDecl(v___x_5337_, v___x_5336_, v___x_5335_, v___x_5334_, v___x_5333_);
return v___x_5338_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl(lean_object* v_e_5339_, lean_object* v_newFn_5340_, lean_object* v_newArg_5341_){
_start:
{
if (lean_ptr_tag(v_e_5339_) == 5)
{
lean_object* v_fn_5342_; lean_object* v_arg_5343_; size_t v___x_5344_; size_t v___x_5345_; uint8_t v___x_5346_; 
v_fn_5342_ = lean_ctor_get(v_e_5339_, 0);
v_arg_5343_ = lean_ctor_get(v_e_5339_, 1);
v___x_5344_ = lean_ptr_addr(v_fn_5342_);
v___x_5345_ = lean_ptr_addr(v_newFn_5340_);
v___x_5346_ = lean_usize_dec_eq(v___x_5344_, v___x_5345_);
if (v___x_5346_ == 0)
{
lean_object* v___x_5347_; 
v___x_5347_ = l_Lean_Expr_app___override(v_newFn_5340_, v_newArg_5341_);
return v___x_5347_;
}
else
{
size_t v___x_5348_; size_t v___x_5349_; uint8_t v___x_5350_; 
v___x_5348_ = lean_ptr_addr(v_arg_5343_);
v___x_5349_ = lean_ptr_addr(v_newArg_5341_);
v___x_5350_ = lean_usize_dec_eq(v___x_5348_, v___x_5349_);
if (v___x_5350_ == 0)
{
lean_object* v___x_5351_; 
v___x_5351_ = l_Lean_Expr_app___override(v_newFn_5340_, v_newArg_5341_);
return v___x_5351_;
}
else
{
lean_dec_ref(v_newArg_5341_);
lean_dec_ref(v_newFn_5340_);
lean_inc_ref(v_e_5339_);
return v_e_5339_;
}
}
}
else
{
lean_object* v___x_5352_; lean_object* v___x_5353_; lean_object* v___x_5354_; 
lean_dec_ref(v_newArg_5341_);
lean_dec_ref(v_newFn_5340_);
v___x_5352_ = l_Lean_instInhabitedExpr;
v___x_5353_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1, &l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1);
v___x_5354_ = l_panic___redArg(v___x_5352_, v___x_5353_);
return v___x_5354_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___boxed(lean_object* v_e_5355_, lean_object* v_newFn_5356_, lean_object* v_newArg_5357_){
_start:
{
lean_object* v_res_5358_; 
v_res_5358_ = l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl(v_e_5355_, v_newFn_5356_, v_newArg_5357_);
lean_dec_ref(v_e_5355_);
return v_res_5358_;
}
}
static lean_object* _init_l_Lean_Expr_updateFVar_x21___closed__1(void){
_start:
{
lean_object* v___x_5360_; lean_object* v___x_5361_; lean_object* v___x_5362_; lean_object* v___x_5363_; lean_object* v___x_5364_; lean_object* v___x_5365_; 
v___x_5360_ = ((lean_object*)(l_Lean_Expr_fvarId_x21___closed__1));
v___x_5361_ = lean_unsigned_to_nat(20u);
v___x_5362_ = lean_unsigned_to_nat(1979u);
v___x_5363_ = ((lean_object*)(l_Lean_Expr_updateFVar_x21___closed__0));
v___x_5364_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5365_ = l_mkPanicMessageWithDecl(v___x_5364_, v___x_5363_, v___x_5362_, v___x_5361_, v___x_5360_);
return v___x_5365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateFVar_x21(lean_object* v_e_5366_, lean_object* v_fvarIdNew_5367_){
_start:
{
if (lean_ptr_tag(v_e_5366_) == 1)
{
lean_object* v_fvarId_5368_; uint8_t v___x_5369_; 
v_fvarId_5368_ = lean_ctor_get(v_e_5366_, 0);
v___x_5369_ = lean_name_eq(v_fvarId_5368_, v_fvarIdNew_5367_);
if (v___x_5369_ == 0)
{
lean_object* v___x_5370_; 
v___x_5370_ = l_Lean_Expr_fvar___override(v_fvarIdNew_5367_);
return v___x_5370_;
}
else
{
lean_dec(v_fvarIdNew_5367_);
lean_inc_ref(v_e_5366_);
return v_e_5366_;
}
}
else
{
lean_object* v___x_5371_; lean_object* v___x_5372_; lean_object* v___x_5373_; 
lean_dec(v_fvarIdNew_5367_);
v___x_5371_ = l_Lean_instInhabitedExpr;
v___x_5372_ = lean_obj_once(&l_Lean_Expr_updateFVar_x21___closed__1, &l_Lean_Expr_updateFVar_x21___closed__1_once, _init_l_Lean_Expr_updateFVar_x21___closed__1);
v___x_5373_ = l_panic___redArg(v___x_5371_, v___x_5372_);
return v___x_5373_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateFVar_x21___boxed(lean_object* v_e_5374_, lean_object* v_fvarIdNew_5375_){
_start:
{
lean_object* v_res_5376_; 
v_res_5376_ = l_Lean_Expr_updateFVar_x21(v_e_5374_, v_fvarIdNew_5375_);
lean_dec_ref(v_e_5374_);
return v_res_5376_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1(void){
_start:
{
lean_object* v___x_5378_; lean_object* v___x_5379_; lean_object* v___x_5380_; lean_object* v___x_5381_; lean_object* v___x_5382_; lean_object* v___x_5383_; 
v___x_5378_ = ((lean_object*)(l_Lean_Expr_constName_x21___closed__1));
v___x_5379_ = lean_unsigned_to_nat(18u);
v___x_5380_ = lean_unsigned_to_nat(1984u);
v___x_5381_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__0));
v___x_5382_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5383_ = l_mkPanicMessageWithDecl(v___x_5382_, v___x_5381_, v___x_5380_, v___x_5379_, v___x_5378_);
return v___x_5383_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl(lean_object* v_e_5384_, lean_object* v_newLevels_5385_){
_start:
{
if (lean_ptr_tag(v_e_5384_) == 4)
{
lean_object* v_declName_5386_; lean_object* v_us_5387_; uint8_t v___x_5388_; 
v_declName_5386_ = lean_ctor_get(v_e_5384_, 0);
v_us_5387_ = lean_ctor_get(v_e_5384_, 1);
v___x_5388_ = l_ptrEqList___redArg(v_us_5387_, v_newLevels_5385_);
if (v___x_5388_ == 0)
{
lean_object* v___x_5389_; 
lean_inc(v_declName_5386_);
lean_dec_ref_known(v_e_5384_, 2);
v___x_5389_ = l_Lean_Expr_const___override(v_declName_5386_, v_newLevels_5385_);
return v___x_5389_;
}
else
{
lean_dec(v_newLevels_5385_);
return v_e_5384_;
}
}
else
{
lean_object* v___x_5390_; lean_object* v___x_5391_; lean_object* v___x_5392_; 
lean_dec(v_newLevels_5385_);
lean_dec_ref(v_e_5384_);
v___x_5390_ = l_Lean_instInhabitedExpr;
v___x_5391_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1, &l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1);
v___x_5392_ = l_panic___redArg(v___x_5390_, v___x_5391_);
return v___x_5392_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5395_; lean_object* v___x_5396_; lean_object* v___x_5397_; lean_object* v___x_5398_; lean_object* v___x_5399_; lean_object* v___x_5400_; 
v___x_5395_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__1));
v___x_5396_ = lean_unsigned_to_nat(14u);
v___x_5397_ = lean_unsigned_to_nat(1995u);
v___x_5398_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__0));
v___x_5399_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5400_ = l_mkPanicMessageWithDecl(v___x_5399_, v___x_5398_, v___x_5397_, v___x_5396_, v___x_5395_);
return v___x_5400_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl(lean_object* v_e_5401_, lean_object* v_u_x27_5402_){
_start:
{
if (lean_ptr_tag(v_e_5401_) == 3)
{
lean_object* v_u_5403_; size_t v___x_5404_; size_t v___x_5405_; uint8_t v___x_5406_; 
v_u_5403_ = lean_ctor_get(v_e_5401_, 0);
v___x_5404_ = lean_ptr_addr(v_u_5403_);
v___x_5405_ = lean_ptr_addr(v_u_x27_5402_);
v___x_5406_ = lean_usize_dec_eq(v___x_5404_, v___x_5405_);
if (v___x_5406_ == 0)
{
lean_object* v___x_5407_; 
v___x_5407_ = l_Lean_Expr_sort___override(v_u_x27_5402_);
return v___x_5407_;
}
else
{
lean_dec(v_u_x27_5402_);
lean_inc_ref(v_e_5401_);
return v_e_5401_;
}
}
else
{
lean_object* v___x_5408_; lean_object* v___x_5409_; lean_object* v___x_5410_; 
lean_dec(v_u_x27_5402_);
v___x_5408_ = l_Lean_instInhabitedExpr;
v___x_5409_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2);
v___x_5410_ = l_panic___redArg(v___x_5408_, v___x_5409_);
return v___x_5410_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___boxed(lean_object* v_e_5411_, lean_object* v_u_x27_5412_){
_start:
{
lean_object* v_res_5413_; 
v_res_5413_ = l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl(v_e_5411_, v_u_x27_5412_);
lean_dec_ref(v_e_5411_);
return v_res_5413_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5416_; lean_object* v___x_5417_; lean_object* v___x_5418_; lean_object* v___x_5419_; lean_object* v___x_5420_; lean_object* v___x_5421_; 
v___x_5416_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__1));
v___x_5417_ = lean_unsigned_to_nat(17u);
v___x_5418_ = lean_unsigned_to_nat(2006u);
v___x_5419_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__0));
v___x_5420_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5421_ = l_mkPanicMessageWithDecl(v___x_5420_, v___x_5419_, v___x_5418_, v___x_5417_, v___x_5416_);
return v___x_5421_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl(lean_object* v_e_5422_, lean_object* v_newExpr_5423_){
_start:
{
if (lean_ptr_tag(v_e_5422_) == 10)
{
lean_object* v_data_5424_; lean_object* v_expr_5425_; size_t v___x_5426_; size_t v___x_5427_; uint8_t v___x_5428_; 
v_data_5424_ = lean_ctor_get(v_e_5422_, 0);
v_expr_5425_ = lean_ctor_get(v_e_5422_, 1);
v___x_5426_ = lean_ptr_addr(v_expr_5425_);
v___x_5427_ = lean_ptr_addr(v_newExpr_5423_);
v___x_5428_ = lean_usize_dec_eq(v___x_5426_, v___x_5427_);
if (v___x_5428_ == 0)
{
lean_object* v___x_5429_; 
lean_inc(v_data_5424_);
lean_dec_ref_known(v_e_5422_, 2);
v___x_5429_ = l_Lean_Expr_mdata___override(v_data_5424_, v_newExpr_5423_);
return v___x_5429_;
}
else
{
lean_dec_ref(v_newExpr_5423_);
return v_e_5422_;
}
}
else
{
lean_object* v___x_5430_; lean_object* v___x_5431_; lean_object* v___x_5432_; 
lean_dec_ref(v_newExpr_5423_);
lean_dec_ref(v_e_5422_);
v___x_5430_ = l_Lean_instInhabitedExpr;
v___x_5431_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2);
v___x_5432_ = l_panic___redArg(v___x_5430_, v___x_5431_);
return v___x_5432_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5435_; lean_object* v___x_5436_; lean_object* v___x_5437_; lean_object* v___x_5438_; lean_object* v___x_5439_; lean_object* v___x_5440_; 
v___x_5435_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__1));
v___x_5436_ = lean_unsigned_to_nat(18u);
v___x_5437_ = lean_unsigned_to_nat(2017u);
v___x_5438_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__0));
v___x_5439_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5440_ = l_mkPanicMessageWithDecl(v___x_5439_, v___x_5438_, v___x_5437_, v___x_5436_, v___x_5435_);
return v___x_5440_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl(lean_object* v_e_5441_, lean_object* v_newExpr_5442_){
_start:
{
if (lean_ptr_tag(v_e_5441_) == 11)
{
lean_object* v_typeName_5443_; lean_object* v_idx_5444_; lean_object* v_struct_5445_; size_t v___x_5446_; size_t v___x_5447_; uint8_t v___x_5448_; 
v_typeName_5443_ = lean_ctor_get(v_e_5441_, 0);
v_idx_5444_ = lean_ctor_get(v_e_5441_, 1);
v_struct_5445_ = lean_ctor_get(v_e_5441_, 2);
v___x_5446_ = lean_ptr_addr(v_struct_5445_);
v___x_5447_ = lean_ptr_addr(v_newExpr_5442_);
v___x_5448_ = lean_usize_dec_eq(v___x_5446_, v___x_5447_);
if (v___x_5448_ == 0)
{
lean_object* v___x_5449_; 
lean_inc(v_idx_5444_);
lean_inc(v_typeName_5443_);
lean_dec_ref_known(v_e_5441_, 3);
v___x_5449_ = l_Lean_Expr_proj___override(v_typeName_5443_, v_idx_5444_, v_newExpr_5442_);
return v___x_5449_;
}
else
{
lean_dec_ref(v_newExpr_5442_);
return v_e_5441_;
}
}
else
{
lean_object* v___x_5450_; lean_object* v___x_5451_; lean_object* v___x_5452_; 
lean_dec_ref(v_newExpr_5442_);
lean_dec_ref(v_e_5441_);
v___x_5450_ = l_Lean_instInhabitedExpr;
v___x_5451_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2);
v___x_5452_ = l_panic___redArg(v___x_5450_, v___x_5451_);
return v___x_5452_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5455_; lean_object* v___x_5456_; lean_object* v___x_5457_; lean_object* v___x_5458_; lean_object* v___x_5459_; lean_object* v___x_5460_; 
v___x_5455_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__1));
v___x_5456_ = lean_unsigned_to_nat(23u);
v___x_5457_ = lean_unsigned_to_nat(2032u);
v___x_5458_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__0));
v___x_5459_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5460_ = l_mkPanicMessageWithDecl(v___x_5459_, v___x_5458_, v___x_5457_, v___x_5456_, v___x_5455_);
return v___x_5460_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl(lean_object* v_e_5461_, uint8_t v_newBinfo_5462_, lean_object* v_newDomain_5463_, lean_object* v_newBody_5464_){
_start:
{
if (lean_ptr_tag(v_e_5461_) == 7)
{
lean_object* v_binderName_5465_; lean_object* v_binderType_5466_; lean_object* v_body_5467_; uint8_t v_binderInfo_5468_; size_t v___x_5469_; size_t v___x_5470_; uint8_t v___x_5471_; 
v_binderName_5465_ = lean_ctor_get(v_e_5461_, 0);
v_binderType_5466_ = lean_ctor_get(v_e_5461_, 1);
v_body_5467_ = lean_ctor_get(v_e_5461_, 2);
v_binderInfo_5468_ = lean_ctor_get_uint8(v_e_5461_, sizeof(void*)*3 + 8);
v___x_5469_ = lean_ptr_addr(v_binderType_5466_);
v___x_5470_ = lean_ptr_addr(v_newDomain_5463_);
v___x_5471_ = lean_usize_dec_eq(v___x_5469_, v___x_5470_);
if (v___x_5471_ == 0)
{
lean_object* v___x_5472_; 
lean_inc(v_binderName_5465_);
lean_dec_ref_known(v_e_5461_, 3);
v___x_5472_ = l_Lean_Expr_forallE___override(v_binderName_5465_, v_newDomain_5463_, v_newBody_5464_, v_newBinfo_5462_);
return v___x_5472_;
}
else
{
size_t v___x_5473_; size_t v___x_5474_; uint8_t v___x_5475_; 
v___x_5473_ = lean_ptr_addr(v_body_5467_);
v___x_5474_ = lean_ptr_addr(v_newBody_5464_);
v___x_5475_ = lean_usize_dec_eq(v___x_5473_, v___x_5474_);
if (v___x_5475_ == 0)
{
lean_object* v___x_5476_; 
lean_inc(v_binderName_5465_);
lean_dec_ref_known(v_e_5461_, 3);
v___x_5476_ = l_Lean_Expr_forallE___override(v_binderName_5465_, v_newDomain_5463_, v_newBody_5464_, v_newBinfo_5462_);
return v___x_5476_;
}
else
{
uint8_t v___x_5477_; 
v___x_5477_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5468_, v_newBinfo_5462_);
if (v___x_5477_ == 0)
{
lean_object* v___x_5478_; 
lean_inc(v_binderName_5465_);
lean_dec_ref_known(v_e_5461_, 3);
v___x_5478_ = l_Lean_Expr_forallE___override(v_binderName_5465_, v_newDomain_5463_, v_newBody_5464_, v_newBinfo_5462_);
return v___x_5478_;
}
else
{
lean_dec_ref(v_newBody_5464_);
lean_dec_ref(v_newDomain_5463_);
return v_e_5461_;
}
}
}
}
else
{
lean_object* v___x_5479_; lean_object* v___x_5480_; lean_object* v___x_5481_; 
lean_dec_ref(v_newBody_5464_);
lean_dec_ref(v_newDomain_5463_);
lean_dec_ref(v_e_5461_);
v___x_5479_ = l_Lean_instInhabitedExpr;
v___x_5480_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2);
v___x_5481_ = l_panic___redArg(v___x_5479_, v___x_5480_);
return v___x_5481_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___boxed(lean_object* v_e_5482_, lean_object* v_newBinfo_5483_, lean_object* v_newDomain_5484_, lean_object* v_newBody_5485_){
_start:
{
uint8_t v_newBinfo_boxed_5486_; lean_object* v_res_5487_; 
v_newBinfo_boxed_5486_ = lean_unbox(v_newBinfo_5483_);
v_res_5487_ = l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl(v_e_5482_, v_newBinfo_boxed_5486_, v_newDomain_5484_, v_newBody_5485_);
return v_res_5487_;
}
}
static lean_object* _init_l_Lean_Expr_updateForallE_x21___closed__1(void){
_start:
{
lean_object* v___x_5489_; lean_object* v___x_5490_; lean_object* v___x_5491_; lean_object* v___x_5492_; lean_object* v___x_5493_; lean_object* v___x_5494_; 
v___x_5489_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__1));
v___x_5490_ = lean_unsigned_to_nat(24u);
v___x_5491_ = lean_unsigned_to_nat(2043u);
v___x_5492_ = ((lean_object*)(l_Lean_Expr_updateForallE_x21___closed__0));
v___x_5493_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5494_ = l_mkPanicMessageWithDecl(v___x_5493_, v___x_5492_, v___x_5491_, v___x_5490_, v___x_5489_);
return v___x_5494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallE_x21(lean_object* v_e_5495_, lean_object* v_newDomain_5496_, lean_object* v_newBody_5497_){
_start:
{
if (lean_ptr_tag(v_e_5495_) == 7)
{
lean_object* v_binderName_5498_; lean_object* v_binderType_5499_; lean_object* v_body_5500_; uint8_t v_binderInfo_5501_; size_t v___x_5502_; size_t v___x_5503_; uint8_t v___x_5504_; 
v_binderName_5498_ = lean_ctor_get(v_e_5495_, 0);
v_binderType_5499_ = lean_ctor_get(v_e_5495_, 1);
v_body_5500_ = lean_ctor_get(v_e_5495_, 2);
v_binderInfo_5501_ = lean_ctor_get_uint8(v_e_5495_, sizeof(void*)*3 + 8);
v___x_5502_ = lean_ptr_addr(v_binderType_5499_);
v___x_5503_ = lean_ptr_addr(v_newDomain_5496_);
v___x_5504_ = lean_usize_dec_eq(v___x_5502_, v___x_5503_);
if (v___x_5504_ == 0)
{
lean_object* v___x_5505_; 
lean_inc(v_binderName_5498_);
lean_dec_ref_known(v_e_5495_, 3);
v___x_5505_ = l_Lean_Expr_forallE___override(v_binderName_5498_, v_newDomain_5496_, v_newBody_5497_, v_binderInfo_5501_);
return v___x_5505_;
}
else
{
size_t v___x_5506_; size_t v___x_5507_; uint8_t v___x_5508_; 
v___x_5506_ = lean_ptr_addr(v_body_5500_);
v___x_5507_ = lean_ptr_addr(v_newBody_5497_);
v___x_5508_ = lean_usize_dec_eq(v___x_5506_, v___x_5507_);
if (v___x_5508_ == 0)
{
lean_object* v___x_5509_; 
lean_inc(v_binderName_5498_);
lean_dec_ref_known(v_e_5495_, 3);
v___x_5509_ = l_Lean_Expr_forallE___override(v_binderName_5498_, v_newDomain_5496_, v_newBody_5497_, v_binderInfo_5501_);
return v___x_5509_;
}
else
{
uint8_t v___x_5510_; 
v___x_5510_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5501_, v_binderInfo_5501_);
if (v___x_5510_ == 0)
{
lean_object* v___x_5511_; 
lean_inc(v_binderName_5498_);
lean_dec_ref_known(v_e_5495_, 3);
v___x_5511_ = l_Lean_Expr_forallE___override(v_binderName_5498_, v_newDomain_5496_, v_newBody_5497_, v_binderInfo_5501_);
return v___x_5511_;
}
else
{
lean_dec_ref(v_newBody_5497_);
lean_dec_ref(v_newDomain_5496_);
return v_e_5495_;
}
}
}
}
else
{
lean_object* v___x_5512_; lean_object* v___x_5513_; lean_object* v___x_5514_; 
lean_dec_ref(v_newBody_5497_);
lean_dec_ref(v_newDomain_5496_);
lean_dec_ref(v_e_5495_);
v___x_5512_ = l_Lean_instInhabitedExpr;
v___x_5513_ = lean_obj_once(&l_Lean_Expr_updateForallE_x21___closed__1, &l_Lean_Expr_updateForallE_x21___closed__1_once, _init_l_Lean_Expr_updateForallE_x21___closed__1);
v___x_5514_ = l_panic___redArg(v___x_5512_, v___x_5513_);
return v___x_5514_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5517_; lean_object* v___x_5518_; lean_object* v___x_5519_; lean_object* v___x_5520_; lean_object* v___x_5521_; lean_object* v___x_5522_; 
v___x_5517_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__1));
v___x_5518_ = lean_unsigned_to_nat(19u);
v___x_5519_ = lean_unsigned_to_nat(2052u);
v___x_5520_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__0));
v___x_5521_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5522_ = l_mkPanicMessageWithDecl(v___x_5521_, v___x_5520_, v___x_5519_, v___x_5518_, v___x_5517_);
return v___x_5522_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl(lean_object* v_e_5523_, uint8_t v_newBinfo_5524_, lean_object* v_newDomain_5525_, lean_object* v_newBody_5526_){
_start:
{
if (lean_ptr_tag(v_e_5523_) == 6)
{
lean_object* v_binderName_5527_; lean_object* v_binderType_5528_; lean_object* v_body_5529_; uint8_t v_binderInfo_5530_; size_t v___x_5531_; size_t v___x_5532_; uint8_t v___x_5533_; 
v_binderName_5527_ = lean_ctor_get(v_e_5523_, 0);
v_binderType_5528_ = lean_ctor_get(v_e_5523_, 1);
v_body_5529_ = lean_ctor_get(v_e_5523_, 2);
v_binderInfo_5530_ = lean_ctor_get_uint8(v_e_5523_, sizeof(void*)*3 + 8);
v___x_5531_ = lean_ptr_addr(v_binderType_5528_);
v___x_5532_ = lean_ptr_addr(v_newDomain_5525_);
v___x_5533_ = lean_usize_dec_eq(v___x_5531_, v___x_5532_);
if (v___x_5533_ == 0)
{
lean_object* v___x_5534_; 
lean_inc(v_binderName_5527_);
lean_dec_ref_known(v_e_5523_, 3);
v___x_5534_ = l_Lean_Expr_lam___override(v_binderName_5527_, v_newDomain_5525_, v_newBody_5526_, v_newBinfo_5524_);
return v___x_5534_;
}
else
{
size_t v___x_5535_; size_t v___x_5536_; uint8_t v___x_5537_; 
v___x_5535_ = lean_ptr_addr(v_body_5529_);
v___x_5536_ = lean_ptr_addr(v_newBody_5526_);
v___x_5537_ = lean_usize_dec_eq(v___x_5535_, v___x_5536_);
if (v___x_5537_ == 0)
{
lean_object* v___x_5538_; 
lean_inc(v_binderName_5527_);
lean_dec_ref_known(v_e_5523_, 3);
v___x_5538_ = l_Lean_Expr_lam___override(v_binderName_5527_, v_newDomain_5525_, v_newBody_5526_, v_newBinfo_5524_);
return v___x_5538_;
}
else
{
uint8_t v___x_5539_; 
v___x_5539_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5530_, v_newBinfo_5524_);
if (v___x_5539_ == 0)
{
lean_object* v___x_5540_; 
lean_inc(v_binderName_5527_);
lean_dec_ref_known(v_e_5523_, 3);
v___x_5540_ = l_Lean_Expr_lam___override(v_binderName_5527_, v_newDomain_5525_, v_newBody_5526_, v_newBinfo_5524_);
return v___x_5540_;
}
else
{
lean_dec_ref(v_newBody_5526_);
lean_dec_ref(v_newDomain_5525_);
return v_e_5523_;
}
}
}
}
else
{
lean_object* v___x_5541_; lean_object* v___x_5542_; lean_object* v___x_5543_; 
lean_dec_ref(v_newBody_5526_);
lean_dec_ref(v_newDomain_5525_);
lean_dec_ref(v_e_5523_);
v___x_5541_ = l_Lean_instInhabitedExpr;
v___x_5542_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2);
v___x_5543_ = l_panic___redArg(v___x_5541_, v___x_5542_);
return v___x_5543_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___boxed(lean_object* v_e_5544_, lean_object* v_newBinfo_5545_, lean_object* v_newDomain_5546_, lean_object* v_newBody_5547_){
_start:
{
uint8_t v_newBinfo_boxed_5548_; lean_object* v_res_5549_; 
v_newBinfo_boxed_5548_ = lean_unbox(v_newBinfo_5545_);
v_res_5549_ = l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl(v_e_5544_, v_newBinfo_boxed_5548_, v_newDomain_5546_, v_newBody_5547_);
return v_res_5549_;
}
}
static lean_object* _init_l_Lean_Expr_updateLambdaE_x21___closed__1(void){
_start:
{
lean_object* v___x_5551_; lean_object* v___x_5552_; lean_object* v___x_5553_; lean_object* v___x_5554_; lean_object* v___x_5555_; lean_object* v___x_5556_; 
v___x_5551_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__1));
v___x_5552_ = lean_unsigned_to_nat(20u);
v___x_5553_ = lean_unsigned_to_nat(2063u);
v___x_5554_ = ((lean_object*)(l_Lean_Expr_updateLambdaE_x21___closed__0));
v___x_5555_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5556_ = l_mkPanicMessageWithDecl(v___x_5555_, v___x_5554_, v___x_5553_, v___x_5552_, v___x_5551_);
return v___x_5556_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateLambdaE_x21(lean_object* v_e_5557_, lean_object* v_newDomain_5558_, lean_object* v_newBody_5559_){
_start:
{
if (lean_ptr_tag(v_e_5557_) == 6)
{
lean_object* v_binderName_5560_; lean_object* v_binderType_5561_; lean_object* v_body_5562_; uint8_t v_binderInfo_5563_; size_t v___x_5564_; size_t v___x_5565_; uint8_t v___x_5566_; 
v_binderName_5560_ = lean_ctor_get(v_e_5557_, 0);
v_binderType_5561_ = lean_ctor_get(v_e_5557_, 1);
v_body_5562_ = lean_ctor_get(v_e_5557_, 2);
v_binderInfo_5563_ = lean_ctor_get_uint8(v_e_5557_, sizeof(void*)*3 + 8);
v___x_5564_ = lean_ptr_addr(v_binderType_5561_);
v___x_5565_ = lean_ptr_addr(v_newDomain_5558_);
v___x_5566_ = lean_usize_dec_eq(v___x_5564_, v___x_5565_);
if (v___x_5566_ == 0)
{
lean_object* v___x_5567_; 
lean_inc(v_binderName_5560_);
lean_dec_ref_known(v_e_5557_, 3);
v___x_5567_ = l_Lean_Expr_lam___override(v_binderName_5560_, v_newDomain_5558_, v_newBody_5559_, v_binderInfo_5563_);
return v___x_5567_;
}
else
{
size_t v___x_5568_; size_t v___x_5569_; uint8_t v___x_5570_; 
v___x_5568_ = lean_ptr_addr(v_body_5562_);
v___x_5569_ = lean_ptr_addr(v_newBody_5559_);
v___x_5570_ = lean_usize_dec_eq(v___x_5568_, v___x_5569_);
if (v___x_5570_ == 0)
{
lean_object* v___x_5571_; 
lean_inc(v_binderName_5560_);
lean_dec_ref_known(v_e_5557_, 3);
v___x_5571_ = l_Lean_Expr_lam___override(v_binderName_5560_, v_newDomain_5558_, v_newBody_5559_, v_binderInfo_5563_);
return v___x_5571_;
}
else
{
uint8_t v___x_5572_; 
v___x_5572_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5563_, v_binderInfo_5563_);
if (v___x_5572_ == 0)
{
lean_object* v___x_5573_; 
lean_inc(v_binderName_5560_);
lean_dec_ref_known(v_e_5557_, 3);
v___x_5573_ = l_Lean_Expr_lam___override(v_binderName_5560_, v_newDomain_5558_, v_newBody_5559_, v_binderInfo_5563_);
return v___x_5573_;
}
else
{
lean_dec_ref(v_newBody_5559_);
lean_dec_ref(v_newDomain_5558_);
return v_e_5557_;
}
}
}
}
else
{
lean_object* v___x_5574_; lean_object* v___x_5575_; lean_object* v___x_5576_; 
lean_dec_ref(v_newBody_5559_);
lean_dec_ref(v_newDomain_5558_);
lean_dec_ref(v_e_5557_);
v___x_5574_ = l_Lean_instInhabitedExpr;
v___x_5575_ = lean_obj_once(&l_Lean_Expr_updateLambdaE_x21___closed__1, &l_Lean_Expr_updateLambdaE_x21___closed__1_once, _init_l_Lean_Expr_updateLambdaE_x21___closed__1);
v___x_5576_ = l_panic___redArg(v___x_5574_, v___x_5575_);
return v___x_5576_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1(void){
_start:
{
lean_object* v___x_5578_; lean_object* v___x_5579_; lean_object* v___x_5580_; lean_object* v___x_5581_; lean_object* v___x_5582_; lean_object* v___x_5583_; 
v___x_5578_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_5579_ = lean_unsigned_to_nat(22u);
v___x_5580_ = lean_unsigned_to_nat(2072u);
v___x_5581_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__0));
v___x_5582_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5583_ = l_mkPanicMessageWithDecl(v___x_5582_, v___x_5581_, v___x_5580_, v___x_5579_, v___x_5578_);
return v___x_5583_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl(lean_object* v_e_5584_, lean_object* v_newType_5585_, lean_object* v_newVal_5586_, lean_object* v_newBody_5587_, uint8_t v_newNondep_5588_){
_start:
{
if (lean_ptr_tag(v_e_5584_) == 8)
{
lean_object* v_declName_5589_; lean_object* v_type_5590_; lean_object* v_value_5591_; lean_object* v_body_5592_; uint8_t v_nondep_5593_; size_t v___x_5594_; size_t v___x_5595_; uint8_t v___x_5596_; 
v_declName_5589_ = lean_ctor_get(v_e_5584_, 0);
v_type_5590_ = lean_ctor_get(v_e_5584_, 1);
v_value_5591_ = lean_ctor_get(v_e_5584_, 2);
v_body_5592_ = lean_ctor_get(v_e_5584_, 3);
v_nondep_5593_ = lean_ctor_get_uint8(v_e_5584_, sizeof(void*)*4 + 8);
v___x_5594_ = lean_ptr_addr(v_type_5590_);
v___x_5595_ = lean_ptr_addr(v_newType_5585_);
v___x_5596_ = lean_usize_dec_eq(v___x_5594_, v___x_5595_);
if (v___x_5596_ == 0)
{
lean_object* v___x_5597_; 
lean_inc(v_declName_5589_);
lean_dec_ref_known(v_e_5584_, 4);
v___x_5597_ = l_Lean_Expr_letE___override(v_declName_5589_, v_newType_5585_, v_newVal_5586_, v_newBody_5587_, v_newNondep_5588_);
return v___x_5597_;
}
else
{
size_t v___x_5598_; size_t v___x_5599_; uint8_t v___x_5600_; 
v___x_5598_ = lean_ptr_addr(v_value_5591_);
v___x_5599_ = lean_ptr_addr(v_newVal_5586_);
v___x_5600_ = lean_usize_dec_eq(v___x_5598_, v___x_5599_);
if (v___x_5600_ == 0)
{
lean_object* v___x_5601_; 
lean_inc(v_declName_5589_);
lean_dec_ref_known(v_e_5584_, 4);
v___x_5601_ = l_Lean_Expr_letE___override(v_declName_5589_, v_newType_5585_, v_newVal_5586_, v_newBody_5587_, v_newNondep_5588_);
return v___x_5601_;
}
else
{
size_t v___x_5602_; size_t v___x_5603_; uint8_t v___x_5604_; 
v___x_5602_ = lean_ptr_addr(v_body_5592_);
v___x_5603_ = lean_ptr_addr(v_newBody_5587_);
v___x_5604_ = lean_usize_dec_eq(v___x_5602_, v___x_5603_);
if (v___x_5604_ == 0)
{
lean_object* v___x_5605_; 
lean_inc(v_declName_5589_);
lean_dec_ref_known(v_e_5584_, 4);
v___x_5605_ = l_Lean_Expr_letE___override(v_declName_5589_, v_newType_5585_, v_newVal_5586_, v_newBody_5587_, v_newNondep_5588_);
return v___x_5605_;
}
else
{
if (v_newNondep_5588_ == 0)
{
if (v_nondep_5593_ == 0)
{
lean_dec_ref(v_newBody_5587_);
lean_dec_ref(v_newVal_5586_);
lean_dec_ref(v_newType_5585_);
return v_e_5584_;
}
else
{
lean_object* v___x_5606_; 
lean_inc(v_declName_5589_);
lean_dec_ref_known(v_e_5584_, 4);
v___x_5606_ = l_Lean_Expr_letE___override(v_declName_5589_, v_newType_5585_, v_newVal_5586_, v_newBody_5587_, v_newNondep_5588_);
return v___x_5606_;
}
}
else
{
if (v_nondep_5593_ == 0)
{
lean_object* v___x_5607_; 
lean_inc(v_declName_5589_);
lean_dec_ref_known(v_e_5584_, 4);
v___x_5607_ = l_Lean_Expr_letE___override(v_declName_5589_, v_newType_5585_, v_newVal_5586_, v_newBody_5587_, v_newNondep_5588_);
return v___x_5607_;
}
else
{
lean_dec_ref(v_newBody_5587_);
lean_dec_ref(v_newVal_5586_);
lean_dec_ref(v_newType_5585_);
return v_e_5584_;
}
}
}
}
}
}
else
{
lean_object* v___x_5608_; lean_object* v___x_5609_; lean_object* v___x_5610_; 
lean_dec_ref(v_newBody_5587_);
lean_dec_ref(v_newVal_5586_);
lean_dec_ref(v_newType_5585_);
lean_dec_ref(v_e_5584_);
v___x_5608_ = l_Lean_instInhabitedExpr;
v___x_5609_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1, &l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1);
v___x_5610_ = l_panic___redArg(v___x_5608_, v___x_5609_);
return v___x_5610_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___boxed(lean_object* v_e_5611_, lean_object* v_newType_5612_, lean_object* v_newVal_5613_, lean_object* v_newBody_5614_, lean_object* v_newNondep_5615_){
_start:
{
uint8_t v_newNondep_boxed_5616_; lean_object* v_res_5617_; 
v_newNondep_boxed_5616_ = lean_unbox(v_newNondep_5615_);
v_res_5617_ = l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl(v_e_5611_, v_newType_5612_, v_newVal_5613_, v_newBody_5614_, v_newNondep_boxed_5616_);
return v_res_5617_;
}
}
static lean_object* _init_l_Lean_Expr_updateLetE_x21___closed__1(void){
_start:
{
lean_object* v___x_5619_; lean_object* v___x_5620_; lean_object* v___x_5621_; lean_object* v___x_5622_; lean_object* v___x_5623_; lean_object* v___x_5624_; 
v___x_5619_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_5620_ = lean_unsigned_to_nat(27u);
v___x_5621_ = lean_unsigned_to_nat(2085u);
v___x_5622_ = ((lean_object*)(l_Lean_Expr_updateLetE_x21___closed__0));
v___x_5623_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5624_ = l_mkPanicMessageWithDecl(v___x_5623_, v___x_5622_, v___x_5621_, v___x_5620_, v___x_5619_);
return v___x_5624_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateLetE_x21(lean_object* v_e_5625_, lean_object* v_newType_5626_, lean_object* v_newVal_5627_, lean_object* v_newBody_5628_){
_start:
{
if (lean_ptr_tag(v_e_5625_) == 8)
{
lean_object* v_declName_5629_; lean_object* v_type_5630_; lean_object* v_value_5631_; lean_object* v_body_5632_; uint8_t v_nondep_5633_; size_t v___x_5634_; size_t v___x_5635_; uint8_t v___x_5636_; 
v_declName_5629_ = lean_ctor_get(v_e_5625_, 0);
v_type_5630_ = lean_ctor_get(v_e_5625_, 1);
v_value_5631_ = lean_ctor_get(v_e_5625_, 2);
v_body_5632_ = lean_ctor_get(v_e_5625_, 3);
v_nondep_5633_ = lean_ctor_get_uint8(v_e_5625_, sizeof(void*)*4 + 8);
v___x_5634_ = lean_ptr_addr(v_type_5630_);
v___x_5635_ = lean_ptr_addr(v_newType_5626_);
v___x_5636_ = lean_usize_dec_eq(v___x_5634_, v___x_5635_);
if (v___x_5636_ == 0)
{
lean_object* v___x_5637_; 
lean_inc(v_declName_5629_);
lean_dec_ref_known(v_e_5625_, 4);
v___x_5637_ = l_Lean_Expr_letE___override(v_declName_5629_, v_newType_5626_, v_newVal_5627_, v_newBody_5628_, v_nondep_5633_);
return v___x_5637_;
}
else
{
size_t v___x_5638_; size_t v___x_5639_; uint8_t v___x_5640_; 
v___x_5638_ = lean_ptr_addr(v_value_5631_);
v___x_5639_ = lean_ptr_addr(v_newVal_5627_);
v___x_5640_ = lean_usize_dec_eq(v___x_5638_, v___x_5639_);
if (v___x_5640_ == 0)
{
lean_object* v___x_5641_; 
lean_inc(v_declName_5629_);
lean_dec_ref_known(v_e_5625_, 4);
v___x_5641_ = l_Lean_Expr_letE___override(v_declName_5629_, v_newType_5626_, v_newVal_5627_, v_newBody_5628_, v_nondep_5633_);
return v___x_5641_;
}
else
{
size_t v___x_5642_; size_t v___x_5643_; uint8_t v___x_5644_; 
v___x_5642_ = lean_ptr_addr(v_body_5632_);
v___x_5643_ = lean_ptr_addr(v_newBody_5628_);
v___x_5644_ = lean_usize_dec_eq(v___x_5642_, v___x_5643_);
if (v___x_5644_ == 0)
{
lean_object* v___x_5645_; 
lean_inc(v_declName_5629_);
lean_dec_ref_known(v_e_5625_, 4);
v___x_5645_ = l_Lean_Expr_letE___override(v_declName_5629_, v_newType_5626_, v_newVal_5627_, v_newBody_5628_, v_nondep_5633_);
return v___x_5645_;
}
else
{
lean_dec_ref(v_newBody_5628_);
lean_dec_ref(v_newVal_5627_);
lean_dec_ref(v_newType_5626_);
return v_e_5625_;
}
}
}
}
else
{
lean_object* v___x_5646_; lean_object* v___x_5647_; lean_object* v___x_5648_; 
lean_dec_ref(v_newBody_5628_);
lean_dec_ref(v_newVal_5627_);
lean_dec_ref(v_newType_5626_);
lean_dec_ref(v_e_5625_);
v___x_5646_ = l_Lean_instInhabitedExpr;
v___x_5647_ = lean_obj_once(&l_Lean_Expr_updateLetE_x21___closed__1, &l_Lean_Expr_updateLetE_x21___closed__1_once, _init_l_Lean_Expr_updateLetE_x21___closed__1);
v___x_5648_ = l_panic___redArg(v___x_5646_, v___x_5647_);
return v___x_5648_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateFn(lean_object* v_x_5649_, lean_object* v_x_5650_){
_start:
{
if (lean_ptr_tag(v_x_5649_) == 5)
{
lean_object* v_fn_5651_; lean_object* v_arg_5652_; lean_object* v___x_5653_; size_t v___x_5654_; size_t v___x_5655_; uint8_t v___x_5656_; 
v_fn_5651_ = lean_ctor_get(v_x_5649_, 0);
v_arg_5652_ = lean_ctor_get(v_x_5649_, 1);
lean_inc_ref(v_fn_5651_);
v___x_5653_ = l_Lean_Expr_updateFn(v_fn_5651_, v_x_5650_);
v___x_5654_ = lean_ptr_addr(v_fn_5651_);
v___x_5655_ = lean_ptr_addr(v___x_5653_);
v___x_5656_ = lean_usize_dec_eq(v___x_5654_, v___x_5655_);
if (v___x_5656_ == 0)
{
lean_object* v___x_5657_; 
lean_inc_ref(v_arg_5652_);
lean_dec_ref_known(v_x_5649_, 2);
v___x_5657_ = l_Lean_Expr_app___override(v___x_5653_, v_arg_5652_);
return v___x_5657_;
}
else
{
size_t v___x_5658_; size_t v___x_5659_; uint8_t v___x_5660_; 
v___x_5658_ = lean_ptr_addr(v_arg_5652_);
v___x_5659_ = lean_ptr_addr(v_arg_5652_);
v___x_5660_ = lean_usize_dec_eq(v___x_5658_, v___x_5659_);
if (v___x_5660_ == 0)
{
lean_object* v___x_5661_; 
lean_inc_ref(v_arg_5652_);
lean_dec_ref_known(v_x_5649_, 2);
v___x_5661_ = l_Lean_Expr_app___override(v___x_5653_, v_arg_5652_);
return v___x_5661_;
}
else
{
lean_dec_ref(v___x_5653_);
return v_x_5649_;
}
}
}
else
{
lean_dec_ref(v_x_5649_);
lean_inc_ref(v_x_5650_);
return v_x_5650_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateFn___boxed(lean_object* v_x_5662_, lean_object* v_x_5663_){
_start:
{
lean_object* v_res_5664_; 
v_res_5664_ = l_Lean_Expr_updateFn(v_x_5662_, v_x_5663_);
lean_dec_ref(v_x_5663_);
return v_res_5664_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateAppN_go(lean_object* v_newFn_5665_, lean_object* v_newArgs_5666_, lean_object* v_a_5667_, lean_object* v_a_5668_){
_start:
{
lean_object* v_i_5670_; 
if (lean_ptr_tag(v_a_5667_) == 5)
{
lean_object* v_fn_5673_; lean_object* v_arg_5674_; lean_object* v_zero_5675_; uint8_t v_isZero_5676_; 
v_fn_5673_ = lean_ctor_get(v_a_5667_, 0);
v_arg_5674_ = lean_ctor_get(v_a_5667_, 1);
v_zero_5675_ = lean_unsigned_to_nat(0u);
v_isZero_5676_ = lean_nat_dec_eq(v_a_5668_, v_zero_5675_);
if (v_isZero_5676_ == 0)
{
lean_object* v___x_5677_; lean_object* v_one_5678_; lean_object* v_n_5679_; lean_object* v___x_5680_; lean_object* v___x_5681_; size_t v___x_5682_; size_t v___x_5683_; uint8_t v___x_5684_; 
v___x_5677_ = l_Lean_instInhabitedExpr;
v_one_5678_ = lean_unsigned_to_nat(1u);
v_n_5679_ = lean_nat_sub(v_a_5668_, v_one_5678_);
v___x_5680_ = l___private_Lean_Expr_0__Lean_Expr_updateAppN_go(v_newFn_5665_, v_newArgs_5666_, v_fn_5673_, v_n_5679_);
v___x_5681_ = lean_array_get_borrowed(v___x_5677_, v_newArgs_5666_, v_n_5679_);
lean_dec(v_n_5679_);
v___x_5682_ = lean_ptr_addr(v_fn_5673_);
v___x_5683_ = lean_ptr_addr(v___x_5680_);
v___x_5684_ = lean_usize_dec_eq(v___x_5682_, v___x_5683_);
if (v___x_5684_ == 0)
{
lean_object* v___x_5685_; 
lean_inc(v___x_5681_);
v___x_5685_ = l_Lean_Expr_app___override(v___x_5680_, v___x_5681_);
return v___x_5685_;
}
else
{
size_t v___x_5686_; size_t v___x_5687_; uint8_t v___x_5688_; 
v___x_5686_ = lean_ptr_addr(v_arg_5674_);
v___x_5687_ = lean_ptr_addr(v___x_5681_);
v___x_5688_ = lean_usize_dec_eq(v___x_5686_, v___x_5687_);
if (v___x_5688_ == 0)
{
lean_object* v___x_5689_; 
lean_inc(v___x_5681_);
v___x_5689_ = l_Lean_Expr_app___override(v___x_5680_, v___x_5681_);
return v___x_5689_;
}
else
{
lean_dec_ref(v___x_5680_);
lean_inc_ref(v_a_5667_);
return v_a_5667_;
}
}
}
else
{
v_i_5670_ = v_a_5668_;
goto v___jp_5669_;
}
}
else
{
v_i_5670_ = v_a_5668_;
goto v___jp_5669_;
}
v___jp_5669_:
{
lean_object* v___x_5671_; lean_object* v___x_5672_; 
v___x_5671_ = lean_unsigned_to_nat(0u);
v___x_5672_ = l___private_Lean_Expr_0__Lean_mkAppRangeAux(v_i_5670_, v_newArgs_5666_, v___x_5671_, v_newFn_5665_);
return v___x_5672_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateAppN_go___boxed(lean_object* v_newFn_5690_, lean_object* v_newArgs_5691_, lean_object* v_a_5692_, lean_object* v_a_5693_){
_start:
{
lean_object* v_res_5694_; 
v_res_5694_ = l___private_Lean_Expr_0__Lean_Expr_updateAppN_go(v_newFn_5690_, v_newArgs_5691_, v_a_5692_, v_a_5693_);
lean_dec(v_a_5693_);
lean_dec_ref(v_a_5692_);
lean_dec_ref(v_newArgs_5691_);
return v_res_5694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateAppN(lean_object* v_e_5695_, lean_object* v_newFn_5696_, lean_object* v_newArgs_5697_){
_start:
{
lean_object* v___x_5698_; lean_object* v___x_5699_; 
v___x_5698_ = lean_array_get_size(v_newArgs_5697_);
v___x_5699_ = l___private_Lean_Expr_0__Lean_Expr_updateAppN_go(v_newFn_5696_, v_newArgs_5697_, v_e_5695_, v___x_5698_);
return v___x_5699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateAppN___boxed(lean_object* v_e_5700_, lean_object* v_newFn_5701_, lean_object* v_newArgs_5702_){
_start:
{
lean_object* v_res_5703_; 
v_res_5703_ = l_Lean_Expr_updateAppN(v_e_5700_, v_newFn_5701_, v_newArgs_5702_);
lean_dec_ref(v_newArgs_5702_);
lean_dec_ref(v_e_5700_);
return v_res_5703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg___lam__0(lean_object* v_e_5704_, lean_object* v_toPure_5705_, lean_object* v_____x_5706_){
_start:
{
lean_object* v_fst_5707_; lean_object* v_snd_5708_; lean_object* v___x_5709_; lean_object* v___x_5710_; 
v_fst_5707_ = lean_ctor_get(v_____x_5706_, 0);
lean_inc(v_fst_5707_);
v_snd_5708_ = lean_ctor_get(v_____x_5706_, 1);
lean_inc(v_snd_5708_);
lean_dec_ref(v_____x_5706_);
v___x_5709_ = l_Lean_Expr_updateAppN(v_e_5704_, v_fst_5707_, v_snd_5708_);
lean_dec(v_snd_5708_);
v___x_5710_ = lean_apply_2(v_toPure_5705_, lean_box(0), v___x_5709_);
return v___x_5710_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg___lam__0___boxed(lean_object* v_e_5711_, lean_object* v_toPure_5712_, lean_object* v_____x_5713_){
_start:
{
lean_object* v_res_5714_; 
v_res_5714_ = l_Lean_Expr_mapAppN___redArg___lam__0(v_e_5711_, v_toPure_5712_, v_____x_5713_);
lean_dec_ref(v_e_5711_);
return v_res_5714_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg(lean_object* v_inst_5715_, lean_object* v_e_5716_, lean_object* v_k_5717_){
_start:
{
lean_object* v_toApplicative_5718_; lean_object* v_toBind_5719_; lean_object* v_toPure_5720_; lean_object* v___f_5721_; lean_object* v_f_5723_; lean_object* v_args_5724_; lean_object* v___x_5727_; uint8_t v___x_5728_; 
v_toApplicative_5718_ = lean_ctor_get(v_inst_5715_, 0);
lean_inc_ref(v_toApplicative_5718_);
v_toBind_5719_ = lean_ctor_get(v_inst_5715_, 1);
lean_inc(v_toBind_5719_);
lean_dec_ref(v_inst_5715_);
v_toPure_5720_ = lean_ctor_get(v_toApplicative_5718_, 1);
lean_inc(v_toPure_5720_);
lean_dec_ref(v_toApplicative_5718_);
lean_inc_ref(v_e_5716_);
v___f_5721_ = lean_alloc_closure((void*)(l_Lean_Expr_mapAppN___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_5721_, 0, v_e_5716_);
lean_closure_set(v___f_5721_, 1, v_toPure_5720_);
v___x_5727_ = l_Lean_Expr_getAppFn(v_e_5716_);
v___x_5728_ = l_Lean_Expr_isApp(v_e_5716_);
if (v___x_5728_ == 0)
{
lean_object* v___x_5729_; 
lean_dec_ref(v_e_5716_);
v___x_5729_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v_f_5723_ = v___x_5727_;
v_args_5724_ = v___x_5729_;
goto v___jp_5722_;
}
else
{
lean_object* v___x_5730_; lean_object* v___x_5731_; 
v___x_5730_ = l_Lean_Expr_getAppNumArgs(v_e_5716_);
v___x_5731_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_5730_, v_e_5716_);
lean_dec_ref(v_e_5716_);
lean_dec(v___x_5730_);
v_f_5723_ = v___x_5727_;
v_args_5724_ = v___x_5731_;
goto v___jp_5722_;
}
v___jp_5722_:
{
lean_object* v___x_5725_; lean_object* v___x_5726_; 
v___x_5725_ = lean_apply_2(v_k_5717_, v_f_5723_, v_args_5724_);
v___x_5726_ = lean_apply_4(v_toBind_5719_, lean_box(0), lean_box(0), v___x_5725_, v___f_5721_);
return v___x_5726_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN(lean_object* v_m_5732_, lean_object* v_inst_5733_, lean_object* v_e_5734_, lean_object* v_k_5735_){
_start:
{
lean_object* v_toApplicative_5736_; lean_object* v_toBind_5737_; lean_object* v_toPure_5738_; lean_object* v___f_5739_; lean_object* v_f_5741_; lean_object* v_args_5742_; lean_object* v___x_5745_; uint8_t v___x_5746_; 
v_toApplicative_5736_ = lean_ctor_get(v_inst_5733_, 0);
lean_inc_ref(v_toApplicative_5736_);
v_toBind_5737_ = lean_ctor_get(v_inst_5733_, 1);
lean_inc(v_toBind_5737_);
lean_dec_ref(v_inst_5733_);
v_toPure_5738_ = lean_ctor_get(v_toApplicative_5736_, 1);
lean_inc(v_toPure_5738_);
lean_dec_ref(v_toApplicative_5736_);
lean_inc_ref(v_e_5734_);
v___f_5739_ = lean_alloc_closure((void*)(l_Lean_Expr_mapAppN___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_5739_, 0, v_e_5734_);
lean_closure_set(v___f_5739_, 1, v_toPure_5738_);
v___x_5745_ = l_Lean_Expr_getAppFn(v_e_5734_);
v___x_5746_ = l_Lean_Expr_isApp(v_e_5734_);
if (v___x_5746_ == 0)
{
lean_object* v___x_5747_; 
lean_dec_ref(v_e_5734_);
v___x_5747_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v_f_5741_ = v___x_5745_;
v_args_5742_ = v___x_5747_;
goto v___jp_5740_;
}
else
{
lean_object* v___x_5748_; lean_object* v___x_5749_; 
v___x_5748_ = l_Lean_Expr_getAppNumArgs(v_e_5734_);
v___x_5749_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_5748_, v_e_5734_);
lean_dec_ref(v_e_5734_);
lean_dec(v___x_5748_);
v_f_5741_ = v___x_5745_;
v_args_5742_ = v___x_5749_;
goto v___jp_5740_;
}
v___jp_5740_:
{
lean_object* v___x_5743_; lean_object* v___x_5744_; 
v___x_5743_ = lean_apply_2(v_k_5735_, v_f_5741_, v_args_5742_);
v___x_5744_ = lean_apply_4(v_toBind_5737_, lean_box(0), lean_box(0), v___x_5743_, v___f_5739_);
return v___x_5744_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_eta(lean_object* v_e_5750_){
_start:
{
if (lean_ptr_tag(v_e_5750_) == 6)
{
lean_object* v_binderName_5751_; lean_object* v_binderType_5752_; lean_object* v_body_5753_; uint8_t v_binderInfo_5754_; lean_object* v_b_x27_5755_; 
v_binderName_5751_ = lean_ctor_get(v_e_5750_, 0);
v_binderType_5752_ = lean_ctor_get(v_e_5750_, 1);
v_body_5753_ = lean_ctor_get(v_e_5750_, 2);
v_binderInfo_5754_ = lean_ctor_get_uint8(v_e_5750_, sizeof(void*)*3 + 8);
lean_inc_ref(v_body_5753_);
v_b_x27_5755_ = l_Lean_Expr_eta(v_body_5753_);
if (lean_ptr_tag(v_b_x27_5755_) == 5)
{
lean_object* v_arg_5767_; 
v_arg_5767_ = lean_ctor_get(v_b_x27_5755_, 1);
if (lean_ptr_tag(v_arg_5767_) == 0)
{
lean_object* v_fn_5768_; lean_object* v_deBruijnIndex_5769_; lean_object* v___x_5770_; uint8_t v___x_5771_; 
v_fn_5768_ = lean_ctor_get(v_b_x27_5755_, 0);
v_deBruijnIndex_5769_ = lean_ctor_get(v_arg_5767_, 0);
v___x_5770_ = lean_unsigned_to_nat(0u);
v___x_5771_ = lean_nat_dec_eq(v_deBruijnIndex_5769_, v___x_5770_);
if (v___x_5771_ == 0)
{
goto v___jp_5756_;
}
else
{
uint8_t v___x_5772_; 
v___x_5772_ = lean_expr_has_loose_bvar(v_fn_5768_, v___x_5770_);
if (v___x_5772_ == 0)
{
lean_object* v___x_5773_; lean_object* v___x_5774_; 
lean_inc_ref(v_fn_5768_);
lean_dec_ref_known(v_b_x27_5755_, 2);
lean_dec_ref_known(v_e_5750_, 3);
v___x_5773_ = lean_unsigned_to_nat(1u);
v___x_5774_ = lean_expr_lower_loose_bvars(v_fn_5768_, v___x_5773_, v___x_5773_);
lean_dec_ref(v_fn_5768_);
return v___x_5774_;
}
else
{
size_t v___x_5775_; size_t v___x_5776_; uint8_t v___x_5777_; 
v___x_5775_ = lean_ptr_addr(v_binderType_5752_);
v___x_5776_ = lean_ptr_addr(v_binderType_5752_);
v___x_5777_ = lean_usize_dec_eq(v___x_5775_, v___x_5776_);
if (v___x_5777_ == 0)
{
lean_object* v___x_5778_; 
lean_inc_ref(v_binderType_5752_);
lean_inc(v_binderName_5751_);
lean_dec_ref_known(v_e_5750_, 3);
v___x_5778_ = l_Lean_Expr_lam___override(v_binderName_5751_, v_binderType_5752_, v_b_x27_5755_, v_binderInfo_5754_);
return v___x_5778_;
}
else
{
size_t v___x_5779_; size_t v___x_5780_; uint8_t v___x_5781_; 
v___x_5779_ = lean_ptr_addr(v_body_5753_);
v___x_5780_ = lean_ptr_addr(v_b_x27_5755_);
v___x_5781_ = lean_usize_dec_eq(v___x_5779_, v___x_5780_);
if (v___x_5781_ == 0)
{
lean_object* v___x_5782_; 
lean_inc_ref(v_binderType_5752_);
lean_inc(v_binderName_5751_);
lean_dec_ref_known(v_e_5750_, 3);
v___x_5782_ = l_Lean_Expr_lam___override(v_binderName_5751_, v_binderType_5752_, v_b_x27_5755_, v_binderInfo_5754_);
return v___x_5782_;
}
else
{
uint8_t v___x_5783_; 
v___x_5783_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5754_, v_binderInfo_5754_);
if (v___x_5783_ == 0)
{
lean_object* v___x_5784_; 
lean_inc_ref(v_binderType_5752_);
lean_inc(v_binderName_5751_);
lean_dec_ref_known(v_e_5750_, 3);
v___x_5784_ = l_Lean_Expr_lam___override(v_binderName_5751_, v_binderType_5752_, v_b_x27_5755_, v_binderInfo_5754_);
return v___x_5784_;
}
else
{
lean_dec_ref_known(v_b_x27_5755_, 2);
return v_e_5750_;
}
}
}
}
}
}
else
{
goto v___jp_5756_;
}
}
else
{
goto v___jp_5756_;
}
v___jp_5756_:
{
size_t v___x_5757_; size_t v___x_5758_; uint8_t v___x_5759_; 
v___x_5757_ = lean_ptr_addr(v_binderType_5752_);
v___x_5758_ = lean_ptr_addr(v_binderType_5752_);
v___x_5759_ = lean_usize_dec_eq(v___x_5757_, v___x_5758_);
if (v___x_5759_ == 0)
{
lean_object* v___x_5760_; 
lean_inc_ref(v_binderType_5752_);
lean_inc(v_binderName_5751_);
lean_dec_ref_known(v_e_5750_, 3);
v___x_5760_ = l_Lean_Expr_lam___override(v_binderName_5751_, v_binderType_5752_, v_b_x27_5755_, v_binderInfo_5754_);
return v___x_5760_;
}
else
{
size_t v___x_5761_; size_t v___x_5762_; uint8_t v___x_5763_; 
v___x_5761_ = lean_ptr_addr(v_body_5753_);
v___x_5762_ = lean_ptr_addr(v_b_x27_5755_);
v___x_5763_ = lean_usize_dec_eq(v___x_5761_, v___x_5762_);
if (v___x_5763_ == 0)
{
lean_object* v___x_5764_; 
lean_inc_ref(v_binderType_5752_);
lean_inc(v_binderName_5751_);
lean_dec_ref_known(v_e_5750_, 3);
v___x_5764_ = l_Lean_Expr_lam___override(v_binderName_5751_, v_binderType_5752_, v_b_x27_5755_, v_binderInfo_5754_);
return v___x_5764_;
}
else
{
uint8_t v___x_5765_; 
v___x_5765_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5754_, v_binderInfo_5754_);
if (v___x_5765_ == 0)
{
lean_object* v___x_5766_; 
lean_inc_ref(v_binderType_5752_);
lean_inc(v_binderName_5751_);
lean_dec_ref_known(v_e_5750_, 3);
v___x_5766_ = l_Lean_Expr_lam___override(v_binderName_5751_, v_binderType_5752_, v_b_x27_5755_, v_binderInfo_5754_);
return v___x_5766_;
}
else
{
lean_dec_ref(v_b_x27_5755_);
return v_e_5750_;
}
}
}
}
}
else
{
return v_e_5750_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setOption___redArg(lean_object* v_e_5785_, lean_object* v_optionName_5786_, lean_object* v_inst_5787_, lean_object* v_val_5788_){
_start:
{
lean_object* v_toDataValue_5789_; lean_object* v___x_5790_; lean_object* v___x_5791_; lean_object* v___x_5792_; lean_object* v___x_5793_; 
v_toDataValue_5789_ = lean_ctor_get(v_inst_5787_, 0);
lean_inc_ref(v_toDataValue_5789_);
lean_dec_ref(v_inst_5787_);
v___x_5790_ = lean_box(0);
v___x_5791_ = lean_apply_1(v_toDataValue_5789_, v_val_5788_);
v___x_5792_ = l_Lean_KVMap_insert(v___x_5790_, v_optionName_5786_, v___x_5791_);
v___x_5793_ = l_Lean_Expr_mdata___override(v___x_5792_, v_e_5785_);
return v___x_5793_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setOption(lean_object* v_00_u03b1_5794_, lean_object* v_e_5795_, lean_object* v_optionName_5796_, lean_object* v_inst_5797_, lean_object* v_val_5798_){
_start:
{
lean_object* v___x_5799_; 
v___x_5799_ = l_Lean_Expr_setOption___redArg(v_e_5795_, v_optionName_5796_, v_inst_5797_, v_val_5798_);
return v___x_5799_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(lean_object* v_e_5800_, lean_object* v_optionName_5801_, uint8_t v_val_5802_){
_start:
{
lean_object* v___x_5803_; lean_object* v___x_5804_; lean_object* v___x_5805_; lean_object* v___x_5806_; 
v___x_5803_ = lean_box(0);
v___x_5804_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_5804_, 0, v_val_5802_);
v___x_5805_ = l_Lean_KVMap_insert(v___x_5803_, v_optionName_5801_, v___x_5804_);
v___x_5806_ = l_Lean_Expr_mdata___override(v___x_5805_, v_e_5800_);
return v___x_5806_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0___boxed(lean_object* v_e_5807_, lean_object* v_optionName_5808_, lean_object* v_val_5809_){
_start:
{
uint8_t v_val_boxed_5810_; lean_object* v_res_5811_; 
v_val_boxed_5810_ = lean_unbox(v_val_5809_);
v_res_5811_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5807_, v_optionName_5808_, v_val_boxed_5810_);
return v_res_5811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPExplicit(lean_object* v_e_5817_, uint8_t v_flag_5818_){
_start:
{
lean_object* v___x_5819_; lean_object* v___x_5820_; 
v___x_5819_ = ((lean_object*)(l_Lean_Expr_setPPExplicit___closed__2));
v___x_5820_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5817_, v___x_5819_, v_flag_5818_);
return v___x_5820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPExplicit___boxed(lean_object* v_e_5821_, lean_object* v_flag_5822_){
_start:
{
uint8_t v_flag_boxed_5823_; lean_object* v_res_5824_; 
v_flag_boxed_5823_ = lean_unbox(v_flag_5822_);
v_res_5824_ = l_Lean_Expr_setPPExplicit(v_e_5821_, v_flag_boxed_5823_);
return v_res_5824_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPUniverses(lean_object* v_e_5829_, uint8_t v_flag_5830_){
_start:
{
lean_object* v___x_5831_; lean_object* v___x_5832_; 
v___x_5831_ = ((lean_object*)(l_Lean_Expr_setPPUniverses___closed__1));
v___x_5832_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5829_, v___x_5831_, v_flag_5830_);
return v___x_5832_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPUniverses___boxed(lean_object* v_e_5833_, lean_object* v_flag_5834_){
_start:
{
uint8_t v_flag_boxed_5835_; lean_object* v_res_5836_; 
v_flag_boxed_5835_ = lean_unbox(v_flag_5834_);
v_res_5836_ = l_Lean_Expr_setPPUniverses(v_e_5833_, v_flag_boxed_5835_);
return v_res_5836_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPPiBinderTypes(lean_object* v_e_5841_, uint8_t v_flag_5842_){
_start:
{
lean_object* v___x_5843_; lean_object* v___x_5844_; 
v___x_5843_ = ((lean_object*)(l_Lean_Expr_setPPPiBinderTypes___closed__1));
v___x_5844_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5841_, v___x_5843_, v_flag_5842_);
return v___x_5844_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPPiBinderTypes___boxed(lean_object* v_e_5845_, lean_object* v_flag_5846_){
_start:
{
uint8_t v_flag_boxed_5847_; lean_object* v_res_5848_; 
v_flag_boxed_5847_ = lean_unbox(v_flag_5846_);
v_res_5848_ = l_Lean_Expr_setPPPiBinderTypes(v_e_5845_, v_flag_boxed_5847_);
return v_res_5848_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPFunBinderTypes(lean_object* v_e_5853_, uint8_t v_flag_5854_){
_start:
{
lean_object* v___x_5855_; lean_object* v___x_5856_; 
v___x_5855_ = ((lean_object*)(l_Lean_Expr_setPPFunBinderTypes___closed__1));
v___x_5856_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5853_, v___x_5855_, v_flag_5854_);
return v___x_5856_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPFunBinderTypes___boxed(lean_object* v_e_5857_, lean_object* v_flag_5858_){
_start:
{
uint8_t v_flag_boxed_5859_; lean_object* v_res_5860_; 
v_flag_boxed_5859_ = lean_unbox(v_flag_5858_);
v_res_5860_ = l_Lean_Expr_setPPFunBinderTypes(v_e_5857_, v_flag_boxed_5859_);
return v_res_5860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPNumericTypes(lean_object* v_e_5865_, uint8_t v_flag_5866_){
_start:
{
lean_object* v___x_5867_; lean_object* v___x_5868_; 
v___x_5867_ = ((lean_object*)(l_Lean_Expr_setPPNumericTypes___closed__1));
v___x_5868_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5865_, v___x_5867_, v_flag_5866_);
return v___x_5868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPNumericTypes___boxed(lean_object* v_e_5869_, lean_object* v_flag_5870_){
_start:
{
uint8_t v_flag_boxed_5871_; lean_object* v_res_5872_; 
v_flag_boxed_5871_ = lean_unbox(v_flag_5870_);
v_res_5872_ = l_Lean_Expr_setPPNumericTypes(v_e_5869_, v_flag_boxed_5871_);
return v_res_5872_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0(size_t v_sz_5873_, size_t v_i_5874_, lean_object* v_bs_5875_){
_start:
{
uint8_t v___x_5876_; 
v___x_5876_ = lean_usize_dec_lt(v_i_5874_, v_sz_5873_);
if (v___x_5876_ == 0)
{
return v_bs_5875_;
}
else
{
uint8_t v___x_5877_; lean_object* v_v_5878_; lean_object* v___x_5879_; lean_object* v_bs_x27_5880_; lean_object* v___x_5881_; size_t v___x_5882_; size_t v___x_5883_; lean_object* v___x_5884_; 
v___x_5877_ = 0;
v_v_5878_ = lean_array_uget(v_bs_5875_, v_i_5874_);
v___x_5879_ = lean_unsigned_to_nat(0u);
v_bs_x27_5880_ = lean_array_uset(v_bs_5875_, v_i_5874_, v___x_5879_);
v___x_5881_ = l_Lean_Expr_setPPExplicit(v_v_5878_, v___x_5877_);
v___x_5882_ = ((size_t)1ULL);
v___x_5883_ = lean_usize_add(v_i_5874_, v___x_5882_);
v___x_5884_ = lean_array_uset(v_bs_x27_5880_, v_i_5874_, v___x_5881_);
v_i_5874_ = v___x_5883_;
v_bs_5875_ = v___x_5884_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0___boxed(lean_object* v_sz_5886_, lean_object* v_i_5887_, lean_object* v_bs_5888_){
_start:
{
size_t v_sz_boxed_5889_; size_t v_i_boxed_5890_; lean_object* v_res_5891_; 
v_sz_boxed_5889_ = lean_unbox_usize(v_sz_5886_);
lean_dec(v_sz_5886_);
v_i_boxed_5890_ = lean_unbox_usize(v_i_5887_);
lean_dec(v_i_5887_);
v_res_5891_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0(v_sz_boxed_5889_, v_i_boxed_5890_, v_bs_5888_);
return v_res_5891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicit(lean_object* v_e_5892_){
_start:
{
if (lean_ptr_tag(v_e_5892_) == 5)
{
lean_object* v___x_5893_; uint8_t v___x_5894_; lean_object* v_f_5895_; lean_object* v___y_5897_; uint8_t v___x_5904_; 
v___x_5893_ = l_Lean_Expr_getAppFn(v_e_5892_);
v___x_5894_ = 0;
v_f_5895_ = l_Lean_Expr_setPPExplicit(v___x_5893_, v___x_5894_);
v___x_5904_ = l_Lean_Expr_isApp(v_e_5892_);
if (v___x_5904_ == 0)
{
lean_object* v___x_5905_; 
v___x_5905_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v___y_5897_ = v___x_5905_;
goto v___jp_5896_;
}
else
{
lean_object* v___x_5906_; lean_object* v___x_5907_; 
v___x_5906_ = l_Lean_Expr_getAppNumArgs(v_e_5892_);
v___x_5907_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_5906_, v_e_5892_);
lean_dec(v___x_5906_);
v___y_5897_ = v___x_5907_;
goto v___jp_5896_;
}
v___jp_5896_:
{
size_t v_sz_5898_; size_t v___x_5899_; lean_object* v_args_5900_; lean_object* v___x_5901_; uint8_t v___x_5902_; lean_object* v___x_5903_; 
v_sz_5898_ = lean_array_size(v___y_5897_);
v___x_5899_ = ((size_t)0ULL);
v_args_5900_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0(v_sz_5898_, v___x_5899_, v___y_5897_);
v___x_5901_ = l_Lean_mkAppN(v_f_5895_, v_args_5900_);
lean_dec_ref(v_args_5900_);
v___x_5902_ = 1;
v___x_5903_ = l_Lean_Expr_setPPExplicit(v___x_5901_, v___x_5902_);
return v___x_5903_;
}
}
else
{
lean_inc_ref(v_e_5892_);
return v_e_5892_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicit___boxed(lean_object* v_e_5908_){
_start:
{
lean_object* v_res_5909_; 
v_res_5909_ = l_Lean_Expr_setAppPPExplicit(v_e_5908_);
lean_dec_ref(v_e_5908_);
return v_res_5909_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0(size_t v_sz_5910_, size_t v_i_5911_, lean_object* v_bs_5912_){
_start:
{
uint8_t v___x_5913_; 
v___x_5913_ = lean_usize_dec_lt(v_i_5911_, v_sz_5910_);
if (v___x_5913_ == 0)
{
return v_bs_5912_;
}
else
{
lean_object* v_v_5914_; lean_object* v___x_5915_; lean_object* v_bs_x27_5916_; lean_object* v___y_5918_; uint8_t v___x_5923_; 
v_v_5914_ = lean_array_uget(v_bs_5912_, v_i_5911_);
v___x_5915_ = lean_unsigned_to_nat(0u);
v_bs_x27_5916_ = lean_array_uset(v_bs_5912_, v_i_5911_, v___x_5915_);
v___x_5923_ = l_Lean_Expr_hasMVar(v_v_5914_);
if (v___x_5923_ == 0)
{
lean_object* v___x_5924_; 
v___x_5924_ = l_Lean_Expr_setPPExplicit(v_v_5914_, v___x_5923_);
v___y_5918_ = v___x_5924_;
goto v___jp_5917_;
}
else
{
v___y_5918_ = v_v_5914_;
goto v___jp_5917_;
}
v___jp_5917_:
{
size_t v___x_5919_; size_t v___x_5920_; lean_object* v___x_5921_; 
v___x_5919_ = ((size_t)1ULL);
v___x_5920_ = lean_usize_add(v_i_5911_, v___x_5919_);
v___x_5921_ = lean_array_uset(v_bs_x27_5916_, v_i_5911_, v___y_5918_);
v_i_5911_ = v___x_5920_;
v_bs_5912_ = v___x_5921_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0___boxed(lean_object* v_sz_5925_, lean_object* v_i_5926_, lean_object* v_bs_5927_){
_start:
{
size_t v_sz_boxed_5928_; size_t v_i_boxed_5929_; lean_object* v_res_5930_; 
v_sz_boxed_5928_ = lean_unbox_usize(v_sz_5925_);
lean_dec(v_sz_5925_);
v_i_boxed_5929_ = lean_unbox_usize(v_i_5926_);
lean_dec(v_i_5926_);
v_res_5930_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0(v_sz_boxed_5928_, v_i_boxed_5929_, v_bs_5927_);
return v_res_5930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicitForExposingMVars(lean_object* v_e_5931_){
_start:
{
if (lean_ptr_tag(v_e_5931_) == 5)
{
lean_object* v___x_5932_; uint8_t v___x_5933_; lean_object* v_f_5934_; lean_object* v___y_5936_; uint8_t v___x_5943_; 
v___x_5932_ = l_Lean_Expr_getAppFn(v_e_5931_);
v___x_5933_ = 0;
v_f_5934_ = l_Lean_Expr_setPPExplicit(v___x_5932_, v___x_5933_);
v___x_5943_ = l_Lean_Expr_isApp(v_e_5931_);
if (v___x_5943_ == 0)
{
lean_object* v___x_5944_; 
v___x_5944_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v___y_5936_ = v___x_5944_;
goto v___jp_5935_;
}
else
{
lean_object* v___x_5945_; lean_object* v___x_5946_; 
v___x_5945_ = l_Lean_Expr_getAppNumArgs(v_e_5931_);
v___x_5946_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_5945_, v_e_5931_);
lean_dec(v___x_5945_);
v___y_5936_ = v___x_5946_;
goto v___jp_5935_;
}
v___jp_5935_:
{
size_t v_sz_5937_; size_t v___x_5938_; lean_object* v_args_5939_; lean_object* v___x_5940_; uint8_t v___x_5941_; lean_object* v___x_5942_; 
v_sz_5937_ = lean_array_size(v___y_5936_);
v___x_5938_ = ((size_t)0ULL);
v_args_5939_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0(v_sz_5937_, v___x_5938_, v___y_5936_);
v___x_5940_ = l_Lean_mkAppN(v_f_5934_, v_args_5939_);
lean_dec_ref(v_args_5939_);
v___x_5941_ = 1;
v___x_5942_ = l_Lean_Expr_setPPExplicit(v___x_5940_, v___x_5941_);
return v___x_5942_;
}
}
else
{
lean_inc_ref(v_e_5931_);
return v_e_5931_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicitForExposingMVars___boxed(lean_object* v_e_5947_){
_start:
{
lean_object* v_res_5948_; 
v_res_5948_ = l_Lean_Expr_setAppPPExplicitForExposingMVars(v_e_5947_);
lean_dec_ref(v_e_5947_);
return v_res_5948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__0(lean_object* v_f_5949_, lean_object* v_body_5950_, lean_object* v_x_5951_){
_start:
{
lean_object* v___x_5952_; 
v___x_5952_ = lean_apply_1(v_f_5949_, v_body_5950_);
return v___x_5952_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__1(lean_object* v_f_5953_, lean_object* v_binderType_5954_, lean_object* v_x_5955_){
_start:
{
lean_object* v___x_5956_; 
v___x_5956_ = lean_apply_1(v_f_5953_, v_binderType_5954_);
return v___x_5956_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__5(lean_object* v_f_5957_, lean_object* v_value_5958_, lean_object* v_x_5959_){
_start:
{
lean_object* v___x_5960_; 
v___x_5960_ = lean_apply_1(v_f_5957_, v_value_5958_);
return v___x_5960_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__2(lean_object* v_f_5961_, lean_object* v_type_5962_, lean_object* v_x_5963_){
_start:
{
lean_object* v___x_5964_; 
v___x_5964_ = lean_apply_1(v_f_5961_, v_type_5962_);
return v___x_5964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__3(lean_object* v_f_5965_, lean_object* v_arg_5966_, lean_object* v_x_5967_){
_start:
{
lean_object* v___x_5968_; 
v___x_5968_ = lean_apply_1(v_f_5965_, v_arg_5966_);
return v___x_5968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__4(lean_object* v_f_5969_, lean_object* v_fn_5970_, lean_object* v_x_5971_){
_start:
{
lean_object* v___x_5972_; 
v___x_5972_ = lean_apply_1(v_f_5969_, v_fn_5970_);
return v___x_5972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg(lean_object* v_inst_5973_, lean_object* v_f_5974_, lean_object* v_x_5975_){
_start:
{
switch(lean_ptr_tag(v_x_5975_))
{
case 7:
{
lean_object* v_toPure_5976_; lean_object* v_toSeq_5977_; lean_object* v_binderType_5978_; lean_object* v_body_5979_; lean_object* v___f_5980_; lean_object* v___f_5981_; lean_object* v___x_5982_; lean_object* v___x_5983_; lean_object* v___x_5984_; lean_object* v___x_5985_; 
v_toPure_5976_ = lean_ctor_get(v_inst_5973_, 1);
lean_inc(v_toPure_5976_);
v_toSeq_5977_ = lean_ctor_get(v_inst_5973_, 2);
lean_inc_n(v_toSeq_5977_, 2);
lean_dec_ref(v_inst_5973_);
v_binderType_5978_ = lean_ctor_get(v_x_5975_, 1);
v_body_5979_ = lean_ctor_get(v_x_5975_, 2);
lean_inc_ref(v_body_5979_);
lean_inc(v_f_5974_);
v___f_5980_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__0), 3, 2);
lean_closure_set(v___f_5980_, 0, v_f_5974_);
lean_closure_set(v___f_5980_, 1, v_body_5979_);
lean_inc_ref(v_binderType_5978_);
v___f_5981_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__1), 3, 2);
lean_closure_set(v___f_5981_, 0, v_f_5974_);
lean_closure_set(v___f_5981_, 1, v_binderType_5978_);
v___x_5982_ = lean_alloc_closure((void*)(l_Lean_Expr_updateForallE_x21), 3, 1);
lean_closure_set(v___x_5982_, 0, v_x_5975_);
v___x_5983_ = lean_apply_2(v_toPure_5976_, lean_box(0), v___x_5982_);
v___x_5984_ = lean_apply_4(v_toSeq_5977_, lean_box(0), lean_box(0), v___x_5983_, v___f_5981_);
v___x_5985_ = lean_apply_4(v_toSeq_5977_, lean_box(0), lean_box(0), v___x_5984_, v___f_5980_);
return v___x_5985_;
}
case 6:
{
lean_object* v_toPure_5986_; lean_object* v_toSeq_5987_; lean_object* v_binderType_5988_; lean_object* v_body_5989_; lean_object* v___f_5990_; lean_object* v___f_5991_; lean_object* v___x_5992_; lean_object* v___x_5993_; lean_object* v___x_5994_; lean_object* v___x_5995_; 
v_toPure_5986_ = lean_ctor_get(v_inst_5973_, 1);
lean_inc(v_toPure_5986_);
v_toSeq_5987_ = lean_ctor_get(v_inst_5973_, 2);
lean_inc_n(v_toSeq_5987_, 2);
lean_dec_ref(v_inst_5973_);
v_binderType_5988_ = lean_ctor_get(v_x_5975_, 1);
v_body_5989_ = lean_ctor_get(v_x_5975_, 2);
lean_inc_ref(v_body_5989_);
lean_inc(v_f_5974_);
v___f_5990_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__0), 3, 2);
lean_closure_set(v___f_5990_, 0, v_f_5974_);
lean_closure_set(v___f_5990_, 1, v_body_5989_);
lean_inc_ref(v_binderType_5988_);
v___f_5991_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__1), 3, 2);
lean_closure_set(v___f_5991_, 0, v_f_5974_);
lean_closure_set(v___f_5991_, 1, v_binderType_5988_);
v___x_5992_ = lean_alloc_closure((void*)(l_Lean_Expr_updateLambdaE_x21), 3, 1);
lean_closure_set(v___x_5992_, 0, v_x_5975_);
v___x_5993_ = lean_apply_2(v_toPure_5986_, lean_box(0), v___x_5992_);
v___x_5994_ = lean_apply_4(v_toSeq_5987_, lean_box(0), lean_box(0), v___x_5993_, v___f_5991_);
v___x_5995_ = lean_apply_4(v_toSeq_5987_, lean_box(0), lean_box(0), v___x_5994_, v___f_5990_);
return v___x_5995_;
}
case 10:
{
lean_object* v_toFunctor_5996_; lean_object* v_expr_5997_; lean_object* v_map_5998_; lean_object* v___x_5999_; lean_object* v___x_6000_; lean_object* v___x_6001_; 
v_toFunctor_5996_ = lean_ctor_get(v_inst_5973_, 0);
lean_inc_ref(v_toFunctor_5996_);
lean_dec_ref(v_inst_5973_);
v_expr_5997_ = lean_ctor_get(v_x_5975_, 1);
lean_inc_ref(v_expr_5997_);
v_map_5998_ = lean_ctor_get(v_toFunctor_5996_, 0);
lean_inc(v_map_5998_);
lean_dec_ref(v_toFunctor_5996_);
v___x_5999_ = lean_alloc_closure((void*)(l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl), 2, 1);
lean_closure_set(v___x_5999_, 0, v_x_5975_);
v___x_6000_ = lean_apply_1(v_f_5974_, v_expr_5997_);
v___x_6001_ = lean_apply_4(v_map_5998_, lean_box(0), lean_box(0), v___x_5999_, v___x_6000_);
return v___x_6001_;
}
case 8:
{
lean_object* v_toPure_6002_; lean_object* v_toSeq_6003_; lean_object* v_type_6004_; lean_object* v_value_6005_; lean_object* v_body_6006_; lean_object* v___f_6007_; lean_object* v___f_6008_; lean_object* v___f_6009_; lean_object* v___x_6010_; lean_object* v___x_6011_; lean_object* v___x_6012_; lean_object* v___x_6013_; lean_object* v___x_6014_; 
v_toPure_6002_ = lean_ctor_get(v_inst_5973_, 1);
lean_inc(v_toPure_6002_);
v_toSeq_6003_ = lean_ctor_get(v_inst_5973_, 2);
lean_inc_n(v_toSeq_6003_, 3);
lean_dec_ref(v_inst_5973_);
v_type_6004_ = lean_ctor_get(v_x_5975_, 1);
v_value_6005_ = lean_ctor_get(v_x_5975_, 2);
v_body_6006_ = lean_ctor_get(v_x_5975_, 3);
lean_inc_ref(v_body_6006_);
lean_inc_n(v_f_5974_, 2);
v___f_6007_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__0), 3, 2);
lean_closure_set(v___f_6007_, 0, v_f_5974_);
lean_closure_set(v___f_6007_, 1, v_body_6006_);
lean_inc_ref(v_value_6005_);
v___f_6008_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__5), 3, 2);
lean_closure_set(v___f_6008_, 0, v_f_5974_);
lean_closure_set(v___f_6008_, 1, v_value_6005_);
lean_inc_ref(v_type_6004_);
v___f_6009_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__2), 3, 2);
lean_closure_set(v___f_6009_, 0, v_f_5974_);
lean_closure_set(v___f_6009_, 1, v_type_6004_);
v___x_6010_ = lean_alloc_closure((void*)(l_Lean_Expr_updateLetE_x21), 4, 1);
lean_closure_set(v___x_6010_, 0, v_x_5975_);
v___x_6011_ = lean_apply_2(v_toPure_6002_, lean_box(0), v___x_6010_);
v___x_6012_ = lean_apply_4(v_toSeq_6003_, lean_box(0), lean_box(0), v___x_6011_, v___f_6009_);
v___x_6013_ = lean_apply_4(v_toSeq_6003_, lean_box(0), lean_box(0), v___x_6012_, v___f_6008_);
v___x_6014_ = lean_apply_4(v_toSeq_6003_, lean_box(0), lean_box(0), v___x_6013_, v___f_6007_);
return v___x_6014_;
}
case 5:
{
lean_object* v_toPure_6015_; lean_object* v_toSeq_6016_; lean_object* v_fn_6017_; lean_object* v_arg_6018_; lean_object* v___f_6019_; lean_object* v___f_6020_; lean_object* v___x_6021_; lean_object* v___x_6022_; lean_object* v___x_6023_; lean_object* v___x_6024_; 
v_toPure_6015_ = lean_ctor_get(v_inst_5973_, 1);
lean_inc(v_toPure_6015_);
v_toSeq_6016_ = lean_ctor_get(v_inst_5973_, 2);
lean_inc_n(v_toSeq_6016_, 2);
lean_dec_ref(v_inst_5973_);
v_fn_6017_ = lean_ctor_get(v_x_5975_, 0);
v_arg_6018_ = lean_ctor_get(v_x_5975_, 1);
lean_inc_ref(v_arg_6018_);
lean_inc(v_f_5974_);
v___f_6019_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__3), 3, 2);
lean_closure_set(v___f_6019_, 0, v_f_5974_);
lean_closure_set(v___f_6019_, 1, v_arg_6018_);
lean_inc_ref(v_fn_6017_);
v___f_6020_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__4), 3, 2);
lean_closure_set(v___f_6020_, 0, v_f_5974_);
lean_closure_set(v___f_6020_, 1, v_fn_6017_);
v___x_6021_ = lean_alloc_closure((void*)(l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___boxed), 3, 1);
lean_closure_set(v___x_6021_, 0, v_x_5975_);
v___x_6022_ = lean_apply_2(v_toPure_6015_, lean_box(0), v___x_6021_);
v___x_6023_ = lean_apply_4(v_toSeq_6016_, lean_box(0), lean_box(0), v___x_6022_, v___f_6020_);
v___x_6024_ = lean_apply_4(v_toSeq_6016_, lean_box(0), lean_box(0), v___x_6023_, v___f_6019_);
return v___x_6024_;
}
case 11:
{
lean_object* v_toFunctor_6025_; lean_object* v_struct_6026_; lean_object* v_map_6027_; lean_object* v___x_6028_; lean_object* v___x_6029_; lean_object* v___x_6030_; 
v_toFunctor_6025_ = lean_ctor_get(v_inst_5973_, 0);
lean_inc_ref(v_toFunctor_6025_);
lean_dec_ref(v_inst_5973_);
v_struct_6026_ = lean_ctor_get(v_x_5975_, 2);
lean_inc_ref(v_struct_6026_);
v_map_6027_ = lean_ctor_get(v_toFunctor_6025_, 0);
lean_inc(v_map_6027_);
lean_dec_ref(v_toFunctor_6025_);
v___x_6028_ = lean_alloc_closure((void*)(l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl), 2, 1);
lean_closure_set(v___x_6028_, 0, v_x_5975_);
v___x_6029_ = lean_apply_1(v_f_5974_, v_struct_6026_);
v___x_6030_ = lean_apply_4(v_map_6027_, lean_box(0), lean_box(0), v___x_6028_, v___x_6029_);
return v___x_6030_;
}
default: 
{
lean_object* v_toPure_6031_; lean_object* v___x_6032_; 
lean_dec(v_f_5974_);
v_toPure_6031_ = lean_ctor_get(v_inst_5973_, 1);
lean_inc(v_toPure_6031_);
lean_dec_ref(v_inst_5973_);
v___x_6032_ = lean_apply_2(v_toPure_6031_, lean_box(0), v_x_5975_);
return v___x_6032_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren(lean_object* v_M_6033_, lean_object* v_inst_6034_, lean_object* v_f_6035_, lean_object* v_x_6036_){
_start:
{
lean_object* v___x_6037_; 
v___x_6037_ = l_Lean_Expr_traverseChildren___redArg(v_inst_6034_, v_f_6035_, v_x_6036_);
return v___x_6037_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__0(lean_object* v_self_6038_){
_start:
{
lean_object* v_snd_6039_; 
v_snd_6039_ = lean_ctor_get(v_self_6038_, 1);
lean_inc(v_snd_6039_);
return v_snd_6039_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__0___boxed(lean_object* v_self_6040_){
_start:
{
lean_object* v_res_6041_; 
v_res_6041_ = l_Lean_Expr_foldlM___redArg___lam__0(v_self_6040_);
lean_dec_ref(v_self_6040_);
return v_res_6041_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__1(lean_object* v_e_x27_6042_, lean_object* v_snd_6043_){
_start:
{
lean_object* v___x_6044_; 
v___x_6044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6044_, 0, v_e_x27_6042_);
lean_ctor_set(v___x_6044_, 1, v_snd_6043_);
return v___x_6044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__2(lean_object* v_f_6045_, lean_object* v_map_6046_, lean_object* v_e_x27_6047_, lean_object* v_a_6048_){
_start:
{
lean_object* v___f_6049_; lean_object* v___x_6050_; lean_object* v___x_6051_; 
lean_inc_ref(v_e_x27_6047_);
v___f_6049_ = lean_alloc_closure((void*)(l_Lean_Expr_foldlM___redArg___lam__1), 2, 1);
lean_closure_set(v___f_6049_, 0, v_e_x27_6047_);
v___x_6050_ = lean_apply_2(v_f_6045_, v_a_6048_, v_e_x27_6047_);
v___x_6051_ = lean_apply_4(v_map_6046_, lean_box(0), lean_box(0), v___f_6049_, v___x_6050_);
return v___x_6051_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg(lean_object* v_inst_6053_, lean_object* v_f_6054_, lean_object* v_init_6055_, lean_object* v_e_6056_){
_start:
{
lean_object* v_toApplicative_6057_; lean_object* v_toFunctor_6058_; lean_object* v___x_6060_; uint8_t v_isShared_6061_; uint8_t v_isSharedCheck_6085_; 
v_toApplicative_6057_ = lean_ctor_get(v_inst_6053_, 0);
lean_inc_ref(v_toApplicative_6057_);
v_toFunctor_6058_ = lean_ctor_get(v_toApplicative_6057_, 0);
v_isSharedCheck_6085_ = !lean_is_exclusive(v_toApplicative_6057_);
if (v_isSharedCheck_6085_ == 0)
{
lean_object* v_unused_6086_; lean_object* v_unused_6087_; lean_object* v_unused_6088_; lean_object* v_unused_6089_; 
v_unused_6086_ = lean_ctor_get(v_toApplicative_6057_, 4);
lean_dec(v_unused_6086_);
v_unused_6087_ = lean_ctor_get(v_toApplicative_6057_, 3);
lean_dec(v_unused_6087_);
v_unused_6088_ = lean_ctor_get(v_toApplicative_6057_, 2);
lean_dec(v_unused_6088_);
v_unused_6089_ = lean_ctor_get(v_toApplicative_6057_, 1);
lean_dec(v_unused_6089_);
v___x_6060_ = v_toApplicative_6057_;
v_isShared_6061_ = v_isSharedCheck_6085_;
goto v_resetjp_6059_;
}
else
{
lean_inc(v_toFunctor_6058_);
lean_dec(v_toApplicative_6057_);
v___x_6060_ = lean_box(0);
v_isShared_6061_ = v_isSharedCheck_6085_;
goto v_resetjp_6059_;
}
v_resetjp_6059_:
{
lean_object* v_map_6062_; lean_object* v___x_6064_; uint8_t v_isShared_6065_; uint8_t v_isSharedCheck_6083_; 
v_map_6062_ = lean_ctor_get(v_toFunctor_6058_, 0);
v_isSharedCheck_6083_ = !lean_is_exclusive(v_toFunctor_6058_);
if (v_isSharedCheck_6083_ == 0)
{
lean_object* v_unused_6084_; 
v_unused_6084_ = lean_ctor_get(v_toFunctor_6058_, 1);
lean_dec(v_unused_6084_);
v___x_6064_ = v_toFunctor_6058_;
v_isShared_6065_ = v_isSharedCheck_6083_;
goto v_resetjp_6063_;
}
else
{
lean_inc(v_map_6062_);
lean_dec(v_toFunctor_6058_);
v___x_6064_ = lean_box(0);
v_isShared_6065_ = v_isSharedCheck_6083_;
goto v_resetjp_6063_;
}
v_resetjp_6063_:
{
lean_object* v___f_6066_; lean_object* v___f_6067_; lean_object* v___f_6068_; lean_object* v___f_6069_; lean_object* v___f_6070_; lean_object* v___f_6071_; lean_object* v___x_6072_; lean_object* v___x_6074_; 
v___f_6066_ = ((lean_object*)(l_Lean_Expr_foldlM___redArg___closed__0));
lean_inc(v_map_6062_);
v___f_6067_ = lean_alloc_closure((void*)(l_Lean_Expr_foldlM___redArg___lam__2), 4, 2);
lean_closure_set(v___f_6067_, 0, v_f_6054_);
lean_closure_set(v___f_6067_, 1, v_map_6062_);
lean_inc_ref_n(v_inst_6053_, 5);
v___f_6068_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_6068_, 0, v_inst_6053_);
v___f_6069_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_6069_, 0, v_inst_6053_);
v___f_6070_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_6070_, 0, v_inst_6053_);
v___f_6071_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_6071_, 0, v_inst_6053_);
v___x_6072_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_6072_, 0, lean_box(0));
lean_closure_set(v___x_6072_, 1, lean_box(0));
lean_closure_set(v___x_6072_, 2, v_inst_6053_);
if (v_isShared_6065_ == 0)
{
lean_ctor_set(v___x_6064_, 1, v___f_6068_);
lean_ctor_set(v___x_6064_, 0, v___x_6072_);
v___x_6074_ = v___x_6064_;
goto v_reusejp_6073_;
}
else
{
lean_object* v_reuseFailAlloc_6082_; 
v_reuseFailAlloc_6082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6082_, 0, v___x_6072_);
lean_ctor_set(v_reuseFailAlloc_6082_, 1, v___f_6068_);
v___x_6074_ = v_reuseFailAlloc_6082_;
goto v_reusejp_6073_;
}
v_reusejp_6073_:
{
lean_object* v___x_6075_; lean_object* v___x_6077_; 
v___x_6075_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_6075_, 0, lean_box(0));
lean_closure_set(v___x_6075_, 1, lean_box(0));
lean_closure_set(v___x_6075_, 2, v_inst_6053_);
if (v_isShared_6061_ == 0)
{
lean_ctor_set(v___x_6060_, 4, v___f_6071_);
lean_ctor_set(v___x_6060_, 3, v___f_6070_);
lean_ctor_set(v___x_6060_, 2, v___f_6069_);
lean_ctor_set(v___x_6060_, 1, v___x_6075_);
lean_ctor_set(v___x_6060_, 0, v___x_6074_);
v___x_6077_ = v___x_6060_;
goto v_reusejp_6076_;
}
else
{
lean_object* v_reuseFailAlloc_6081_; 
v_reuseFailAlloc_6081_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6081_, 0, v___x_6074_);
lean_ctor_set(v_reuseFailAlloc_6081_, 1, v___x_6075_);
lean_ctor_set(v_reuseFailAlloc_6081_, 2, v___f_6069_);
lean_ctor_set(v_reuseFailAlloc_6081_, 3, v___f_6070_);
lean_ctor_set(v_reuseFailAlloc_6081_, 4, v___f_6071_);
v___x_6077_ = v_reuseFailAlloc_6081_;
goto v_reusejp_6076_;
}
v_reusejp_6076_:
{
lean_object* v___x_30__overap_6078_; lean_object* v___x_6079_; lean_object* v___x_6080_; 
v___x_30__overap_6078_ = l_Lean_Expr_traverseChildren___redArg(v___x_6077_, v___f_6067_, v_e_6056_);
v___x_6079_ = lean_apply_1(v___x_30__overap_6078_, v_init_6055_);
v___x_6080_ = lean_apply_4(v_map_6062_, lean_box(0), lean_box(0), v___f_6066_, v___x_6079_);
return v___x_6080_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM(lean_object* v_00_u03b1_6090_, lean_object* v_m_6091_, lean_object* v_inst_6092_, lean_object* v_f_6093_, lean_object* v_init_6094_, lean_object* v_e_6095_){
_start:
{
lean_object* v___x_6096_; 
v___x_6096_ = l_Lean_Expr_foldlM___redArg(v_inst_6092_, v_f_6093_, v_init_6094_, v_e_6095_);
return v___x_6096_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sizeWithoutSharing(lean_object* v_x_6097_){
_start:
{
lean_object* v_d_6099_; lean_object* v_b_6100_; 
switch(lean_ptr_tag(v_x_6097_))
{
case 5:
{
lean_object* v_fn_6106_; lean_object* v_arg_6107_; lean_object* v___x_6108_; lean_object* v___x_6109_; lean_object* v___x_6110_; lean_object* v___x_6111_; lean_object* v___x_6112_; 
v_fn_6106_ = lean_ctor_get(v_x_6097_, 0);
v_arg_6107_ = lean_ctor_get(v_x_6097_, 1);
v___x_6108_ = lean_unsigned_to_nat(1u);
v___x_6109_ = l_Lean_Expr_sizeWithoutSharing(v_fn_6106_);
v___x_6110_ = lean_nat_add(v___x_6108_, v___x_6109_);
lean_dec(v___x_6109_);
v___x_6111_ = l_Lean_Expr_sizeWithoutSharing(v_arg_6107_);
v___x_6112_ = lean_nat_add(v___x_6110_, v___x_6111_);
lean_dec(v___x_6111_);
lean_dec(v___x_6110_);
return v___x_6112_;
}
case 6:
{
lean_object* v_binderType_6113_; lean_object* v_body_6114_; 
v_binderType_6113_ = lean_ctor_get(v_x_6097_, 1);
v_body_6114_ = lean_ctor_get(v_x_6097_, 2);
v_d_6099_ = v_binderType_6113_;
v_b_6100_ = v_body_6114_;
goto v___jp_6098_;
}
case 7:
{
lean_object* v_binderType_6115_; lean_object* v_body_6116_; 
v_binderType_6115_ = lean_ctor_get(v_x_6097_, 1);
v_body_6116_ = lean_ctor_get(v_x_6097_, 2);
v_d_6099_ = v_binderType_6115_;
v_b_6100_ = v_body_6116_;
goto v___jp_6098_;
}
case 8:
{
lean_object* v_type_6117_; lean_object* v_value_6118_; lean_object* v_body_6119_; lean_object* v___x_6120_; lean_object* v___x_6121_; lean_object* v___x_6122_; lean_object* v___x_6123_; lean_object* v___x_6124_; lean_object* v___x_6125_; lean_object* v___x_6126_; 
v_type_6117_ = lean_ctor_get(v_x_6097_, 1);
v_value_6118_ = lean_ctor_get(v_x_6097_, 2);
v_body_6119_ = lean_ctor_get(v_x_6097_, 3);
v___x_6120_ = lean_unsigned_to_nat(1u);
v___x_6121_ = l_Lean_Expr_sizeWithoutSharing(v_type_6117_);
v___x_6122_ = lean_nat_add(v___x_6120_, v___x_6121_);
lean_dec(v___x_6121_);
v___x_6123_ = l_Lean_Expr_sizeWithoutSharing(v_value_6118_);
v___x_6124_ = lean_nat_add(v___x_6122_, v___x_6123_);
lean_dec(v___x_6123_);
lean_dec(v___x_6122_);
v___x_6125_ = l_Lean_Expr_sizeWithoutSharing(v_body_6119_);
v___x_6126_ = lean_nat_add(v___x_6124_, v___x_6125_);
lean_dec(v___x_6125_);
lean_dec(v___x_6124_);
return v___x_6126_;
}
case 10:
{
lean_object* v_expr_6127_; lean_object* v___x_6128_; lean_object* v___x_6129_; lean_object* v___x_6130_; 
v_expr_6127_ = lean_ctor_get(v_x_6097_, 1);
v___x_6128_ = lean_unsigned_to_nat(1u);
v___x_6129_ = l_Lean_Expr_sizeWithoutSharing(v_expr_6127_);
v___x_6130_ = lean_nat_add(v___x_6128_, v___x_6129_);
lean_dec(v___x_6129_);
return v___x_6130_;
}
case 11:
{
lean_object* v_struct_6131_; lean_object* v___x_6132_; lean_object* v___x_6133_; lean_object* v___x_6134_; 
v_struct_6131_ = lean_ctor_get(v_x_6097_, 2);
v___x_6132_ = lean_unsigned_to_nat(1u);
v___x_6133_ = l_Lean_Expr_sizeWithoutSharing(v_struct_6131_);
v___x_6134_ = lean_nat_add(v___x_6132_, v___x_6133_);
lean_dec(v___x_6133_);
return v___x_6134_;
}
default: 
{
lean_object* v___x_6135_; 
v___x_6135_ = lean_unsigned_to_nat(1u);
return v___x_6135_;
}
}
v___jp_6098_:
{
lean_object* v___x_6101_; lean_object* v___x_6102_; lean_object* v___x_6103_; lean_object* v___x_6104_; lean_object* v___x_6105_; 
v___x_6101_ = lean_unsigned_to_nat(1u);
v___x_6102_ = l_Lean_Expr_sizeWithoutSharing(v_d_6099_);
v___x_6103_ = lean_nat_add(v___x_6101_, v___x_6102_);
lean_dec(v___x_6102_);
v___x_6104_ = l_Lean_Expr_sizeWithoutSharing(v_b_6100_);
v___x_6105_ = lean_nat_add(v___x_6103_, v___x_6104_);
lean_dec(v___x_6104_);
lean_dec(v___x_6103_);
return v___x_6105_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sizeWithoutSharing___boxed(lean_object* v_x_6136_){
_start:
{
lean_object* v_res_6137_; 
v_res_6137_ = l_Lean_Expr_sizeWithoutSharing(v_x_6136_);
lean_dec_ref(v_x_6136_);
return v_res_6137_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAnnotation(lean_object* v_kind_6140_, lean_object* v_e_6141_){
_start:
{
lean_object* v___x_6142_; lean_object* v___x_6143_; lean_object* v___x_6144_; lean_object* v___x_6145_; 
v___x_6142_ = l_Lean_KVMap_empty;
v___x_6143_ = ((lean_object*)(l_Lean_mkAnnotation___closed__0));
v___x_6144_ = l_Lean_KVMap_insert(v___x_6142_, v_kind_6140_, v___x_6143_);
v___x_6145_ = l_Lean_Expr_mdata___override(v___x_6144_, v_e_6141_);
return v___x_6145_;
}
}
LEAN_EXPORT lean_object* l_Lean_annotation_x3f(lean_object* v_kind_6146_, lean_object* v_e_6147_){
_start:
{
if (lean_ptr_tag(v_e_6147_) == 10)
{
lean_object* v_data_6148_; lean_object* v_expr_6149_; lean_object* v___x_6150_; lean_object* v___x_6151_; uint8_t v___x_6152_; 
v_data_6148_ = lean_ctor_get(v_e_6147_, 0);
v_expr_6149_ = lean_ctor_get(v_e_6147_, 1);
v___x_6150_ = l_Lean_KVMap_size(v_data_6148_);
v___x_6151_ = lean_unsigned_to_nat(1u);
v___x_6152_ = lean_nat_dec_eq(v___x_6150_, v___x_6151_);
lean_dec(v___x_6150_);
if (v___x_6152_ == 0)
{
lean_object* v___x_6153_; 
v___x_6153_ = lean_box(0);
return v___x_6153_;
}
else
{
uint8_t v___x_6154_; uint8_t v___x_6155_; 
v___x_6154_ = 0;
v___x_6155_ = l_Lean_KVMap_getBool(v_data_6148_, v_kind_6146_, v___x_6154_);
if (v___x_6155_ == 0)
{
lean_object* v___x_6156_; 
v___x_6156_ = lean_box(0);
return v___x_6156_;
}
else
{
lean_object* v___x_6157_; 
lean_inc_ref(v_expr_6149_);
v___x_6157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6157_, 0, v_expr_6149_);
return v___x_6157_;
}
}
}
else
{
lean_object* v___x_6158_; 
v___x_6158_ = lean_box(0);
return v___x_6158_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_annotation_x3f___boxed(lean_object* v_kind_6159_, lean_object* v_e_6160_){
_start:
{
lean_object* v_res_6161_; 
v_res_6161_ = l_Lean_annotation_x3f(v_kind_6159_, v_e_6160_);
lean_dec_ref(v_e_6160_);
lean_dec(v_kind_6159_);
return v_res_6161_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkInaccessible(lean_object* v_e_6165_){
_start:
{
lean_object* v___x_6166_; lean_object* v___x_6167_; 
v___x_6166_ = ((lean_object*)(l_Lean_mkInaccessible___closed__1));
v___x_6167_ = l_Lean_mkAnnotation(v___x_6166_, v_e_6165_);
return v___x_6167_;
}
}
LEAN_EXPORT lean_object* l_Lean_inaccessible_x3f(lean_object* v_e_6168_){
_start:
{
lean_object* v___x_6169_; lean_object* v___x_6170_; 
v___x_6169_ = ((lean_object*)(l_Lean_mkInaccessible___closed__1));
v___x_6170_ = l_Lean_annotation_x3f(v___x_6169_, v_e_6168_);
return v___x_6170_;
}
}
LEAN_EXPORT lean_object* l_Lean_inaccessible_x3f___boxed(lean_object* v_e_6171_){
_start:
{
lean_object* v_res_6172_; 
v_res_6172_ = l_Lean_inaccessible_x3f(v_e_6171_);
lean_dec_ref(v_e_6171_);
return v_res_6172_;
}
}
LEAN_EXPORT lean_object* l_Lean_patternWithRef_x3f(lean_object* v_p_6177_){
_start:
{
if (lean_ptr_tag(v_p_6177_) == 10)
{
lean_object* v_data_6178_; lean_object* v___x_6179_; lean_object* v___x_6180_; 
v_data_6178_ = lean_ctor_get(v_p_6177_, 0);
v___x_6179_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_patternRefAnnotationKey));
v___x_6180_ = l_Lean_KVMap_find(v_data_6178_, v___x_6179_);
if (lean_obj_tag(v___x_6180_) == 1)
{
lean_object* v_val_6181_; lean_object* v___x_6183_; uint8_t v_isShared_6184_; uint8_t v_isSharedCheck_6192_; 
v_val_6181_ = lean_ctor_get(v___x_6180_, 0);
v_isSharedCheck_6192_ = !lean_is_exclusive(v___x_6180_);
if (v_isSharedCheck_6192_ == 0)
{
v___x_6183_ = v___x_6180_;
v_isShared_6184_ = v_isSharedCheck_6192_;
goto v_resetjp_6182_;
}
else
{
lean_inc(v_val_6181_);
lean_dec(v___x_6180_);
v___x_6183_ = lean_box(0);
v_isShared_6184_ = v_isSharedCheck_6192_;
goto v_resetjp_6182_;
}
v_resetjp_6182_:
{
if (lean_obj_tag(v_val_6181_) == 5)
{
lean_object* v_v_6185_; lean_object* v___x_6186_; lean_object* v___x_6187_; lean_object* v___x_6189_; 
v_v_6185_ = lean_ctor_get(v_val_6181_, 0);
lean_inc(v_v_6185_);
lean_dec_ref_known(v_val_6181_, 1);
v___x_6186_ = l_Lean_Expr_mdataExpr_x21(v_p_6177_);
v___x_6187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6187_, 0, v_v_6185_);
lean_ctor_set(v___x_6187_, 1, v___x_6186_);
if (v_isShared_6184_ == 0)
{
lean_ctor_set(v___x_6183_, 0, v___x_6187_);
v___x_6189_ = v___x_6183_;
goto v_reusejp_6188_;
}
else
{
lean_object* v_reuseFailAlloc_6190_; 
v_reuseFailAlloc_6190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6190_, 0, v___x_6187_);
v___x_6189_ = v_reuseFailAlloc_6190_;
goto v_reusejp_6188_;
}
v_reusejp_6188_:
{
return v___x_6189_;
}
}
else
{
lean_object* v___x_6191_; 
lean_del_object(v___x_6183_);
lean_dec(v_val_6181_);
v___x_6191_ = lean_box(0);
return v___x_6191_;
}
}
}
else
{
lean_object* v___x_6193_; 
lean_dec(v___x_6180_);
v___x_6193_ = lean_box(0);
return v___x_6193_;
}
}
else
{
lean_object* v___x_6194_; 
v___x_6194_ = lean_box(0);
return v___x_6194_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_patternWithRef_x3f___boxed(lean_object* v_p_6195_){
_start:
{
lean_object* v_res_6196_; 
v_res_6196_ = l_Lean_patternWithRef_x3f(v_p_6195_);
lean_dec_ref(v_p_6195_);
return v_res_6196_;
}
}
LEAN_EXPORT uint8_t l_Lean_isPatternWithRef(lean_object* v_p_6197_){
_start:
{
lean_object* v___x_6198_; 
v___x_6198_ = l_Lean_patternWithRef_x3f(v_p_6197_);
if (!lean_is_scalar(v___x_6198_))
{
uint8_t v___x_6200_; 
lean_dec_ref_known(v___x_6198_, 1);
v___x_6200_ = 1;
return v___x_6200_;
}
else
{
uint8_t v___x_6199_; 
v___x_6199_ = 0;
return v___x_6199_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isPatternWithRef___boxed(lean_object* v_p_6201_){
_start:
{
uint8_t v_res_6202_; lean_object* v_r_6203_; 
v_res_6202_ = l_Lean_isPatternWithRef(v_p_6201_);
lean_dec_ref(v_p_6201_);
v_r_6203_ = lean_box(v_res_6202_);
return v_r_6203_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPatternWithRef(lean_object* v_p_6204_, lean_object* v_stx_6205_){
_start:
{
lean_object* v___x_6206_; 
v___x_6206_ = l_Lean_patternWithRef_x3f(v_p_6204_);
if (!lean_is_scalar(v___x_6206_))
{
lean_dec_ref_known(v___x_6206_, 1);
lean_dec(v_stx_6205_);
return v_p_6204_;
}
else
{
lean_object* v___x_6207_; lean_object* v___x_6208_; lean_object* v___x_6209_; lean_object* v___x_6210_; lean_object* v___x_6211_; 
v___x_6207_ = l_Lean_KVMap_empty;
v___x_6208_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_patternRefAnnotationKey));
v___x_6209_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_6209_, 0, v_stx_6205_);
v___x_6210_ = l_Lean_KVMap_insert(v___x_6207_, v___x_6208_, v___x_6209_);
v___x_6211_ = l_Lean_Expr_mdata___override(v___x_6210_, v_p_6204_);
return v___x_6211_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_patternAnnotation_x3f(lean_object* v_e_6212_){
_start:
{
lean_object* v___x_6213_; 
v___x_6213_ = l_Lean_inaccessible_x3f(v_e_6212_);
if (lean_obj_tag(v___x_6213_) == 1)
{
return v___x_6213_;
}
else
{
lean_object* v___x_6214_; 
lean_dec(v___x_6213_);
v___x_6214_ = l_Lean_patternWithRef_x3f(v_e_6212_);
if (lean_obj_tag(v___x_6214_) == 1)
{
lean_object* v_val_6215_; lean_object* v___x_6217_; uint8_t v_isShared_6218_; uint8_t v_isSharedCheck_6223_; 
v_val_6215_ = lean_ctor_get(v___x_6214_, 0);
v_isSharedCheck_6223_ = !lean_is_exclusive(v___x_6214_);
if (v_isSharedCheck_6223_ == 0)
{
v___x_6217_ = v___x_6214_;
v_isShared_6218_ = v_isSharedCheck_6223_;
goto v_resetjp_6216_;
}
else
{
lean_inc(v_val_6215_);
lean_dec(v___x_6214_);
v___x_6217_ = lean_box(0);
v_isShared_6218_ = v_isSharedCheck_6223_;
goto v_resetjp_6216_;
}
v_resetjp_6216_:
{
lean_object* v_snd_6219_; lean_object* v___x_6221_; 
v_snd_6219_ = lean_ctor_get(v_val_6215_, 1);
lean_inc(v_snd_6219_);
lean_dec(v_val_6215_);
if (v_isShared_6218_ == 0)
{
lean_ctor_set(v___x_6217_, 0, v_snd_6219_);
v___x_6221_ = v___x_6217_;
goto v_reusejp_6220_;
}
else
{
lean_object* v_reuseFailAlloc_6222_; 
v_reuseFailAlloc_6222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6222_, 0, v_snd_6219_);
v___x_6221_ = v_reuseFailAlloc_6222_;
goto v_reusejp_6220_;
}
v_reusejp_6220_:
{
return v___x_6221_;
}
}
}
else
{
lean_object* v___x_6224_; 
lean_dec(v___x_6214_);
v___x_6224_ = lean_box(0);
return v___x_6224_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_patternAnnotation_x3f___boxed(lean_object* v_e_6225_){
_start:
{
lean_object* v_res_6226_; 
v_res_6226_ = l_Lean_patternAnnotation_x3f(v_e_6225_);
lean_dec_ref(v_e_6225_);
return v_res_6226_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLHSGoalRaw(lean_object* v_e_6230_){
_start:
{
lean_object* v___x_6231_; lean_object* v___x_6232_; 
v___x_6231_ = ((lean_object*)(l_Lean_mkLHSGoalRaw___closed__1));
v___x_6232_ = l_Lean_mkAnnotation(v___x_6231_, v_e_6230_);
return v___x_6232_;
}
}
LEAN_EXPORT lean_object* l_Lean_isLHSGoal_x3f(lean_object* v_e_6236_){
_start:
{
lean_object* v___x_6237_; lean_object* v___x_6238_; 
v___x_6237_ = ((lean_object*)(l_Lean_mkLHSGoalRaw___closed__1));
v___x_6238_ = l_Lean_annotation_x3f(v___x_6237_, v_e_6236_);
if (!lean_is_scalar(v___x_6238_))
{
lean_object* v_val_6239_; lean_object* v___x_6241_; uint8_t v_isShared_6242_; uint8_t v_isSharedCheck_6252_; 
v_val_6239_ = lean_ctor_get(v___x_6238_, 0);
v_isSharedCheck_6252_ = !lean_is_exclusive(v___x_6238_);
if (v_isSharedCheck_6252_ == 0)
{
v___x_6241_ = v___x_6238_;
v_isShared_6242_ = v_isSharedCheck_6252_;
goto v_resetjp_6240_;
}
else
{
lean_inc(v_val_6239_);
lean_dec(v___x_6238_);
v___x_6241_ = lean_box(0);
v_isShared_6242_ = v_isSharedCheck_6252_;
goto v_resetjp_6240_;
}
v_resetjp_6240_:
{
lean_object* v___x_6243_; lean_object* v___x_6244_; uint8_t v___x_6245_; 
v___x_6243_ = ((lean_object*)(l_Lean_isLHSGoal_x3f___closed__1));
v___x_6244_ = lean_unsigned_to_nat(3u);
v___x_6245_ = l_Lean_Expr_isAppOfArity(v_val_6239_, v___x_6243_, v___x_6244_);
if (v___x_6245_ == 0)
{
lean_object* v___x_6246_; 
lean_del_object(v___x_6241_);
lean_dec(v_val_6239_);
v___x_6246_ = lean_box(0);
return v___x_6246_;
}
else
{
lean_object* v___x_6247_; lean_object* v___x_6248_; lean_object* v___x_6250_; 
v___x_6247_ = l_Lean_Expr_appFn_x21(v_val_6239_);
lean_dec(v_val_6239_);
v___x_6248_ = l_Lean_Expr_appArg_x21(v___x_6247_);
lean_dec_ref(v___x_6247_);
if (v_isShared_6242_ == 0)
{
lean_ctor_set(v___x_6241_, 0, v___x_6248_);
v___x_6250_ = v___x_6241_;
goto v_reusejp_6249_;
}
else
{
lean_object* v_reuseFailAlloc_6251_; 
v_reuseFailAlloc_6251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6251_, 0, v___x_6248_);
v___x_6250_ = v_reuseFailAlloc_6251_;
goto v_reusejp_6249_;
}
v_reusejp_6249_:
{
return v___x_6250_;
}
}
}
}
else
{
return v___x_6238_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLHSGoal_x3f___boxed(lean_object* v_e_6253_){
_start:
{
lean_object* v_res_6254_; 
v_res_6254_ = l_Lean_isLHSGoal_x3f(v_e_6253_);
lean_dec_ref(v_e_6253_);
return v_res_6254_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___redArg___lam__0(lean_object* v_toPure_6255_, lean_object* v_____do__lift_6256_){
_start:
{
lean_object* v___x_6257_; 
v___x_6257_ = lean_apply_2(v_toPure_6255_, lean_box(0), v_____do__lift_6256_);
return v___x_6257_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___redArg(lean_object* v_inst_6258_, lean_object* v_inst_6259_){
_start:
{
lean_object* v_toApplicative_6260_; lean_object* v_toBind_6261_; lean_object* v_toPure_6262_; lean_object* v___x_6263_; lean_object* v___f_6264_; lean_object* v___x_6265_; 
v_toApplicative_6260_ = lean_ctor_get(v_inst_6258_, 0);
v_toBind_6261_ = lean_ctor_get(v_inst_6258_, 1);
lean_inc(v_toBind_6261_);
v_toPure_6262_ = lean_ctor_get(v_toApplicative_6260_, 1);
lean_inc(v_toPure_6262_);
v___x_6263_ = l_Lean_mkFreshId___redArg(v_inst_6258_, v_inst_6259_);
v___f_6264_ = lean_alloc_closure((void*)(l_Lean_mkFreshFVarId___redArg___lam__0), 2, 1);
lean_closure_set(v___f_6264_, 0, v_toPure_6262_);
v___x_6265_ = lean_apply_4(v_toBind_6261_, lean_box(0), lean_box(0), v___x_6263_, v___f_6264_);
return v___x_6265_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId(lean_object* v_m_6266_, lean_object* v_inst_6267_, lean_object* v_inst_6268_){
_start:
{
lean_object* v___x_6269_; 
v___x_6269_ = l_Lean_mkFreshFVarId___redArg(v_inst_6267_, v_inst_6268_);
return v___x_6269_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshMVarId___redArg(lean_object* v_inst_6270_, lean_object* v_inst_6271_){
_start:
{
lean_object* v_toApplicative_6272_; lean_object* v_toBind_6273_; lean_object* v_toPure_6274_; lean_object* v___x_6275_; lean_object* v___f_6276_; lean_object* v___x_6277_; 
v_toApplicative_6272_ = lean_ctor_get(v_inst_6270_, 0);
v_toBind_6273_ = lean_ctor_get(v_inst_6270_, 1);
lean_inc(v_toBind_6273_);
v_toPure_6274_ = lean_ctor_get(v_toApplicative_6272_, 1);
lean_inc(v_toPure_6274_);
v___x_6275_ = l_Lean_mkFreshId___redArg(v_inst_6270_, v_inst_6271_);
v___f_6276_ = lean_alloc_closure((void*)(l_Lean_mkFreshFVarId___redArg___lam__0), 2, 1);
lean_closure_set(v___f_6276_, 0, v_toPure_6274_);
v___x_6277_ = lean_apply_4(v_toBind_6273_, lean_box(0), lean_box(0), v___x_6275_, v___f_6276_);
return v___x_6277_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshMVarId(lean_object* v_m_6278_, lean_object* v_inst_6279_, lean_object* v_inst_6280_){
_start:
{
lean_object* v___x_6281_; 
v___x_6281_ = l_Lean_mkFreshMVarId___redArg(v_inst_6279_, v_inst_6280_);
return v___x_6281_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshLMVarId___redArg(lean_object* v_inst_6282_, lean_object* v_inst_6283_){
_start:
{
lean_object* v_toApplicative_6284_; lean_object* v_toBind_6285_; lean_object* v_toPure_6286_; lean_object* v___x_6287_; lean_object* v___f_6288_; lean_object* v___x_6289_; 
v_toApplicative_6284_ = lean_ctor_get(v_inst_6282_, 0);
v_toBind_6285_ = lean_ctor_get(v_inst_6282_, 1);
lean_inc(v_toBind_6285_);
v_toPure_6286_ = lean_ctor_get(v_toApplicative_6284_, 1);
lean_inc(v_toPure_6286_);
v___x_6287_ = l_Lean_mkFreshId___redArg(v_inst_6282_, v_inst_6283_);
v___f_6288_ = lean_alloc_closure((void*)(l_Lean_mkFreshFVarId___redArg___lam__0), 2, 1);
lean_closure_set(v___f_6288_, 0, v_toPure_6286_);
v___x_6289_ = lean_apply_4(v_toBind_6285_, lean_box(0), lean_box(0), v___x_6287_, v___f_6288_);
return v___x_6289_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshLMVarId(lean_object* v_m_6290_, lean_object* v_inst_6291_, lean_object* v_inst_6292_){
_start:
{
lean_object* v___x_6293_; 
v___x_6293_ = l_Lean_mkFreshLMVarId___redArg(v_inst_6291_, v_inst_6292_);
return v___x_6293_;
}
}
static lean_object* _init_l_Lean_mkNot___closed__2(void){
_start:
{
lean_object* v___x_6297_; lean_object* v___x_6298_; lean_object* v___x_6299_; 
v___x_6297_ = lean_box(0);
v___x_6298_ = ((lean_object*)(l_Lean_mkNot___closed__1));
v___x_6299_ = l_Lean_Expr_const___override(v___x_6298_, v___x_6297_);
return v___x_6299_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNot(lean_object* v_p_6300_){
_start:
{
lean_object* v___x_6301_; lean_object* v___x_6302_; 
v___x_6301_ = lean_obj_once(&l_Lean_mkNot___closed__2, &l_Lean_mkNot___closed__2_once, _init_l_Lean_mkNot___closed__2);
v___x_6302_ = l_Lean_Expr_app___override(v___x_6301_, v_p_6300_);
return v___x_6302_;
}
}
static lean_object* _init_l_Lean_mkOr___closed__2(void){
_start:
{
lean_object* v___x_6306_; lean_object* v___x_6307_; lean_object* v___x_6308_; 
v___x_6306_ = lean_box(0);
v___x_6307_ = ((lean_object*)(l_Lean_mkOr___closed__1));
v___x_6308_ = l_Lean_Expr_const___override(v___x_6307_, v___x_6306_);
return v___x_6308_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkOr(lean_object* v_p_6309_, lean_object* v_q_6310_){
_start:
{
lean_object* v___x_6311_; lean_object* v___x_6312_; 
v___x_6311_ = lean_obj_once(&l_Lean_mkOr___closed__2, &l_Lean_mkOr___closed__2_once, _init_l_Lean_mkOr___closed__2);
v___x_6312_ = l_Lean_mkAppB(v___x_6311_, v_p_6309_, v_q_6310_);
return v___x_6312_;
}
}
static lean_object* _init_l_Lean_mkAnd___closed__2(void){
_start:
{
lean_object* v___x_6316_; lean_object* v___x_6317_; lean_object* v___x_6318_; 
v___x_6316_ = lean_box(0);
v___x_6317_ = ((lean_object*)(l_Lean_mkAnd___closed__1));
v___x_6318_ = l_Lean_Expr_const___override(v___x_6317_, v___x_6316_);
return v___x_6318_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAnd(lean_object* v_p_6319_, lean_object* v_q_6320_){
_start:
{
lean_object* v___x_6321_; lean_object* v___x_6322_; 
v___x_6321_ = lean_obj_once(&l_Lean_mkAnd___closed__2, &l_Lean_mkAnd___closed__2_once, _init_l_Lean_mkAnd___closed__2);
v___x_6322_ = l_Lean_mkAppB(v___x_6321_, v_p_6319_, v_q_6320_);
return v___x_6322_;
}
}
static lean_object* _init_l_Lean_mkAndN___closed__0(void){
_start:
{
lean_object* v___x_6323_; lean_object* v___x_6324_; lean_object* v___x_6325_; 
v___x_6323_ = lean_box(0);
v___x_6324_ = ((lean_object*)(l_Lean_Expr_isTrue___closed__1));
v___x_6325_ = l_Lean_Expr_const___override(v___x_6324_, v___x_6323_);
return v___x_6325_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAndN(lean_object* v_x_6326_){
_start:
{
if (!lean_is_scalar(v_x_6326_))
{
lean_object* v_tail_6328_; 
v_tail_6328_ = lean_ctor_get(v_x_6326_, 1);
if (lean_obj_tag(v_tail_6328_) == 0)
{
lean_object* v_head_6329_; 
v_head_6329_ = lean_ctor_get(v_x_6326_, 0);
lean_inc(v_head_6329_);
lean_dec_ref_known(v_x_6326_, 2);
return v_head_6329_;
}
else
{
lean_object* v_head_6330_; lean_object* v___x_6331_; lean_object* v___x_6332_; 
lean_inc(v_tail_6328_);
v_head_6330_ = lean_ctor_get(v_x_6326_, 0);
lean_inc(v_head_6330_);
lean_dec_ref_known(v_x_6326_, 2);
v___x_6331_ = l_Lean_mkAndN(v_tail_6328_);
v___x_6332_ = l_Lean_mkAnd(v_head_6330_, v___x_6331_);
return v___x_6332_;
}
}
else
{
lean_object* v___x_6327_; 
v___x_6327_ = lean_obj_once(&l_Lean_mkAndN___closed__0, &l_Lean_mkAndN___closed__0_once, _init_l_Lean_mkAndN___closed__0);
return v___x_6327_;
}
}
}
static lean_object* _init_l_Lean_mkEM___closed__3(void){
_start:
{
lean_object* v___x_6338_; lean_object* v___x_6339_; lean_object* v___x_6340_; 
v___x_6338_ = lean_box(0);
v___x_6339_ = ((lean_object*)(l_Lean_mkEM___closed__2));
v___x_6340_ = l_Lean_Expr_const___override(v___x_6339_, v___x_6338_);
return v___x_6340_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkEM(lean_object* v_p_6341_){
_start:
{
lean_object* v___x_6342_; lean_object* v___x_6343_; 
v___x_6342_ = lean_obj_once(&l_Lean_mkEM___closed__3, &l_Lean_mkEM___closed__3_once, _init_l_Lean_mkEM___closed__3);
v___x_6343_ = l_Lean_Expr_app___override(v___x_6342_, v_p_6341_);
return v___x_6343_;
}
}
static lean_object* _init_l_Lean_mkIff___closed__2(void){
_start:
{
lean_object* v___x_6347_; lean_object* v___x_6348_; lean_object* v___x_6349_; 
v___x_6347_ = lean_box(0);
v___x_6348_ = ((lean_object*)(l_Lean_mkIff___closed__1));
v___x_6349_ = l_Lean_Expr_const___override(v___x_6348_, v___x_6347_);
return v___x_6349_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIff(lean_object* v_p_6350_, lean_object* v_q_6351_){
_start:
{
lean_object* v___x_6352_; lean_object* v___x_6353_; 
v___x_6352_ = lean_obj_once(&l_Lean_mkIff___closed__2, &l_Lean_mkIff___closed__2_once, _init_l_Lean_mkIff___closed__2);
v___x_6353_ = l_Lean_mkAppB(v___x_6352_, v_p_6350_, v_q_6351_);
return v___x_6353_;
}
}
static lean_object* _init_l_Lean_Nat_mkType(void){
_start:
{
lean_object* v___x_6354_; 
v___x_6354_ = lean_obj_once(&l_Lean_Literal_type___closed__2, &l_Lean_Literal_type___closed__2_once, _init_l_Lean_Literal_type___closed__2);
return v___x_6354_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstAdd___closed__2(void){
_start:
{
lean_object* v___x_6358_; lean_object* v___x_6359_; lean_object* v___x_6360_; 
v___x_6358_ = lean_box(0);
v___x_6359_ = ((lean_object*)(l_Lean_Nat_mkInstAdd___closed__1));
v___x_6360_ = l_Lean_Expr_const___override(v___x_6359_, v___x_6358_);
return v___x_6360_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstAdd(void){
_start:
{
lean_object* v___x_6361_; 
v___x_6361_ = lean_obj_once(&l_Lean_Nat_mkInstAdd___closed__2, &l_Lean_Nat_mkInstAdd___closed__2_once, _init_l_Lean_Nat_mkInstAdd___closed__2);
return v___x_6361_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHAdd___closed__2(void){
_start:
{
lean_object* v___x_6365_; lean_object* v___x_6366_; lean_object* v___x_6367_; 
v___x_6365_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6366_ = ((lean_object*)(l_Lean_Nat_mkInstHAdd___closed__1));
v___x_6367_ = l_Lean_Expr_const___override(v___x_6366_, v___x_6365_);
return v___x_6367_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHAdd___closed__3(void){
_start:
{
lean_object* v___x_6368_; lean_object* v___x_6369_; lean_object* v___x_6370_; lean_object* v___x_6371_; 
v___x_6368_ = l_Lean_Nat_mkInstAdd;
v___x_6369_ = l_Lean_Nat_mkType;
v___x_6370_ = lean_obj_once(&l_Lean_Nat_mkInstHAdd___closed__2, &l_Lean_Nat_mkInstHAdd___closed__2_once, _init_l_Lean_Nat_mkInstHAdd___closed__2);
v___x_6371_ = l_Lean_mkAppB(v___x_6370_, v___x_6369_, v___x_6368_);
return v___x_6371_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHAdd(void){
_start:
{
lean_object* v___x_6372_; 
v___x_6372_ = lean_obj_once(&l_Lean_Nat_mkInstHAdd___closed__3, &l_Lean_Nat_mkInstHAdd___closed__3_once, _init_l_Lean_Nat_mkInstHAdd___closed__3);
return v___x_6372_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstSub___closed__2(void){
_start:
{
lean_object* v___x_6376_; lean_object* v___x_6377_; lean_object* v___x_6378_; 
v___x_6376_ = lean_box(0);
v___x_6377_ = ((lean_object*)(l_Lean_Nat_mkInstSub___closed__1));
v___x_6378_ = l_Lean_Expr_const___override(v___x_6377_, v___x_6376_);
return v___x_6378_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstSub(void){
_start:
{
lean_object* v___x_6379_; 
v___x_6379_ = lean_obj_once(&l_Lean_Nat_mkInstSub___closed__2, &l_Lean_Nat_mkInstSub___closed__2_once, _init_l_Lean_Nat_mkInstSub___closed__2);
return v___x_6379_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHSub___closed__2(void){
_start:
{
lean_object* v___x_6383_; lean_object* v___x_6384_; lean_object* v___x_6385_; 
v___x_6383_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6384_ = ((lean_object*)(l_Lean_Nat_mkInstHSub___closed__1));
v___x_6385_ = l_Lean_Expr_const___override(v___x_6384_, v___x_6383_);
return v___x_6385_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHSub___closed__3(void){
_start:
{
lean_object* v___x_6386_; lean_object* v___x_6387_; lean_object* v___x_6388_; lean_object* v___x_6389_; 
v___x_6386_ = l_Lean_Nat_mkInstSub;
v___x_6387_ = l_Lean_Nat_mkType;
v___x_6388_ = lean_obj_once(&l_Lean_Nat_mkInstHSub___closed__2, &l_Lean_Nat_mkInstHSub___closed__2_once, _init_l_Lean_Nat_mkInstHSub___closed__2);
v___x_6389_ = l_Lean_mkAppB(v___x_6388_, v___x_6387_, v___x_6386_);
return v___x_6389_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHSub(void){
_start:
{
lean_object* v___x_6390_; 
v___x_6390_ = lean_obj_once(&l_Lean_Nat_mkInstHSub___closed__3, &l_Lean_Nat_mkInstHSub___closed__3_once, _init_l_Lean_Nat_mkInstHSub___closed__3);
return v___x_6390_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstMul___closed__2(void){
_start:
{
lean_object* v___x_6394_; lean_object* v___x_6395_; lean_object* v___x_6396_; 
v___x_6394_ = lean_box(0);
v___x_6395_ = ((lean_object*)(l_Lean_Nat_mkInstMul___closed__1));
v___x_6396_ = l_Lean_Expr_const___override(v___x_6395_, v___x_6394_);
return v___x_6396_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstMul(void){
_start:
{
lean_object* v___x_6397_; 
v___x_6397_ = lean_obj_once(&l_Lean_Nat_mkInstMul___closed__2, &l_Lean_Nat_mkInstMul___closed__2_once, _init_l_Lean_Nat_mkInstMul___closed__2);
return v___x_6397_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMul___closed__2(void){
_start:
{
lean_object* v___x_6401_; lean_object* v___x_6402_; lean_object* v___x_6403_; 
v___x_6401_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6402_ = ((lean_object*)(l_Lean_Nat_mkInstHMul___closed__1));
v___x_6403_ = l_Lean_Expr_const___override(v___x_6402_, v___x_6401_);
return v___x_6403_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMul___closed__3(void){
_start:
{
lean_object* v___x_6404_; lean_object* v___x_6405_; lean_object* v___x_6406_; lean_object* v___x_6407_; 
v___x_6404_ = l_Lean_Nat_mkInstMul;
v___x_6405_ = l_Lean_Nat_mkType;
v___x_6406_ = lean_obj_once(&l_Lean_Nat_mkInstHMul___closed__2, &l_Lean_Nat_mkInstHMul___closed__2_once, _init_l_Lean_Nat_mkInstHMul___closed__2);
v___x_6407_ = l_Lean_mkAppB(v___x_6406_, v___x_6405_, v___x_6404_);
return v___x_6407_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMul(void){
_start:
{
lean_object* v___x_6408_; 
v___x_6408_ = lean_obj_once(&l_Lean_Nat_mkInstHMul___closed__3, &l_Lean_Nat_mkInstHMul___closed__3_once, _init_l_Lean_Nat_mkInstHMul___closed__3);
return v___x_6408_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstDiv___closed__2(void){
_start:
{
lean_object* v___x_6413_; lean_object* v___x_6414_; lean_object* v___x_6415_; 
v___x_6413_ = lean_box(0);
v___x_6414_ = ((lean_object*)(l_Lean_Nat_mkInstDiv___closed__1));
v___x_6415_ = l_Lean_Expr_const___override(v___x_6414_, v___x_6413_);
return v___x_6415_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstDiv(void){
_start:
{
lean_object* v___x_6416_; 
v___x_6416_ = lean_obj_once(&l_Lean_Nat_mkInstDiv___closed__2, &l_Lean_Nat_mkInstDiv___closed__2_once, _init_l_Lean_Nat_mkInstDiv___closed__2);
return v___x_6416_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHDiv___closed__2(void){
_start:
{
lean_object* v___x_6420_; lean_object* v___x_6421_; lean_object* v___x_6422_; 
v___x_6420_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6421_ = ((lean_object*)(l_Lean_Nat_mkInstHDiv___closed__1));
v___x_6422_ = l_Lean_Expr_const___override(v___x_6421_, v___x_6420_);
return v___x_6422_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHDiv___closed__3(void){
_start:
{
lean_object* v___x_6423_; lean_object* v___x_6424_; lean_object* v___x_6425_; lean_object* v___x_6426_; 
v___x_6423_ = l_Lean_Nat_mkInstDiv;
v___x_6424_ = l_Lean_Nat_mkType;
v___x_6425_ = lean_obj_once(&l_Lean_Nat_mkInstHDiv___closed__2, &l_Lean_Nat_mkInstHDiv___closed__2_once, _init_l_Lean_Nat_mkInstHDiv___closed__2);
v___x_6426_ = l_Lean_mkAppB(v___x_6425_, v___x_6424_, v___x_6423_);
return v___x_6426_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHDiv(void){
_start:
{
lean_object* v___x_6427_; 
v___x_6427_ = lean_obj_once(&l_Lean_Nat_mkInstHDiv___closed__3, &l_Lean_Nat_mkInstHDiv___closed__3_once, _init_l_Lean_Nat_mkInstHDiv___closed__3);
return v___x_6427_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstMod___closed__2(void){
_start:
{
lean_object* v___x_6432_; lean_object* v___x_6433_; lean_object* v___x_6434_; 
v___x_6432_ = lean_box(0);
v___x_6433_ = ((lean_object*)(l_Lean_Nat_mkInstMod___closed__1));
v___x_6434_ = l_Lean_Expr_const___override(v___x_6433_, v___x_6432_);
return v___x_6434_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstMod(void){
_start:
{
lean_object* v___x_6435_; 
v___x_6435_ = lean_obj_once(&l_Lean_Nat_mkInstMod___closed__2, &l_Lean_Nat_mkInstMod___closed__2_once, _init_l_Lean_Nat_mkInstMod___closed__2);
return v___x_6435_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMod___closed__2(void){
_start:
{
lean_object* v___x_6439_; lean_object* v___x_6440_; lean_object* v___x_6441_; 
v___x_6439_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6440_ = ((lean_object*)(l_Lean_Nat_mkInstHMod___closed__1));
v___x_6441_ = l_Lean_Expr_const___override(v___x_6440_, v___x_6439_);
return v___x_6441_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMod___closed__3(void){
_start:
{
lean_object* v___x_6442_; lean_object* v___x_6443_; lean_object* v___x_6444_; lean_object* v___x_6445_; 
v___x_6442_ = l_Lean_Nat_mkInstMod;
v___x_6443_ = l_Lean_Nat_mkType;
v___x_6444_ = lean_obj_once(&l_Lean_Nat_mkInstHMod___closed__2, &l_Lean_Nat_mkInstHMod___closed__2_once, _init_l_Lean_Nat_mkInstHMod___closed__2);
v___x_6445_ = l_Lean_mkAppB(v___x_6444_, v___x_6443_, v___x_6442_);
return v___x_6445_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMod(void){
_start:
{
lean_object* v___x_6446_; 
v___x_6446_ = lean_obj_once(&l_Lean_Nat_mkInstHMod___closed__3, &l_Lean_Nat_mkInstHMod___closed__3_once, _init_l_Lean_Nat_mkInstHMod___closed__3);
return v___x_6446_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstNatPow___closed__2(void){
_start:
{
lean_object* v___x_6450_; lean_object* v___x_6451_; lean_object* v___x_6452_; 
v___x_6450_ = lean_box(0);
v___x_6451_ = ((lean_object*)(l_Lean_Nat_mkInstNatPow___closed__1));
v___x_6452_ = l_Lean_Expr_const___override(v___x_6451_, v___x_6450_);
return v___x_6452_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstNatPow(void){
_start:
{
lean_object* v___x_6453_; 
v___x_6453_ = lean_obj_once(&l_Lean_Nat_mkInstNatPow___closed__2, &l_Lean_Nat_mkInstNatPow___closed__2_once, _init_l_Lean_Nat_mkInstNatPow___closed__2);
return v___x_6453_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstPow___closed__2(void){
_start:
{
lean_object* v___x_6457_; lean_object* v___x_6458_; lean_object* v___x_6459_; 
v___x_6457_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6458_ = ((lean_object*)(l_Lean_Nat_mkInstPow___closed__1));
v___x_6459_ = l_Lean_Expr_const___override(v___x_6458_, v___x_6457_);
return v___x_6459_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstPow___closed__3(void){
_start:
{
lean_object* v___x_6460_; lean_object* v___x_6461_; lean_object* v___x_6462_; lean_object* v___x_6463_; 
v___x_6460_ = l_Lean_Nat_mkInstNatPow;
v___x_6461_ = l_Lean_Nat_mkType;
v___x_6462_ = lean_obj_once(&l_Lean_Nat_mkInstPow___closed__2, &l_Lean_Nat_mkInstPow___closed__2_once, _init_l_Lean_Nat_mkInstPow___closed__2);
v___x_6463_ = l_Lean_mkAppB(v___x_6462_, v___x_6461_, v___x_6460_);
return v___x_6463_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstPow(void){
_start:
{
lean_object* v___x_6464_; 
v___x_6464_ = lean_obj_once(&l_Lean_Nat_mkInstPow___closed__3, &l_Lean_Nat_mkInstPow___closed__3_once, _init_l_Lean_Nat_mkInstPow___closed__3);
return v___x_6464_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHPow___closed__3(void){
_start:
{
lean_object* v___x_6471_; lean_object* v___x_6472_; lean_object* v___x_6473_; 
v___x_6471_ = ((lean_object*)(l_Lean_Nat_mkInstHPow___closed__2));
v___x_6472_ = ((lean_object*)(l_Lean_Nat_mkInstHPow___closed__1));
v___x_6473_ = l_Lean_Expr_const___override(v___x_6472_, v___x_6471_);
return v___x_6473_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHPow___closed__4(void){
_start:
{
lean_object* v___x_6474_; lean_object* v___x_6475_; lean_object* v___x_6476_; lean_object* v___x_6477_; 
v___x_6474_ = l_Lean_Nat_mkInstPow;
v___x_6475_ = l_Lean_Nat_mkType;
v___x_6476_ = lean_obj_once(&l_Lean_Nat_mkInstHPow___closed__3, &l_Lean_Nat_mkInstHPow___closed__3_once, _init_l_Lean_Nat_mkInstHPow___closed__3);
v___x_6477_ = l_Lean_mkApp3(v___x_6476_, v___x_6475_, v___x_6475_, v___x_6474_);
return v___x_6477_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHPow(void){
_start:
{
lean_object* v___x_6478_; 
v___x_6478_ = lean_obj_once(&l_Lean_Nat_mkInstHPow___closed__4, &l_Lean_Nat_mkInstHPow___closed__4_once, _init_l_Lean_Nat_mkInstHPow___closed__4);
return v___x_6478_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstLT___closed__2(void){
_start:
{
lean_object* v___x_6482_; lean_object* v___x_6483_; lean_object* v___x_6484_; 
v___x_6482_ = lean_box(0);
v___x_6483_ = ((lean_object*)(l_Lean_Nat_mkInstLT___closed__1));
v___x_6484_ = l_Lean_Expr_const___override(v___x_6483_, v___x_6482_);
return v___x_6484_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstLT(void){
_start:
{
lean_object* v___x_6485_; 
v___x_6485_ = lean_obj_once(&l_Lean_Nat_mkInstLT___closed__2, &l_Lean_Nat_mkInstLT___closed__2_once, _init_l_Lean_Nat_mkInstLT___closed__2);
return v___x_6485_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstLE___closed__2(void){
_start:
{
lean_object* v___x_6489_; lean_object* v___x_6490_; lean_object* v___x_6491_; 
v___x_6489_ = lean_box(0);
v___x_6490_ = ((lean_object*)(l_Lean_Nat_mkInstLE___closed__1));
v___x_6491_ = l_Lean_Expr_const___override(v___x_6490_, v___x_6489_);
return v___x_6491_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstLE(void){
_start:
{
lean_object* v___x_6492_; 
v___x_6492_ = lean_obj_once(&l_Lean_Nat_mkInstLE___closed__2, &l_Lean_Nat_mkInstLE___closed__2_once, _init_l_Lean_Nat_mkInstLE___closed__2);
return v___x_6492_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3(void){
_start:
{
lean_object* v___x_6498_; lean_object* v___x_6499_; 
v___x_6498_ = lean_unsigned_to_nat(0u);
v___x_6499_ = l_Lean_Level_ofNat(v___x_6498_);
return v___x_6499_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4(void){
_start:
{
lean_object* v___x_6500_; lean_object* v___x_6501_; lean_object* v___x_6502_; 
v___x_6500_ = lean_box(0);
v___x_6501_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__3, &l___private_Lean_Expr_0__Lean_natAddFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3);
v___x_6502_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6502_, 0, v___x_6501_);
lean_ctor_set(v___x_6502_, 1, v___x_6500_);
return v___x_6502_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__5(void){
_start:
{
lean_object* v___x_6503_; lean_object* v___x_6504_; lean_object* v___x_6505_; 
v___x_6503_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6504_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__3, &l___private_Lean_Expr_0__Lean_natAddFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3);
v___x_6505_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6505_, 0, v___x_6504_);
lean_ctor_set(v___x_6505_, 1, v___x_6503_);
return v___x_6505_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6(void){
_start:
{
lean_object* v___x_6506_; lean_object* v___x_6507_; lean_object* v___x_6508_; 
v___x_6506_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__5, &l___private_Lean_Expr_0__Lean_natAddFn___closed__5_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__5);
v___x_6507_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__3, &l___private_Lean_Expr_0__Lean_natAddFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3);
v___x_6508_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6508_, 0, v___x_6507_);
lean_ctor_set(v___x_6508_, 1, v___x_6506_);
return v___x_6508_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__7(void){
_start:
{
lean_object* v___x_6509_; lean_object* v___x_6510_; lean_object* v___x_6511_; 
v___x_6509_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6510_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natAddFn___closed__2));
v___x_6511_ = l_Lean_Expr_const___override(v___x_6510_, v___x_6509_);
return v___x_6511_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__8(void){
_start:
{
lean_object* v___x_6512_; lean_object* v___x_6513_; lean_object* v___x_6514_; lean_object* v___x_6515_; 
v___x_6512_ = l_Lean_Nat_mkInstHAdd;
v___x_6513_ = l_Lean_Nat_mkType;
v___x_6514_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__7, &l___private_Lean_Expr_0__Lean_natAddFn___closed__7_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__7);
v___x_6515_ = l_Lean_mkApp4(v___x_6514_, v___x_6513_, v___x_6513_, v___x_6513_, v___x_6512_);
return v___x_6515_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn(void){
_start:
{
lean_object* v___x_6516_; 
v___x_6516_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__8, &l___private_Lean_Expr_0__Lean_natAddFn___closed__8_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__8);
return v___x_6516_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__3(void){
_start:
{
lean_object* v___x_6522_; lean_object* v___x_6523_; lean_object* v___x_6524_; 
v___x_6522_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6523_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natSubFn___closed__2));
v___x_6524_ = l_Lean_Expr_const___override(v___x_6523_, v___x_6522_);
return v___x_6524_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__4(void){
_start:
{
lean_object* v___x_6525_; lean_object* v___x_6526_; lean_object* v___x_6527_; lean_object* v___x_6528_; 
v___x_6525_ = l_Lean_Nat_mkInstHSub;
v___x_6526_ = l_Lean_Nat_mkType;
v___x_6527_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natSubFn___closed__3, &l___private_Lean_Expr_0__Lean_natSubFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__3);
v___x_6528_ = l_Lean_mkApp4(v___x_6527_, v___x_6526_, v___x_6526_, v___x_6526_, v___x_6525_);
return v___x_6528_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natSubFn(void){
_start:
{
lean_object* v___x_6529_; 
v___x_6529_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natSubFn___closed__4, &l___private_Lean_Expr_0__Lean_natSubFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__4);
return v___x_6529_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__3(void){
_start:
{
lean_object* v___x_6535_; lean_object* v___x_6536_; lean_object* v___x_6537_; 
v___x_6535_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6536_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natMulFn___closed__2));
v___x_6537_ = l_Lean_Expr_const___override(v___x_6536_, v___x_6535_);
return v___x_6537_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__4(void){
_start:
{
lean_object* v___x_6538_; lean_object* v___x_6539_; lean_object* v___x_6540_; lean_object* v___x_6541_; 
v___x_6538_ = l_Lean_Nat_mkInstHMul;
v___x_6539_ = l_Lean_Nat_mkType;
v___x_6540_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natMulFn___closed__3, &l___private_Lean_Expr_0__Lean_natMulFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__3);
v___x_6541_ = l_Lean_mkApp4(v___x_6540_, v___x_6539_, v___x_6539_, v___x_6539_, v___x_6538_);
return v___x_6541_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natMulFn(void){
_start:
{
lean_object* v___x_6542_; 
v___x_6542_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natMulFn___closed__4, &l___private_Lean_Expr_0__Lean_natMulFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__4);
return v___x_6542_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__3(void){
_start:
{
lean_object* v___x_6548_; lean_object* v___x_6549_; lean_object* v___x_6550_; 
v___x_6548_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6549_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natPowFn___closed__2));
v___x_6550_ = l_Lean_Expr_const___override(v___x_6549_, v___x_6548_);
return v___x_6550_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__4(void){
_start:
{
lean_object* v___x_6551_; lean_object* v___x_6552_; lean_object* v___x_6553_; lean_object* v___x_6554_; 
v___x_6551_ = l_Lean_Nat_mkInstHPow;
v___x_6552_ = l_Lean_Nat_mkType;
v___x_6553_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natPowFn___closed__3, &l___private_Lean_Expr_0__Lean_natPowFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__3);
v___x_6554_ = l_Lean_mkApp4(v___x_6553_, v___x_6552_, v___x_6552_, v___x_6552_, v___x_6551_);
return v___x_6554_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natPowFn(void){
_start:
{
lean_object* v___x_6555_; 
v___x_6555_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natPowFn___closed__4, &l___private_Lean_Expr_0__Lean_natPowFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__4);
return v___x_6555_;
}
}
static lean_object* _init_l_Lean_mkNatSucc___closed__2(void){
_start:
{
lean_object* v___x_6560_; lean_object* v___x_6561_; lean_object* v___x_6562_; 
v___x_6560_ = lean_box(0);
v___x_6561_ = ((lean_object*)(l_Lean_mkNatSucc___closed__1));
v___x_6562_ = l_Lean_Expr_const___override(v___x_6561_, v___x_6560_);
return v___x_6562_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatSucc(lean_object* v_a_6563_){
_start:
{
lean_object* v___x_6564_; lean_object* v___x_6565_; 
v___x_6564_ = lean_obj_once(&l_Lean_mkNatSucc___closed__2, &l_Lean_mkNatSucc___closed__2_once, _init_l_Lean_mkNatSucc___closed__2);
v___x_6565_ = l_Lean_Expr_app___override(v___x_6564_, v_a_6563_);
return v___x_6565_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatAdd(lean_object* v_a_6566_, lean_object* v_b_6567_){
_start:
{
lean_object* v___x_6568_; lean_object* v___x_6569_; 
v___x_6568_ = l___private_Lean_Expr_0__Lean_natAddFn;
v___x_6569_ = l_Lean_mkAppB(v___x_6568_, v_a_6566_, v_b_6567_);
return v___x_6569_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatSub(lean_object* v_a_6570_, lean_object* v_b_6571_){
_start:
{
lean_object* v___x_6572_; lean_object* v___x_6573_; 
v___x_6572_ = l___private_Lean_Expr_0__Lean_natSubFn;
v___x_6573_ = l_Lean_mkAppB(v___x_6572_, v_a_6570_, v_b_6571_);
return v___x_6573_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatMul(lean_object* v_a_6574_, lean_object* v_b_6575_){
_start:
{
lean_object* v___x_6576_; lean_object* v___x_6577_; 
v___x_6576_ = l___private_Lean_Expr_0__Lean_natMulFn;
v___x_6577_ = l_Lean_mkAppB(v___x_6576_, v_a_6574_, v_b_6575_);
return v___x_6577_;
}
}
static lean_object* _init_l_Lean_mkNatDiv___closed__3(void){
_start:
{
lean_object* v___x_6583_; lean_object* v___x_6584_; lean_object* v___x_6585_; 
v___x_6583_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6584_ = ((lean_object*)(l_Lean_mkNatDiv___closed__2));
v___x_6585_ = l_Lean_Expr_const___override(v___x_6584_, v___x_6583_);
return v___x_6585_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatDiv(lean_object* v_a_6586_, lean_object* v_b_6587_){
_start:
{
lean_object* v___x_6588_; lean_object* v___x_6589_; lean_object* v___x_6590_; lean_object* v___x_6591_; 
v___x_6588_ = lean_obj_once(&l_Lean_mkNatDiv___closed__3, &l_Lean_mkNatDiv___closed__3_once, _init_l_Lean_mkNatDiv___closed__3);
v___x_6589_ = l_Lean_Nat_mkType;
v___x_6590_ = l_Lean_Nat_mkInstHDiv;
v___x_6591_ = l_Lean_mkApp6(v___x_6588_, v___x_6589_, v___x_6589_, v___x_6589_, v___x_6590_, v_a_6586_, v_b_6587_);
return v___x_6591_;
}
}
static lean_object* _init_l_Lean_mkNatMod___closed__3(void){
_start:
{
lean_object* v___x_6597_; lean_object* v___x_6598_; lean_object* v___x_6599_; 
v___x_6597_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6598_ = ((lean_object*)(l_Lean_mkNatMod___closed__2));
v___x_6599_ = l_Lean_Expr_const___override(v___x_6598_, v___x_6597_);
return v___x_6599_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatMod(lean_object* v_a_6600_, lean_object* v_b_6601_){
_start:
{
lean_object* v___x_6602_; lean_object* v___x_6603_; lean_object* v___x_6604_; lean_object* v___x_6605_; 
v___x_6602_ = lean_obj_once(&l_Lean_mkNatMod___closed__3, &l_Lean_mkNatMod___closed__3_once, _init_l_Lean_mkNatMod___closed__3);
v___x_6603_ = l_Lean_Nat_mkType;
v___x_6604_ = l_Lean_Nat_mkInstHMod;
v___x_6605_ = l_Lean_mkApp6(v___x_6602_, v___x_6603_, v___x_6603_, v___x_6603_, v___x_6604_, v_a_6600_, v_b_6601_);
return v___x_6605_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatPow(lean_object* v_a_6606_, lean_object* v_b_6607_){
_start:
{
lean_object* v___x_6608_; lean_object* v___x_6609_; 
v___x_6608_ = l___private_Lean_Expr_0__Lean_natPowFn;
v___x_6609_ = l_Lean_mkAppB(v___x_6608_, v_a_6606_, v_b_6607_);
return v___x_6609_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__3(void){
_start:
{
lean_object* v___x_6615_; lean_object* v___x_6616_; lean_object* v___x_6617_; 
v___x_6615_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6616_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natLEPred___closed__2));
v___x_6617_ = l_Lean_Expr_const___override(v___x_6616_, v___x_6615_);
return v___x_6617_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__4(void){
_start:
{
lean_object* v___x_6618_; lean_object* v___x_6619_; lean_object* v___x_6620_; lean_object* v___x_6621_; 
v___x_6618_ = l_Lean_Nat_mkInstLE;
v___x_6619_ = l_Lean_Nat_mkType;
v___x_6620_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natLEPred___closed__3, &l___private_Lean_Expr_0__Lean_natLEPred___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__3);
v___x_6621_ = l_Lean_mkAppB(v___x_6620_, v___x_6619_, v___x_6618_);
return v___x_6621_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natLEPred(void){
_start:
{
lean_object* v___x_6622_; 
v___x_6622_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natLEPred___closed__4, &l___private_Lean_Expr_0__Lean_natLEPred___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__4);
return v___x_6622_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatLE(lean_object* v_a_6623_, lean_object* v_b_6624_){
_start:
{
lean_object* v___x_6625_; lean_object* v___x_6626_; 
v___x_6625_ = l___private_Lean_Expr_0__Lean_natLEPred;
v___x_6626_ = l_Lean_mkAppB(v___x_6625_, v_a_6623_, v_b_6624_);
return v___x_6626_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__0(void){
_start:
{
lean_object* v___x_6627_; lean_object* v___x_6628_; 
v___x_6627_ = lean_unsigned_to_nat(1u);
v___x_6628_ = l_Lean_Level_ofNat(v___x_6627_);
return v___x_6628_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__1(void){
_start:
{
lean_object* v___x_6629_; lean_object* v___x_6630_; lean_object* v___x_6631_; 
v___x_6629_ = lean_box(0);
v___x_6630_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__0, &l___private_Lean_Expr_0__Lean_natEqPred___closed__0_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__0);
v___x_6631_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6631_, 0, v___x_6630_);
lean_ctor_set(v___x_6631_, 1, v___x_6629_);
return v___x_6631_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2(void){
_start:
{
lean_object* v___x_6632_; lean_object* v___x_6633_; lean_object* v___x_6634_; 
v___x_6632_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__1, &l___private_Lean_Expr_0__Lean_natEqPred___closed__1_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__1);
v___x_6633_ = ((lean_object*)(l_Lean_isLHSGoal_x3f___closed__1));
v___x_6634_ = l_Lean_Expr_const___override(v___x_6633_, v___x_6632_);
return v___x_6634_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__3(void){
_start:
{
lean_object* v___x_6635_; lean_object* v___x_6636_; lean_object* v___x_6637_; 
v___x_6635_ = l_Lean_Nat_mkType;
v___x_6636_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_6637_ = l_Lean_Expr_app___override(v___x_6636_, v___x_6635_);
return v___x_6637_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred(void){
_start:
{
lean_object* v___x_6638_; 
v___x_6638_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__3, &l___private_Lean_Expr_0__Lean_natEqPred___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__3);
return v___x_6638_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatEq(lean_object* v_a_6639_, lean_object* v_b_6640_){
_start:
{
lean_object* v___x_6641_; lean_object* v___x_6642_; 
v___x_6641_ = l___private_Lean_Expr_0__Lean_natEqPred;
v___x_6642_ = l_Lean_mkAppB(v___x_6641_, v_a_6639_, v_b_6640_);
return v___x_6642_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_propEq___closed__0(void){
_start:
{
lean_object* v___x_6643_; lean_object* v___x_6644_; 
v___x_6643_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__3, &l___private_Lean_Expr_0__Lean_natAddFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3);
v___x_6644_ = l_Lean_Expr_sort___override(v___x_6643_);
return v___x_6644_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_propEq___closed__1(void){
_start:
{
lean_object* v___x_6645_; lean_object* v___x_6646_; lean_object* v___x_6647_; 
v___x_6645_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_propEq___closed__0, &l___private_Lean_Expr_0__Lean_propEq___closed__0_once, _init_l___private_Lean_Expr_0__Lean_propEq___closed__0);
v___x_6646_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_6647_ = l_Lean_Expr_app___override(v___x_6646_, v___x_6645_);
return v___x_6647_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_propEq(void){
_start:
{
lean_object* v___x_6648_; 
v___x_6648_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_propEq___closed__1, &l___private_Lean_Expr_0__Lean_propEq___closed__1_once, _init_l___private_Lean_Expr_0__Lean_propEq___closed__1);
return v___x_6648_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPropEq(lean_object* v_a_6649_, lean_object* v_b_6650_){
_start:
{
lean_object* v___x_6651_; lean_object* v___x_6652_; 
v___x_6651_ = l___private_Lean_Expr_0__Lean_propEq;
v___x_6652_ = l_Lean_mkAppB(v___x_6651_, v_a_6649_, v_b_6650_);
return v___x_6652_;
}
}
static lean_object* _init_l_Lean_Int_mkType___closed__2(void){
_start:
{
lean_object* v___x_6656_; lean_object* v___x_6657_; lean_object* v___x_6658_; 
v___x_6656_ = lean_box(0);
v___x_6657_ = ((lean_object*)(l_Lean_Int_mkType___closed__1));
v___x_6658_ = l_Lean_Expr_const___override(v___x_6657_, v___x_6656_);
return v___x_6658_;
}
}
static lean_object* _init_l_Lean_Int_mkType(void){
_start:
{
lean_object* v___x_6659_; 
v___x_6659_ = lean_obj_once(&l_Lean_Int_mkType___closed__2, &l_Lean_Int_mkType___closed__2_once, _init_l_Lean_Int_mkType___closed__2);
return v___x_6659_;
}
}
static lean_object* _init_l_Lean_Int_mkInstNeg___closed__2(void){
_start:
{
lean_object* v___x_6664_; lean_object* v___x_6665_; lean_object* v___x_6666_; 
v___x_6664_ = lean_box(0);
v___x_6665_ = ((lean_object*)(l_Lean_Int_mkInstNeg___closed__1));
v___x_6666_ = l_Lean_Expr_const___override(v___x_6665_, v___x_6664_);
return v___x_6666_;
}
}
static lean_object* _init_l_Lean_Int_mkInstNeg(void){
_start:
{
lean_object* v___x_6667_; 
v___x_6667_ = lean_obj_once(&l_Lean_Int_mkInstNeg___closed__2, &l_Lean_Int_mkInstNeg___closed__2_once, _init_l_Lean_Int_mkInstNeg___closed__2);
return v___x_6667_;
}
}
static lean_object* _init_l_Lean_Int_mkInstAdd___closed__2(void){
_start:
{
lean_object* v___x_6672_; lean_object* v___x_6673_; lean_object* v___x_6674_; 
v___x_6672_ = lean_box(0);
v___x_6673_ = ((lean_object*)(l_Lean_Int_mkInstAdd___closed__1));
v___x_6674_ = l_Lean_Expr_const___override(v___x_6673_, v___x_6672_);
return v___x_6674_;
}
}
static lean_object* _init_l_Lean_Int_mkInstAdd(void){
_start:
{
lean_object* v___x_6675_; 
v___x_6675_ = lean_obj_once(&l_Lean_Int_mkInstAdd___closed__2, &l_Lean_Int_mkInstAdd___closed__2_once, _init_l_Lean_Int_mkInstAdd___closed__2);
return v___x_6675_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHAdd___closed__0(void){
_start:
{
lean_object* v___x_6676_; lean_object* v___x_6677_; lean_object* v___x_6678_; lean_object* v___x_6679_; 
v___x_6676_ = l_Lean_Int_mkInstAdd;
v___x_6677_ = l_Lean_Int_mkType;
v___x_6678_ = lean_obj_once(&l_Lean_Nat_mkInstHAdd___closed__2, &l_Lean_Nat_mkInstHAdd___closed__2_once, _init_l_Lean_Nat_mkInstHAdd___closed__2);
v___x_6679_ = l_Lean_mkAppB(v___x_6678_, v___x_6677_, v___x_6676_);
return v___x_6679_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHAdd(void){
_start:
{
lean_object* v___x_6680_; 
v___x_6680_ = lean_obj_once(&l_Lean_Int_mkInstHAdd___closed__0, &l_Lean_Int_mkInstHAdd___closed__0_once, _init_l_Lean_Int_mkInstHAdd___closed__0);
return v___x_6680_;
}
}
static lean_object* _init_l_Lean_Int_mkInstSub___closed__2(void){
_start:
{
lean_object* v___x_6685_; lean_object* v___x_6686_; lean_object* v___x_6687_; 
v___x_6685_ = lean_box(0);
v___x_6686_ = ((lean_object*)(l_Lean_Int_mkInstSub___closed__1));
v___x_6687_ = l_Lean_Expr_const___override(v___x_6686_, v___x_6685_);
return v___x_6687_;
}
}
static lean_object* _init_l_Lean_Int_mkInstSub(void){
_start:
{
lean_object* v___x_6688_; 
v___x_6688_ = lean_obj_once(&l_Lean_Int_mkInstSub___closed__2, &l_Lean_Int_mkInstSub___closed__2_once, _init_l_Lean_Int_mkInstSub___closed__2);
return v___x_6688_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHSub___closed__0(void){
_start:
{
lean_object* v___x_6689_; lean_object* v___x_6690_; lean_object* v___x_6691_; lean_object* v___x_6692_; 
v___x_6689_ = l_Lean_Int_mkInstSub;
v___x_6690_ = l_Lean_Int_mkType;
v___x_6691_ = lean_obj_once(&l_Lean_Nat_mkInstHSub___closed__2, &l_Lean_Nat_mkInstHSub___closed__2_once, _init_l_Lean_Nat_mkInstHSub___closed__2);
v___x_6692_ = l_Lean_mkAppB(v___x_6691_, v___x_6690_, v___x_6689_);
return v___x_6692_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHSub(void){
_start:
{
lean_object* v___x_6693_; 
v___x_6693_ = lean_obj_once(&l_Lean_Int_mkInstHSub___closed__0, &l_Lean_Int_mkInstHSub___closed__0_once, _init_l_Lean_Int_mkInstHSub___closed__0);
return v___x_6693_;
}
}
static lean_object* _init_l_Lean_Int_mkInstMul___closed__2(void){
_start:
{
lean_object* v___x_6698_; lean_object* v___x_6699_; lean_object* v___x_6700_; 
v___x_6698_ = lean_box(0);
v___x_6699_ = ((lean_object*)(l_Lean_Int_mkInstMul___closed__1));
v___x_6700_ = l_Lean_Expr_const___override(v___x_6699_, v___x_6698_);
return v___x_6700_;
}
}
static lean_object* _init_l_Lean_Int_mkInstMul(void){
_start:
{
lean_object* v___x_6701_; 
v___x_6701_ = lean_obj_once(&l_Lean_Int_mkInstMul___closed__2, &l_Lean_Int_mkInstMul___closed__2_once, _init_l_Lean_Int_mkInstMul___closed__2);
return v___x_6701_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHMul___closed__0(void){
_start:
{
lean_object* v___x_6702_; lean_object* v___x_6703_; lean_object* v___x_6704_; lean_object* v___x_6705_; 
v___x_6702_ = l_Lean_Int_mkInstMul;
v___x_6703_ = l_Lean_Int_mkType;
v___x_6704_ = lean_obj_once(&l_Lean_Nat_mkInstHMul___closed__2, &l_Lean_Nat_mkInstHMul___closed__2_once, _init_l_Lean_Nat_mkInstHMul___closed__2);
v___x_6705_ = l_Lean_mkAppB(v___x_6704_, v___x_6703_, v___x_6702_);
return v___x_6705_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHMul(void){
_start:
{
lean_object* v___x_6706_; 
v___x_6706_ = lean_obj_once(&l_Lean_Int_mkInstHMul___closed__0, &l_Lean_Int_mkInstHMul___closed__0_once, _init_l_Lean_Int_mkInstHMul___closed__0);
return v___x_6706_;
}
}
static lean_object* _init_l_Lean_Int_mkInstDiv___closed__1(void){
_start:
{
lean_object* v___x_6710_; lean_object* v___x_6711_; lean_object* v___x_6712_; 
v___x_6710_ = lean_box(0);
v___x_6711_ = ((lean_object*)(l_Lean_Int_mkInstDiv___closed__0));
v___x_6712_ = l_Lean_Expr_const___override(v___x_6711_, v___x_6710_);
return v___x_6712_;
}
}
static lean_object* _init_l_Lean_Int_mkInstDiv(void){
_start:
{
lean_object* v___x_6713_; 
v___x_6713_ = lean_obj_once(&l_Lean_Int_mkInstDiv___closed__1, &l_Lean_Int_mkInstDiv___closed__1_once, _init_l_Lean_Int_mkInstDiv___closed__1);
return v___x_6713_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHDiv___closed__0(void){
_start:
{
lean_object* v___x_6714_; lean_object* v___x_6715_; lean_object* v___x_6716_; lean_object* v___x_6717_; 
v___x_6714_ = l_Lean_Int_mkInstDiv;
v___x_6715_ = l_Lean_Int_mkType;
v___x_6716_ = lean_obj_once(&l_Lean_Nat_mkInstHDiv___closed__2, &l_Lean_Nat_mkInstHDiv___closed__2_once, _init_l_Lean_Nat_mkInstHDiv___closed__2);
v___x_6717_ = l_Lean_mkAppB(v___x_6716_, v___x_6715_, v___x_6714_);
return v___x_6717_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHDiv(void){
_start:
{
lean_object* v___x_6718_; 
v___x_6718_ = lean_obj_once(&l_Lean_Int_mkInstHDiv___closed__0, &l_Lean_Int_mkInstHDiv___closed__0_once, _init_l_Lean_Int_mkInstHDiv___closed__0);
return v___x_6718_;
}
}
static lean_object* _init_l_Lean_Int_mkInstMod___closed__1(void){
_start:
{
lean_object* v___x_6722_; lean_object* v___x_6723_; lean_object* v___x_6724_; 
v___x_6722_ = lean_box(0);
v___x_6723_ = ((lean_object*)(l_Lean_Int_mkInstMod___closed__0));
v___x_6724_ = l_Lean_Expr_const___override(v___x_6723_, v___x_6722_);
return v___x_6724_;
}
}
static lean_object* _init_l_Lean_Int_mkInstMod(void){
_start:
{
lean_object* v___x_6725_; 
v___x_6725_ = lean_obj_once(&l_Lean_Int_mkInstMod___closed__1, &l_Lean_Int_mkInstMod___closed__1_once, _init_l_Lean_Int_mkInstMod___closed__1);
return v___x_6725_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHMod___closed__0(void){
_start:
{
lean_object* v___x_6726_; lean_object* v___x_6727_; lean_object* v___x_6728_; lean_object* v___x_6729_; 
v___x_6726_ = l_Lean_Int_mkInstMod;
v___x_6727_ = l_Lean_Int_mkType;
v___x_6728_ = lean_obj_once(&l_Lean_Nat_mkInstHMod___closed__2, &l_Lean_Nat_mkInstHMod___closed__2_once, _init_l_Lean_Nat_mkInstHMod___closed__2);
v___x_6729_ = l_Lean_mkAppB(v___x_6728_, v___x_6727_, v___x_6726_);
return v___x_6729_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHMod(void){
_start:
{
lean_object* v___x_6730_; 
v___x_6730_ = lean_obj_once(&l_Lean_Int_mkInstHMod___closed__0, &l_Lean_Int_mkInstHMod___closed__0_once, _init_l_Lean_Int_mkInstHMod___closed__0);
return v___x_6730_;
}
}
static lean_object* _init_l_Lean_Int_mkInstPow___closed__2(void){
_start:
{
lean_object* v___x_6735_; lean_object* v___x_6736_; lean_object* v___x_6737_; 
v___x_6735_ = lean_box(0);
v___x_6736_ = ((lean_object*)(l_Lean_Int_mkInstPow___closed__1));
v___x_6737_ = l_Lean_Expr_const___override(v___x_6736_, v___x_6735_);
return v___x_6737_;
}
}
static lean_object* _init_l_Lean_Int_mkInstPow(void){
_start:
{
lean_object* v___x_6738_; 
v___x_6738_ = lean_obj_once(&l_Lean_Int_mkInstPow___closed__2, &l_Lean_Int_mkInstPow___closed__2_once, _init_l_Lean_Int_mkInstPow___closed__2);
return v___x_6738_;
}
}
static lean_object* _init_l_Lean_Int_mkInstPowNat___closed__0(void){
_start:
{
lean_object* v___x_6739_; lean_object* v___x_6740_; lean_object* v___x_6741_; lean_object* v___x_6742_; 
v___x_6739_ = l_Lean_Int_mkInstPow;
v___x_6740_ = l_Lean_Int_mkType;
v___x_6741_ = lean_obj_once(&l_Lean_Nat_mkInstPow___closed__2, &l_Lean_Nat_mkInstPow___closed__2_once, _init_l_Lean_Nat_mkInstPow___closed__2);
v___x_6742_ = l_Lean_mkAppB(v___x_6741_, v___x_6740_, v___x_6739_);
return v___x_6742_;
}
}
static lean_object* _init_l_Lean_Int_mkInstPowNat(void){
_start:
{
lean_object* v___x_6743_; 
v___x_6743_ = lean_obj_once(&l_Lean_Int_mkInstPowNat___closed__0, &l_Lean_Int_mkInstPowNat___closed__0_once, _init_l_Lean_Int_mkInstPowNat___closed__0);
return v___x_6743_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHPow___closed__0(void){
_start:
{
lean_object* v___x_6744_; lean_object* v___x_6745_; lean_object* v___x_6746_; lean_object* v___x_6747_; lean_object* v___x_6748_; 
v___x_6744_ = l_Lean_Int_mkInstPowNat;
v___x_6745_ = l_Lean_Nat_mkType;
v___x_6746_ = l_Lean_Int_mkType;
v___x_6747_ = lean_obj_once(&l_Lean_Nat_mkInstHPow___closed__3, &l_Lean_Nat_mkInstHPow___closed__3_once, _init_l_Lean_Nat_mkInstHPow___closed__3);
v___x_6748_ = l_Lean_mkApp3(v___x_6747_, v___x_6746_, v___x_6745_, v___x_6744_);
return v___x_6748_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHPow(void){
_start:
{
lean_object* v___x_6749_; 
v___x_6749_ = lean_obj_once(&l_Lean_Int_mkInstHPow___closed__0, &l_Lean_Int_mkInstHPow___closed__0_once, _init_l_Lean_Int_mkInstHPow___closed__0);
return v___x_6749_;
}
}
static lean_object* _init_l_Lean_Int_mkInstLT___closed__2(void){
_start:
{
lean_object* v___x_6754_; lean_object* v___x_6755_; lean_object* v___x_6756_; 
v___x_6754_ = lean_box(0);
v___x_6755_ = ((lean_object*)(l_Lean_Int_mkInstLT___closed__1));
v___x_6756_ = l_Lean_Expr_const___override(v___x_6755_, v___x_6754_);
return v___x_6756_;
}
}
static lean_object* _init_l_Lean_Int_mkInstLT(void){
_start:
{
lean_object* v___x_6757_; 
v___x_6757_ = lean_obj_once(&l_Lean_Int_mkInstLT___closed__2, &l_Lean_Int_mkInstLT___closed__2_once, _init_l_Lean_Int_mkInstLT___closed__2);
return v___x_6757_;
}
}
static lean_object* _init_l_Lean_Int_mkInstLE___closed__2(void){
_start:
{
lean_object* v___x_6762_; lean_object* v___x_6763_; lean_object* v___x_6764_; 
v___x_6762_ = lean_box(0);
v___x_6763_ = ((lean_object*)(l_Lean_Int_mkInstLE___closed__1));
v___x_6764_ = l_Lean_Expr_const___override(v___x_6763_, v___x_6762_);
return v___x_6764_;
}
}
static lean_object* _init_l_Lean_Int_mkInstLE(void){
_start:
{
lean_object* v___x_6765_; 
v___x_6765_ = lean_obj_once(&l_Lean_Int_mkInstLE___closed__2, &l_Lean_Int_mkInstLE___closed__2_once, _init_l_Lean_Int_mkInstLE___closed__2);
return v___x_6765_;
}
}
static lean_object* _init_l_Lean_Int_mkInstNatCast___closed__2(void){
_start:
{
lean_object* v___x_6769_; lean_object* v___x_6770_; lean_object* v___x_6771_; 
v___x_6769_ = lean_box(0);
v___x_6770_ = ((lean_object*)(l_Lean_Int_mkInstNatCast___closed__1));
v___x_6771_ = l_Lean_Expr_const___override(v___x_6770_, v___x_6769_);
return v___x_6771_;
}
}
static lean_object* _init_l_Lean_Int_mkInstNatCast(void){
_start:
{
lean_object* v___x_6772_; 
v___x_6772_ = lean_obj_once(&l_Lean_Int_mkInstNatCast___closed__2, &l_Lean_Int_mkInstNatCast___closed__2_once, _init_l_Lean_Int_mkInstNatCast___closed__2);
return v___x_6772_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNegFn___closed__0(void){
_start:
{
lean_object* v___x_6773_; lean_object* v___x_6774_; lean_object* v___x_6775_; 
v___x_6773_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6774_ = ((lean_object*)(l_Lean_Expr_int_x3f___closed__2));
v___x_6775_ = l_Lean_Expr_const___override(v___x_6774_, v___x_6773_);
return v___x_6775_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNegFn___closed__1(void){
_start:
{
lean_object* v___x_6776_; lean_object* v___x_6777_; lean_object* v___x_6778_; lean_object* v___x_6779_; 
v___x_6776_ = l_Lean_Int_mkInstNeg;
v___x_6777_ = l_Lean_Int_mkType;
v___x_6778_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intNegFn___closed__0, &l___private_Lean_Expr_0__Lean_intNegFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intNegFn___closed__0);
v___x_6779_ = l_Lean_mkAppB(v___x_6778_, v___x_6777_, v___x_6776_);
return v___x_6779_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNegFn(void){
_start:
{
lean_object* v___x_6780_; 
v___x_6780_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intNegFn___closed__1, &l___private_Lean_Expr_0__Lean_intNegFn___closed__1_once, _init_l___private_Lean_Expr_0__Lean_intNegFn___closed__1);
return v___x_6780_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intAddFn___closed__0(void){
_start:
{
lean_object* v___x_6781_; lean_object* v___x_6782_; lean_object* v___x_6783_; lean_object* v___x_6784_; 
v___x_6781_ = l_Lean_Int_mkInstHAdd;
v___x_6782_ = l_Lean_Int_mkType;
v___x_6783_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__7, &l___private_Lean_Expr_0__Lean_natAddFn___closed__7_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__7);
v___x_6784_ = l_Lean_mkApp4(v___x_6783_, v___x_6782_, v___x_6782_, v___x_6782_, v___x_6781_);
return v___x_6784_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intAddFn(void){
_start:
{
lean_object* v___x_6785_; 
v___x_6785_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intAddFn___closed__0, &l___private_Lean_Expr_0__Lean_intAddFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intAddFn___closed__0);
return v___x_6785_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intSubFn___closed__0(void){
_start:
{
lean_object* v___x_6786_; lean_object* v___x_6787_; lean_object* v___x_6788_; lean_object* v___x_6789_; 
v___x_6786_ = l_Lean_Int_mkInstHSub;
v___x_6787_ = l_Lean_Int_mkType;
v___x_6788_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natSubFn___closed__3, &l___private_Lean_Expr_0__Lean_natSubFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__3);
v___x_6789_ = l_Lean_mkApp4(v___x_6788_, v___x_6787_, v___x_6787_, v___x_6787_, v___x_6786_);
return v___x_6789_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intSubFn(void){
_start:
{
lean_object* v___x_6790_; 
v___x_6790_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intSubFn___closed__0, &l___private_Lean_Expr_0__Lean_intSubFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intSubFn___closed__0);
return v___x_6790_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intMulFn___closed__0(void){
_start:
{
lean_object* v___x_6791_; lean_object* v___x_6792_; lean_object* v___x_6793_; lean_object* v___x_6794_; 
v___x_6791_ = l_Lean_Int_mkInstHMul;
v___x_6792_ = l_Lean_Int_mkType;
v___x_6793_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natMulFn___closed__3, &l___private_Lean_Expr_0__Lean_natMulFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__3);
v___x_6794_ = l_Lean_mkApp4(v___x_6793_, v___x_6792_, v___x_6792_, v___x_6792_, v___x_6791_);
return v___x_6794_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intMulFn(void){
_start:
{
lean_object* v___x_6795_; 
v___x_6795_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intMulFn___closed__0, &l___private_Lean_Expr_0__Lean_intMulFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intMulFn___closed__0);
return v___x_6795_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intDivFn___closed__0(void){
_start:
{
lean_object* v___x_6796_; lean_object* v___x_6797_; lean_object* v___x_6798_; lean_object* v___x_6799_; 
v___x_6796_ = l_Lean_Int_mkInstHDiv;
v___x_6797_ = l_Lean_Int_mkType;
v___x_6798_ = lean_obj_once(&l_Lean_mkNatDiv___closed__3, &l_Lean_mkNatDiv___closed__3_once, _init_l_Lean_mkNatDiv___closed__3);
v___x_6799_ = l_Lean_mkApp4(v___x_6798_, v___x_6797_, v___x_6797_, v___x_6797_, v___x_6796_);
return v___x_6799_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intDivFn(void){
_start:
{
lean_object* v___x_6800_; 
v___x_6800_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intDivFn___closed__0, &l___private_Lean_Expr_0__Lean_intDivFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intDivFn___closed__0);
return v___x_6800_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intModFn___closed__0(void){
_start:
{
lean_object* v___x_6801_; lean_object* v___x_6802_; lean_object* v___x_6803_; lean_object* v___x_6804_; 
v___x_6801_ = l_Lean_Int_mkInstHMod;
v___x_6802_ = l_Lean_Int_mkType;
v___x_6803_ = lean_obj_once(&l_Lean_mkNatMod___closed__3, &l_Lean_mkNatMod___closed__3_once, _init_l_Lean_mkNatMod___closed__3);
v___x_6804_ = l_Lean_mkApp4(v___x_6803_, v___x_6802_, v___x_6802_, v___x_6802_, v___x_6801_);
return v___x_6804_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intModFn(void){
_start:
{
lean_object* v___x_6805_; 
v___x_6805_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intModFn___closed__0, &l___private_Lean_Expr_0__Lean_intModFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intModFn___closed__0);
return v___x_6805_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0(void){
_start:
{
lean_object* v___x_6806_; lean_object* v___x_6807_; lean_object* v___x_6808_; lean_object* v___x_6809_; lean_object* v___x_6810_; 
v___x_6806_ = l_Lean_Int_mkInstHPow;
v___x_6807_ = l_Lean_Nat_mkType;
v___x_6808_ = l_Lean_Int_mkType;
v___x_6809_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natPowFn___closed__3, &l___private_Lean_Expr_0__Lean_natPowFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__3);
v___x_6810_ = l_Lean_mkApp4(v___x_6809_, v___x_6808_, v___x_6807_, v___x_6808_, v___x_6806_);
return v___x_6810_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intPowNatFn(void){
_start:
{
lean_object* v___x_6811_; 
v___x_6811_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0, &l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0);
return v___x_6811_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3(void){
_start:
{
lean_object* v___x_6817_; lean_object* v___x_6818_; lean_object* v___x_6819_; 
v___x_6817_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6818_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_intNatCastFn___closed__2));
v___x_6819_ = l_Lean_Expr_const___override(v___x_6818_, v___x_6817_);
return v___x_6819_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4(void){
_start:
{
lean_object* v___x_6820_; lean_object* v___x_6821_; lean_object* v___x_6822_; lean_object* v___x_6823_; 
v___x_6820_ = l_Lean_Int_mkInstNatCast;
v___x_6821_ = l_Lean_Int_mkType;
v___x_6822_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3, &l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3);
v___x_6823_ = l_Lean_mkAppB(v___x_6822_, v___x_6821_, v___x_6820_);
return v___x_6823_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNatCastFn(void){
_start:
{
lean_object* v___x_6824_; 
v___x_6824_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4, &l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4);
return v___x_6824_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntNeg(lean_object* v_a_6825_){
_start:
{
lean_object* v___x_6826_; lean_object* v___x_6827_; 
v___x_6826_ = l___private_Lean_Expr_0__Lean_intNegFn;
v___x_6827_ = l_Lean_Expr_app___override(v___x_6826_, v_a_6825_);
return v___x_6827_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntAdd(lean_object* v_a_6828_, lean_object* v_b_6829_){
_start:
{
lean_object* v___x_6830_; lean_object* v___x_6831_; 
v___x_6830_ = l___private_Lean_Expr_0__Lean_intAddFn;
v___x_6831_ = l_Lean_mkAppB(v___x_6830_, v_a_6828_, v_b_6829_);
return v___x_6831_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntSub(lean_object* v_a_6832_, lean_object* v_b_6833_){
_start:
{
lean_object* v___x_6834_; lean_object* v___x_6835_; 
v___x_6834_ = l___private_Lean_Expr_0__Lean_intSubFn;
v___x_6835_ = l_Lean_mkAppB(v___x_6834_, v_a_6832_, v_b_6833_);
return v___x_6835_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntMul(lean_object* v_a_6836_, lean_object* v_b_6837_){
_start:
{
lean_object* v___x_6838_; lean_object* v___x_6839_; 
v___x_6838_ = l___private_Lean_Expr_0__Lean_intMulFn;
v___x_6839_ = l_Lean_mkAppB(v___x_6838_, v_a_6836_, v_b_6837_);
return v___x_6839_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntDiv(lean_object* v_a_6840_, lean_object* v_b_6841_){
_start:
{
lean_object* v___x_6842_; lean_object* v___x_6843_; 
v___x_6842_ = l___private_Lean_Expr_0__Lean_intDivFn;
v___x_6843_ = l_Lean_mkAppB(v___x_6842_, v_a_6840_, v_b_6841_);
return v___x_6843_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntMod(lean_object* v_a_6844_, lean_object* v_b_6845_){
_start:
{
lean_object* v___x_6846_; lean_object* v___x_6847_; 
v___x_6846_ = l___private_Lean_Expr_0__Lean_intModFn;
v___x_6847_ = l_Lean_mkAppB(v___x_6846_, v_a_6844_, v_b_6845_);
return v___x_6847_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntNatCast(lean_object* v_a_6848_){
_start:
{
lean_object* v___x_6849_; lean_object* v___x_6850_; 
v___x_6849_ = l___private_Lean_Expr_0__Lean_intNatCastFn;
v___x_6850_ = l_Lean_Expr_app___override(v___x_6849_, v_a_6848_);
return v___x_6850_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntPowNat(lean_object* v_a_6851_, lean_object* v_b_6852_){
_start:
{
lean_object* v___x_6853_; lean_object* v___x_6854_; 
v___x_6853_ = l___private_Lean_Expr_0__Lean_intPowNatFn;
v___x_6854_ = l_Lean_mkAppB(v___x_6853_, v_a_6851_, v_b_6852_);
return v___x_6854_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLEPred___closed__0(void){
_start:
{
lean_object* v___x_6855_; lean_object* v___x_6856_; lean_object* v___x_6857_; lean_object* v___x_6858_; 
v___x_6855_ = l_Lean_Int_mkInstLE;
v___x_6856_ = l_Lean_Int_mkType;
v___x_6857_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natLEPred___closed__3, &l___private_Lean_Expr_0__Lean_natLEPred___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__3);
v___x_6858_ = l_Lean_mkAppB(v___x_6857_, v___x_6856_, v___x_6855_);
return v___x_6858_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLEPred(void){
_start:
{
lean_object* v___x_6859_; 
v___x_6859_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intLEPred___closed__0, &l___private_Lean_Expr_0__Lean_intLEPred___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intLEPred___closed__0);
return v___x_6859_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntLE(lean_object* v_a_6860_, lean_object* v_b_6861_){
_start:
{
lean_object* v___x_6862_; lean_object* v___x_6863_; 
v___x_6862_ = l___private_Lean_Expr_0__Lean_intLEPred;
v___x_6863_ = l_Lean_mkAppB(v___x_6862_, v_a_6860_, v_b_6861_);
return v___x_6863_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLTPred___closed__3(void){
_start:
{
lean_object* v___x_6869_; lean_object* v___x_6870_; lean_object* v___x_6871_; 
v___x_6869_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6870_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_intLTPred___closed__2));
v___x_6871_ = l_Lean_Expr_const___override(v___x_6870_, v___x_6869_);
return v___x_6871_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLTPred___closed__4(void){
_start:
{
lean_object* v___x_6872_; lean_object* v___x_6873_; lean_object* v___x_6874_; lean_object* v___x_6875_; 
v___x_6872_ = l_Lean_Int_mkInstLT;
v___x_6873_ = l_Lean_Int_mkType;
v___x_6874_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intLTPred___closed__3, &l___private_Lean_Expr_0__Lean_intLTPred___closed__3_once, _init_l___private_Lean_Expr_0__Lean_intLTPred___closed__3);
v___x_6875_ = l_Lean_mkAppB(v___x_6874_, v___x_6873_, v___x_6872_);
return v___x_6875_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLTPred(void){
_start:
{
lean_object* v___x_6876_; 
v___x_6876_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intLTPred___closed__4, &l___private_Lean_Expr_0__Lean_intLTPred___closed__4_once, _init_l___private_Lean_Expr_0__Lean_intLTPred___closed__4);
return v___x_6876_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntLT(lean_object* v_a_6877_, lean_object* v_b_6878_){
_start:
{
lean_object* v___x_6879_; lean_object* v___x_6880_; 
v___x_6879_ = l___private_Lean_Expr_0__Lean_intLTPred;
v___x_6880_ = l_Lean_mkAppB(v___x_6879_, v_a_6877_, v_b_6878_);
return v___x_6880_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intEqPred___closed__0(void){
_start:
{
lean_object* v___x_6881_; lean_object* v___x_6882_; lean_object* v___x_6883_; 
v___x_6881_ = l_Lean_Int_mkType;
v___x_6882_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_6883_ = l_Lean_Expr_app___override(v___x_6882_, v___x_6881_);
return v___x_6883_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intEqPred(void){
_start:
{
lean_object* v___x_6884_; 
v___x_6884_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intEqPred___closed__0, &l___private_Lean_Expr_0__Lean_intEqPred___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intEqPred___closed__0);
return v___x_6884_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntEq(lean_object* v_a_6885_, lean_object* v_b_6886_){
_start:
{
lean_object* v___x_6887_; lean_object* v___x_6888_; 
v___x_6887_ = l___private_Lean_Expr_0__Lean_intEqPred;
v___x_6888_ = l_Lean_mkAppB(v___x_6887_, v_a_6885_, v_b_6886_);
return v___x_6888_;
}
}
static lean_object* _init_l_Lean_mkIntDvd___closed__3(void){
_start:
{
lean_object* v___x_6894_; lean_object* v___x_6895_; lean_object* v___x_6896_; 
v___x_6894_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6895_ = ((lean_object*)(l_Lean_mkIntDvd___closed__2));
v___x_6896_ = l_Lean_Expr_const___override(v___x_6895_, v___x_6894_);
return v___x_6896_;
}
}
static lean_object* _init_l_Lean_mkIntDvd___closed__6(void){
_start:
{
lean_object* v___x_6901_; lean_object* v___x_6902_; lean_object* v___x_6903_; 
v___x_6901_ = lean_box(0);
v___x_6902_ = ((lean_object*)(l_Lean_mkIntDvd___closed__5));
v___x_6903_ = l_Lean_Expr_const___override(v___x_6902_, v___x_6901_);
return v___x_6903_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntDvd(lean_object* v_a_6904_, lean_object* v_b_6905_){
_start:
{
lean_object* v___x_6906_; lean_object* v___x_6907_; lean_object* v___x_6908_; lean_object* v___x_6909_; 
v___x_6906_ = lean_obj_once(&l_Lean_mkIntDvd___closed__3, &l_Lean_mkIntDvd___closed__3_once, _init_l_Lean_mkIntDvd___closed__3);
v___x_6907_ = l_Lean_Int_mkType;
v___x_6908_ = lean_obj_once(&l_Lean_mkIntDvd___closed__6, &l_Lean_mkIntDvd___closed__6_once, _init_l_Lean_mkIntDvd___closed__6);
v___x_6909_ = l_Lean_mkApp4(v___x_6906_, v___x_6907_, v___x_6908_, v_a_6904_, v_b_6905_);
return v___x_6909_;
}
}
static lean_object* _init_l_Lean_mkIntLit___closed__2(void){
_start:
{
lean_object* v___x_6913_; lean_object* v___x_6914_; lean_object* v___x_6915_; 
v___x_6913_ = lean_box(0);
v___x_6914_ = ((lean_object*)(l_Lean_mkIntLit___closed__1));
v___x_6915_ = l_Lean_Expr_const___override(v___x_6914_, v___x_6913_);
return v___x_6915_;
}
}
static lean_object* _init_l_Lean_mkIntLit___closed__3(void){
_start:
{
lean_object* v___x_6916_; lean_object* v___x_6917_; 
v___x_6916_ = lean_unsigned_to_nat(0u);
v___x_6917_ = lean_nat_to_int(v___x_6916_);
return v___x_6917_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntLit(lean_object* v_n_6918_){
_start:
{
lean_object* v___x_6919_; lean_object* v_r_6920_; lean_object* v___x_6921_; lean_object* v___x_6922_; lean_object* v___x_6923_; lean_object* v___x_6924_; lean_object* v_r_6925_; lean_object* v___x_6926_; uint8_t v___x_6927_; 
v___x_6919_ = lean_nat_abs(v_n_6918_);
v_r_6920_ = l_Lean_mkRawNatLit(v___x_6919_);
v___x_6921_ = lean_obj_once(&l_Lean_mkNatLitCore___closed__4, &l_Lean_mkNatLitCore___closed__4_once, _init_l_Lean_mkNatLitCore___closed__4);
v___x_6922_ = l_Lean_Int_mkType;
v___x_6923_ = lean_obj_once(&l_Lean_mkIntLit___closed__2, &l_Lean_mkIntLit___closed__2_once, _init_l_Lean_mkIntLit___closed__2);
lean_inc_ref(v_r_6920_);
v___x_6924_ = l_Lean_Expr_app___override(v___x_6923_, v_r_6920_);
v_r_6925_ = l_Lean_mkApp3(v___x_6921_, v___x_6922_, v_r_6920_, v___x_6924_);
v___x_6926_ = lean_obj_once(&l_Lean_mkIntLit___closed__3, &l_Lean_mkIntLit___closed__3_once, _init_l_Lean_mkIntLit___closed__3);
v___x_6927_ = lean_int_dec_lt(v_n_6918_, v___x_6926_);
if (v___x_6927_ == 0)
{
return v_r_6925_;
}
else
{
lean_object* v___x_6928_; 
v___x_6928_ = l_Lean_mkIntNeg(v_r_6925_);
return v___x_6928_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntLit___boxed(lean_object* v_n_6929_){
_start:
{
lean_object* v_res_6930_; 
v_res_6930_ = l_Lean_mkIntLit(v_n_6929_);
lean_dec(v_n_6929_);
return v_res_6930_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__2(void){
_start:
{
lean_object* v___x_6935_; lean_object* v___x_6936_; 
v___x_6935_ = lean_box(0);
v___x_6936_ = l_Lean_Level_succ___override(v___x_6935_);
return v___x_6936_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__3(void){
_start:
{
lean_object* v___x_6937_; lean_object* v___x_6938_; lean_object* v___x_6939_; 
v___x_6937_ = lean_box(0);
v___x_6938_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__2, &l_Lean_reflBoolTrue___closed__2_once, _init_l_Lean_reflBoolTrue___closed__2);
v___x_6939_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6939_, 0, v___x_6938_);
lean_ctor_set(v___x_6939_, 1, v___x_6937_);
return v___x_6939_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__4(void){
_start:
{
lean_object* v___x_6940_; lean_object* v___x_6941_; lean_object* v___x_6942_; 
v___x_6940_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__3, &l_Lean_reflBoolTrue___closed__3_once, _init_l_Lean_reflBoolTrue___closed__3);
v___x_6941_ = ((lean_object*)(l_Lean_reflBoolTrue___closed__1));
v___x_6942_ = l_Lean_Expr_const___override(v___x_6941_, v___x_6940_);
return v___x_6942_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__6(void){
_start:
{
lean_object* v___x_6945_; lean_object* v___x_6946_; lean_object* v___x_6947_; 
v___x_6945_ = lean_box(0);
v___x_6946_ = ((lean_object*)(l_Lean_reflBoolTrue___closed__5));
v___x_6947_ = l_Lean_Expr_const___override(v___x_6946_, v___x_6945_);
return v___x_6947_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__7(void){
_start:
{
lean_object* v___x_6948_; lean_object* v___x_6949_; lean_object* v___x_6950_; 
v___x_6948_ = lean_box(0);
v___x_6949_ = ((lean_object*)(l_Lean_Expr_isBoolTrue___closed__0));
v___x_6950_ = l_Lean_Expr_const___override(v___x_6949_, v___x_6948_);
return v___x_6950_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__8(void){
_start:
{
lean_object* v___x_6951_; lean_object* v___x_6952_; lean_object* v___x_6953_; lean_object* v___x_6954_; 
v___x_6951_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__7, &l_Lean_reflBoolTrue___closed__7_once, _init_l_Lean_reflBoolTrue___closed__7);
v___x_6952_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__6, &l_Lean_reflBoolTrue___closed__6_once, _init_l_Lean_reflBoolTrue___closed__6);
v___x_6953_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__4, &l_Lean_reflBoolTrue___closed__4_once, _init_l_Lean_reflBoolTrue___closed__4);
v___x_6954_ = l_Lean_mkAppB(v___x_6953_, v___x_6952_, v___x_6951_);
return v___x_6954_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue(void){
_start:
{
lean_object* v___x_6955_; 
v___x_6955_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__8, &l_Lean_reflBoolTrue___closed__8_once, _init_l_Lean_reflBoolTrue___closed__8);
return v___x_6955_;
}
}
static lean_object* _init_l_Lean_reflBoolFalse___closed__0(void){
_start:
{
lean_object* v___x_6956_; lean_object* v___x_6957_; lean_object* v___x_6958_; 
v___x_6956_ = lean_box(0);
v___x_6957_ = ((lean_object*)(l_Lean_Expr_isBoolFalse___closed__2));
v___x_6958_ = l_Lean_Expr_const___override(v___x_6957_, v___x_6956_);
return v___x_6958_;
}
}
static lean_object* _init_l_Lean_reflBoolFalse___closed__1(void){
_start:
{
lean_object* v___x_6959_; lean_object* v___x_6960_; lean_object* v___x_6961_; lean_object* v___x_6962_; 
v___x_6959_ = lean_obj_once(&l_Lean_reflBoolFalse___closed__0, &l_Lean_reflBoolFalse___closed__0_once, _init_l_Lean_reflBoolFalse___closed__0);
v___x_6960_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__6, &l_Lean_reflBoolTrue___closed__6_once, _init_l_Lean_reflBoolTrue___closed__6);
v___x_6961_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__4, &l_Lean_reflBoolTrue___closed__4_once, _init_l_Lean_reflBoolTrue___closed__4);
v___x_6962_ = l_Lean_mkAppB(v___x_6961_, v___x_6960_, v___x_6959_);
return v___x_6962_;
}
}
static lean_object* _init_l_Lean_reflBoolFalse(void){
_start:
{
lean_object* v___x_6963_; 
v___x_6963_ = lean_obj_once(&l_Lean_reflBoolFalse___closed__1, &l_Lean_reflBoolFalse___closed__1_once, _init_l_Lean_reflBoolFalse___closed__1);
return v___x_6963_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolTrue___closed__2(void){
_start:
{
lean_object* v___x_6967_; lean_object* v___x_6968_; lean_object* v___x_6969_; 
v___x_6967_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6968_ = ((lean_object*)(l_Lean_eagerReflBoolTrue___closed__1));
v___x_6969_ = l_Lean_Expr_const___override(v___x_6968_, v___x_6967_);
return v___x_6969_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolTrue___closed__3(void){
_start:
{
lean_object* v___x_6970_; lean_object* v___x_6971_; lean_object* v___x_6972_; lean_object* v___x_6973_; 
v___x_6970_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__7, &l_Lean_reflBoolTrue___closed__7_once, _init_l_Lean_reflBoolTrue___closed__7);
v___x_6971_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__6, &l_Lean_reflBoolTrue___closed__6_once, _init_l_Lean_reflBoolTrue___closed__6);
v___x_6972_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_6973_ = l_Lean_mkApp3(v___x_6972_, v___x_6971_, v___x_6970_, v___x_6970_);
return v___x_6973_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolTrue___closed__4(void){
_start:
{
lean_object* v___x_6974_; lean_object* v___x_6975_; lean_object* v___x_6976_; lean_object* v___x_6977_; 
v___x_6974_ = l_Lean_reflBoolTrue;
v___x_6975_ = lean_obj_once(&l_Lean_eagerReflBoolTrue___closed__3, &l_Lean_eagerReflBoolTrue___closed__3_once, _init_l_Lean_eagerReflBoolTrue___closed__3);
v___x_6976_ = lean_obj_once(&l_Lean_eagerReflBoolTrue___closed__2, &l_Lean_eagerReflBoolTrue___closed__2_once, _init_l_Lean_eagerReflBoolTrue___closed__2);
v___x_6977_ = l_Lean_mkAppB(v___x_6976_, v___x_6975_, v___x_6974_);
return v___x_6977_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolTrue(void){
_start:
{
lean_object* v___x_6978_; 
v___x_6978_ = lean_obj_once(&l_Lean_eagerReflBoolTrue___closed__4, &l_Lean_eagerReflBoolTrue___closed__4_once, _init_l_Lean_eagerReflBoolTrue___closed__4);
return v___x_6978_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolFalse___closed__0(void){
_start:
{
lean_object* v___x_6979_; lean_object* v___x_6980_; lean_object* v___x_6981_; lean_object* v___x_6982_; 
v___x_6979_ = lean_obj_once(&l_Lean_reflBoolFalse___closed__0, &l_Lean_reflBoolFalse___closed__0_once, _init_l_Lean_reflBoolFalse___closed__0);
v___x_6980_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__6, &l_Lean_reflBoolTrue___closed__6_once, _init_l_Lean_reflBoolTrue___closed__6);
v___x_6981_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_6982_ = l_Lean_mkApp3(v___x_6981_, v___x_6980_, v___x_6979_, v___x_6979_);
return v___x_6982_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolFalse___closed__1(void){
_start:
{
lean_object* v___x_6983_; lean_object* v___x_6984_; lean_object* v___x_6985_; lean_object* v___x_6986_; 
v___x_6983_ = l_Lean_reflBoolFalse;
v___x_6984_ = lean_obj_once(&l_Lean_eagerReflBoolFalse___closed__0, &l_Lean_eagerReflBoolFalse___closed__0_once, _init_l_Lean_eagerReflBoolFalse___closed__0);
v___x_6985_ = lean_obj_once(&l_Lean_eagerReflBoolTrue___closed__2, &l_Lean_eagerReflBoolTrue___closed__2_once, _init_l_Lean_eagerReflBoolTrue___closed__2);
v___x_6986_ = l_Lean_mkAppB(v___x_6985_, v___x_6984_, v___x_6983_);
return v___x_6986_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolFalse(void){
_start:
{
lean_object* v___x_6987_; 
v___x_6987_ = lean_obj_once(&l_Lean_eagerReflBoolFalse___closed__1, &l_Lean_eagerReflBoolFalse___closed__1_once, _init_l_Lean_eagerReflBoolFalse___closed__1);
return v___x_6987_;
}
}
static lean_object* _init_l_Lean_Expr_replaceFn___closed__2(void){
_start:
{
lean_object* v___x_6990_; lean_object* v___x_6991_; lean_object* v___x_6992_; lean_object* v___x_6993_; lean_object* v___x_6994_; lean_object* v___x_6995_; 
v___x_6990_ = ((lean_object*)(l_Lean_Expr_replaceFn___closed__1));
v___x_6991_ = lean_unsigned_to_nat(9u);
v___x_6992_ = lean_unsigned_to_nat(2592u);
v___x_6993_ = ((lean_object*)(l_Lean_Expr_replaceFn___closed__0));
v___x_6994_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_6995_ = l_mkPanicMessageWithDecl(v___x_6994_, v___x_6993_, v___x_6992_, v___x_6991_, v___x_6990_);
return v___x_6995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFn(lean_object* v_e_6996_, lean_object* v_declName_6997_){
_start:
{
switch(lean_ptr_tag(v_e_6996_))
{
case 5:
{
lean_object* v_fn_6998_; lean_object* v_arg_6999_; lean_object* v___x_7000_; lean_object* v___x_7001_; 
v_fn_6998_ = lean_ctor_get(v_e_6996_, 0);
lean_inc_ref(v_fn_6998_);
v_arg_6999_ = lean_ctor_get(v_e_6996_, 1);
lean_inc_ref(v_arg_6999_);
lean_dec_ref_known(v_e_6996_, 2);
v___x_7000_ = l_Lean_Expr_replaceFn(v_fn_6998_, v_declName_6997_);
v___x_7001_ = l_Lean_Expr_app___override(v___x_7000_, v_arg_6999_);
return v___x_7001_;
}
case 4:
{
lean_object* v_us_7002_; lean_object* v___x_7003_; 
v_us_7002_ = lean_ctor_get(v_e_6996_, 1);
lean_inc(v_us_7002_);
lean_dec_ref_known(v_e_6996_, 2);
v___x_7003_ = l_Lean_Expr_const___override(v_declName_6997_, v_us_7002_);
return v___x_7003_;
}
default: 
{
lean_object* v___x_7004_; lean_object* v___x_7005_; 
lean_dec(v_declName_6997_);
lean_dec_ref(v_e_6996_);
v___x_7004_ = lean_obj_once(&l_Lean_Expr_replaceFn___closed__2, &l_Lean_Expr_replaceFn___closed__2_once, _init_l_Lean_Expr_replaceFn___closed__2);
v___x_7005_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_7004_);
return v___x_7005_;
}
}
}
}
lean_object* runtime_initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* runtime_initialize_Init_System_IO(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_LBool(uint8_t builtin);
lean_object* runtime_initialize_Lean_Level(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Expr(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_LBool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Level(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_instLTLiteral = _init_l_Lean_instLTLiteral();
lean_mark_persistent(l_Lean_instLTLiteral);
l_Lean_instInhabitedBinderInfo_default = _init_l_Lean_instInhabitedBinderInfo_default();
l_Lean_instInhabitedBinderInfo = _init_l_Lean_instInhabitedBinderInfo();
l_Lean_MData_empty = _init_l_Lean_MData_empty();
lean_mark_persistent(l_Lean_MData_empty);
l_Lean_instInhabitedData__1___aux__1 = _init_l_Lean_instInhabitedData__1___aux__1();
l_Lean_instInhabitedData__1 = _init_l_Lean_instInhabitedData__1();
l_Lean_instInhabitedFVarId_default = _init_l_Lean_instInhabitedFVarId_default();
lean_mark_persistent(l_Lean_instInhabitedFVarId_default);
l_Lean_instInhabitedFVarId = _init_l_Lean_instInhabitedFVarId();
lean_mark_persistent(l_Lean_instInhabitedFVarId);
l_Lean_instInhabitedFVarIdSet___aux__1 = _init_l_Lean_instInhabitedFVarIdSet___aux__1();
lean_mark_persistent(l_Lean_instInhabitedFVarIdSet___aux__1);
l_Lean_instInhabitedFVarIdSet = _init_l_Lean_instInhabitedFVarIdSet();
lean_mark_persistent(l_Lean_instInhabitedFVarIdSet);
l_Lean_instEmptyCollectionFVarIdSet___aux__1 = _init_l_Lean_instEmptyCollectionFVarIdSet___aux__1();
lean_mark_persistent(l_Lean_instEmptyCollectionFVarIdSet___aux__1);
l_Lean_instEmptyCollectionFVarIdSet = _init_l_Lean_instEmptyCollectionFVarIdSet();
lean_mark_persistent(l_Lean_instEmptyCollectionFVarIdSet);
l_Lean_instInhabitedFVarIdHashSet___aux__1 = _init_l_Lean_instInhabitedFVarIdHashSet___aux__1();
lean_mark_persistent(l_Lean_instInhabitedFVarIdHashSet___aux__1);
l_Lean_instInhabitedFVarIdHashSet = _init_l_Lean_instInhabitedFVarIdHashSet();
lean_mark_persistent(l_Lean_instInhabitedFVarIdHashSet);
l_Lean_instEmptyCollectionFVarIdHashSet___aux__1 = _init_l_Lean_instEmptyCollectionFVarIdHashSet___aux__1();
lean_mark_persistent(l_Lean_instEmptyCollectionFVarIdHashSet___aux__1);
l_Lean_instEmptyCollectionFVarIdHashSet = _init_l_Lean_instEmptyCollectionFVarIdHashSet();
lean_mark_persistent(l_Lean_instEmptyCollectionFVarIdHashSet);
l_Lean_instInhabitedMVarId_default = _init_l_Lean_instInhabitedMVarId_default();
lean_mark_persistent(l_Lean_instInhabitedMVarId_default);
l_Lean_instInhabitedMVarId = _init_l_Lean_instInhabitedMVarId();
lean_mark_persistent(l_Lean_instInhabitedMVarId);
l_Lean_instInhabitedMVarIdSet___aux__1 = _init_l_Lean_instInhabitedMVarIdSet___aux__1();
lean_mark_persistent(l_Lean_instInhabitedMVarIdSet___aux__1);
l_Lean_instInhabitedMVarIdSet = _init_l_Lean_instInhabitedMVarIdSet();
lean_mark_persistent(l_Lean_instInhabitedMVarIdSet);
l_Lean_instEmptyCollectionMVarIdSet___aux__1 = _init_l_Lean_instEmptyCollectionMVarIdSet___aux__1();
lean_mark_persistent(l_Lean_instEmptyCollectionMVarIdSet___aux__1);
l_Lean_instEmptyCollectionMVarIdSet = _init_l_Lean_instEmptyCollectionMVarIdSet();
lean_mark_persistent(l_Lean_instEmptyCollectionMVarIdSet);
l_Lean_instInhabitedExpr = _init_l_Lean_instInhabitedExpr();
lean_mark_persistent(l_Lean_instInhabitedExpr);
l_Lean_instInhabitedExprStructEq_default = _init_l_Lean_instInhabitedExprStructEq_default();
lean_mark_persistent(l_Lean_instInhabitedExprStructEq_default);
l_Lean_instInhabitedExprStructEq = _init_l_Lean_instInhabitedExprStructEq();
lean_mark_persistent(l_Lean_instInhabitedExprStructEq);
l_Lean_Nat_mkType = _init_l_Lean_Nat_mkType();
lean_mark_persistent(l_Lean_Nat_mkType);
l_Lean_Nat_mkInstAdd = _init_l_Lean_Nat_mkInstAdd();
lean_mark_persistent(l_Lean_Nat_mkInstAdd);
l_Lean_Nat_mkInstHAdd = _init_l_Lean_Nat_mkInstHAdd();
lean_mark_persistent(l_Lean_Nat_mkInstHAdd);
l_Lean_Nat_mkInstSub = _init_l_Lean_Nat_mkInstSub();
lean_mark_persistent(l_Lean_Nat_mkInstSub);
l_Lean_Nat_mkInstHSub = _init_l_Lean_Nat_mkInstHSub();
lean_mark_persistent(l_Lean_Nat_mkInstHSub);
l_Lean_Nat_mkInstMul = _init_l_Lean_Nat_mkInstMul();
lean_mark_persistent(l_Lean_Nat_mkInstMul);
l_Lean_Nat_mkInstHMul = _init_l_Lean_Nat_mkInstHMul();
lean_mark_persistent(l_Lean_Nat_mkInstHMul);
l_Lean_Nat_mkInstDiv = _init_l_Lean_Nat_mkInstDiv();
lean_mark_persistent(l_Lean_Nat_mkInstDiv);
l_Lean_Nat_mkInstHDiv = _init_l_Lean_Nat_mkInstHDiv();
lean_mark_persistent(l_Lean_Nat_mkInstHDiv);
l_Lean_Nat_mkInstMod = _init_l_Lean_Nat_mkInstMod();
lean_mark_persistent(l_Lean_Nat_mkInstMod);
l_Lean_Nat_mkInstHMod = _init_l_Lean_Nat_mkInstHMod();
lean_mark_persistent(l_Lean_Nat_mkInstHMod);
l_Lean_Nat_mkInstNatPow = _init_l_Lean_Nat_mkInstNatPow();
lean_mark_persistent(l_Lean_Nat_mkInstNatPow);
l_Lean_Nat_mkInstPow = _init_l_Lean_Nat_mkInstPow();
lean_mark_persistent(l_Lean_Nat_mkInstPow);
l_Lean_Nat_mkInstHPow = _init_l_Lean_Nat_mkInstHPow();
lean_mark_persistent(l_Lean_Nat_mkInstHPow);
l_Lean_Nat_mkInstLT = _init_l_Lean_Nat_mkInstLT();
lean_mark_persistent(l_Lean_Nat_mkInstLT);
l_Lean_Nat_mkInstLE = _init_l_Lean_Nat_mkInstLE();
lean_mark_persistent(l_Lean_Nat_mkInstLE);
l___private_Lean_Expr_0__Lean_natAddFn = _init_l___private_Lean_Expr_0__Lean_natAddFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_natAddFn);
l___private_Lean_Expr_0__Lean_natSubFn = _init_l___private_Lean_Expr_0__Lean_natSubFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_natSubFn);
l___private_Lean_Expr_0__Lean_natMulFn = _init_l___private_Lean_Expr_0__Lean_natMulFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_natMulFn);
l___private_Lean_Expr_0__Lean_natPowFn = _init_l___private_Lean_Expr_0__Lean_natPowFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_natPowFn);
l___private_Lean_Expr_0__Lean_natLEPred = _init_l___private_Lean_Expr_0__Lean_natLEPred();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_natLEPred);
l___private_Lean_Expr_0__Lean_natEqPred = _init_l___private_Lean_Expr_0__Lean_natEqPred();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_natEqPred);
l___private_Lean_Expr_0__Lean_propEq = _init_l___private_Lean_Expr_0__Lean_propEq();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_propEq);
l_Lean_Int_mkType = _init_l_Lean_Int_mkType();
lean_mark_persistent(l_Lean_Int_mkType);
l_Lean_Int_mkInstNeg = _init_l_Lean_Int_mkInstNeg();
lean_mark_persistent(l_Lean_Int_mkInstNeg);
l_Lean_Int_mkInstAdd = _init_l_Lean_Int_mkInstAdd();
lean_mark_persistent(l_Lean_Int_mkInstAdd);
l_Lean_Int_mkInstHAdd = _init_l_Lean_Int_mkInstHAdd();
lean_mark_persistent(l_Lean_Int_mkInstHAdd);
l_Lean_Int_mkInstSub = _init_l_Lean_Int_mkInstSub();
lean_mark_persistent(l_Lean_Int_mkInstSub);
l_Lean_Int_mkInstHSub = _init_l_Lean_Int_mkInstHSub();
lean_mark_persistent(l_Lean_Int_mkInstHSub);
l_Lean_Int_mkInstMul = _init_l_Lean_Int_mkInstMul();
lean_mark_persistent(l_Lean_Int_mkInstMul);
l_Lean_Int_mkInstHMul = _init_l_Lean_Int_mkInstHMul();
lean_mark_persistent(l_Lean_Int_mkInstHMul);
l_Lean_Int_mkInstDiv = _init_l_Lean_Int_mkInstDiv();
lean_mark_persistent(l_Lean_Int_mkInstDiv);
l_Lean_Int_mkInstHDiv = _init_l_Lean_Int_mkInstHDiv();
lean_mark_persistent(l_Lean_Int_mkInstHDiv);
l_Lean_Int_mkInstMod = _init_l_Lean_Int_mkInstMod();
lean_mark_persistent(l_Lean_Int_mkInstMod);
l_Lean_Int_mkInstHMod = _init_l_Lean_Int_mkInstHMod();
lean_mark_persistent(l_Lean_Int_mkInstHMod);
l_Lean_Int_mkInstPow = _init_l_Lean_Int_mkInstPow();
lean_mark_persistent(l_Lean_Int_mkInstPow);
l_Lean_Int_mkInstPowNat = _init_l_Lean_Int_mkInstPowNat();
lean_mark_persistent(l_Lean_Int_mkInstPowNat);
l_Lean_Int_mkInstHPow = _init_l_Lean_Int_mkInstHPow();
lean_mark_persistent(l_Lean_Int_mkInstHPow);
l_Lean_Int_mkInstLT = _init_l_Lean_Int_mkInstLT();
lean_mark_persistent(l_Lean_Int_mkInstLT);
l_Lean_Int_mkInstLE = _init_l_Lean_Int_mkInstLE();
lean_mark_persistent(l_Lean_Int_mkInstLE);
l_Lean_Int_mkInstNatCast = _init_l_Lean_Int_mkInstNatCast();
lean_mark_persistent(l_Lean_Int_mkInstNatCast);
l___private_Lean_Expr_0__Lean_intNegFn = _init_l___private_Lean_Expr_0__Lean_intNegFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intNegFn);
l___private_Lean_Expr_0__Lean_intAddFn = _init_l___private_Lean_Expr_0__Lean_intAddFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intAddFn);
l___private_Lean_Expr_0__Lean_intSubFn = _init_l___private_Lean_Expr_0__Lean_intSubFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intSubFn);
l___private_Lean_Expr_0__Lean_intMulFn = _init_l___private_Lean_Expr_0__Lean_intMulFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intMulFn);
l___private_Lean_Expr_0__Lean_intDivFn = _init_l___private_Lean_Expr_0__Lean_intDivFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intDivFn);
l___private_Lean_Expr_0__Lean_intModFn = _init_l___private_Lean_Expr_0__Lean_intModFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intModFn);
l___private_Lean_Expr_0__Lean_intPowNatFn = _init_l___private_Lean_Expr_0__Lean_intPowNatFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intPowNatFn);
l___private_Lean_Expr_0__Lean_intNatCastFn = _init_l___private_Lean_Expr_0__Lean_intNatCastFn();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intNatCastFn);
l___private_Lean_Expr_0__Lean_intLEPred = _init_l___private_Lean_Expr_0__Lean_intLEPred();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intLEPred);
l___private_Lean_Expr_0__Lean_intLTPred = _init_l___private_Lean_Expr_0__Lean_intLTPred();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intLTPred);
l___private_Lean_Expr_0__Lean_intEqPred = _init_l___private_Lean_Expr_0__Lean_intEqPred();
lean_mark_persistent(l___private_Lean_Expr_0__Lean_intEqPred);
l_Lean_reflBoolTrue = _init_l_Lean_reflBoolTrue();
lean_mark_persistent(l_Lean_reflBoolTrue);
l_Lean_reflBoolFalse = _init_l_Lean_reflBoolFalse();
lean_mark_persistent(l_Lean_reflBoolFalse);
l_Lean_eagerReflBoolTrue = _init_l_Lean_eagerReflBoolTrue();
lean_mark_persistent(l_Lean_eagerReflBoolTrue);
l_Lean_eagerReflBoolFalse = _init_l_Lean_eagerReflBoolFalse();
lean_mark_persistent(l_Lean_eagerReflBoolFalse);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Expr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* initialize_Init_System_IO(uint8_t builtin);
lean_object* initialize_Lean_Data_LBool(uint8_t builtin);
lean_object* initialize_Lean_Level(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Expr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_LBool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Level(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Expr(builtin);
}
#ifdef __cplusplus
}
#endif
