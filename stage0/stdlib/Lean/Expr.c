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
lean_object* v_size_660_; lean_object* v_k_661_; lean_object* v_v_662_; lean_object* v_l_663_; lean_object* v_r_664_; lean_object* v___x_666_; uint8_t v_isShared_667_; uint8_t v_isSharedCheck_944_; 
v_size_660_ = lean_ctor_get(v_t_659_, 0);
v_k_661_ = lean_ctor_get(v_t_659_, 1);
v_v_662_ = lean_ctor_get(v_t_659_, 2);
v_l_663_ = lean_ctor_get(v_t_659_, 3);
v_r_664_ = lean_ctor_get(v_t_659_, 4);
v_isSharedCheck_944_ = !lean_is_exclusive(v_t_659_);
if (v_isSharedCheck_944_ == 0)
{
v___x_666_ = v_t_659_;
v_isShared_667_ = v_isSharedCheck_944_;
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
v_isShared_667_ = v_isSharedCheck_944_;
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
lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_750_; 
lean_inc(v_l_675_);
lean_inc(v_v_674_);
lean_inc(v_k_673_);
lean_inc(v_size_672_);
v_isSharedCheck_750_ = !lean_is_exclusive(v_impl_669_);
if (v_isSharedCheck_750_ == 0)
{
lean_object* v_unused_751_; lean_object* v_unused_752_; lean_object* v_unused_753_; lean_object* v_unused_754_; lean_object* v_unused_755_; 
v_unused_751_ = lean_ctor_get(v_impl_669_, 4);
lean_dec(v_unused_751_);
v_unused_752_ = lean_ctor_get(v_impl_669_, 3);
lean_dec(v_unused_752_);
v_unused_753_ = lean_ctor_get(v_impl_669_, 2);
lean_dec(v_unused_753_);
v_unused_754_ = lean_ctor_get(v_impl_669_, 1);
lean_dec(v_unused_754_);
v_unused_755_ = lean_ctor_get(v_impl_669_, 0);
lean_dec(v_unused_755_);
v___x_686_ = v_impl_669_;
v_isShared_687_ = v_isSharedCheck_750_;
goto v_resetjp_685_;
}
else
{
lean_dec(v_impl_669_);
v___x_686_ = lean_box(0);
v_isShared_687_ = v_isSharedCheck_750_;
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
lean_del_object(v___x_666_);
v___x_731_ = lean_nat_add(v___x_670_, v_size_672_);
lean_dec(v_size_672_);
v___x_732_ = lean_nat_add(v___x_731_, v_size_671_);
lean_dec(v___x_731_);
v___x_733_ = lean_nat_add(v___x_670_, v_size_671_);
v___x_734_ = lean_nat_add(v___x_733_, v_size_689_);
lean_dec(v___x_733_);
lean_inc_ref(v_r_664_);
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
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v___x_734_);
lean_ctor_set(v_reuseFailAlloc_749_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_749_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_749_, 3, v_r_676_);
lean_ctor_set(v_reuseFailAlloc_749_, 4, v_r_664_);
v___x_736_ = v_reuseFailAlloc_749_;
goto v_reusejp_735_;
}
v_reusejp_735_:
{
lean_object* v___x_738_; uint8_t v_isShared_739_; uint8_t v_isSharedCheck_743_; 
v_isSharedCheck_743_ = !lean_is_exclusive(v_r_664_);
if (v_isSharedCheck_743_ == 0)
{
lean_object* v_unused_744_; lean_object* v_unused_745_; lean_object* v_unused_746_; lean_object* v_unused_747_; lean_object* v_unused_748_; 
v_unused_744_ = lean_ctor_get(v_r_664_, 4);
lean_dec(v_unused_744_);
v_unused_745_ = lean_ctor_get(v_r_664_, 3);
lean_dec(v_unused_745_);
v_unused_746_ = lean_ctor_get(v_r_664_, 2);
lean_dec(v_unused_746_);
v_unused_747_ = lean_ctor_get(v_r_664_, 1);
lean_dec(v_unused_747_);
v_unused_748_ = lean_ctor_get(v_r_664_, 0);
lean_dec(v_unused_748_);
v___x_738_ = v_r_664_;
v_isShared_739_ = v_isSharedCheck_743_;
goto v_resetjp_737_;
}
else
{
lean_dec(v_r_664_);
v___x_738_ = lean_box(0);
v_isShared_739_ = v_isSharedCheck_743_;
goto v_resetjp_737_;
}
v_resetjp_737_:
{
lean_object* v___x_741_; 
if (v_isShared_739_ == 0)
{
lean_ctor_set(v___x_738_, 4, v___x_736_);
lean_ctor_set(v___x_738_, 3, v_l_675_);
lean_ctor_set(v___x_738_, 2, v_v_674_);
lean_ctor_set(v___x_738_, 1, v_k_673_);
lean_ctor_set(v___x_738_, 0, v___x_732_);
v___x_741_ = v___x_738_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v___x_732_);
lean_ctor_set(v_reuseFailAlloc_742_, 1, v_k_673_);
lean_ctor_set(v_reuseFailAlloc_742_, 2, v_v_674_);
lean_ctor_set(v_reuseFailAlloc_742_, 3, v_l_675_);
lean_ctor_set(v_reuseFailAlloc_742_, 4, v___x_736_);
v___x_741_ = v_reuseFailAlloc_742_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
return v___x_741_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_756_; 
v_l_756_ = lean_ctor_get(v_impl_669_, 3);
if (!lean_is_scalar(v_l_756_))
{
lean_object* v_r_757_; lean_object* v_k_758_; lean_object* v_v_759_; lean_object* v___x_761_; uint8_t v_isShared_762_; uint8_t v_isSharedCheck_770_; 
lean_inc_ref(v_l_756_);
v_r_757_ = lean_ctor_get(v_impl_669_, 4);
v_k_758_ = lean_ctor_get(v_impl_669_, 1);
v_v_759_ = lean_ctor_get(v_impl_669_, 2);
v_isSharedCheck_770_ = !lean_is_exclusive(v_impl_669_);
if (v_isSharedCheck_770_ == 0)
{
lean_object* v_unused_771_; lean_object* v_unused_772_; 
v_unused_771_ = lean_ctor_get(v_impl_669_, 3);
lean_dec(v_unused_771_);
v_unused_772_ = lean_ctor_get(v_impl_669_, 0);
lean_dec(v_unused_772_);
v___x_761_ = v_impl_669_;
v_isShared_762_ = v_isSharedCheck_770_;
goto v_resetjp_760_;
}
else
{
lean_inc(v_r_757_);
lean_inc(v_v_759_);
lean_inc(v_k_758_);
lean_dec(v_impl_669_);
v___x_761_ = lean_box(0);
v_isShared_762_ = v_isSharedCheck_770_;
goto v_resetjp_760_;
}
v_resetjp_760_:
{
lean_object* v___x_763_; lean_object* v___x_765_; 
v___x_763_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_757_);
if (v_isShared_762_ == 0)
{
lean_ctor_set(v___x_761_, 3, v_r_757_);
lean_ctor_set(v___x_761_, 2, v_v_662_);
lean_ctor_set(v___x_761_, 1, v_k_661_);
lean_ctor_set(v___x_761_, 0, v___x_670_);
v___x_765_ = v___x_761_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v___x_670_);
lean_ctor_set(v_reuseFailAlloc_769_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_769_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_769_, 3, v_r_757_);
lean_ctor_set(v_reuseFailAlloc_769_, 4, v_r_757_);
v___x_765_ = v_reuseFailAlloc_769_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
lean_object* v___x_767_; 
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v___x_765_);
lean_ctor_set(v___x_666_, 3, v_l_756_);
lean_ctor_set(v___x_666_, 2, v_v_759_);
lean_ctor_set(v___x_666_, 1, v_k_758_);
lean_ctor_set(v___x_666_, 0, v___x_763_);
v___x_767_ = v___x_666_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_768_; 
v_reuseFailAlloc_768_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_768_, 0, v___x_763_);
lean_ctor_set(v_reuseFailAlloc_768_, 1, v_k_758_);
lean_ctor_set(v_reuseFailAlloc_768_, 2, v_v_759_);
lean_ctor_set(v_reuseFailAlloc_768_, 3, v_l_756_);
lean_ctor_set(v_reuseFailAlloc_768_, 4, v___x_765_);
v___x_767_ = v_reuseFailAlloc_768_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
return v___x_767_;
}
}
}
}
else
{
lean_object* v_r_773_; 
v_r_773_ = lean_ctor_get(v_impl_669_, 4);
lean_inc(v_r_773_);
if (!lean_is_scalar(v_r_773_))
{
lean_object* v_k_774_; lean_object* v_v_775_; lean_object* v___x_777_; uint8_t v_isShared_778_; uint8_t v_isSharedCheck_798_; 
lean_inc(v_l_756_);
v_k_774_ = lean_ctor_get(v_impl_669_, 1);
v_v_775_ = lean_ctor_get(v_impl_669_, 2);
v_isSharedCheck_798_ = !lean_is_exclusive(v_impl_669_);
if (v_isSharedCheck_798_ == 0)
{
lean_object* v_unused_799_; lean_object* v_unused_800_; lean_object* v_unused_801_; 
v_unused_799_ = lean_ctor_get(v_impl_669_, 4);
lean_dec(v_unused_799_);
v_unused_800_ = lean_ctor_get(v_impl_669_, 3);
lean_dec(v_unused_800_);
v_unused_801_ = lean_ctor_get(v_impl_669_, 0);
lean_dec(v_unused_801_);
v___x_777_ = v_impl_669_;
v_isShared_778_ = v_isSharedCheck_798_;
goto v_resetjp_776_;
}
else
{
lean_inc(v_v_775_);
lean_inc(v_k_774_);
lean_dec(v_impl_669_);
v___x_777_ = lean_box(0);
v_isShared_778_ = v_isSharedCheck_798_;
goto v_resetjp_776_;
}
v_resetjp_776_:
{
lean_object* v_k_779_; lean_object* v_v_780_; lean_object* v___x_782_; uint8_t v_isShared_783_; uint8_t v_isSharedCheck_794_; 
v_k_779_ = lean_ctor_get(v_r_773_, 1);
v_v_780_ = lean_ctor_get(v_r_773_, 2);
v_isSharedCheck_794_ = !lean_is_exclusive(v_r_773_);
if (v_isSharedCheck_794_ == 0)
{
lean_object* v_unused_795_; lean_object* v_unused_796_; lean_object* v_unused_797_; 
v_unused_795_ = lean_ctor_get(v_r_773_, 4);
lean_dec(v_unused_795_);
v_unused_796_ = lean_ctor_get(v_r_773_, 3);
lean_dec(v_unused_796_);
v_unused_797_ = lean_ctor_get(v_r_773_, 0);
lean_dec(v_unused_797_);
v___x_782_ = v_r_773_;
v_isShared_783_ = v_isSharedCheck_794_;
goto v_resetjp_781_;
}
else
{
lean_inc(v_v_780_);
lean_inc(v_k_779_);
lean_dec(v_r_773_);
v___x_782_ = lean_box(0);
v_isShared_783_ = v_isSharedCheck_794_;
goto v_resetjp_781_;
}
v_resetjp_781_:
{
lean_object* v___x_784_; lean_object* v___x_786_; 
v___x_784_ = lean_unsigned_to_nat(3u);
if (v_isShared_783_ == 0)
{
lean_ctor_set(v___x_782_, 4, v_l_756_);
lean_ctor_set(v___x_782_, 3, v_l_756_);
lean_ctor_set(v___x_782_, 2, v_v_775_);
lean_ctor_set(v___x_782_, 1, v_k_774_);
lean_ctor_set(v___x_782_, 0, v___x_670_);
v___x_786_ = v___x_782_;
goto v_reusejp_785_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v___x_670_);
lean_ctor_set(v_reuseFailAlloc_793_, 1, v_k_774_);
lean_ctor_set(v_reuseFailAlloc_793_, 2, v_v_775_);
lean_ctor_set(v_reuseFailAlloc_793_, 3, v_l_756_);
lean_ctor_set(v_reuseFailAlloc_793_, 4, v_l_756_);
v___x_786_ = v_reuseFailAlloc_793_;
goto v_reusejp_785_;
}
v_reusejp_785_:
{
lean_object* v___x_788_; 
if (v_isShared_778_ == 0)
{
lean_ctor_set(v___x_777_, 4, v_l_756_);
lean_ctor_set(v___x_777_, 2, v_v_662_);
lean_ctor_set(v___x_777_, 1, v_k_661_);
lean_ctor_set(v___x_777_, 0, v___x_670_);
v___x_788_ = v___x_777_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_792_; 
v_reuseFailAlloc_792_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_792_, 0, v___x_670_);
lean_ctor_set(v_reuseFailAlloc_792_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_792_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_792_, 3, v_l_756_);
lean_ctor_set(v_reuseFailAlloc_792_, 4, v_l_756_);
v___x_788_ = v_reuseFailAlloc_792_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
lean_object* v___x_790_; 
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v___x_788_);
lean_ctor_set(v___x_666_, 3, v___x_786_);
lean_ctor_set(v___x_666_, 2, v_v_780_);
lean_ctor_set(v___x_666_, 1, v_k_779_);
lean_ctor_set(v___x_666_, 0, v___x_784_);
v___x_790_ = v___x_666_;
goto v_reusejp_789_;
}
else
{
lean_object* v_reuseFailAlloc_791_; 
v_reuseFailAlloc_791_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_791_, 0, v___x_784_);
lean_ctor_set(v_reuseFailAlloc_791_, 1, v_k_779_);
lean_ctor_set(v_reuseFailAlloc_791_, 2, v_v_780_);
lean_ctor_set(v_reuseFailAlloc_791_, 3, v___x_786_);
lean_ctor_set(v_reuseFailAlloc_791_, 4, v___x_788_);
v___x_790_ = v_reuseFailAlloc_791_;
goto v_reusejp_789_;
}
v_reusejp_789_:
{
return v___x_790_;
}
}
}
}
}
}
else
{
lean_object* v___x_802_; lean_object* v___x_804_; 
v___x_802_ = lean_unsigned_to_nat(2u);
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v_r_773_);
lean_ctor_set(v___x_666_, 3, v_impl_669_);
lean_ctor_set(v___x_666_, 0, v___x_802_);
v___x_804_ = v___x_666_;
goto v_reusejp_803_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v___x_802_);
lean_ctor_set(v_reuseFailAlloc_805_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_805_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_805_, 3, v_impl_669_);
lean_ctor_set(v_reuseFailAlloc_805_, 4, v_r_773_);
v___x_804_ = v_reuseFailAlloc_805_;
goto v_reusejp_803_;
}
v_reusejp_803_:
{
return v___x_804_;
}
}
}
}
}
case 1:
{
lean_object* v___x_807_; 
lean_dec(v_v_662_);
lean_dec(v_k_661_);
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 2, v_v_658_);
lean_ctor_set(v___x_666_, 1, v_k_657_);
v___x_807_ = v___x_666_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v_size_660_);
lean_ctor_set(v_reuseFailAlloc_808_, 1, v_k_657_);
lean_ctor_set(v_reuseFailAlloc_808_, 2, v_v_658_);
lean_ctor_set(v_reuseFailAlloc_808_, 3, v_l_663_);
lean_ctor_set(v_reuseFailAlloc_808_, 4, v_r_664_);
v___x_807_ = v_reuseFailAlloc_808_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
return v___x_807_;
}
}
case 2:
{
lean_object* v_impl_809_; lean_object* v___x_810_; 
lean_dec(v_size_660_);
v_impl_809_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_k_657_, v_v_658_, v_r_664_);
v___x_810_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_663_))
{
lean_object* v_size_811_; lean_object* v_size_812_; lean_object* v_k_813_; lean_object* v_v_814_; lean_object* v_l_815_; lean_object* v_r_816_; lean_object* v___x_817_; lean_object* v___x_818_; uint8_t v___x_819_; 
v_size_811_ = lean_ctor_get(v_l_663_, 0);
v_size_812_ = lean_ctor_get(v_impl_809_, 0);
v_k_813_ = lean_ctor_get(v_impl_809_, 1);
v_v_814_ = lean_ctor_get(v_impl_809_, 2);
v_l_815_ = lean_ctor_get(v_impl_809_, 3);
lean_inc(v_l_815_);
v_r_816_ = lean_ctor_get(v_impl_809_, 4);
v___x_817_ = lean_unsigned_to_nat(3u);
v___x_818_ = lean_nat_mul(v___x_817_, v_size_811_);
v___x_819_ = lean_nat_dec_lt(v___x_818_, v_size_812_);
lean_dec(v___x_818_);
if (v___x_819_ == 0)
{
lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_823_; 
lean_dec(v_l_815_);
v___x_820_ = lean_nat_add(v___x_810_, v_size_811_);
v___x_821_ = lean_nat_add(v___x_820_, v_size_812_);
lean_dec(v___x_820_);
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v_impl_809_);
lean_ctor_set(v___x_666_, 0, v___x_821_);
v___x_823_ = v___x_666_;
goto v_reusejp_822_;
}
else
{
lean_object* v_reuseFailAlloc_824_; 
v_reuseFailAlloc_824_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_824_, 0, v___x_821_);
lean_ctor_set(v_reuseFailAlloc_824_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_824_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_824_, 3, v_l_663_);
lean_ctor_set(v_reuseFailAlloc_824_, 4, v_impl_809_);
v___x_823_ = v_reuseFailAlloc_824_;
goto v_reusejp_822_;
}
v_reusejp_822_:
{
return v___x_823_;
}
}
else
{
lean_object* v___x_826_; uint8_t v_isShared_827_; uint8_t v_isSharedCheck_888_; 
lean_inc(v_r_816_);
lean_inc(v_v_814_);
lean_inc(v_k_813_);
lean_inc(v_size_812_);
v_isSharedCheck_888_ = !lean_is_exclusive(v_impl_809_);
if (v_isSharedCheck_888_ == 0)
{
lean_object* v_unused_889_; lean_object* v_unused_890_; lean_object* v_unused_891_; lean_object* v_unused_892_; lean_object* v_unused_893_; 
v_unused_889_ = lean_ctor_get(v_impl_809_, 4);
lean_dec(v_unused_889_);
v_unused_890_ = lean_ctor_get(v_impl_809_, 3);
lean_dec(v_unused_890_);
v_unused_891_ = lean_ctor_get(v_impl_809_, 2);
lean_dec(v_unused_891_);
v_unused_892_ = lean_ctor_get(v_impl_809_, 1);
lean_dec(v_unused_892_);
v_unused_893_ = lean_ctor_get(v_impl_809_, 0);
lean_dec(v_unused_893_);
v___x_826_ = v_impl_809_;
v_isShared_827_ = v_isSharedCheck_888_;
goto v_resetjp_825_;
}
else
{
lean_dec(v_impl_809_);
v___x_826_ = lean_box(0);
v_isShared_827_ = v_isSharedCheck_888_;
goto v_resetjp_825_;
}
v_resetjp_825_:
{
lean_object* v_size_828_; lean_object* v_k_829_; lean_object* v_v_830_; lean_object* v_l_831_; lean_object* v_r_832_; lean_object* v_size_833_; lean_object* v___x_834_; lean_object* v___x_835_; uint8_t v___x_836_; 
v_size_828_ = lean_ctor_get(v_l_815_, 0);
v_k_829_ = lean_ctor_get(v_l_815_, 1);
v_v_830_ = lean_ctor_get(v_l_815_, 2);
v_l_831_ = lean_ctor_get(v_l_815_, 3);
v_r_832_ = lean_ctor_get(v_l_815_, 4);
v_size_833_ = lean_ctor_get(v_r_816_, 0);
v___x_834_ = lean_unsigned_to_nat(2u);
v___x_835_ = lean_nat_mul(v___x_834_, v_size_833_);
v___x_836_ = lean_nat_dec_lt(v_size_828_, v___x_835_);
lean_dec(v___x_835_);
if (v___x_836_ == 0)
{
lean_object* v___x_838_; uint8_t v_isShared_839_; uint8_t v_isSharedCheck_864_; 
lean_inc(v_r_832_);
lean_inc(v_l_831_);
lean_inc(v_v_830_);
lean_inc(v_k_829_);
v_isSharedCheck_864_ = !lean_is_exclusive(v_l_815_);
if (v_isSharedCheck_864_ == 0)
{
lean_object* v_unused_865_; lean_object* v_unused_866_; lean_object* v_unused_867_; lean_object* v_unused_868_; lean_object* v_unused_869_; 
v_unused_865_ = lean_ctor_get(v_l_815_, 4);
lean_dec(v_unused_865_);
v_unused_866_ = lean_ctor_get(v_l_815_, 3);
lean_dec(v_unused_866_);
v_unused_867_ = lean_ctor_get(v_l_815_, 2);
lean_dec(v_unused_867_);
v_unused_868_ = lean_ctor_get(v_l_815_, 1);
lean_dec(v_unused_868_);
v_unused_869_ = lean_ctor_get(v_l_815_, 0);
lean_dec(v_unused_869_);
v___x_838_ = v_l_815_;
v_isShared_839_ = v_isSharedCheck_864_;
goto v_resetjp_837_;
}
else
{
lean_dec(v_l_815_);
v___x_838_ = lean_box(0);
v_isShared_839_ = v_isSharedCheck_864_;
goto v_resetjp_837_;
}
v_resetjp_837_:
{
lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___y_843_; lean_object* v___y_844_; lean_object* v___y_845_; lean_object* v___y_854_; 
v___x_840_ = lean_nat_add(v___x_810_, v_size_811_);
v___x_841_ = lean_nat_add(v___x_840_, v_size_812_);
lean_dec(v_size_812_);
if (!lean_is_scalar(v_l_831_))
{
lean_object* v_size_862_; 
v_size_862_ = lean_ctor_get(v_l_831_, 0);
lean_inc(v_size_862_);
v___y_854_ = v_size_862_;
goto v___jp_853_;
}
else
{
lean_object* v___x_863_; 
v___x_863_ = lean_unsigned_to_nat(0u);
v___y_854_ = v___x_863_;
goto v___jp_853_;
}
v___jp_842_:
{
lean_object* v___x_846_; lean_object* v___x_848_; 
v___x_846_ = lean_nat_add(v___y_843_, v___y_845_);
lean_dec(v___y_845_);
lean_dec(v___y_843_);
if (v_isShared_839_ == 0)
{
lean_ctor_set(v___x_838_, 4, v_r_816_);
lean_ctor_set(v___x_838_, 3, v_r_832_);
lean_ctor_set(v___x_838_, 2, v_v_814_);
lean_ctor_set(v___x_838_, 1, v_k_813_);
lean_ctor_set(v___x_838_, 0, v___x_846_);
v___x_848_ = v___x_838_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_852_; 
v_reuseFailAlloc_852_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_852_, 0, v___x_846_);
lean_ctor_set(v_reuseFailAlloc_852_, 1, v_k_813_);
lean_ctor_set(v_reuseFailAlloc_852_, 2, v_v_814_);
lean_ctor_set(v_reuseFailAlloc_852_, 3, v_r_832_);
lean_ctor_set(v_reuseFailAlloc_852_, 4, v_r_816_);
v___x_848_ = v_reuseFailAlloc_852_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
lean_object* v___x_850_; 
if (v_isShared_827_ == 0)
{
lean_ctor_set(v___x_826_, 4, v___x_848_);
lean_ctor_set(v___x_826_, 3, v___y_844_);
lean_ctor_set(v___x_826_, 2, v_v_830_);
lean_ctor_set(v___x_826_, 1, v_k_829_);
lean_ctor_set(v___x_826_, 0, v___x_841_);
v___x_850_ = v___x_826_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_851_; 
v_reuseFailAlloc_851_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_851_, 0, v___x_841_);
lean_ctor_set(v_reuseFailAlloc_851_, 1, v_k_829_);
lean_ctor_set(v_reuseFailAlloc_851_, 2, v_v_830_);
lean_ctor_set(v_reuseFailAlloc_851_, 3, v___y_844_);
lean_ctor_set(v_reuseFailAlloc_851_, 4, v___x_848_);
v___x_850_ = v_reuseFailAlloc_851_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
return v___x_850_;
}
}
}
v___jp_853_:
{
lean_object* v___x_855_; lean_object* v___x_857_; 
v___x_855_ = lean_nat_add(v___x_840_, v___y_854_);
lean_dec(v___y_854_);
lean_dec(v___x_840_);
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v_l_831_);
lean_ctor_set(v___x_666_, 0, v___x_855_);
v___x_857_ = v___x_666_;
goto v_reusejp_856_;
}
else
{
lean_object* v_reuseFailAlloc_861_; 
v_reuseFailAlloc_861_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_861_, 0, v___x_855_);
lean_ctor_set(v_reuseFailAlloc_861_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_861_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_861_, 3, v_l_663_);
lean_ctor_set(v_reuseFailAlloc_861_, 4, v_l_831_);
v___x_857_ = v_reuseFailAlloc_861_;
goto v_reusejp_856_;
}
v_reusejp_856_:
{
lean_object* v___x_858_; 
v___x_858_ = lean_nat_add(v___x_810_, v_size_833_);
if (!lean_is_scalar(v_r_832_))
{
lean_object* v_size_859_; 
v_size_859_ = lean_ctor_get(v_r_832_, 0);
lean_inc(v_size_859_);
v___y_843_ = v___x_858_;
v___y_844_ = v___x_857_;
v___y_845_ = v_size_859_;
goto v___jp_842_;
}
else
{
lean_object* v___x_860_; 
v___x_860_ = lean_unsigned_to_nat(0u);
v___y_843_ = v___x_858_;
v___y_844_ = v___x_857_;
v___y_845_ = v___x_860_;
goto v___jp_842_;
}
}
}
}
}
else
{
lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_874_; 
lean_del_object(v___x_666_);
v___x_870_ = lean_nat_add(v___x_810_, v_size_811_);
v___x_871_ = lean_nat_add(v___x_870_, v_size_812_);
lean_dec(v_size_812_);
v___x_872_ = lean_nat_add(v___x_870_, v_size_828_);
lean_dec(v___x_870_);
lean_inc_ref(v_l_663_);
if (v_isShared_827_ == 0)
{
lean_ctor_set(v___x_826_, 4, v_l_815_);
lean_ctor_set(v___x_826_, 3, v_l_663_);
lean_ctor_set(v___x_826_, 2, v_v_662_);
lean_ctor_set(v___x_826_, 1, v_k_661_);
lean_ctor_set(v___x_826_, 0, v___x_872_);
v___x_874_ = v___x_826_;
goto v_reusejp_873_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v___x_872_);
lean_ctor_set(v_reuseFailAlloc_887_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_887_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_887_, 3, v_l_663_);
lean_ctor_set(v_reuseFailAlloc_887_, 4, v_l_815_);
v___x_874_ = v_reuseFailAlloc_887_;
goto v_reusejp_873_;
}
v_reusejp_873_:
{
lean_object* v___x_876_; uint8_t v_isShared_877_; uint8_t v_isSharedCheck_881_; 
v_isSharedCheck_881_ = !lean_is_exclusive(v_l_663_);
if (v_isSharedCheck_881_ == 0)
{
lean_object* v_unused_882_; lean_object* v_unused_883_; lean_object* v_unused_884_; lean_object* v_unused_885_; lean_object* v_unused_886_; 
v_unused_882_ = lean_ctor_get(v_l_663_, 4);
lean_dec(v_unused_882_);
v_unused_883_ = lean_ctor_get(v_l_663_, 3);
lean_dec(v_unused_883_);
v_unused_884_ = lean_ctor_get(v_l_663_, 2);
lean_dec(v_unused_884_);
v_unused_885_ = lean_ctor_get(v_l_663_, 1);
lean_dec(v_unused_885_);
v_unused_886_ = lean_ctor_get(v_l_663_, 0);
lean_dec(v_unused_886_);
v___x_876_ = v_l_663_;
v_isShared_877_ = v_isSharedCheck_881_;
goto v_resetjp_875_;
}
else
{
lean_dec(v_l_663_);
v___x_876_ = lean_box(0);
v_isShared_877_ = v_isSharedCheck_881_;
goto v_resetjp_875_;
}
v_resetjp_875_:
{
lean_object* v___x_879_; 
if (v_isShared_877_ == 0)
{
lean_ctor_set(v___x_876_, 4, v_r_816_);
lean_ctor_set(v___x_876_, 3, v___x_874_);
lean_ctor_set(v___x_876_, 2, v_v_814_);
lean_ctor_set(v___x_876_, 1, v_k_813_);
lean_ctor_set(v___x_876_, 0, v___x_871_);
v___x_879_ = v___x_876_;
goto v_reusejp_878_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v___x_871_);
lean_ctor_set(v_reuseFailAlloc_880_, 1, v_k_813_);
lean_ctor_set(v_reuseFailAlloc_880_, 2, v_v_814_);
lean_ctor_set(v_reuseFailAlloc_880_, 3, v___x_874_);
lean_ctor_set(v_reuseFailAlloc_880_, 4, v_r_816_);
v___x_879_ = v_reuseFailAlloc_880_;
goto v_reusejp_878_;
}
v_reusejp_878_:
{
return v___x_879_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_894_; 
v_l_894_ = lean_ctor_get(v_impl_809_, 3);
lean_inc(v_l_894_);
if (!lean_is_scalar(v_l_894_))
{
lean_object* v_r_895_; lean_object* v_k_896_; lean_object* v_v_897_; lean_object* v___x_899_; uint8_t v_isShared_900_; uint8_t v_isSharedCheck_920_; 
v_r_895_ = lean_ctor_get(v_impl_809_, 4);
v_k_896_ = lean_ctor_get(v_impl_809_, 1);
v_v_897_ = lean_ctor_get(v_impl_809_, 2);
v_isSharedCheck_920_ = !lean_is_exclusive(v_impl_809_);
if (v_isSharedCheck_920_ == 0)
{
lean_object* v_unused_921_; lean_object* v_unused_922_; 
v_unused_921_ = lean_ctor_get(v_impl_809_, 3);
lean_dec(v_unused_921_);
v_unused_922_ = lean_ctor_get(v_impl_809_, 0);
lean_dec(v_unused_922_);
v___x_899_ = v_impl_809_;
v_isShared_900_ = v_isSharedCheck_920_;
goto v_resetjp_898_;
}
else
{
lean_inc(v_r_895_);
lean_inc(v_v_897_);
lean_inc(v_k_896_);
lean_dec(v_impl_809_);
v___x_899_ = lean_box(0);
v_isShared_900_ = v_isSharedCheck_920_;
goto v_resetjp_898_;
}
v_resetjp_898_:
{
lean_object* v_k_901_; lean_object* v_v_902_; lean_object* v___x_904_; uint8_t v_isShared_905_; uint8_t v_isSharedCheck_916_; 
v_k_901_ = lean_ctor_get(v_l_894_, 1);
v_v_902_ = lean_ctor_get(v_l_894_, 2);
v_isSharedCheck_916_ = !lean_is_exclusive(v_l_894_);
if (v_isSharedCheck_916_ == 0)
{
lean_object* v_unused_917_; lean_object* v_unused_918_; lean_object* v_unused_919_; 
v_unused_917_ = lean_ctor_get(v_l_894_, 4);
lean_dec(v_unused_917_);
v_unused_918_ = lean_ctor_get(v_l_894_, 3);
lean_dec(v_unused_918_);
v_unused_919_ = lean_ctor_get(v_l_894_, 0);
lean_dec(v_unused_919_);
v___x_904_ = v_l_894_;
v_isShared_905_ = v_isSharedCheck_916_;
goto v_resetjp_903_;
}
else
{
lean_inc(v_v_902_);
lean_inc(v_k_901_);
lean_dec(v_l_894_);
v___x_904_ = lean_box(0);
v_isShared_905_ = v_isSharedCheck_916_;
goto v_resetjp_903_;
}
v_resetjp_903_:
{
lean_object* v___x_906_; lean_object* v___x_908_; 
v___x_906_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_895_, 2);
if (v_isShared_905_ == 0)
{
lean_ctor_set(v___x_904_, 4, v_r_895_);
lean_ctor_set(v___x_904_, 3, v_r_895_);
lean_ctor_set(v___x_904_, 2, v_v_662_);
lean_ctor_set(v___x_904_, 1, v_k_661_);
lean_ctor_set(v___x_904_, 0, v___x_810_);
v___x_908_ = v___x_904_;
goto v_reusejp_907_;
}
else
{
lean_object* v_reuseFailAlloc_915_; 
v_reuseFailAlloc_915_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_915_, 0, v___x_810_);
lean_ctor_set(v_reuseFailAlloc_915_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_915_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_915_, 3, v_r_895_);
lean_ctor_set(v_reuseFailAlloc_915_, 4, v_r_895_);
v___x_908_ = v_reuseFailAlloc_915_;
goto v_reusejp_907_;
}
v_reusejp_907_:
{
lean_object* v___x_910_; 
lean_inc(v_r_895_);
if (v_isShared_900_ == 0)
{
lean_ctor_set(v___x_899_, 3, v_r_895_);
lean_ctor_set(v___x_899_, 0, v___x_810_);
v___x_910_ = v___x_899_;
goto v_reusejp_909_;
}
else
{
lean_object* v_reuseFailAlloc_914_; 
v_reuseFailAlloc_914_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_914_, 0, v___x_810_);
lean_ctor_set(v_reuseFailAlloc_914_, 1, v_k_896_);
lean_ctor_set(v_reuseFailAlloc_914_, 2, v_v_897_);
lean_ctor_set(v_reuseFailAlloc_914_, 3, v_r_895_);
lean_ctor_set(v_reuseFailAlloc_914_, 4, v_r_895_);
v___x_910_ = v_reuseFailAlloc_914_;
goto v_reusejp_909_;
}
v_reusejp_909_:
{
lean_object* v___x_912_; 
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v___x_910_);
lean_ctor_set(v___x_666_, 3, v___x_908_);
lean_ctor_set(v___x_666_, 2, v_v_902_);
lean_ctor_set(v___x_666_, 1, v_k_901_);
lean_ctor_set(v___x_666_, 0, v___x_906_);
v___x_912_ = v___x_666_;
goto v_reusejp_911_;
}
else
{
lean_object* v_reuseFailAlloc_913_; 
v_reuseFailAlloc_913_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_913_, 0, v___x_906_);
lean_ctor_set(v_reuseFailAlloc_913_, 1, v_k_901_);
lean_ctor_set(v_reuseFailAlloc_913_, 2, v_v_902_);
lean_ctor_set(v_reuseFailAlloc_913_, 3, v___x_908_);
lean_ctor_set(v_reuseFailAlloc_913_, 4, v___x_910_);
v___x_912_ = v_reuseFailAlloc_913_;
goto v_reusejp_911_;
}
v_reusejp_911_:
{
return v___x_912_;
}
}
}
}
}
}
else
{
lean_object* v_r_923_; 
v_r_923_ = lean_ctor_get(v_impl_809_, 4);
lean_inc(v_r_923_);
if (!lean_is_scalar(v_r_923_))
{
lean_object* v_k_924_; lean_object* v_v_925_; lean_object* v___x_927_; uint8_t v_isShared_928_; uint8_t v_isSharedCheck_936_; 
v_k_924_ = lean_ctor_get(v_impl_809_, 1);
v_v_925_ = lean_ctor_get(v_impl_809_, 2);
v_isSharedCheck_936_ = !lean_is_exclusive(v_impl_809_);
if (v_isSharedCheck_936_ == 0)
{
lean_object* v_unused_937_; lean_object* v_unused_938_; lean_object* v_unused_939_; 
v_unused_937_ = lean_ctor_get(v_impl_809_, 4);
lean_dec(v_unused_937_);
v_unused_938_ = lean_ctor_get(v_impl_809_, 3);
lean_dec(v_unused_938_);
v_unused_939_ = lean_ctor_get(v_impl_809_, 0);
lean_dec(v_unused_939_);
v___x_927_ = v_impl_809_;
v_isShared_928_ = v_isSharedCheck_936_;
goto v_resetjp_926_;
}
else
{
lean_inc(v_v_925_);
lean_inc(v_k_924_);
lean_dec(v_impl_809_);
v___x_927_ = lean_box(0);
v_isShared_928_ = v_isSharedCheck_936_;
goto v_resetjp_926_;
}
v_resetjp_926_:
{
lean_object* v___x_929_; lean_object* v___x_931_; 
v___x_929_ = lean_unsigned_to_nat(3u);
if (v_isShared_928_ == 0)
{
lean_ctor_set(v___x_927_, 4, v_l_894_);
lean_ctor_set(v___x_927_, 2, v_v_662_);
lean_ctor_set(v___x_927_, 1, v_k_661_);
lean_ctor_set(v___x_927_, 0, v___x_810_);
v___x_931_ = v___x_927_;
goto v_reusejp_930_;
}
else
{
lean_object* v_reuseFailAlloc_935_; 
v_reuseFailAlloc_935_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_935_, 0, v___x_810_);
lean_ctor_set(v_reuseFailAlloc_935_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_935_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_935_, 3, v_l_894_);
lean_ctor_set(v_reuseFailAlloc_935_, 4, v_l_894_);
v___x_931_ = v_reuseFailAlloc_935_;
goto v_reusejp_930_;
}
v_reusejp_930_:
{
lean_object* v___x_933_; 
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v_r_923_);
lean_ctor_set(v___x_666_, 3, v___x_931_);
lean_ctor_set(v___x_666_, 2, v_v_925_);
lean_ctor_set(v___x_666_, 1, v_k_924_);
lean_ctor_set(v___x_666_, 0, v___x_929_);
v___x_933_ = v___x_666_;
goto v_reusejp_932_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v___x_929_);
lean_ctor_set(v_reuseFailAlloc_934_, 1, v_k_924_);
lean_ctor_set(v_reuseFailAlloc_934_, 2, v_v_925_);
lean_ctor_set(v_reuseFailAlloc_934_, 3, v___x_931_);
lean_ctor_set(v_reuseFailAlloc_934_, 4, v_r_923_);
v___x_933_ = v_reuseFailAlloc_934_;
goto v_reusejp_932_;
}
v_reusejp_932_:
{
return v___x_933_;
}
}
}
}
else
{
lean_object* v___x_940_; lean_object* v___x_942_; 
v___x_940_ = lean_unsigned_to_nat(2u);
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 4, v_impl_809_);
lean_ctor_set(v___x_666_, 3, v_r_923_);
lean_ctor_set(v___x_666_, 0, v___x_940_);
v___x_942_ = v___x_666_;
goto v_reusejp_941_;
}
else
{
lean_object* v_reuseFailAlloc_943_; 
v_reuseFailAlloc_943_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_943_, 0, v___x_940_);
lean_ctor_set(v_reuseFailAlloc_943_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_943_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_943_, 3, v_r_923_);
lean_ctor_set(v_reuseFailAlloc_943_, 4, v_impl_809_);
v___x_942_ = v_reuseFailAlloc_943_;
goto v_reusejp_941_;
}
v_reusejp_941_:
{
return v___x_942_;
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
lean_object* v___x_945_; lean_object* v___x_946_; 
v___x_945_ = lean_unsigned_to_nat(1u);
v___x_946_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_946_, 0, v___x_945_);
lean_ctor_set(v___x_946_, 1, v_k_657_);
lean_ctor_set(v___x_946_, 2, v_v_658_);
lean_ctor_set(v___x_946_, 3, v_t_659_);
lean_ctor_set(v___x_946_, 4, v_t_659_);
return v___x_946_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(lean_object* v_k_947_, lean_object* v_t_948_){
_start:
{
if (!lean_is_scalar(v_t_948_))
{
lean_object* v_k_949_; lean_object* v_l_950_; lean_object* v_r_951_; uint8_t v___x_952_; 
v_k_949_ = lean_ctor_get(v_t_948_, 1);
v_l_950_ = lean_ctor_get(v_t_948_, 3);
v_r_951_ = lean_ctor_get(v_t_948_, 4);
v___x_952_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_947_, v_k_949_);
switch(v___x_952_)
{
case 0:
{
v_t_948_ = v_l_950_;
goto _start;
}
case 1:
{
uint8_t v___x_954_; 
v___x_954_ = 1;
return v___x_954_;
}
case 2:
{
v_t_948_ = v_r_951_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_956_; 
v___x_956_ = 0;
return v___x_956_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg___boxed(lean_object* v_k_957_, lean_object* v_t_958_){
_start:
{
uint8_t v_res_959_; lean_object* v_r_960_; 
v_res_959_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(v_k_957_, v_t_958_);
lean_dec(v_t_958_);
lean_dec(v_k_957_);
v_r_960_ = lean_box(v_res_959_);
return v_r_960_;
}
}
LEAN_EXPORT lean_object* l_Lean_instSingletonFVarIdFVarIdSet___lam__0(lean_object* v___y_961_){
_start:
{
lean_object* v___x_962_; uint8_t v___x_963_; 
v___x_962_ = lean_box(1);
v___x_963_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(v___y_961_, v___x_962_);
if (v___x_963_ == 0)
{
lean_object* v___x_964_; lean_object* v___x_965_; 
v___x_964_ = lean_box(0);
v___x_965_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v___y_961_, v___x_964_, v___x_962_);
return v___x_965_;
}
else
{
lean_dec(v___y_961_);
return v___x_962_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0(lean_object* v_00_u03b2_968_, lean_object* v_k_969_, lean_object* v_t_970_){
_start:
{
uint8_t v___x_971_; 
v___x_971_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(v_k_969_, v_t_970_);
return v___x_971_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___boxed(lean_object* v_00_u03b2_972_, lean_object* v_k_973_, lean_object* v_t_974_){
_start:
{
uint8_t v_res_975_; lean_object* v_r_976_; 
v_res_975_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0(v_00_u03b2_972_, v_k_973_, v_t_974_);
lean_dec(v_t_974_);
lean_dec(v_k_973_);
v_r_976_ = lean_box(v_res_975_);
return v_r_976_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1(lean_object* v_00_u03b2_977_, lean_object* v_k_978_, lean_object* v_v_979_, lean_object* v_t_980_, lean_object* v_hl_981_){
_start:
{
lean_object* v___x_982_; 
v___x_982_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_k_978_, v_v_979_, v_t_980_);
return v___x_982_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0(lean_object* v_f_983_, lean_object* v_a_984_, lean_object* v_b_985_, lean_object* v_c_986_){
_start:
{
lean_object* v___x_987_; 
v___x_987_ = lean_apply_2(v_f_983_, v_a_984_, v_c_986_);
return v___x_987_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1(lean_object* v_toPure_988_, lean_object* v_____do__lift_989_){
_start:
{
lean_object* v_a_990_; lean_object* v___x_991_; 
v_a_990_ = lean_ctor_get(v_____do__lift_989_, 0);
lean_inc(v_a_990_);
lean_dec_ref(v_____do__lift_989_);
v___x_991_ = lean_apply_2(v_toPure_988_, lean_box(0), v_a_990_);
return v___x_991_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg(lean_object* v_inst_992_, lean_object* v_m_993_, lean_object* v_init_994_, lean_object* v_f_995_){
_start:
{
lean_object* v_toApplicative_996_; lean_object* v_toBind_997_; lean_object* v_toPure_998_; lean_object* v___f_999_; lean_object* v___x_1000_; lean_object* v___f_1001_; lean_object* v___x_1002_; 
v_toApplicative_996_ = lean_ctor_get(v_inst_992_, 0);
v_toBind_997_ = lean_ctor_get(v_inst_992_, 1);
lean_inc(v_toBind_997_);
v_toPure_998_ = lean_ctor_get(v_toApplicative_996_, 1);
lean_inc(v_toPure_998_);
v___f_999_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_999_, 0, v_f_995_);
v___x_1000_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_992_, v___f_999_, v_init_994_, v_m_993_);
v___f_1001_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1001_, 0, v_toPure_998_);
v___x_1002_ = lean_apply_4(v_toBind_997_, lean_box(0), lean_box(0), v___x_1000_, v___f_1001_);
return v___x_1002_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1(lean_object* v_m_1003_, lean_object* v_inst_1004_, lean_object* v_00_u03b2_1005_, lean_object* v_m_1006_, lean_object* v_init_1007_, lean_object* v_f_1008_){
_start:
{
lean_object* v_toApplicative_1009_; lean_object* v_toBind_1010_; lean_object* v_toPure_1011_; lean_object* v___f_1012_; lean_object* v___x_1013_; lean_object* v___f_1014_; lean_object* v___x_1015_; 
v_toApplicative_1009_ = lean_ctor_get(v_inst_1004_, 0);
v_toBind_1010_ = lean_ctor_get(v_inst_1004_, 1);
lean_inc(v_toBind_1010_);
v_toPure_1011_ = lean_ctor_get(v_toApplicative_1009_, 1);
lean_inc(v_toPure_1011_);
v___f_1012_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1012_, 0, v_f_1008_);
v___x_1013_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1004_, v___f_1012_, v_init_1007_, v_m_1006_);
v___f_1014_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1014_, 0, v_toPure_1011_);
v___x_1015_ = lean_apply_4(v_toBind_1010_, lean_box(0), lean_box(0), v___x_1013_, v___f_1014_);
return v___x_1015_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___redArg(lean_object* v_inst_1016_){
_start:
{
lean_object* v___x_1017_; 
v___x_1017_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_1017_, 0, lean_box(0));
lean_closure_set(v___x_1017_, 1, v_inst_1016_);
return v___x_1017_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad(lean_object* v_m_1018_, lean_object* v_inst_1019_){
_start:
{
lean_object* v___x_1020_; 
v___x_1020_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_1020_, 0, lean_box(0));
lean_closure_set(v___x_1020_, 1, v_inst_1019_);
return v___x_1020_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_insert(lean_object* v_s_1021_, lean_object* v_fvarId_1022_){
_start:
{
uint8_t v___x_1023_; 
v___x_1023_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(v_fvarId_1022_, v_s_1021_);
if (v___x_1023_ == 0)
{
lean_object* v___x_1024_; lean_object* v___x_1025_; 
v___x_1024_ = lean_box(0);
v___x_1025_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1022_, v___x_1024_, v_s_1021_);
return v___x_1025_;
}
else
{
lean_dec(v_fvarId_1022_);
return v_s_1021_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0_spec__0(lean_object* v_init_1026_, lean_object* v_x_1027_){
_start:
{
if (!lean_is_scalar(v_x_1027_))
{
lean_object* v_k_1028_; lean_object* v_l_1029_; lean_object* v_r_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; 
v_k_1028_ = lean_ctor_get(v_x_1027_, 1);
lean_inc(v_k_1028_);
v_l_1029_ = lean_ctor_get(v_x_1027_, 3);
lean_inc(v_l_1029_);
v_r_1030_ = lean_ctor_get(v_x_1027_, 4);
lean_inc(v_r_1030_);
lean_dec_ref_known(v_x_1027_, 5);
v___x_1031_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0_spec__0(v_init_1026_, v_l_1029_);
v___x_1032_ = l_Lean_FVarIdSet_insert(v___x_1031_, v_k_1028_);
v_init_1026_ = v___x_1032_;
v_x_1027_ = v_r_1030_;
goto _start;
}
else
{
return v_init_1026_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_union(lean_object* v_vs_u2081_1034_, lean_object* v_vs_u2082_1035_){
_start:
{
lean_object* v___x_1036_; 
v___x_1036_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0_spec__0(v_vs_u2082_1035_, v_vs_u2081_1034_);
return v___x_1036_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0(lean_object* v_init_1037_, lean_object* v_t_1038_){
_start:
{
lean_object* v___x_1039_; 
v___x_1039_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0_spec__0(v_init_1037_, v_t_1038_);
return v___x_1039_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofList(lean_object* v_l_1040_){
_start:
{
lean_object* v___f_1041_; lean_object* v___x_1042_; 
v___f_1041_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_1042_ = l_Std_TreeSet_ofList___redArg(v_l_1040_, v___f_1041_);
return v___x_1042_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofList___boxed(lean_object* v_l_1043_){
_start:
{
lean_object* v_res_1044_; 
v_res_1044_ = l_Lean_FVarIdSet_ofList(v_l_1043_);
lean_dec(v_l_1043_);
return v_res_1044_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofArray(lean_object* v_l_1045_){
_start:
{
lean_object* v___f_1046_; lean_object* v___x_1047_; 
v___f_1046_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_1047_ = l_Std_TreeSet_ofArray___redArg(v_l_1045_, v___f_1046_);
return v___x_1047_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofArray___boxed(lean_object* v_l_1048_){
_start:
{
lean_object* v_res_1049_; 
v_res_1049_ = l_Lean_FVarIdSet_ofArray(v_l_1048_);
lean_dec_ref(v_l_1048_);
return v_res_1049_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0(void){
_start:
{
lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; 
v___x_1050_ = lean_box(0);
v___x_1051_ = lean_unsigned_to_nat(16u);
v___x_1052_ = lean_mk_array(v___x_1051_, v___x_1050_);
return v___x_1052_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1(void){
_start:
{
lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; 
v___x_1053_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0);
v___x_1054_ = lean_unsigned_to_nat(0u);
v___x_1055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1055_, 0, v___x_1054_);
lean_ctor_set(v___x_1055_, 1, v___x_1053_);
return v___x_1055_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdHashSet___aux__1(void){
_start:
{
lean_object* v___x_1056_; 
v___x_1056_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1);
return v___x_1056_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdHashSet(void){
_start:
{
lean_object* v___x_1057_; 
v___x_1057_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1);
return v___x_1057_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionFVarIdHashSet___aux__1(void){
_start:
{
lean_object* v___x_1058_; 
v___x_1058_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1);
return v___x_1058_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionFVarIdHashSet(void){
_start:
{
lean_object* v___x_1059_; 
v___x_1059_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1);
return v___x_1059_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdMap_insert___redArg(lean_object* v_s_1060_, lean_object* v_fvarId_1061_, lean_object* v_a_1062_){
_start:
{
lean_object* v___x_1063_; 
v___x_1063_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1061_, v_a_1062_, v_s_1060_);
return v___x_1063_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdMap_insert(lean_object* v_00_u03b1_1064_, lean_object* v_s_1065_, lean_object* v_fvarId_1066_, lean_object* v_a_1067_){
_start:
{
lean_object* v___x_1068_; 
v___x_1068_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1066_, v_a_1067_, v_s_1065_);
return v___x_1068_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___aux__1___redArg(){
_start:
{
lean_object* v___x_1070_; 
v___x_1070_ = lean_box(1);
return v___x_1070_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___aux__1___redArg___boxed(lean_object* v___dummy_1071_){
_start:
{
lean_object* v_res_1072_; 
v_res_1072_ = l_Lean_instEmptyCollectionFVarIdMap___aux__1___redArg();
return v_res_1072_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___aux__1(lean_object* v_00_u03b1_1073_){
_start:
{
lean_object* v___x_1074_; 
v___x_1074_ = lean_box(1);
return v___x_1074_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___redArg(){
_start:
{
lean_object* v___x_1076_; 
v___x_1076_ = lean_box(1);
return v___x_1076_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___redArg___boxed(lean_object* v___dummy_1077_){
_start:
{
lean_object* v_res_1078_; 
v_res_1078_ = l_Lean_instEmptyCollectionFVarIdMap___redArg();
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap(lean_object* v_00_u03b1_1079_){
_start:
{
lean_object* v___x_1080_; 
v___x_1080_ = lean_box(1);
return v___x_1080_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdMap___redArg(){
_start:
{
lean_object* v___x_1082_; 
v___x_1082_ = lean_box(1);
return v___x_1082_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdMap___redArg___boxed(lean_object* v___dummy_1083_){
_start:
{
lean_object* v_res_1084_; 
v_res_1084_ = l_Lean_instInhabitedFVarIdMap___redArg();
return v_res_1084_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdMap(lean_object* v_00_u03b1_1085_){
_start:
{
lean_object* v___x_1086_; 
v___x_1086_ = lean_box(1);
return v___x_1086_;
}
}
static lean_object* _init_l_Lean_instInhabitedMVarId_default(void){
_start:
{
lean_object* v___x_1087_; 
v___x_1087_ = lean_box(0);
return v___x_1087_;
}
}
static lean_object* _init_l_Lean_instInhabitedMVarId(void){
_start:
{
lean_object* v___x_1088_; 
v___x_1088_ = lean_box(0);
return v___x_1088_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqMVarId_beq(lean_object* v_x_1089_, lean_object* v_x_1090_){
_start:
{
uint8_t v___x_1091_; 
v___x_1091_ = lean_name_eq(v_x_1089_, v_x_1090_);
return v___x_1091_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqMVarId_beq___boxed(lean_object* v_x_1092_, lean_object* v_x_1093_){
_start:
{
uint8_t v_res_1094_; lean_object* v_r_1095_; 
v_res_1094_ = l_Lean_instBEqMVarId_beq(v_x_1092_, v_x_1093_);
lean_dec(v_x_1093_);
lean_dec(v_x_1092_);
v_r_1095_ = lean_box(v_res_1094_);
return v_r_1095_;
}
}
LEAN_EXPORT uint64_t l_Lean_instHashableMVarId_hash(lean_object* v_t_1098_){
_start:
{
if (lean_obj_tag(v_t_1098_) == 0)
{
uint64_t v___x_1099_; 
v___x_1099_ = 1723ULL;
return v___x_1099_;
}
else
{
uint64_t v_hash_1100_; 
v_hash_1100_ = lean_ctor_get_uint64(v_t_1098_, sizeof(void*)*2);
return v_hash_1100_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instHashableMVarId_hash___boxed(lean_object* v_t_1101_){
_start:
{
uint64_t v_res_1102_; lean_object* v_r_1103_; 
v_res_1102_ = l_Lean_instHashableMVarId_hash(v_t_1101_);
lean_dec(v_t_1101_);
v_r_1103_ = lean_box_uint64(v_res_1102_);
return v_r_1103_;
}
}
static lean_object* _init_l_Lean_instInhabitedMVarIdSet___aux__1(void){
_start:
{
lean_object* v___x_1107_; 
v___x_1107_ = lean_box(1);
return v___x_1107_;
}
}
static lean_object* _init_l_Lean_instInhabitedMVarIdSet(void){
_start:
{
lean_object* v___x_1108_; 
v___x_1108_ = lean_box(1);
return v___x_1108_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionMVarIdSet___aux__1(void){
_start:
{
lean_object* v___x_1109_; 
v___x_1109_ = lean_box(1);
return v___x_1109_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionMVarIdSet(void){
_start:
{
lean_object* v___x_1110_; 
v___x_1110_ = lean_box(1);
return v___x_1110_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg(lean_object* v_k_1111_, lean_object* v_t_1112_){
_start:
{
if (!lean_is_scalar(v_t_1112_))
{
lean_object* v_k_1113_; lean_object* v_l_1114_; lean_object* v_r_1115_; uint8_t v___x_1116_; 
v_k_1113_ = lean_ctor_get(v_t_1112_, 1);
v_l_1114_ = lean_ctor_get(v_t_1112_, 3);
v_r_1115_ = lean_ctor_get(v_t_1112_, 4);
v___x_1116_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1111_, v_k_1113_);
switch(v___x_1116_)
{
case 0:
{
v_t_1112_ = v_l_1114_;
goto _start;
}
case 1:
{
uint8_t v___x_1118_; 
v___x_1118_ = 1;
return v___x_1118_;
}
case 2:
{
v_t_1112_ = v_r_1115_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_1120_; 
v___x_1120_ = 0;
return v___x_1120_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg___boxed(lean_object* v_k_1121_, lean_object* v_t_1122_){
_start:
{
uint8_t v_res_1123_; lean_object* v_r_1124_; 
v_res_1123_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg(v_k_1121_, v_t_1122_);
lean_dec(v_t_1122_);
lean_dec(v_k_1121_);
v_r_1124_ = lean_box(v_res_1123_);
return v_r_1124_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(lean_object* v_k_1125_, lean_object* v_v_1126_, lean_object* v_t_1127_){
_start:
{
if (!lean_is_scalar(v_t_1127_))
{
lean_object* v_size_1128_; lean_object* v_k_1129_; lean_object* v_v_1130_; lean_object* v_l_1131_; lean_object* v_r_1132_; lean_object* v___x_1134_; uint8_t v_isShared_1135_; uint8_t v_isSharedCheck_1412_; 
v_size_1128_ = lean_ctor_get(v_t_1127_, 0);
v_k_1129_ = lean_ctor_get(v_t_1127_, 1);
v_v_1130_ = lean_ctor_get(v_t_1127_, 2);
v_l_1131_ = lean_ctor_get(v_t_1127_, 3);
v_r_1132_ = lean_ctor_get(v_t_1127_, 4);
v_isSharedCheck_1412_ = !lean_is_exclusive(v_t_1127_);
if (v_isSharedCheck_1412_ == 0)
{
v___x_1134_ = v_t_1127_;
v_isShared_1135_ = v_isSharedCheck_1412_;
goto v_resetjp_1133_;
}
else
{
lean_inc(v_r_1132_);
lean_inc(v_l_1131_);
lean_inc(v_v_1130_);
lean_inc(v_k_1129_);
lean_inc(v_size_1128_);
lean_dec(v_t_1127_);
v___x_1134_ = lean_box(0);
v_isShared_1135_ = v_isSharedCheck_1412_;
goto v_resetjp_1133_;
}
v_resetjp_1133_:
{
uint8_t v___x_1136_; 
v___x_1136_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1125_, v_k_1129_);
switch(v___x_1136_)
{
case 0:
{
lean_object* v_impl_1137_; lean_object* v___x_1138_; 
lean_dec(v_size_1128_);
v_impl_1137_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_k_1125_, v_v_1126_, v_l_1131_);
v___x_1138_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_1132_))
{
lean_object* v_size_1139_; lean_object* v_size_1140_; lean_object* v_k_1141_; lean_object* v_v_1142_; lean_object* v_l_1143_; lean_object* v_r_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; uint8_t v___x_1147_; 
v_size_1139_ = lean_ctor_get(v_r_1132_, 0);
v_size_1140_ = lean_ctor_get(v_impl_1137_, 0);
v_k_1141_ = lean_ctor_get(v_impl_1137_, 1);
v_v_1142_ = lean_ctor_get(v_impl_1137_, 2);
v_l_1143_ = lean_ctor_get(v_impl_1137_, 3);
v_r_1144_ = lean_ctor_get(v_impl_1137_, 4);
lean_inc(v_r_1144_);
v___x_1145_ = lean_unsigned_to_nat(3u);
v___x_1146_ = lean_nat_mul(v___x_1145_, v_size_1139_);
v___x_1147_ = lean_nat_dec_lt(v___x_1146_, v_size_1140_);
lean_dec(v___x_1146_);
if (v___x_1147_ == 0)
{
lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1151_; 
lean_dec(v_r_1144_);
v___x_1148_ = lean_nat_add(v___x_1138_, v_size_1140_);
v___x_1149_ = lean_nat_add(v___x_1148_, v_size_1139_);
lean_dec(v___x_1148_);
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 3, v_impl_1137_);
lean_ctor_set(v___x_1134_, 0, v___x_1149_);
v___x_1151_ = v___x_1134_;
goto v_reusejp_1150_;
}
else
{
lean_object* v_reuseFailAlloc_1152_; 
v_reuseFailAlloc_1152_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1152_, 0, v___x_1149_);
lean_ctor_set(v_reuseFailAlloc_1152_, 1, v_k_1129_);
lean_ctor_set(v_reuseFailAlloc_1152_, 2, v_v_1130_);
lean_ctor_set(v_reuseFailAlloc_1152_, 3, v_impl_1137_);
lean_ctor_set(v_reuseFailAlloc_1152_, 4, v_r_1132_);
v___x_1151_ = v_reuseFailAlloc_1152_;
goto v_reusejp_1150_;
}
v_reusejp_1150_:
{
return v___x_1151_;
}
}
else
{
lean_object* v___x_1154_; uint8_t v_isShared_1155_; uint8_t v_isSharedCheck_1218_; 
lean_inc(v_l_1143_);
lean_inc(v_v_1142_);
lean_inc(v_k_1141_);
lean_inc(v_size_1140_);
v_isSharedCheck_1218_ = !lean_is_exclusive(v_impl_1137_);
if (v_isSharedCheck_1218_ == 0)
{
lean_object* v_unused_1219_; lean_object* v_unused_1220_; lean_object* v_unused_1221_; lean_object* v_unused_1222_; lean_object* v_unused_1223_; 
v_unused_1219_ = lean_ctor_get(v_impl_1137_, 4);
lean_dec(v_unused_1219_);
v_unused_1220_ = lean_ctor_get(v_impl_1137_, 3);
lean_dec(v_unused_1220_);
v_unused_1221_ = lean_ctor_get(v_impl_1137_, 2);
lean_dec(v_unused_1221_);
v_unused_1222_ = lean_ctor_get(v_impl_1137_, 1);
lean_dec(v_unused_1222_);
v_unused_1223_ = lean_ctor_get(v_impl_1137_, 0);
lean_dec(v_unused_1223_);
v___x_1154_ = v_impl_1137_;
v_isShared_1155_ = v_isSharedCheck_1218_;
goto v_resetjp_1153_;
}
else
{
lean_dec(v_impl_1137_);
v___x_1154_ = lean_box(0);
v_isShared_1155_ = v_isSharedCheck_1218_;
goto v_resetjp_1153_;
}
v_resetjp_1153_:
{
lean_object* v_size_1156_; lean_object* v_size_1157_; lean_object* v_k_1158_; lean_object* v_v_1159_; lean_object* v_l_1160_; lean_object* v_r_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; uint8_t v___x_1164_; 
v_size_1156_ = lean_ctor_get(v_l_1143_, 0);
v_size_1157_ = lean_ctor_get(v_r_1144_, 0);
v_k_1158_ = lean_ctor_get(v_r_1144_, 1);
v_v_1159_ = lean_ctor_get(v_r_1144_, 2);
v_l_1160_ = lean_ctor_get(v_r_1144_, 3);
v_r_1161_ = lean_ctor_get(v_r_1144_, 4);
v___x_1162_ = lean_unsigned_to_nat(2u);
v___x_1163_ = lean_nat_mul(v___x_1162_, v_size_1156_);
v___x_1164_ = lean_nat_dec_lt(v_size_1157_, v___x_1163_);
lean_dec(v___x_1163_);
if (v___x_1164_ == 0)
{
lean_object* v___x_1166_; uint8_t v_isShared_1167_; uint8_t v_isSharedCheck_1193_; 
lean_inc(v_r_1161_);
lean_inc(v_l_1160_);
lean_inc(v_v_1159_);
lean_inc(v_k_1158_);
v_isSharedCheck_1193_ = !lean_is_exclusive(v_r_1144_);
if (v_isSharedCheck_1193_ == 0)
{
lean_object* v_unused_1194_; lean_object* v_unused_1195_; lean_object* v_unused_1196_; lean_object* v_unused_1197_; lean_object* v_unused_1198_; 
v_unused_1194_ = lean_ctor_get(v_r_1144_, 4);
lean_dec(v_unused_1194_);
v_unused_1195_ = lean_ctor_get(v_r_1144_, 3);
lean_dec(v_unused_1195_);
v_unused_1196_ = lean_ctor_get(v_r_1144_, 2);
lean_dec(v_unused_1196_);
v_unused_1197_ = lean_ctor_get(v_r_1144_, 1);
lean_dec(v_unused_1197_);
v_unused_1198_ = lean_ctor_get(v_r_1144_, 0);
lean_dec(v_unused_1198_);
v___x_1166_ = v_r_1144_;
v_isShared_1167_ = v_isSharedCheck_1193_;
goto v_resetjp_1165_;
}
else
{
lean_dec(v_r_1144_);
v___x_1166_ = lean_box(0);
v_isShared_1167_ = v_isSharedCheck_1193_;
goto v_resetjp_1165_;
}
v_resetjp_1165_:
{
lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___y_1171_; lean_object* v___y_1172_; lean_object* v___y_1173_; lean_object* v___x_1181_; lean_object* v___y_1183_; 
v___x_1168_ = lean_nat_add(v___x_1138_, v_size_1140_);
lean_dec(v_size_1140_);
v___x_1169_ = lean_nat_add(v___x_1168_, v_size_1139_);
lean_dec(v___x_1168_);
v___x_1181_ = lean_nat_add(v___x_1138_, v_size_1156_);
if (!lean_is_scalar(v_l_1160_))
{
lean_object* v_size_1191_; 
v_size_1191_ = lean_ctor_get(v_l_1160_, 0);
lean_inc(v_size_1191_);
v___y_1183_ = v_size_1191_;
goto v___jp_1182_;
}
else
{
lean_object* v___x_1192_; 
v___x_1192_ = lean_unsigned_to_nat(0u);
v___y_1183_ = v___x_1192_;
goto v___jp_1182_;
}
v___jp_1170_:
{
lean_object* v___x_1174_; lean_object* v___x_1176_; 
v___x_1174_ = lean_nat_add(v___y_1171_, v___y_1173_);
lean_dec(v___y_1173_);
lean_dec(v___y_1171_);
if (v_isShared_1167_ == 0)
{
lean_ctor_set(v___x_1166_, 4, v_r_1132_);
lean_ctor_set(v___x_1166_, 3, v_r_1161_);
lean_ctor_set(v___x_1166_, 2, v_v_1130_);
lean_ctor_set(v___x_1166_, 1, v_k_1129_);
lean_ctor_set(v___x_1166_, 0, v___x_1174_);
v___x_1176_ = v___x_1166_;
goto v_reusejp_1175_;
}
else
{
lean_object* v_reuseFailAlloc_1180_; 
v_reuseFailAlloc_1180_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1180_, 0, v___x_1174_);
lean_ctor_set(v_reuseFailAlloc_1180_, 1, v_k_1129_);
lean_ctor_set(v_reuseFailAlloc_1180_, 2, v_v_1130_);
lean_ctor_set(v_reuseFailAlloc_1180_, 3, v_r_1161_);
lean_ctor_set(v_reuseFailAlloc_1180_, 4, v_r_1132_);
v___x_1176_ = v_reuseFailAlloc_1180_;
goto v_reusejp_1175_;
}
v_reusejp_1175_:
{
lean_object* v___x_1178_; 
if (v_isShared_1155_ == 0)
{
lean_ctor_set(v___x_1154_, 4, v___x_1176_);
lean_ctor_set(v___x_1154_, 3, v___y_1172_);
lean_ctor_set(v___x_1154_, 2, v_v_1159_);
lean_ctor_set(v___x_1154_, 1, v_k_1158_);
lean_ctor_set(v___x_1154_, 0, v___x_1169_);
v___x_1178_ = v___x_1154_;
goto v_reusejp_1177_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v___x_1169_);
lean_ctor_set(v_reuseFailAlloc_1179_, 1, v_k_1158_);
lean_ctor_set(v_reuseFailAlloc_1179_, 2, v_v_1159_);
lean_ctor_set(v_reuseFailAlloc_1179_, 3, v___y_1172_);
lean_ctor_set(v_reuseFailAlloc_1179_, 4, v___x_1176_);
v___x_1178_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1177_;
}
v_reusejp_1177_:
{
return v___x_1178_;
}
}
}
v___jp_1182_:
{
lean_object* v___x_1184_; lean_object* v___x_1186_; 
v___x_1184_ = lean_nat_add(v___x_1181_, v___y_1183_);
lean_dec(v___y_1183_);
lean_dec(v___x_1181_);
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 4, v_l_1160_);
lean_ctor_set(v___x_1134_, 3, v_l_1143_);
lean_ctor_set(v___x_1134_, 2, v_v_1142_);
lean_ctor_set(v___x_1134_, 1, v_k_1141_);
lean_ctor_set(v___x_1134_, 0, v___x_1184_);
v___x_1186_ = v___x_1134_;
goto v_reusejp_1185_;
}
else
{
lean_object* v_reuseFailAlloc_1190_; 
v_reuseFailAlloc_1190_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1190_, 0, v___x_1184_);
lean_ctor_set(v_reuseFailAlloc_1190_, 1, v_k_1141_);
lean_ctor_set(v_reuseFailAlloc_1190_, 2, v_v_1142_);
lean_ctor_set(v_reuseFailAlloc_1190_, 3, v_l_1143_);
lean_ctor_set(v_reuseFailAlloc_1190_, 4, v_l_1160_);
v___x_1186_ = v_reuseFailAlloc_1190_;
goto v_reusejp_1185_;
}
v_reusejp_1185_:
{
lean_object* v___x_1187_; 
v___x_1187_ = lean_nat_add(v___x_1138_, v_size_1139_);
if (!lean_is_scalar(v_r_1161_))
{
lean_object* v_size_1188_; 
v_size_1188_ = lean_ctor_get(v_r_1161_, 0);
lean_inc(v_size_1188_);
v___y_1171_ = v___x_1187_;
v___y_1172_ = v___x_1186_;
v___y_1173_ = v_size_1188_;
goto v___jp_1170_;
}
else
{
lean_object* v___x_1189_; 
v___x_1189_ = lean_unsigned_to_nat(0u);
v___y_1171_ = v___x_1187_;
v___y_1172_ = v___x_1186_;
v___y_1173_ = v___x_1189_;
goto v___jp_1170_;
}
}
}
}
}
else
{
lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1204_; 
lean_del_object(v___x_1134_);
v___x_1199_ = lean_nat_add(v___x_1138_, v_size_1140_);
lean_dec(v_size_1140_);
v___x_1200_ = lean_nat_add(v___x_1199_, v_size_1139_);
lean_dec(v___x_1199_);
v___x_1201_ = lean_nat_add(v___x_1138_, v_size_1139_);
v___x_1202_ = lean_nat_add(v___x_1201_, v_size_1157_);
lean_dec(v___x_1201_);
lean_inc_ref(v_r_1132_);
if (v_isShared_1155_ == 0)
{
lean_ctor_set(v___x_1154_, 4, v_r_1132_);
lean_ctor_set(v___x_1154_, 3, v_r_1144_);
lean_ctor_set(v___x_1154_, 2, v_v_1130_);
lean_ctor_set(v___x_1154_, 1, v_k_1129_);
lean_ctor_set(v___x_1154_, 0, v___x_1202_);
v___x_1204_ = v___x_1154_;
goto v_reusejp_1203_;
}
else
{
lean_object* v_reuseFailAlloc_1217_; 
v_reuseFailAlloc_1217_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1217_, 0, v___x_1202_);
lean_ctor_set(v_reuseFailAlloc_1217_, 1, v_k_1129_);
lean_ctor_set(v_reuseFailAlloc_1217_, 2, v_v_1130_);
lean_ctor_set(v_reuseFailAlloc_1217_, 3, v_r_1144_);
lean_ctor_set(v_reuseFailAlloc_1217_, 4, v_r_1132_);
v___x_1204_ = v_reuseFailAlloc_1217_;
goto v_reusejp_1203_;
}
v_reusejp_1203_:
{
lean_object* v___x_1206_; uint8_t v_isShared_1207_; uint8_t v_isSharedCheck_1211_; 
v_isSharedCheck_1211_ = !lean_is_exclusive(v_r_1132_);
if (v_isSharedCheck_1211_ == 0)
{
lean_object* v_unused_1212_; lean_object* v_unused_1213_; lean_object* v_unused_1214_; lean_object* v_unused_1215_; lean_object* v_unused_1216_; 
v_unused_1212_ = lean_ctor_get(v_r_1132_, 4);
lean_dec(v_unused_1212_);
v_unused_1213_ = lean_ctor_get(v_r_1132_, 3);
lean_dec(v_unused_1213_);
v_unused_1214_ = lean_ctor_get(v_r_1132_, 2);
lean_dec(v_unused_1214_);
v_unused_1215_ = lean_ctor_get(v_r_1132_, 1);
lean_dec(v_unused_1215_);
v_unused_1216_ = lean_ctor_get(v_r_1132_, 0);
lean_dec(v_unused_1216_);
v___x_1206_ = v_r_1132_;
v_isShared_1207_ = v_isSharedCheck_1211_;
goto v_resetjp_1205_;
}
else
{
lean_dec(v_r_1132_);
v___x_1206_ = lean_box(0);
v_isShared_1207_ = v_isSharedCheck_1211_;
goto v_resetjp_1205_;
}
v_resetjp_1205_:
{
lean_object* v___x_1209_; 
if (v_isShared_1207_ == 0)
{
lean_ctor_set(v___x_1206_, 4, v___x_1204_);
lean_ctor_set(v___x_1206_, 3, v_l_1143_);
lean_ctor_set(v___x_1206_, 2, v_v_1142_);
lean_ctor_set(v___x_1206_, 1, v_k_1141_);
lean_ctor_set(v___x_1206_, 0, v___x_1200_);
v___x_1209_ = v___x_1206_;
goto v_reusejp_1208_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v___x_1200_);
lean_ctor_set(v_reuseFailAlloc_1210_, 1, v_k_1141_);
lean_ctor_set(v_reuseFailAlloc_1210_, 2, v_v_1142_);
lean_ctor_set(v_reuseFailAlloc_1210_, 3, v_l_1143_);
lean_ctor_set(v_reuseFailAlloc_1210_, 4, v___x_1204_);
v___x_1209_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1208_;
}
v_reusejp_1208_:
{
return v___x_1209_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_1224_; 
v_l_1224_ = lean_ctor_get(v_impl_1137_, 3);
if (!lean_is_scalar(v_l_1224_))
{
lean_object* v_r_1225_; lean_object* v_k_1226_; lean_object* v_v_1227_; lean_object* v___x_1229_; uint8_t v_isShared_1230_; uint8_t v_isSharedCheck_1238_; 
lean_inc_ref(v_l_1224_);
v_r_1225_ = lean_ctor_get(v_impl_1137_, 4);
v_k_1226_ = lean_ctor_get(v_impl_1137_, 1);
v_v_1227_ = lean_ctor_get(v_impl_1137_, 2);
v_isSharedCheck_1238_ = !lean_is_exclusive(v_impl_1137_);
if (v_isSharedCheck_1238_ == 0)
{
lean_object* v_unused_1239_; lean_object* v_unused_1240_; 
v_unused_1239_ = lean_ctor_get(v_impl_1137_, 3);
lean_dec(v_unused_1239_);
v_unused_1240_ = lean_ctor_get(v_impl_1137_, 0);
lean_dec(v_unused_1240_);
v___x_1229_ = v_impl_1137_;
v_isShared_1230_ = v_isSharedCheck_1238_;
goto v_resetjp_1228_;
}
else
{
lean_inc(v_r_1225_);
lean_inc(v_v_1227_);
lean_inc(v_k_1226_);
lean_dec(v_impl_1137_);
v___x_1229_ = lean_box(0);
v_isShared_1230_ = v_isSharedCheck_1238_;
goto v_resetjp_1228_;
}
v_resetjp_1228_:
{
lean_object* v___x_1231_; lean_object* v___x_1233_; 
v___x_1231_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_1225_);
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 3, v_r_1225_);
lean_ctor_set(v___x_1229_, 2, v_v_1130_);
lean_ctor_set(v___x_1229_, 1, v_k_1129_);
lean_ctor_set(v___x_1229_, 0, v___x_1138_);
v___x_1233_ = v___x_1229_;
goto v_reusejp_1232_;
}
else
{
lean_object* v_reuseFailAlloc_1237_; 
v_reuseFailAlloc_1237_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1237_, 0, v___x_1138_);
lean_ctor_set(v_reuseFailAlloc_1237_, 1, v_k_1129_);
lean_ctor_set(v_reuseFailAlloc_1237_, 2, v_v_1130_);
lean_ctor_set(v_reuseFailAlloc_1237_, 3, v_r_1225_);
lean_ctor_set(v_reuseFailAlloc_1237_, 4, v_r_1225_);
v___x_1233_ = v_reuseFailAlloc_1237_;
goto v_reusejp_1232_;
}
v_reusejp_1232_:
{
lean_object* v___x_1235_; 
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 4, v___x_1233_);
lean_ctor_set(v___x_1134_, 3, v_l_1224_);
lean_ctor_set(v___x_1134_, 2, v_v_1227_);
lean_ctor_set(v___x_1134_, 1, v_k_1226_);
lean_ctor_set(v___x_1134_, 0, v___x_1231_);
v___x_1235_ = v___x_1134_;
goto v_reusejp_1234_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v___x_1231_);
lean_ctor_set(v_reuseFailAlloc_1236_, 1, v_k_1226_);
lean_ctor_set(v_reuseFailAlloc_1236_, 2, v_v_1227_);
lean_ctor_set(v_reuseFailAlloc_1236_, 3, v_l_1224_);
lean_ctor_set(v_reuseFailAlloc_1236_, 4, v___x_1233_);
v___x_1235_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1234_;
}
v_reusejp_1234_:
{
return v___x_1235_;
}
}
}
}
else
{
lean_object* v_r_1241_; 
v_r_1241_ = lean_ctor_get(v_impl_1137_, 4);
lean_inc(v_r_1241_);
if (!lean_is_scalar(v_r_1241_))
{
lean_object* v_k_1242_; lean_object* v_v_1243_; lean_object* v___x_1245_; uint8_t v_isShared_1246_; uint8_t v_isSharedCheck_1266_; 
lean_inc(v_l_1224_);
v_k_1242_ = lean_ctor_get(v_impl_1137_, 1);
v_v_1243_ = lean_ctor_get(v_impl_1137_, 2);
v_isSharedCheck_1266_ = !lean_is_exclusive(v_impl_1137_);
if (v_isSharedCheck_1266_ == 0)
{
lean_object* v_unused_1267_; lean_object* v_unused_1268_; lean_object* v_unused_1269_; 
v_unused_1267_ = lean_ctor_get(v_impl_1137_, 4);
lean_dec(v_unused_1267_);
v_unused_1268_ = lean_ctor_get(v_impl_1137_, 3);
lean_dec(v_unused_1268_);
v_unused_1269_ = lean_ctor_get(v_impl_1137_, 0);
lean_dec(v_unused_1269_);
v___x_1245_ = v_impl_1137_;
v_isShared_1246_ = v_isSharedCheck_1266_;
goto v_resetjp_1244_;
}
else
{
lean_inc(v_v_1243_);
lean_inc(v_k_1242_);
lean_dec(v_impl_1137_);
v___x_1245_ = lean_box(0);
v_isShared_1246_ = v_isSharedCheck_1266_;
goto v_resetjp_1244_;
}
v_resetjp_1244_:
{
lean_object* v_k_1247_; lean_object* v_v_1248_; lean_object* v___x_1250_; uint8_t v_isShared_1251_; uint8_t v_isSharedCheck_1262_; 
v_k_1247_ = lean_ctor_get(v_r_1241_, 1);
v_v_1248_ = lean_ctor_get(v_r_1241_, 2);
v_isSharedCheck_1262_ = !lean_is_exclusive(v_r_1241_);
if (v_isSharedCheck_1262_ == 0)
{
lean_object* v_unused_1263_; lean_object* v_unused_1264_; lean_object* v_unused_1265_; 
v_unused_1263_ = lean_ctor_get(v_r_1241_, 4);
lean_dec(v_unused_1263_);
v_unused_1264_ = lean_ctor_get(v_r_1241_, 3);
lean_dec(v_unused_1264_);
v_unused_1265_ = lean_ctor_get(v_r_1241_, 0);
lean_dec(v_unused_1265_);
v___x_1250_ = v_r_1241_;
v_isShared_1251_ = v_isSharedCheck_1262_;
goto v_resetjp_1249_;
}
else
{
lean_inc(v_v_1248_);
lean_inc(v_k_1247_);
lean_dec(v_r_1241_);
v___x_1250_ = lean_box(0);
v_isShared_1251_ = v_isSharedCheck_1262_;
goto v_resetjp_1249_;
}
v_resetjp_1249_:
{
lean_object* v___x_1252_; lean_object* v___x_1254_; 
v___x_1252_ = lean_unsigned_to_nat(3u);
if (v_isShared_1251_ == 0)
{
lean_ctor_set(v___x_1250_, 4, v_l_1224_);
lean_ctor_set(v___x_1250_, 3, v_l_1224_);
lean_ctor_set(v___x_1250_, 2, v_v_1243_);
lean_ctor_set(v___x_1250_, 1, v_k_1242_);
lean_ctor_set(v___x_1250_, 0, v___x_1138_);
v___x_1254_ = v___x_1250_;
goto v_reusejp_1253_;
}
else
{
lean_object* v_reuseFailAlloc_1261_; 
v_reuseFailAlloc_1261_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1261_, 0, v___x_1138_);
lean_ctor_set(v_reuseFailAlloc_1261_, 1, v_k_1242_);
lean_ctor_set(v_reuseFailAlloc_1261_, 2, v_v_1243_);
lean_ctor_set(v_reuseFailAlloc_1261_, 3, v_l_1224_);
lean_ctor_set(v_reuseFailAlloc_1261_, 4, v_l_1224_);
v___x_1254_ = v_reuseFailAlloc_1261_;
goto v_reusejp_1253_;
}
v_reusejp_1253_:
{
lean_object* v___x_1256_; 
if (v_isShared_1246_ == 0)
{
lean_ctor_set(v___x_1245_, 4, v_l_1224_);
lean_ctor_set(v___x_1245_, 2, v_v_1130_);
lean_ctor_set(v___x_1245_, 1, v_k_1129_);
lean_ctor_set(v___x_1245_, 0, v___x_1138_);
v___x_1256_ = v___x_1245_;
goto v_reusejp_1255_;
}
else
{
lean_object* v_reuseFailAlloc_1260_; 
v_reuseFailAlloc_1260_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1260_, 0, v___x_1138_);
lean_ctor_set(v_reuseFailAlloc_1260_, 1, v_k_1129_);
lean_ctor_set(v_reuseFailAlloc_1260_, 2, v_v_1130_);
lean_ctor_set(v_reuseFailAlloc_1260_, 3, v_l_1224_);
lean_ctor_set(v_reuseFailAlloc_1260_, 4, v_l_1224_);
v___x_1256_ = v_reuseFailAlloc_1260_;
goto v_reusejp_1255_;
}
v_reusejp_1255_:
{
lean_object* v___x_1258_; 
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 4, v___x_1256_);
lean_ctor_set(v___x_1134_, 3, v___x_1254_);
lean_ctor_set(v___x_1134_, 2, v_v_1248_);
lean_ctor_set(v___x_1134_, 1, v_k_1247_);
lean_ctor_set(v___x_1134_, 0, v___x_1252_);
v___x_1258_ = v___x_1134_;
goto v_reusejp_1257_;
}
else
{
lean_object* v_reuseFailAlloc_1259_; 
v_reuseFailAlloc_1259_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1259_, 0, v___x_1252_);
lean_ctor_set(v_reuseFailAlloc_1259_, 1, v_k_1247_);
lean_ctor_set(v_reuseFailAlloc_1259_, 2, v_v_1248_);
lean_ctor_set(v_reuseFailAlloc_1259_, 3, v___x_1254_);
lean_ctor_set(v_reuseFailAlloc_1259_, 4, v___x_1256_);
v___x_1258_ = v_reuseFailAlloc_1259_;
goto v_reusejp_1257_;
}
v_reusejp_1257_:
{
return v___x_1258_;
}
}
}
}
}
}
else
{
lean_object* v___x_1270_; lean_object* v___x_1272_; 
v___x_1270_ = lean_unsigned_to_nat(2u);
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 4, v_r_1241_);
lean_ctor_set(v___x_1134_, 3, v_impl_1137_);
lean_ctor_set(v___x_1134_, 0, v___x_1270_);
v___x_1272_ = v___x_1134_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1273_; 
v_reuseFailAlloc_1273_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1273_, 0, v___x_1270_);
lean_ctor_set(v_reuseFailAlloc_1273_, 1, v_k_1129_);
lean_ctor_set(v_reuseFailAlloc_1273_, 2, v_v_1130_);
lean_ctor_set(v_reuseFailAlloc_1273_, 3, v_impl_1137_);
lean_ctor_set(v_reuseFailAlloc_1273_, 4, v_r_1241_);
v___x_1272_ = v_reuseFailAlloc_1273_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
return v___x_1272_;
}
}
}
}
}
case 1:
{
lean_object* v___x_1275_; 
lean_dec(v_v_1130_);
lean_dec(v_k_1129_);
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 2, v_v_1126_);
lean_ctor_set(v___x_1134_, 1, v_k_1125_);
v___x_1275_ = v___x_1134_;
goto v_reusejp_1274_;
}
else
{
lean_object* v_reuseFailAlloc_1276_; 
v_reuseFailAlloc_1276_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1276_, 0, v_size_1128_);
lean_ctor_set(v_reuseFailAlloc_1276_, 1, v_k_1125_);
lean_ctor_set(v_reuseFailAlloc_1276_, 2, v_v_1126_);
lean_ctor_set(v_reuseFailAlloc_1276_, 3, v_l_1131_);
lean_ctor_set(v_reuseFailAlloc_1276_, 4, v_r_1132_);
v___x_1275_ = v_reuseFailAlloc_1276_;
goto v_reusejp_1274_;
}
v_reusejp_1274_:
{
return v___x_1275_;
}
}
case 2:
{
lean_object* v_impl_1277_; lean_object* v___x_1278_; 
lean_dec(v_size_1128_);
v_impl_1277_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_k_1125_, v_v_1126_, v_r_1132_);
v___x_1278_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_1131_))
{
lean_object* v_size_1279_; lean_object* v_size_1280_; lean_object* v_k_1281_; lean_object* v_v_1282_; lean_object* v_l_1283_; lean_object* v_r_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; uint8_t v___x_1287_; 
v_size_1279_ = lean_ctor_get(v_l_1131_, 0);
v_size_1280_ = lean_ctor_get(v_impl_1277_, 0);
v_k_1281_ = lean_ctor_get(v_impl_1277_, 1);
v_v_1282_ = lean_ctor_get(v_impl_1277_, 2);
v_l_1283_ = lean_ctor_get(v_impl_1277_, 3);
lean_inc(v_l_1283_);
v_r_1284_ = lean_ctor_get(v_impl_1277_, 4);
v___x_1285_ = lean_unsigned_to_nat(3u);
v___x_1286_ = lean_nat_mul(v___x_1285_, v_size_1279_);
v___x_1287_ = lean_nat_dec_lt(v___x_1286_, v_size_1280_);
lean_dec(v___x_1286_);
if (v___x_1287_ == 0)
{
lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1291_; 
lean_dec(v_l_1283_);
v___x_1288_ = lean_nat_add(v___x_1278_, v_size_1279_);
v___x_1289_ = lean_nat_add(v___x_1288_, v_size_1280_);
lean_dec(v___x_1288_);
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 4, v_impl_1277_);
lean_ctor_set(v___x_1134_, 0, v___x_1289_);
v___x_1291_ = v___x_1134_;
goto v_reusejp_1290_;
}
else
{
lean_object* v_reuseFailAlloc_1292_; 
v_reuseFailAlloc_1292_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1292_, 0, v___x_1289_);
lean_ctor_set(v_reuseFailAlloc_1292_, 1, v_k_1129_);
lean_ctor_set(v_reuseFailAlloc_1292_, 2, v_v_1130_);
lean_ctor_set(v_reuseFailAlloc_1292_, 3, v_l_1131_);
lean_ctor_set(v_reuseFailAlloc_1292_, 4, v_impl_1277_);
v___x_1291_ = v_reuseFailAlloc_1292_;
goto v_reusejp_1290_;
}
v_reusejp_1290_:
{
return v___x_1291_;
}
}
else
{
lean_object* v___x_1294_; uint8_t v_isShared_1295_; uint8_t v_isSharedCheck_1356_; 
lean_inc(v_r_1284_);
lean_inc(v_v_1282_);
lean_inc(v_k_1281_);
lean_inc(v_size_1280_);
v_isSharedCheck_1356_ = !lean_is_exclusive(v_impl_1277_);
if (v_isSharedCheck_1356_ == 0)
{
lean_object* v_unused_1357_; lean_object* v_unused_1358_; lean_object* v_unused_1359_; lean_object* v_unused_1360_; lean_object* v_unused_1361_; 
v_unused_1357_ = lean_ctor_get(v_impl_1277_, 4);
lean_dec(v_unused_1357_);
v_unused_1358_ = lean_ctor_get(v_impl_1277_, 3);
lean_dec(v_unused_1358_);
v_unused_1359_ = lean_ctor_get(v_impl_1277_, 2);
lean_dec(v_unused_1359_);
v_unused_1360_ = lean_ctor_get(v_impl_1277_, 1);
lean_dec(v_unused_1360_);
v_unused_1361_ = lean_ctor_get(v_impl_1277_, 0);
lean_dec(v_unused_1361_);
v___x_1294_ = v_impl_1277_;
v_isShared_1295_ = v_isSharedCheck_1356_;
goto v_resetjp_1293_;
}
else
{
lean_dec(v_impl_1277_);
v___x_1294_ = lean_box(0);
v_isShared_1295_ = v_isSharedCheck_1356_;
goto v_resetjp_1293_;
}
v_resetjp_1293_:
{
lean_object* v_size_1296_; lean_object* v_k_1297_; lean_object* v_v_1298_; lean_object* v_l_1299_; lean_object* v_r_1300_; lean_object* v_size_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; uint8_t v___x_1304_; 
v_size_1296_ = lean_ctor_get(v_l_1283_, 0);
v_k_1297_ = lean_ctor_get(v_l_1283_, 1);
v_v_1298_ = lean_ctor_get(v_l_1283_, 2);
v_l_1299_ = lean_ctor_get(v_l_1283_, 3);
v_r_1300_ = lean_ctor_get(v_l_1283_, 4);
v_size_1301_ = lean_ctor_get(v_r_1284_, 0);
v___x_1302_ = lean_unsigned_to_nat(2u);
v___x_1303_ = lean_nat_mul(v___x_1302_, v_size_1301_);
v___x_1304_ = lean_nat_dec_lt(v_size_1296_, v___x_1303_);
lean_dec(v___x_1303_);
if (v___x_1304_ == 0)
{
lean_object* v___x_1306_; uint8_t v_isShared_1307_; uint8_t v_isSharedCheck_1332_; 
lean_inc(v_r_1300_);
lean_inc(v_l_1299_);
lean_inc(v_v_1298_);
lean_inc(v_k_1297_);
v_isSharedCheck_1332_ = !lean_is_exclusive(v_l_1283_);
if (v_isSharedCheck_1332_ == 0)
{
lean_object* v_unused_1333_; lean_object* v_unused_1334_; lean_object* v_unused_1335_; lean_object* v_unused_1336_; lean_object* v_unused_1337_; 
v_unused_1333_ = lean_ctor_get(v_l_1283_, 4);
lean_dec(v_unused_1333_);
v_unused_1334_ = lean_ctor_get(v_l_1283_, 3);
lean_dec(v_unused_1334_);
v_unused_1335_ = lean_ctor_get(v_l_1283_, 2);
lean_dec(v_unused_1335_);
v_unused_1336_ = lean_ctor_get(v_l_1283_, 1);
lean_dec(v_unused_1336_);
v_unused_1337_ = lean_ctor_get(v_l_1283_, 0);
lean_dec(v_unused_1337_);
v___x_1306_ = v_l_1283_;
v_isShared_1307_ = v_isSharedCheck_1332_;
goto v_resetjp_1305_;
}
else
{
lean_dec(v_l_1283_);
v___x_1306_ = lean_box(0);
v_isShared_1307_ = v_isSharedCheck_1332_;
goto v_resetjp_1305_;
}
v_resetjp_1305_:
{
lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___y_1311_; lean_object* v___y_1312_; lean_object* v___y_1313_; lean_object* v___y_1322_; 
v___x_1308_ = lean_nat_add(v___x_1278_, v_size_1279_);
v___x_1309_ = lean_nat_add(v___x_1308_, v_size_1280_);
lean_dec(v_size_1280_);
if (!lean_is_scalar(v_l_1299_))
{
lean_object* v_size_1330_; 
v_size_1330_ = lean_ctor_get(v_l_1299_, 0);
lean_inc(v_size_1330_);
v___y_1322_ = v_size_1330_;
goto v___jp_1321_;
}
else
{
lean_object* v___x_1331_; 
v___x_1331_ = lean_unsigned_to_nat(0u);
v___y_1322_ = v___x_1331_;
goto v___jp_1321_;
}
v___jp_1310_:
{
lean_object* v___x_1314_; lean_object* v___x_1316_; 
v___x_1314_ = lean_nat_add(v___y_1311_, v___y_1313_);
lean_dec(v___y_1313_);
lean_dec(v___y_1311_);
if (v_isShared_1307_ == 0)
{
lean_ctor_set(v___x_1306_, 4, v_r_1284_);
lean_ctor_set(v___x_1306_, 3, v_r_1300_);
lean_ctor_set(v___x_1306_, 2, v_v_1282_);
lean_ctor_set(v___x_1306_, 1, v_k_1281_);
lean_ctor_set(v___x_1306_, 0, v___x_1314_);
v___x_1316_ = v___x_1306_;
goto v_reusejp_1315_;
}
else
{
lean_object* v_reuseFailAlloc_1320_; 
v_reuseFailAlloc_1320_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1320_, 0, v___x_1314_);
lean_ctor_set(v_reuseFailAlloc_1320_, 1, v_k_1281_);
lean_ctor_set(v_reuseFailAlloc_1320_, 2, v_v_1282_);
lean_ctor_set(v_reuseFailAlloc_1320_, 3, v_r_1300_);
lean_ctor_set(v_reuseFailAlloc_1320_, 4, v_r_1284_);
v___x_1316_ = v_reuseFailAlloc_1320_;
goto v_reusejp_1315_;
}
v_reusejp_1315_:
{
lean_object* v___x_1318_; 
if (v_isShared_1295_ == 0)
{
lean_ctor_set(v___x_1294_, 4, v___x_1316_);
lean_ctor_set(v___x_1294_, 3, v___y_1312_);
lean_ctor_set(v___x_1294_, 2, v_v_1298_);
lean_ctor_set(v___x_1294_, 1, v_k_1297_);
lean_ctor_set(v___x_1294_, 0, v___x_1309_);
v___x_1318_ = v___x_1294_;
goto v_reusejp_1317_;
}
else
{
lean_object* v_reuseFailAlloc_1319_; 
v_reuseFailAlloc_1319_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1319_, 0, v___x_1309_);
lean_ctor_set(v_reuseFailAlloc_1319_, 1, v_k_1297_);
lean_ctor_set(v_reuseFailAlloc_1319_, 2, v_v_1298_);
lean_ctor_set(v_reuseFailAlloc_1319_, 3, v___y_1312_);
lean_ctor_set(v_reuseFailAlloc_1319_, 4, v___x_1316_);
v___x_1318_ = v_reuseFailAlloc_1319_;
goto v_reusejp_1317_;
}
v_reusejp_1317_:
{
return v___x_1318_;
}
}
}
v___jp_1321_:
{
lean_object* v___x_1323_; lean_object* v___x_1325_; 
v___x_1323_ = lean_nat_add(v___x_1308_, v___y_1322_);
lean_dec(v___y_1322_);
lean_dec(v___x_1308_);
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 4, v_l_1299_);
lean_ctor_set(v___x_1134_, 0, v___x_1323_);
v___x_1325_ = v___x_1134_;
goto v_reusejp_1324_;
}
else
{
lean_object* v_reuseFailAlloc_1329_; 
v_reuseFailAlloc_1329_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1329_, 0, v___x_1323_);
lean_ctor_set(v_reuseFailAlloc_1329_, 1, v_k_1129_);
lean_ctor_set(v_reuseFailAlloc_1329_, 2, v_v_1130_);
lean_ctor_set(v_reuseFailAlloc_1329_, 3, v_l_1131_);
lean_ctor_set(v_reuseFailAlloc_1329_, 4, v_l_1299_);
v___x_1325_ = v_reuseFailAlloc_1329_;
goto v_reusejp_1324_;
}
v_reusejp_1324_:
{
lean_object* v___x_1326_; 
v___x_1326_ = lean_nat_add(v___x_1278_, v_size_1301_);
if (!lean_is_scalar(v_r_1300_))
{
lean_object* v_size_1327_; 
v_size_1327_ = lean_ctor_get(v_r_1300_, 0);
lean_inc(v_size_1327_);
v___y_1311_ = v___x_1326_;
v___y_1312_ = v___x_1325_;
v___y_1313_ = v_size_1327_;
goto v___jp_1310_;
}
else
{
lean_object* v___x_1328_; 
v___x_1328_ = lean_unsigned_to_nat(0u);
v___y_1311_ = v___x_1326_;
v___y_1312_ = v___x_1325_;
v___y_1313_ = v___x_1328_;
goto v___jp_1310_;
}
}
}
}
}
else
{
lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1342_; 
lean_del_object(v___x_1134_);
v___x_1338_ = lean_nat_add(v___x_1278_, v_size_1279_);
v___x_1339_ = lean_nat_add(v___x_1338_, v_size_1280_);
lean_dec(v_size_1280_);
v___x_1340_ = lean_nat_add(v___x_1338_, v_size_1296_);
lean_dec(v___x_1338_);
lean_inc_ref(v_l_1131_);
if (v_isShared_1295_ == 0)
{
lean_ctor_set(v___x_1294_, 4, v_l_1283_);
lean_ctor_set(v___x_1294_, 3, v_l_1131_);
lean_ctor_set(v___x_1294_, 2, v_v_1130_);
lean_ctor_set(v___x_1294_, 1, v_k_1129_);
lean_ctor_set(v___x_1294_, 0, v___x_1340_);
v___x_1342_ = v___x_1294_;
goto v_reusejp_1341_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v___x_1340_);
lean_ctor_set(v_reuseFailAlloc_1355_, 1, v_k_1129_);
lean_ctor_set(v_reuseFailAlloc_1355_, 2, v_v_1130_);
lean_ctor_set(v_reuseFailAlloc_1355_, 3, v_l_1131_);
lean_ctor_set(v_reuseFailAlloc_1355_, 4, v_l_1283_);
v___x_1342_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1341_;
}
v_reusejp_1341_:
{
lean_object* v___x_1344_; uint8_t v_isShared_1345_; uint8_t v_isSharedCheck_1349_; 
v_isSharedCheck_1349_ = !lean_is_exclusive(v_l_1131_);
if (v_isSharedCheck_1349_ == 0)
{
lean_object* v_unused_1350_; lean_object* v_unused_1351_; lean_object* v_unused_1352_; lean_object* v_unused_1353_; lean_object* v_unused_1354_; 
v_unused_1350_ = lean_ctor_get(v_l_1131_, 4);
lean_dec(v_unused_1350_);
v_unused_1351_ = lean_ctor_get(v_l_1131_, 3);
lean_dec(v_unused_1351_);
v_unused_1352_ = lean_ctor_get(v_l_1131_, 2);
lean_dec(v_unused_1352_);
v_unused_1353_ = lean_ctor_get(v_l_1131_, 1);
lean_dec(v_unused_1353_);
v_unused_1354_ = lean_ctor_get(v_l_1131_, 0);
lean_dec(v_unused_1354_);
v___x_1344_ = v_l_1131_;
v_isShared_1345_ = v_isSharedCheck_1349_;
goto v_resetjp_1343_;
}
else
{
lean_dec(v_l_1131_);
v___x_1344_ = lean_box(0);
v_isShared_1345_ = v_isSharedCheck_1349_;
goto v_resetjp_1343_;
}
v_resetjp_1343_:
{
lean_object* v___x_1347_; 
if (v_isShared_1345_ == 0)
{
lean_ctor_set(v___x_1344_, 4, v_r_1284_);
lean_ctor_set(v___x_1344_, 3, v___x_1342_);
lean_ctor_set(v___x_1344_, 2, v_v_1282_);
lean_ctor_set(v___x_1344_, 1, v_k_1281_);
lean_ctor_set(v___x_1344_, 0, v___x_1339_);
v___x_1347_ = v___x_1344_;
goto v_reusejp_1346_;
}
else
{
lean_object* v_reuseFailAlloc_1348_; 
v_reuseFailAlloc_1348_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1348_, 0, v___x_1339_);
lean_ctor_set(v_reuseFailAlloc_1348_, 1, v_k_1281_);
lean_ctor_set(v_reuseFailAlloc_1348_, 2, v_v_1282_);
lean_ctor_set(v_reuseFailAlloc_1348_, 3, v___x_1342_);
lean_ctor_set(v_reuseFailAlloc_1348_, 4, v_r_1284_);
v___x_1347_ = v_reuseFailAlloc_1348_;
goto v_reusejp_1346_;
}
v_reusejp_1346_:
{
return v___x_1347_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_1362_; 
v_l_1362_ = lean_ctor_get(v_impl_1277_, 3);
lean_inc(v_l_1362_);
if (!lean_is_scalar(v_l_1362_))
{
lean_object* v_r_1363_; lean_object* v_k_1364_; lean_object* v_v_1365_; lean_object* v___x_1367_; uint8_t v_isShared_1368_; uint8_t v_isSharedCheck_1388_; 
v_r_1363_ = lean_ctor_get(v_impl_1277_, 4);
v_k_1364_ = lean_ctor_get(v_impl_1277_, 1);
v_v_1365_ = lean_ctor_get(v_impl_1277_, 2);
v_isSharedCheck_1388_ = !lean_is_exclusive(v_impl_1277_);
if (v_isSharedCheck_1388_ == 0)
{
lean_object* v_unused_1389_; lean_object* v_unused_1390_; 
v_unused_1389_ = lean_ctor_get(v_impl_1277_, 3);
lean_dec(v_unused_1389_);
v_unused_1390_ = lean_ctor_get(v_impl_1277_, 0);
lean_dec(v_unused_1390_);
v___x_1367_ = v_impl_1277_;
v_isShared_1368_ = v_isSharedCheck_1388_;
goto v_resetjp_1366_;
}
else
{
lean_inc(v_r_1363_);
lean_inc(v_v_1365_);
lean_inc(v_k_1364_);
lean_dec(v_impl_1277_);
v___x_1367_ = lean_box(0);
v_isShared_1368_ = v_isSharedCheck_1388_;
goto v_resetjp_1366_;
}
v_resetjp_1366_:
{
lean_object* v_k_1369_; lean_object* v_v_1370_; lean_object* v___x_1372_; uint8_t v_isShared_1373_; uint8_t v_isSharedCheck_1384_; 
v_k_1369_ = lean_ctor_get(v_l_1362_, 1);
v_v_1370_ = lean_ctor_get(v_l_1362_, 2);
v_isSharedCheck_1384_ = !lean_is_exclusive(v_l_1362_);
if (v_isSharedCheck_1384_ == 0)
{
lean_object* v_unused_1385_; lean_object* v_unused_1386_; lean_object* v_unused_1387_; 
v_unused_1385_ = lean_ctor_get(v_l_1362_, 4);
lean_dec(v_unused_1385_);
v_unused_1386_ = lean_ctor_get(v_l_1362_, 3);
lean_dec(v_unused_1386_);
v_unused_1387_ = lean_ctor_get(v_l_1362_, 0);
lean_dec(v_unused_1387_);
v___x_1372_ = v_l_1362_;
v_isShared_1373_ = v_isSharedCheck_1384_;
goto v_resetjp_1371_;
}
else
{
lean_inc(v_v_1370_);
lean_inc(v_k_1369_);
lean_dec(v_l_1362_);
v___x_1372_ = lean_box(0);
v_isShared_1373_ = v_isSharedCheck_1384_;
goto v_resetjp_1371_;
}
v_resetjp_1371_:
{
lean_object* v___x_1374_; lean_object* v___x_1376_; 
v___x_1374_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_1363_, 2);
if (v_isShared_1373_ == 0)
{
lean_ctor_set(v___x_1372_, 4, v_r_1363_);
lean_ctor_set(v___x_1372_, 3, v_r_1363_);
lean_ctor_set(v___x_1372_, 2, v_v_1130_);
lean_ctor_set(v___x_1372_, 1, v_k_1129_);
lean_ctor_set(v___x_1372_, 0, v___x_1278_);
v___x_1376_ = v___x_1372_;
goto v_reusejp_1375_;
}
else
{
lean_object* v_reuseFailAlloc_1383_; 
v_reuseFailAlloc_1383_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1383_, 0, v___x_1278_);
lean_ctor_set(v_reuseFailAlloc_1383_, 1, v_k_1129_);
lean_ctor_set(v_reuseFailAlloc_1383_, 2, v_v_1130_);
lean_ctor_set(v_reuseFailAlloc_1383_, 3, v_r_1363_);
lean_ctor_set(v_reuseFailAlloc_1383_, 4, v_r_1363_);
v___x_1376_ = v_reuseFailAlloc_1383_;
goto v_reusejp_1375_;
}
v_reusejp_1375_:
{
lean_object* v___x_1378_; 
lean_inc(v_r_1363_);
if (v_isShared_1368_ == 0)
{
lean_ctor_set(v___x_1367_, 3, v_r_1363_);
lean_ctor_set(v___x_1367_, 0, v___x_1278_);
v___x_1378_ = v___x_1367_;
goto v_reusejp_1377_;
}
else
{
lean_object* v_reuseFailAlloc_1382_; 
v_reuseFailAlloc_1382_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1382_, 0, v___x_1278_);
lean_ctor_set(v_reuseFailAlloc_1382_, 1, v_k_1364_);
lean_ctor_set(v_reuseFailAlloc_1382_, 2, v_v_1365_);
lean_ctor_set(v_reuseFailAlloc_1382_, 3, v_r_1363_);
lean_ctor_set(v_reuseFailAlloc_1382_, 4, v_r_1363_);
v___x_1378_ = v_reuseFailAlloc_1382_;
goto v_reusejp_1377_;
}
v_reusejp_1377_:
{
lean_object* v___x_1380_; 
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 4, v___x_1378_);
lean_ctor_set(v___x_1134_, 3, v___x_1376_);
lean_ctor_set(v___x_1134_, 2, v_v_1370_);
lean_ctor_set(v___x_1134_, 1, v_k_1369_);
lean_ctor_set(v___x_1134_, 0, v___x_1374_);
v___x_1380_ = v___x_1134_;
goto v_reusejp_1379_;
}
else
{
lean_object* v_reuseFailAlloc_1381_; 
v_reuseFailAlloc_1381_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1381_, 0, v___x_1374_);
lean_ctor_set(v_reuseFailAlloc_1381_, 1, v_k_1369_);
lean_ctor_set(v_reuseFailAlloc_1381_, 2, v_v_1370_);
lean_ctor_set(v_reuseFailAlloc_1381_, 3, v___x_1376_);
lean_ctor_set(v_reuseFailAlloc_1381_, 4, v___x_1378_);
v___x_1380_ = v_reuseFailAlloc_1381_;
goto v_reusejp_1379_;
}
v_reusejp_1379_:
{
return v___x_1380_;
}
}
}
}
}
}
else
{
lean_object* v_r_1391_; 
v_r_1391_ = lean_ctor_get(v_impl_1277_, 4);
lean_inc(v_r_1391_);
if (!lean_is_scalar(v_r_1391_))
{
lean_object* v_k_1392_; lean_object* v_v_1393_; lean_object* v___x_1395_; uint8_t v_isShared_1396_; uint8_t v_isSharedCheck_1404_; 
v_k_1392_ = lean_ctor_get(v_impl_1277_, 1);
v_v_1393_ = lean_ctor_get(v_impl_1277_, 2);
v_isSharedCheck_1404_ = !lean_is_exclusive(v_impl_1277_);
if (v_isSharedCheck_1404_ == 0)
{
lean_object* v_unused_1405_; lean_object* v_unused_1406_; lean_object* v_unused_1407_; 
v_unused_1405_ = lean_ctor_get(v_impl_1277_, 4);
lean_dec(v_unused_1405_);
v_unused_1406_ = lean_ctor_get(v_impl_1277_, 3);
lean_dec(v_unused_1406_);
v_unused_1407_ = lean_ctor_get(v_impl_1277_, 0);
lean_dec(v_unused_1407_);
v___x_1395_ = v_impl_1277_;
v_isShared_1396_ = v_isSharedCheck_1404_;
goto v_resetjp_1394_;
}
else
{
lean_inc(v_v_1393_);
lean_inc(v_k_1392_);
lean_dec(v_impl_1277_);
v___x_1395_ = lean_box(0);
v_isShared_1396_ = v_isSharedCheck_1404_;
goto v_resetjp_1394_;
}
v_resetjp_1394_:
{
lean_object* v___x_1397_; lean_object* v___x_1399_; 
v___x_1397_ = lean_unsigned_to_nat(3u);
if (v_isShared_1396_ == 0)
{
lean_ctor_set(v___x_1395_, 4, v_l_1362_);
lean_ctor_set(v___x_1395_, 2, v_v_1130_);
lean_ctor_set(v___x_1395_, 1, v_k_1129_);
lean_ctor_set(v___x_1395_, 0, v___x_1278_);
v___x_1399_ = v___x_1395_;
goto v_reusejp_1398_;
}
else
{
lean_object* v_reuseFailAlloc_1403_; 
v_reuseFailAlloc_1403_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1403_, 0, v___x_1278_);
lean_ctor_set(v_reuseFailAlloc_1403_, 1, v_k_1129_);
lean_ctor_set(v_reuseFailAlloc_1403_, 2, v_v_1130_);
lean_ctor_set(v_reuseFailAlloc_1403_, 3, v_l_1362_);
lean_ctor_set(v_reuseFailAlloc_1403_, 4, v_l_1362_);
v___x_1399_ = v_reuseFailAlloc_1403_;
goto v_reusejp_1398_;
}
v_reusejp_1398_:
{
lean_object* v___x_1401_; 
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 4, v_r_1391_);
lean_ctor_set(v___x_1134_, 3, v___x_1399_);
lean_ctor_set(v___x_1134_, 2, v_v_1393_);
lean_ctor_set(v___x_1134_, 1, v_k_1392_);
lean_ctor_set(v___x_1134_, 0, v___x_1397_);
v___x_1401_ = v___x_1134_;
goto v_reusejp_1400_;
}
else
{
lean_object* v_reuseFailAlloc_1402_; 
v_reuseFailAlloc_1402_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1402_, 0, v___x_1397_);
lean_ctor_set(v_reuseFailAlloc_1402_, 1, v_k_1392_);
lean_ctor_set(v_reuseFailAlloc_1402_, 2, v_v_1393_);
lean_ctor_set(v_reuseFailAlloc_1402_, 3, v___x_1399_);
lean_ctor_set(v_reuseFailAlloc_1402_, 4, v_r_1391_);
v___x_1401_ = v_reuseFailAlloc_1402_;
goto v_reusejp_1400_;
}
v_reusejp_1400_:
{
return v___x_1401_;
}
}
}
}
else
{
lean_object* v___x_1408_; lean_object* v___x_1410_; 
v___x_1408_ = lean_unsigned_to_nat(2u);
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 4, v_impl_1277_);
lean_ctor_set(v___x_1134_, 3, v_r_1391_);
lean_ctor_set(v___x_1134_, 0, v___x_1408_);
v___x_1410_ = v___x_1134_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1411_; 
v_reuseFailAlloc_1411_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1411_, 0, v___x_1408_);
lean_ctor_set(v_reuseFailAlloc_1411_, 1, v_k_1129_);
lean_ctor_set(v_reuseFailAlloc_1411_, 2, v_v_1130_);
lean_ctor_set(v_reuseFailAlloc_1411_, 3, v_r_1391_);
lean_ctor_set(v_reuseFailAlloc_1411_, 4, v_impl_1277_);
v___x_1410_ = v_reuseFailAlloc_1411_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
return v___x_1410_;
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
lean_object* v___x_1413_; lean_object* v___x_1414_; 
v___x_1413_ = lean_unsigned_to_nat(1u);
v___x_1414_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1414_, 0, v___x_1413_);
lean_ctor_set(v___x_1414_, 1, v_k_1125_);
lean_ctor_set(v___x_1414_, 2, v_v_1126_);
lean_ctor_set(v___x_1414_, 3, v_t_1127_);
lean_ctor_set(v___x_1414_, 4, v_t_1127_);
return v___x_1414_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_insert(lean_object* v_s_1415_, lean_object* v_mvarId_1416_){
_start:
{
uint8_t v___x_1417_; 
v___x_1417_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg(v_mvarId_1416_, v_s_1415_);
if (v___x_1417_ == 0)
{
lean_object* v___x_1418_; lean_object* v___x_1419_; 
v___x_1418_ = lean_box(0);
v___x_1419_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_mvarId_1416_, v___x_1418_, v_s_1415_);
return v___x_1419_;
}
else
{
lean_dec(v_mvarId_1416_);
return v_s_1415_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0(lean_object* v_00_u03b2_1420_, lean_object* v_k_1421_, lean_object* v_t_1422_){
_start:
{
uint8_t v___x_1423_; 
v___x_1423_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg(v_k_1421_, v_t_1422_);
return v___x_1423_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___boxed(lean_object* v_00_u03b2_1424_, lean_object* v_k_1425_, lean_object* v_t_1426_){
_start:
{
uint8_t v_res_1427_; lean_object* v_r_1428_; 
v_res_1427_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0(v_00_u03b2_1424_, v_k_1425_, v_t_1426_);
lean_dec(v_t_1426_);
lean_dec(v_k_1425_);
v_r_1428_ = lean_box(v_res_1427_);
return v_r_1428_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1(lean_object* v_00_u03b2_1429_, lean_object* v_k_1430_, lean_object* v_v_1431_, lean_object* v_t_1432_, lean_object* v_hl_1433_){
_start:
{
lean_object* v___x_1434_; 
v___x_1434_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_k_1430_, v_v_1431_, v_t_1432_);
return v___x_1434_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofList(lean_object* v_l_1435_){
_start:
{
lean_object* v___f_1436_; lean_object* v___x_1437_; 
v___f_1436_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_1437_ = l_Std_TreeSet_ofList___redArg(v_l_1435_, v___f_1436_);
return v___x_1437_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofList___boxed(lean_object* v_l_1438_){
_start:
{
lean_object* v_res_1439_; 
v_res_1439_ = l_Lean_MVarIdSet_ofList(v_l_1438_);
lean_dec(v_l_1438_);
return v_res_1439_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofArray(lean_object* v_l_1440_){
_start:
{
lean_object* v___f_1441_; lean_object* v___x_1442_; 
v___f_1441_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_1442_ = l_Std_TreeSet_ofArray___redArg(v_l_1440_, v___f_1441_);
return v___x_1442_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofArray___boxed(lean_object* v_l_1443_){
_start:
{
lean_object* v_res_1444_; 
v_res_1444_ = l_Lean_MVarIdSet_ofArray(v_l_1443_);
lean_dec_ref(v_l_1443_);
return v_res_1444_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1___redArg(lean_object* v_inst_1445_, lean_object* v_m_1446_, lean_object* v_init_1447_, lean_object* v_f_1448_){
_start:
{
lean_object* v_toApplicative_1449_; lean_object* v_toBind_1450_; lean_object* v_toPure_1451_; lean_object* v___f_1452_; lean_object* v___x_1453_; lean_object* v___f_1454_; lean_object* v___x_1455_; 
v_toApplicative_1449_ = lean_ctor_get(v_inst_1445_, 0);
v_toBind_1450_ = lean_ctor_get(v_inst_1445_, 1);
lean_inc(v_toBind_1450_);
v_toPure_1451_ = lean_ctor_get(v_toApplicative_1449_, 1);
lean_inc(v_toPure_1451_);
v___f_1452_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1452_, 0, v_f_1448_);
v___x_1453_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1445_, v___f_1452_, v_init_1447_, v_m_1446_);
v___f_1454_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1454_, 0, v_toPure_1451_);
v___x_1455_ = lean_apply_4(v_toBind_1450_, lean_box(0), lean_box(0), v___x_1453_, v___f_1454_);
return v___x_1455_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1(lean_object* v_m_1456_, lean_object* v_inst_1457_, lean_object* v_00_u03b2_1458_, lean_object* v_m_1459_, lean_object* v_init_1460_, lean_object* v_f_1461_){
_start:
{
lean_object* v_toApplicative_1462_; lean_object* v_toBind_1463_; lean_object* v_toPure_1464_; lean_object* v___f_1465_; lean_object* v___x_1466_; lean_object* v___f_1467_; lean_object* v___x_1468_; 
v_toApplicative_1462_ = lean_ctor_get(v_inst_1457_, 0);
v_toBind_1463_ = lean_ctor_get(v_inst_1457_, 1);
lean_inc(v_toBind_1463_);
v_toPure_1464_ = lean_ctor_get(v_toApplicative_1462_, 1);
lean_inc(v_toPure_1464_);
v___f_1465_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1465_, 0, v_f_1461_);
v___x_1466_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1457_, v___f_1465_, v_init_1460_, v_m_1459_);
v___f_1467_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1467_, 0, v_toPure_1464_);
v___x_1468_ = lean_apply_4(v_toBind_1463_, lean_box(0), lean_box(0), v___x_1466_, v___f_1467_);
return v___x_1468_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad___redArg(lean_object* v_inst_1469_){
_start:
{
lean_object* v___x_1470_; 
v___x_1470_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_1470_, 0, lean_box(0));
lean_closure_set(v___x_1470_, 1, v_inst_1469_);
return v___x_1470_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad(lean_object* v_m_1471_, lean_object* v_inst_1472_){
_start:
{
lean_object* v___x_1473_; 
v___x_1473_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_1473_, 0, lean_box(0));
lean_closure_set(v___x_1473_, 1, v_inst_1472_);
return v___x_1473_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdMap_insert___redArg(lean_object* v_s_1474_, lean_object* v_mvarId_1475_, lean_object* v_a_1476_){
_start:
{
lean_object* v___x_1477_; 
v___x_1477_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_mvarId_1475_, v_a_1476_, v_s_1474_);
return v___x_1477_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdMap_insert(lean_object* v_00_u03b1_1478_, lean_object* v_s_1479_, lean_object* v_mvarId_1480_, lean_object* v_a_1481_){
_start:
{
lean_object* v___x_1482_; 
v___x_1482_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_mvarId_1480_, v_a_1481_, v_s_1479_);
return v___x_1482_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___aux__1___redArg(){
_start:
{
lean_object* v___x_1484_; 
v___x_1484_ = lean_box(1);
return v___x_1484_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___aux__1___redArg___boxed(lean_object* v___dummy_1485_){
_start:
{
lean_object* v_res_1486_; 
v_res_1486_ = l_Lean_instEmptyCollectionMVarIdMap___aux__1___redArg();
return v_res_1486_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___aux__1(lean_object* v_00_u03b1_1487_){
_start:
{
lean_object* v___x_1488_; 
v___x_1488_ = lean_box(1);
return v___x_1488_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___redArg(){
_start:
{
lean_object* v___x_1490_; 
v___x_1490_ = lean_box(1);
return v___x_1490_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___redArg___boxed(lean_object* v___dummy_1491_){
_start:
{
lean_object* v_res_1492_; 
v_res_1492_ = l_Lean_instEmptyCollectionMVarIdMap___redArg();
return v_res_1492_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap(lean_object* v_00_u03b1_1493_){
_start:
{
lean_object* v___x_1494_; 
v___x_1494_ = lean_box(1);
return v___x_1494_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg___lam__0(lean_object* v_f_1495_, lean_object* v_a_1496_, lean_object* v_b_1497_, lean_object* v_c_1498_){
_start:
{
lean_object* v___x_1499_; lean_object* v___x_1500_; 
v___x_1499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1499_, 0, v_a_1496_);
lean_ctor_set(v___x_1499_, 1, v_b_1497_);
v___x_1500_ = lean_apply_2(v_f_1495_, v___x_1499_, v_c_1498_);
return v___x_1500_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg(lean_object* v_inst_1501_, lean_object* v_m_1502_, lean_object* v_init_1503_, lean_object* v_f_1504_){
_start:
{
lean_object* v_toApplicative_1505_; lean_object* v_toBind_1506_; lean_object* v_toPure_1507_; lean_object* v___f_1508_; lean_object* v___x_1509_; lean_object* v___f_1510_; lean_object* v___x_1511_; 
v_toApplicative_1505_ = lean_ctor_get(v_inst_1501_, 0);
v_toBind_1506_ = lean_ctor_get(v_inst_1501_, 1);
lean_inc(v_toBind_1506_);
v_toPure_1507_ = lean_ctor_get(v_toApplicative_1505_, 1);
lean_inc(v_toPure_1507_);
v___f_1508_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1508_, 0, v_f_1504_);
v___x_1509_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1501_, v___f_1508_, v_init_1503_, v_m_1502_);
v___f_1510_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1510_, 0, v_toPure_1507_);
v___x_1511_ = lean_apply_4(v_toBind_1506_, lean_box(0), lean_box(0), v___x_1509_, v___f_1510_);
return v___x_1511_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1(lean_object* v_m_1512_, lean_object* v_00_u03b1_1513_, lean_object* v_inst_1514_, lean_object* v_00_u03b2_1515_, lean_object* v_m_1516_, lean_object* v_init_1517_, lean_object* v_f_1518_){
_start:
{
lean_object* v_toApplicative_1519_; lean_object* v_toBind_1520_; lean_object* v_toPure_1521_; lean_object* v___f_1522_; lean_object* v___x_1523_; lean_object* v___f_1524_; lean_object* v___x_1525_; 
v_toApplicative_1519_ = lean_ctor_get(v_inst_1514_, 0);
v_toBind_1520_ = lean_ctor_get(v_inst_1514_, 1);
lean_inc(v_toBind_1520_);
v_toPure_1521_ = lean_ctor_get(v_toApplicative_1519_, 1);
lean_inc(v_toPure_1521_);
v___f_1522_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1522_, 0, v_f_1518_);
v___x_1523_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1514_, v___f_1522_, v_init_1517_, v_m_1516_);
v___f_1524_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1524_, 0, v_toPure_1521_);
v___x_1525_ = lean_apply_4(v_toBind_1520_, lean_box(0), lean_box(0), v___x_1523_, v___f_1524_);
return v___x_1525_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___redArg(lean_object* v_inst_1526_){
_start:
{
lean_object* v___x_1527_; 
v___x_1527_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_1527_, 0, lean_box(0));
lean_closure_set(v___x_1527_, 1, lean_box(0));
lean_closure_set(v___x_1527_, 2, v_inst_1526_);
return v___x_1527_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad(lean_object* v_m_1528_, lean_object* v_00_u03b1_1529_, lean_object* v_inst_1530_){
_start:
{
lean_object* v___x_1531_; 
v___x_1531_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_1531_, 0, lean_box(0));
lean_closure_set(v___x_1531_, 1, lean_box(0));
lean_closure_set(v___x_1531_, 2, v_inst_1530_);
return v___x_1531_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdMap___redArg(){
_start:
{
lean_object* v___x_1533_; 
v___x_1533_ = lean_box(1);
return v___x_1533_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdMap___redArg___boxed(lean_object* v___dummy_1534_){
_start:
{
lean_object* v_res_1535_; 
v_res_1535_ = l_Lean_instInhabitedMVarIdMap___redArg();
return v_res_1535_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdMap(lean_object* v_00_u03b1_1536_){
_start:
{
lean_object* v___x_1537_; 
v___x_1537_ = lean_box(1);
return v___x_1537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorIdx___impl(lean_object* v_x_1538_){
_start:
{
lean_object* v___x_1539_; 
v___x_1539_ = lean_obj_tag_nat(v_x_1538_);
return v___x_1539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorIdx___impl___boxed(lean_object* v_x_1540_){
_start:
{
lean_object* v_res_1541_; 
v_res_1541_ = l_Lean_Expr_ctorIdx___impl(v_x_1540_);
lean_dec_ref(v_x_1540_);
return v_res_1541_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorElim___redArg(lean_object* v_t_1542_, lean_object* v_k_1543_){
_start:
{
switch(lean_ptr_tag(v_t_1542_))
{
case 4:
{
lean_object* v_declName_1544_; lean_object* v_us_1545_; lean_object* v___x_1546_; 
v_declName_1544_ = lean_ctor_get(v_t_1542_, 0);
lean_inc(v_declName_1544_);
v_us_1545_ = lean_ctor_get(v_t_1542_, 1);
lean_inc(v_us_1545_);
lean_dec_ref_known(v_t_1542_, 2);
v___x_1546_ = lean_apply_2(v_k_1543_, v_declName_1544_, v_us_1545_);
return v___x_1546_;
}
case 5:
{
lean_object* v_fn_1547_; lean_object* v_arg_1548_; lean_object* v___x_1549_; 
v_fn_1547_ = lean_ctor_get(v_t_1542_, 0);
lean_inc_ref(v_fn_1547_);
v_arg_1548_ = lean_ctor_get(v_t_1542_, 1);
lean_inc_ref(v_arg_1548_);
lean_dec_ref_known(v_t_1542_, 2);
v___x_1549_ = lean_apply_2(v_k_1543_, v_fn_1547_, v_arg_1548_);
return v___x_1549_;
}
case 6:
{
lean_object* v_binderName_1550_; lean_object* v_binderType_1551_; lean_object* v_body_1552_; uint8_t v_binderInfo_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; 
v_binderName_1550_ = lean_ctor_get(v_t_1542_, 0);
lean_inc(v_binderName_1550_);
v_binderType_1551_ = lean_ctor_get(v_t_1542_, 1);
lean_inc_ref(v_binderType_1551_);
v_body_1552_ = lean_ctor_get(v_t_1542_, 2);
lean_inc_ref(v_body_1552_);
v_binderInfo_1553_ = lean_ctor_get_uint8(v_t_1542_, sizeof(void*)*3);
lean_dec_ref_known(v_t_1542_, 3);
v___x_1554_ = lean_box(v_binderInfo_1553_);
v___x_1555_ = lean_apply_4(v_k_1543_, v_binderName_1550_, v_binderType_1551_, v_body_1552_, v___x_1554_);
return v___x_1555_;
}
case 7:
{
lean_object* v_binderName_1556_; lean_object* v_binderType_1557_; lean_object* v_body_1558_; uint8_t v_binderInfo_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; 
v_binderName_1556_ = lean_ctor_get(v_t_1542_, 0);
lean_inc(v_binderName_1556_);
v_binderType_1557_ = lean_ctor_get(v_t_1542_, 1);
lean_inc_ref(v_binderType_1557_);
v_body_1558_ = lean_ctor_get(v_t_1542_, 2);
lean_inc_ref(v_body_1558_);
v_binderInfo_1559_ = lean_ctor_get_uint8(v_t_1542_, sizeof(void*)*3);
lean_dec_ref_known(v_t_1542_, 3);
v___x_1560_ = lean_box(v_binderInfo_1559_);
v___x_1561_ = lean_apply_4(v_k_1543_, v_binderName_1556_, v_binderType_1557_, v_body_1558_, v___x_1560_);
return v___x_1561_;
}
case 8:
{
lean_object* v_declName_1562_; lean_object* v_type_1563_; lean_object* v_value_1564_; lean_object* v_body_1565_; uint8_t v_nondep_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; 
v_declName_1562_ = lean_ctor_get(v_t_1542_, 0);
lean_inc(v_declName_1562_);
v_type_1563_ = lean_ctor_get(v_t_1542_, 1);
lean_inc_ref(v_type_1563_);
v_value_1564_ = lean_ctor_get(v_t_1542_, 2);
lean_inc_ref(v_value_1564_);
v_body_1565_ = lean_ctor_get(v_t_1542_, 3);
lean_inc_ref(v_body_1565_);
v_nondep_1566_ = lean_ctor_get_uint8(v_t_1542_, sizeof(void*)*4);
lean_dec_ref_known(v_t_1542_, 4);
v___x_1567_ = lean_box(v_nondep_1566_);
v___x_1568_ = lean_apply_5(v_k_1543_, v_declName_1562_, v_type_1563_, v_value_1564_, v_body_1565_, v___x_1567_);
return v___x_1568_;
}
case 9:
{
lean_object* v_a_1569_; lean_object* v___x_1570_; 
v_a_1569_ = lean_ctor_get(v_t_1542_, 0);
lean_inc_ref(v_a_1569_);
lean_dec_ref_known(v_t_1542_, 1);
v___x_1570_ = lean_apply_1(v_k_1543_, v_a_1569_);
return v___x_1570_;
}
case 10:
{
lean_object* v_data_1571_; lean_object* v_expr_1572_; lean_object* v___x_1573_; 
v_data_1571_ = lean_ctor_get(v_t_1542_, 0);
lean_inc(v_data_1571_);
v_expr_1572_ = lean_ctor_get(v_t_1542_, 1);
lean_inc_ref(v_expr_1572_);
lean_dec_ref_known(v_t_1542_, 2);
v___x_1573_ = lean_apply_2(v_k_1543_, v_data_1571_, v_expr_1572_);
return v___x_1573_;
}
case 11:
{
lean_object* v_typeName_1574_; lean_object* v_idx_1575_; lean_object* v_struct_1576_; lean_object* v___x_1577_; 
v_typeName_1574_ = lean_ctor_get(v_t_1542_, 0);
lean_inc(v_typeName_1574_);
v_idx_1575_ = lean_ctor_get(v_t_1542_, 1);
lean_inc(v_idx_1575_);
v_struct_1576_ = lean_ctor_get(v_t_1542_, 2);
lean_inc_ref(v_struct_1576_);
lean_dec_ref_known(v_t_1542_, 3);
v___x_1577_ = lean_apply_3(v_k_1543_, v_typeName_1574_, v_idx_1575_, v_struct_1576_);
return v___x_1577_;
}
default: 
{
lean_object* v_deBruijnIndex_1578_; lean_object* v___x_1579_; 
v_deBruijnIndex_1578_ = lean_ctor_get(v_t_1542_, 0);
lean_inc(v_deBruijnIndex_1578_);
lean_dec_ref(v_t_1542_);
v___x_1579_ = lean_apply_1(v_k_1543_, v_deBruijnIndex_1578_);
return v___x_1579_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorElim(lean_object* v_motive_1580_, lean_object* v_ctorIdx_1581_, lean_object* v_t_1582_, lean_object* v_h_1583_, lean_object* v_k_1584_){
_start:
{
lean_object* v___x_1585_; 
v___x_1585_ = l_Lean_Expr_ctorElim___redArg(v_t_1582_, v_k_1584_);
return v___x_1585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorElim___boxed(lean_object* v_motive_1586_, lean_object* v_ctorIdx_1587_, lean_object* v_t_1588_, lean_object* v_h_1589_, lean_object* v_k_1590_){
_start:
{
lean_object* v_res_1591_; 
v_res_1591_ = l_Lean_Expr_ctorElim(v_motive_1586_, v_ctorIdx_1587_, v_t_1588_, v_h_1589_, v_k_1590_);
lean_dec(v_ctorIdx_1587_);
return v_res_1591_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvar_elim___redArg(lean_object* v_t_1592_, lean_object* v_bvar_1593_){
_start:
{
lean_object* v___x_1594_; 
v___x_1594_ = l_Lean_Expr_ctorElim___redArg(v_t_1592_, v_bvar_1593_);
return v___x_1594_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvar_elim(lean_object* v_motive_1595_, lean_object* v_t_1596_, lean_object* v_h_1597_, lean_object* v_bvar_1598_){
_start:
{
lean_object* v___x_1599_; 
v___x_1599_ = l_Lean_Expr_ctorElim___redArg(v_t_1596_, v_bvar_1598_);
return v___x_1599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvar_elim___redArg(lean_object* v_t_1600_, lean_object* v_fvar_1601_){
_start:
{
lean_object* v___x_1602_; 
v___x_1602_ = l_Lean_Expr_ctorElim___redArg(v_t_1600_, v_fvar_1601_);
return v___x_1602_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvar_elim(lean_object* v_motive_1603_, lean_object* v_t_1604_, lean_object* v_h_1605_, lean_object* v_fvar_1606_){
_start:
{
lean_object* v___x_1607_; 
v___x_1607_ = l_Lean_Expr_ctorElim___redArg(v_t_1604_, v_fvar_1606_);
return v___x_1607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvar_elim___redArg(lean_object* v_t_1608_, lean_object* v_mvar_1609_){
_start:
{
lean_object* v___x_1610_; 
v___x_1610_ = l_Lean_Expr_ctorElim___redArg(v_t_1608_, v_mvar_1609_);
return v___x_1610_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvar_elim(lean_object* v_motive_1611_, lean_object* v_t_1612_, lean_object* v_h_1613_, lean_object* v_mvar_1614_){
_start:
{
lean_object* v___x_1615_; 
v___x_1615_ = l_Lean_Expr_ctorElim___redArg(v_t_1612_, v_mvar_1614_);
return v___x_1615_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sort_elim___redArg(lean_object* v_t_1616_, lean_object* v_sort_1617_){
_start:
{
lean_object* v___x_1618_; 
v___x_1618_ = l_Lean_Expr_ctorElim___redArg(v_t_1616_, v_sort_1617_);
return v___x_1618_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sort_elim(lean_object* v_motive_1619_, lean_object* v_t_1620_, lean_object* v_h_1621_, lean_object* v_sort_1622_){
_start:
{
lean_object* v___x_1623_; 
v___x_1623_ = l_Lean_Expr_ctorElim___redArg(v_t_1620_, v_sort_1622_);
return v___x_1623_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_const_elim___redArg(lean_object* v_t_1624_, lean_object* v_const_1625_){
_start:
{
lean_object* v___x_1626_; 
v___x_1626_ = l_Lean_Expr_ctorElim___redArg(v_t_1624_, v_const_1625_);
return v___x_1626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_const_elim(lean_object* v_motive_1627_, lean_object* v_t_1628_, lean_object* v_h_1629_, lean_object* v_const_1630_){
_start:
{
lean_object* v___x_1631_; 
v___x_1631_ = l_Lean_Expr_ctorElim___redArg(v_t_1628_, v_const_1630_);
return v___x_1631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app_elim___redArg(lean_object* v_t_1632_, lean_object* v_app_1633_){
_start:
{
lean_object* v___x_1634_; 
v___x_1634_ = l_Lean_Expr_ctorElim___redArg(v_t_1632_, v_app_1633_);
return v___x_1634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app_elim(lean_object* v_motive_1635_, lean_object* v_t_1636_, lean_object* v_h_1637_, lean_object* v_app_1638_){
_start:
{
lean_object* v___x_1639_; 
v___x_1639_ = l_Lean_Expr_ctorElim___redArg(v_t_1636_, v_app_1638_);
return v___x_1639_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lam_elim___redArg(lean_object* v_t_1640_, lean_object* v_lam_1641_){
_start:
{
lean_object* v___x_1642_; 
v___x_1642_ = l_Lean_Expr_ctorElim___redArg(v_t_1640_, v_lam_1641_);
return v___x_1642_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lam_elim(lean_object* v_motive_1643_, lean_object* v_t_1644_, lean_object* v_h_1645_, lean_object* v_lam_1646_){
_start:
{
lean_object* v___x_1647_; 
v___x_1647_ = l_Lean_Expr_ctorElim___redArg(v_t_1644_, v_lam_1646_);
return v___x_1647_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallE_elim___redArg(lean_object* v_t_1648_, lean_object* v_forallE_1649_){
_start:
{
lean_object* v___x_1650_; 
v___x_1650_ = l_Lean_Expr_ctorElim___redArg(v_t_1648_, v_forallE_1649_);
return v___x_1650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallE_elim(lean_object* v_motive_1651_, lean_object* v_t_1652_, lean_object* v_h_1653_, lean_object* v_forallE_1654_){
_start:
{
lean_object* v___x_1655_; 
v___x_1655_ = l_Lean_Expr_ctorElim___redArg(v_t_1652_, v_forallE_1654_);
return v___x_1655_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letE_elim___redArg(lean_object* v_t_1656_, lean_object* v_letE_1657_){
_start:
{
lean_object* v___x_1658_; 
v___x_1658_ = l_Lean_Expr_ctorElim___redArg(v_t_1656_, v_letE_1657_);
return v___x_1658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letE_elim(lean_object* v_motive_1659_, lean_object* v_t_1660_, lean_object* v_h_1661_, lean_object* v_letE_1662_){
_start:
{
lean_object* v___x_1663_; 
v___x_1663_ = l_Lean_Expr_ctorElim___redArg(v_t_1660_, v_letE_1662_);
return v___x_1663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lit_elim___redArg(lean_object* v_t_1664_, lean_object* v_lit_1665_){
_start:
{
lean_object* v___x_1666_; 
v___x_1666_ = l_Lean_Expr_ctorElim___redArg(v_t_1664_, v_lit_1665_);
return v___x_1666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lit_elim(lean_object* v_motive_1667_, lean_object* v_t_1668_, lean_object* v_h_1669_, lean_object* v_lit_1670_){
_start:
{
lean_object* v___x_1671_; 
v___x_1671_ = l_Lean_Expr_ctorElim___redArg(v_t_1668_, v_lit_1670_);
return v___x_1671_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdata_elim___redArg(lean_object* v_t_1672_, lean_object* v_mdata_1673_){
_start:
{
lean_object* v___x_1674_; 
v___x_1674_ = l_Lean_Expr_ctorElim___redArg(v_t_1672_, v_mdata_1673_);
return v___x_1674_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdata_elim(lean_object* v_motive_1675_, lean_object* v_t_1676_, lean_object* v_h_1677_, lean_object* v_mdata_1678_){
_start:
{
lean_object* v___x_1679_; 
v___x_1679_ = l_Lean_Expr_ctorElim___redArg(v_t_1676_, v_mdata_1678_);
return v___x_1679_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_proj_elim___redArg(lean_object* v_t_1680_, lean_object* v_proj_1681_){
_start:
{
lean_object* v___x_1682_; 
v___x_1682_ = l_Lean_Expr_ctorElim___redArg(v_t_1680_, v_proj_1681_);
return v___x_1682_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_proj_elim(lean_object* v_motive_1683_, lean_object* v_t_1684_, lean_object* v_h_1685_, lean_object* v_proj_1686_){
_start:
{
lean_object* v___x_1687_; 
v___x_1687_ = l_Lean_Expr_ctorElim___redArg(v_t_1684_, v_proj_1686_);
return v___x_1687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_data___boxed(lean_object* v_a_00___x40___internal___hyg_1689_){
_start:
{
uint64_t v_res_1690_; lean_object* v_r_1691_; 
v_res_1690_ = lean_expr_data(v_a_00___x40___internal___hyg_1689_);
lean_dec_ref(v_a_00___x40___internal___hyg_1689_);
v_r_1691_ = lean_box_uint64(v_res_1690_);
return v_r_1691_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_casesOn___override___redArg(lean_object* v_t_1692_, lean_object* v_bvar_1693_, lean_object* v_fvar_1694_, lean_object* v_mvar_1695_, lean_object* v_sort_1696_, lean_object* v_const_1697_, lean_object* v_app_1698_, lean_object* v_lam_1699_, lean_object* v_forallE_1700_, lean_object* v_letE_1701_, lean_object* v_lit_1702_, lean_object* v_mdata_1703_, lean_object* v_proj_1704_){
_start:
{
switch(lean_ptr_tag(v_t_1692_))
{
case 0:
{
lean_object* v_deBruijnIndex_1705_; lean_object* v___x_1706_; 
lean_dec(v_proj_1704_);
lean_dec(v_mdata_1703_);
lean_dec(v_lit_1702_);
lean_dec(v_letE_1701_);
lean_dec(v_forallE_1700_);
lean_dec(v_lam_1699_);
lean_dec(v_app_1698_);
lean_dec(v_const_1697_);
lean_dec(v_sort_1696_);
lean_dec(v_mvar_1695_);
lean_dec(v_fvar_1694_);
v_deBruijnIndex_1705_ = lean_ctor_get(v_t_1692_, 0);
lean_inc(v_deBruijnIndex_1705_);
lean_dec_ref_known(v_t_1692_, 1);
v___x_1706_ = lean_apply_1(v_bvar_1693_, v_deBruijnIndex_1705_);
return v___x_1706_;
}
case 1:
{
lean_object* v_fvarId_1707_; lean_object* v___x_1708_; 
lean_dec(v_proj_1704_);
lean_dec(v_mdata_1703_);
lean_dec(v_lit_1702_);
lean_dec(v_letE_1701_);
lean_dec(v_forallE_1700_);
lean_dec(v_lam_1699_);
lean_dec(v_app_1698_);
lean_dec(v_const_1697_);
lean_dec(v_sort_1696_);
lean_dec(v_mvar_1695_);
lean_dec(v_bvar_1693_);
v_fvarId_1707_ = lean_ctor_get(v_t_1692_, 0);
lean_inc(v_fvarId_1707_);
lean_dec_ref_known(v_t_1692_, 1);
v___x_1708_ = lean_apply_1(v_fvar_1694_, v_fvarId_1707_);
return v___x_1708_;
}
case 2:
{
lean_object* v_mvarId_1709_; lean_object* v___x_1710_; 
lean_dec(v_proj_1704_);
lean_dec(v_mdata_1703_);
lean_dec(v_lit_1702_);
lean_dec(v_letE_1701_);
lean_dec(v_forallE_1700_);
lean_dec(v_lam_1699_);
lean_dec(v_app_1698_);
lean_dec(v_const_1697_);
lean_dec(v_sort_1696_);
lean_dec(v_fvar_1694_);
lean_dec(v_bvar_1693_);
v_mvarId_1709_ = lean_ctor_get(v_t_1692_, 0);
lean_inc(v_mvarId_1709_);
lean_dec_ref_known(v_t_1692_, 1);
v___x_1710_ = lean_apply_1(v_mvar_1695_, v_mvarId_1709_);
return v___x_1710_;
}
case 3:
{
lean_object* v_u_1711_; lean_object* v___x_1712_; 
lean_dec(v_proj_1704_);
lean_dec(v_mdata_1703_);
lean_dec(v_lit_1702_);
lean_dec(v_letE_1701_);
lean_dec(v_forallE_1700_);
lean_dec(v_lam_1699_);
lean_dec(v_app_1698_);
lean_dec(v_const_1697_);
lean_dec(v_mvar_1695_);
lean_dec(v_fvar_1694_);
lean_dec(v_bvar_1693_);
v_u_1711_ = lean_ctor_get(v_t_1692_, 0);
lean_inc(v_u_1711_);
lean_dec_ref_known(v_t_1692_, 1);
v___x_1712_ = lean_apply_1(v_sort_1696_, v_u_1711_);
return v___x_1712_;
}
case 4:
{
lean_object* v_declName_1713_; lean_object* v_us_1714_; lean_object* v___x_1715_; 
lean_dec(v_proj_1704_);
lean_dec(v_mdata_1703_);
lean_dec(v_lit_1702_);
lean_dec(v_letE_1701_);
lean_dec(v_forallE_1700_);
lean_dec(v_lam_1699_);
lean_dec(v_app_1698_);
lean_dec(v_sort_1696_);
lean_dec(v_mvar_1695_);
lean_dec(v_fvar_1694_);
lean_dec(v_bvar_1693_);
v_declName_1713_ = lean_ctor_get(v_t_1692_, 0);
lean_inc(v_declName_1713_);
v_us_1714_ = lean_ctor_get(v_t_1692_, 1);
lean_inc(v_us_1714_);
lean_dec_ref_known(v_t_1692_, 2);
v___x_1715_ = lean_apply_2(v_const_1697_, v_declName_1713_, v_us_1714_);
return v___x_1715_;
}
case 5:
{
lean_object* v_fn_1716_; lean_object* v_arg_1717_; lean_object* v___x_1718_; 
lean_dec(v_proj_1704_);
lean_dec(v_mdata_1703_);
lean_dec(v_lit_1702_);
lean_dec(v_letE_1701_);
lean_dec(v_forallE_1700_);
lean_dec(v_lam_1699_);
lean_dec(v_const_1697_);
lean_dec(v_sort_1696_);
lean_dec(v_mvar_1695_);
lean_dec(v_fvar_1694_);
lean_dec(v_bvar_1693_);
v_fn_1716_ = lean_ctor_get(v_t_1692_, 0);
lean_inc_ref(v_fn_1716_);
v_arg_1717_ = lean_ctor_get(v_t_1692_, 1);
lean_inc_ref(v_arg_1717_);
lean_dec_ref_known(v_t_1692_, 2);
v___x_1718_ = lean_apply_2(v_app_1698_, v_fn_1716_, v_arg_1717_);
return v___x_1718_;
}
case 6:
{
lean_object* v_binderName_1719_; lean_object* v_binderType_1720_; lean_object* v_body_1721_; uint8_t v_binderInfo_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; 
lean_dec(v_proj_1704_);
lean_dec(v_mdata_1703_);
lean_dec(v_lit_1702_);
lean_dec(v_letE_1701_);
lean_dec(v_forallE_1700_);
lean_dec(v_app_1698_);
lean_dec(v_const_1697_);
lean_dec(v_sort_1696_);
lean_dec(v_mvar_1695_);
lean_dec(v_fvar_1694_);
lean_dec(v_bvar_1693_);
v_binderName_1719_ = lean_ctor_get(v_t_1692_, 0);
lean_inc(v_binderName_1719_);
v_binderType_1720_ = lean_ctor_get(v_t_1692_, 1);
lean_inc_ref(v_binderType_1720_);
v_body_1721_ = lean_ctor_get(v_t_1692_, 2);
lean_inc_ref(v_body_1721_);
v_binderInfo_1722_ = lean_ctor_get_uint8(v_t_1692_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_t_1692_, 3);
v___x_1723_ = lean_box(v_binderInfo_1722_);
v___x_1724_ = lean_apply_4(v_lam_1699_, v_binderName_1719_, v_binderType_1720_, v_body_1721_, v___x_1723_);
return v___x_1724_;
}
case 7:
{
lean_object* v_binderName_1725_; lean_object* v_binderType_1726_; lean_object* v_body_1727_; uint8_t v_binderInfo_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; 
lean_dec(v_proj_1704_);
lean_dec(v_mdata_1703_);
lean_dec(v_lit_1702_);
lean_dec(v_letE_1701_);
lean_dec(v_lam_1699_);
lean_dec(v_app_1698_);
lean_dec(v_const_1697_);
lean_dec(v_sort_1696_);
lean_dec(v_mvar_1695_);
lean_dec(v_fvar_1694_);
lean_dec(v_bvar_1693_);
v_binderName_1725_ = lean_ctor_get(v_t_1692_, 0);
lean_inc(v_binderName_1725_);
v_binderType_1726_ = lean_ctor_get(v_t_1692_, 1);
lean_inc_ref(v_binderType_1726_);
v_body_1727_ = lean_ctor_get(v_t_1692_, 2);
lean_inc_ref(v_body_1727_);
v_binderInfo_1728_ = lean_ctor_get_uint8(v_t_1692_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_t_1692_, 3);
v___x_1729_ = lean_box(v_binderInfo_1728_);
v___x_1730_ = lean_apply_4(v_forallE_1700_, v_binderName_1725_, v_binderType_1726_, v_body_1727_, v___x_1729_);
return v___x_1730_;
}
case 8:
{
lean_object* v_declName_1731_; lean_object* v_type_1732_; lean_object* v_value_1733_; lean_object* v_body_1734_; uint8_t v_nondep_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; 
lean_dec(v_proj_1704_);
lean_dec(v_mdata_1703_);
lean_dec(v_lit_1702_);
lean_dec(v_forallE_1700_);
lean_dec(v_lam_1699_);
lean_dec(v_app_1698_);
lean_dec(v_const_1697_);
lean_dec(v_sort_1696_);
lean_dec(v_mvar_1695_);
lean_dec(v_fvar_1694_);
lean_dec(v_bvar_1693_);
v_declName_1731_ = lean_ctor_get(v_t_1692_, 0);
lean_inc(v_declName_1731_);
v_type_1732_ = lean_ctor_get(v_t_1692_, 1);
lean_inc_ref(v_type_1732_);
v_value_1733_ = lean_ctor_get(v_t_1692_, 2);
lean_inc_ref(v_value_1733_);
v_body_1734_ = lean_ctor_get(v_t_1692_, 3);
lean_inc_ref(v_body_1734_);
v_nondep_1735_ = lean_ctor_get_uint8(v_t_1692_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_t_1692_, 4);
v___x_1736_ = lean_box(v_nondep_1735_);
v___x_1737_ = lean_apply_5(v_letE_1701_, v_declName_1731_, v_type_1732_, v_value_1733_, v_body_1734_, v___x_1736_);
return v___x_1737_;
}
case 9:
{
lean_object* v_a_1738_; lean_object* v___x_1739_; 
lean_dec(v_proj_1704_);
lean_dec(v_mdata_1703_);
lean_dec(v_letE_1701_);
lean_dec(v_forallE_1700_);
lean_dec(v_lam_1699_);
lean_dec(v_app_1698_);
lean_dec(v_const_1697_);
lean_dec(v_sort_1696_);
lean_dec(v_mvar_1695_);
lean_dec(v_fvar_1694_);
lean_dec(v_bvar_1693_);
v_a_1738_ = lean_ctor_get(v_t_1692_, 0);
lean_inc_ref(v_a_1738_);
lean_dec_ref_known(v_t_1692_, 1);
v___x_1739_ = lean_apply_1(v_lit_1702_, v_a_1738_);
return v___x_1739_;
}
case 10:
{
lean_object* v_data_1740_; lean_object* v_expr_1741_; lean_object* v___x_1742_; 
lean_dec(v_proj_1704_);
lean_dec(v_lit_1702_);
lean_dec(v_letE_1701_);
lean_dec(v_forallE_1700_);
lean_dec(v_lam_1699_);
lean_dec(v_app_1698_);
lean_dec(v_const_1697_);
lean_dec(v_sort_1696_);
lean_dec(v_mvar_1695_);
lean_dec(v_fvar_1694_);
lean_dec(v_bvar_1693_);
v_data_1740_ = lean_ctor_get(v_t_1692_, 0);
lean_inc(v_data_1740_);
v_expr_1741_ = lean_ctor_get(v_t_1692_, 1);
lean_inc_ref(v_expr_1741_);
lean_dec_ref_known(v_t_1692_, 2);
v___x_1742_ = lean_apply_2(v_mdata_1703_, v_data_1740_, v_expr_1741_);
return v___x_1742_;
}
case 11:
{
lean_object* v_typeName_1743_; lean_object* v_idx_1744_; lean_object* v_struct_1745_; lean_object* v___x_1746_; 
lean_dec(v_mdata_1703_);
lean_dec(v_lit_1702_);
lean_dec(v_letE_1701_);
lean_dec(v_forallE_1700_);
lean_dec(v_lam_1699_);
lean_dec(v_app_1698_);
lean_dec(v_const_1697_);
lean_dec(v_sort_1696_);
lean_dec(v_mvar_1695_);
lean_dec(v_fvar_1694_);
lean_dec(v_bvar_1693_);
v_typeName_1743_ = lean_ctor_get(v_t_1692_, 0);
lean_inc(v_typeName_1743_);
v_idx_1744_ = lean_ctor_get(v_t_1692_, 1);
lean_inc(v_idx_1744_);
v_struct_1745_ = lean_ctor_get(v_t_1692_, 2);
lean_inc_ref(v_struct_1745_);
lean_dec_ref_known(v_t_1692_, 3);
v___x_1746_ = lean_apply_3(v_proj_1704_, v_typeName_1743_, v_idx_1744_, v_struct_1745_);
return v___x_1746_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_casesOn___override(lean_object* v_motive_1747_, lean_object* v_t_1748_, lean_object* v_bvar_1749_, lean_object* v_fvar_1750_, lean_object* v_mvar_1751_, lean_object* v_sort_1752_, lean_object* v_const_1753_, lean_object* v_app_1754_, lean_object* v_lam_1755_, lean_object* v_forallE_1756_, lean_object* v_letE_1757_, lean_object* v_lit_1758_, lean_object* v_mdata_1759_, lean_object* v_proj_1760_){
_start:
{
switch(lean_ptr_tag(v_t_1748_))
{
case 0:
{
lean_object* v_deBruijnIndex_1761_; lean_object* v___x_1762_; 
lean_dec(v_proj_1760_);
lean_dec(v_mdata_1759_);
lean_dec(v_lit_1758_);
lean_dec(v_letE_1757_);
lean_dec(v_forallE_1756_);
lean_dec(v_lam_1755_);
lean_dec(v_app_1754_);
lean_dec(v_const_1753_);
lean_dec(v_sort_1752_);
lean_dec(v_mvar_1751_);
lean_dec(v_fvar_1750_);
v_deBruijnIndex_1761_ = lean_ctor_get(v_t_1748_, 0);
lean_inc(v_deBruijnIndex_1761_);
lean_dec_ref_known(v_t_1748_, 1);
v___x_1762_ = lean_apply_1(v_bvar_1749_, v_deBruijnIndex_1761_);
return v___x_1762_;
}
case 1:
{
lean_object* v_fvarId_1763_; lean_object* v___x_1764_; 
lean_dec(v_proj_1760_);
lean_dec(v_mdata_1759_);
lean_dec(v_lit_1758_);
lean_dec(v_letE_1757_);
lean_dec(v_forallE_1756_);
lean_dec(v_lam_1755_);
lean_dec(v_app_1754_);
lean_dec(v_const_1753_);
lean_dec(v_sort_1752_);
lean_dec(v_mvar_1751_);
lean_dec(v_bvar_1749_);
v_fvarId_1763_ = lean_ctor_get(v_t_1748_, 0);
lean_inc(v_fvarId_1763_);
lean_dec_ref_known(v_t_1748_, 1);
v___x_1764_ = lean_apply_1(v_fvar_1750_, v_fvarId_1763_);
return v___x_1764_;
}
case 2:
{
lean_object* v_mvarId_1765_; lean_object* v___x_1766_; 
lean_dec(v_proj_1760_);
lean_dec(v_mdata_1759_);
lean_dec(v_lit_1758_);
lean_dec(v_letE_1757_);
lean_dec(v_forallE_1756_);
lean_dec(v_lam_1755_);
lean_dec(v_app_1754_);
lean_dec(v_const_1753_);
lean_dec(v_sort_1752_);
lean_dec(v_fvar_1750_);
lean_dec(v_bvar_1749_);
v_mvarId_1765_ = lean_ctor_get(v_t_1748_, 0);
lean_inc(v_mvarId_1765_);
lean_dec_ref_known(v_t_1748_, 1);
v___x_1766_ = lean_apply_1(v_mvar_1751_, v_mvarId_1765_);
return v___x_1766_;
}
case 3:
{
lean_object* v_u_1767_; lean_object* v___x_1768_; 
lean_dec(v_proj_1760_);
lean_dec(v_mdata_1759_);
lean_dec(v_lit_1758_);
lean_dec(v_letE_1757_);
lean_dec(v_forallE_1756_);
lean_dec(v_lam_1755_);
lean_dec(v_app_1754_);
lean_dec(v_const_1753_);
lean_dec(v_mvar_1751_);
lean_dec(v_fvar_1750_);
lean_dec(v_bvar_1749_);
v_u_1767_ = lean_ctor_get(v_t_1748_, 0);
lean_inc(v_u_1767_);
lean_dec_ref_known(v_t_1748_, 1);
v___x_1768_ = lean_apply_1(v_sort_1752_, v_u_1767_);
return v___x_1768_;
}
case 4:
{
lean_object* v_declName_1769_; lean_object* v_us_1770_; lean_object* v___x_1771_; 
lean_dec(v_proj_1760_);
lean_dec(v_mdata_1759_);
lean_dec(v_lit_1758_);
lean_dec(v_letE_1757_);
lean_dec(v_forallE_1756_);
lean_dec(v_lam_1755_);
lean_dec(v_app_1754_);
lean_dec(v_sort_1752_);
lean_dec(v_mvar_1751_);
lean_dec(v_fvar_1750_);
lean_dec(v_bvar_1749_);
v_declName_1769_ = lean_ctor_get(v_t_1748_, 0);
lean_inc(v_declName_1769_);
v_us_1770_ = lean_ctor_get(v_t_1748_, 1);
lean_inc(v_us_1770_);
lean_dec_ref_known(v_t_1748_, 2);
v___x_1771_ = lean_apply_2(v_const_1753_, v_declName_1769_, v_us_1770_);
return v___x_1771_;
}
case 5:
{
lean_object* v_fn_1772_; lean_object* v_arg_1773_; lean_object* v___x_1774_; 
lean_dec(v_proj_1760_);
lean_dec(v_mdata_1759_);
lean_dec(v_lit_1758_);
lean_dec(v_letE_1757_);
lean_dec(v_forallE_1756_);
lean_dec(v_lam_1755_);
lean_dec(v_const_1753_);
lean_dec(v_sort_1752_);
lean_dec(v_mvar_1751_);
lean_dec(v_fvar_1750_);
lean_dec(v_bvar_1749_);
v_fn_1772_ = lean_ctor_get(v_t_1748_, 0);
lean_inc_ref(v_fn_1772_);
v_arg_1773_ = lean_ctor_get(v_t_1748_, 1);
lean_inc_ref(v_arg_1773_);
lean_dec_ref_known(v_t_1748_, 2);
v___x_1774_ = lean_apply_2(v_app_1754_, v_fn_1772_, v_arg_1773_);
return v___x_1774_;
}
case 6:
{
lean_object* v_binderName_1775_; lean_object* v_binderType_1776_; lean_object* v_body_1777_; uint8_t v_binderInfo_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; 
lean_dec(v_proj_1760_);
lean_dec(v_mdata_1759_);
lean_dec(v_lit_1758_);
lean_dec(v_letE_1757_);
lean_dec(v_forallE_1756_);
lean_dec(v_app_1754_);
lean_dec(v_const_1753_);
lean_dec(v_sort_1752_);
lean_dec(v_mvar_1751_);
lean_dec(v_fvar_1750_);
lean_dec(v_bvar_1749_);
v_binderName_1775_ = lean_ctor_get(v_t_1748_, 0);
lean_inc(v_binderName_1775_);
v_binderType_1776_ = lean_ctor_get(v_t_1748_, 1);
lean_inc_ref(v_binderType_1776_);
v_body_1777_ = lean_ctor_get(v_t_1748_, 2);
lean_inc_ref(v_body_1777_);
v_binderInfo_1778_ = lean_ctor_get_uint8(v_t_1748_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_t_1748_, 3);
v___x_1779_ = lean_box(v_binderInfo_1778_);
v___x_1780_ = lean_apply_4(v_lam_1755_, v_binderName_1775_, v_binderType_1776_, v_body_1777_, v___x_1779_);
return v___x_1780_;
}
case 7:
{
lean_object* v_binderName_1781_; lean_object* v_binderType_1782_; lean_object* v_body_1783_; uint8_t v_binderInfo_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; 
lean_dec(v_proj_1760_);
lean_dec(v_mdata_1759_);
lean_dec(v_lit_1758_);
lean_dec(v_letE_1757_);
lean_dec(v_lam_1755_);
lean_dec(v_app_1754_);
lean_dec(v_const_1753_);
lean_dec(v_sort_1752_);
lean_dec(v_mvar_1751_);
lean_dec(v_fvar_1750_);
lean_dec(v_bvar_1749_);
v_binderName_1781_ = lean_ctor_get(v_t_1748_, 0);
lean_inc(v_binderName_1781_);
v_binderType_1782_ = lean_ctor_get(v_t_1748_, 1);
lean_inc_ref(v_binderType_1782_);
v_body_1783_ = lean_ctor_get(v_t_1748_, 2);
lean_inc_ref(v_body_1783_);
v_binderInfo_1784_ = lean_ctor_get_uint8(v_t_1748_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_t_1748_, 3);
v___x_1785_ = lean_box(v_binderInfo_1784_);
v___x_1786_ = lean_apply_4(v_forallE_1756_, v_binderName_1781_, v_binderType_1782_, v_body_1783_, v___x_1785_);
return v___x_1786_;
}
case 8:
{
lean_object* v_declName_1787_; lean_object* v_type_1788_; lean_object* v_value_1789_; lean_object* v_body_1790_; uint8_t v_nondep_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; 
lean_dec(v_proj_1760_);
lean_dec(v_mdata_1759_);
lean_dec(v_lit_1758_);
lean_dec(v_forallE_1756_);
lean_dec(v_lam_1755_);
lean_dec(v_app_1754_);
lean_dec(v_const_1753_);
lean_dec(v_sort_1752_);
lean_dec(v_mvar_1751_);
lean_dec(v_fvar_1750_);
lean_dec(v_bvar_1749_);
v_declName_1787_ = lean_ctor_get(v_t_1748_, 0);
lean_inc(v_declName_1787_);
v_type_1788_ = lean_ctor_get(v_t_1748_, 1);
lean_inc_ref(v_type_1788_);
v_value_1789_ = lean_ctor_get(v_t_1748_, 2);
lean_inc_ref(v_value_1789_);
v_body_1790_ = lean_ctor_get(v_t_1748_, 3);
lean_inc_ref(v_body_1790_);
v_nondep_1791_ = lean_ctor_get_uint8(v_t_1748_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_t_1748_, 4);
v___x_1792_ = lean_box(v_nondep_1791_);
v___x_1793_ = lean_apply_5(v_letE_1757_, v_declName_1787_, v_type_1788_, v_value_1789_, v_body_1790_, v___x_1792_);
return v___x_1793_;
}
case 9:
{
lean_object* v_a_1794_; lean_object* v___x_1795_; 
lean_dec(v_proj_1760_);
lean_dec(v_mdata_1759_);
lean_dec(v_letE_1757_);
lean_dec(v_forallE_1756_);
lean_dec(v_lam_1755_);
lean_dec(v_app_1754_);
lean_dec(v_const_1753_);
lean_dec(v_sort_1752_);
lean_dec(v_mvar_1751_);
lean_dec(v_fvar_1750_);
lean_dec(v_bvar_1749_);
v_a_1794_ = lean_ctor_get(v_t_1748_, 0);
lean_inc_ref(v_a_1794_);
lean_dec_ref_known(v_t_1748_, 1);
v___x_1795_ = lean_apply_1(v_lit_1758_, v_a_1794_);
return v___x_1795_;
}
case 10:
{
lean_object* v_data_1796_; lean_object* v_expr_1797_; lean_object* v___x_1798_; 
lean_dec(v_proj_1760_);
lean_dec(v_lit_1758_);
lean_dec(v_letE_1757_);
lean_dec(v_forallE_1756_);
lean_dec(v_lam_1755_);
lean_dec(v_app_1754_);
lean_dec(v_const_1753_);
lean_dec(v_sort_1752_);
lean_dec(v_mvar_1751_);
lean_dec(v_fvar_1750_);
lean_dec(v_bvar_1749_);
v_data_1796_ = lean_ctor_get(v_t_1748_, 0);
lean_inc(v_data_1796_);
v_expr_1797_ = lean_ctor_get(v_t_1748_, 1);
lean_inc_ref(v_expr_1797_);
lean_dec_ref_known(v_t_1748_, 2);
v___x_1798_ = lean_apply_2(v_mdata_1759_, v_data_1796_, v_expr_1797_);
return v___x_1798_;
}
case 11:
{
lean_object* v_typeName_1799_; lean_object* v_idx_1800_; lean_object* v_struct_1801_; lean_object* v___x_1802_; 
lean_dec(v_mdata_1759_);
lean_dec(v_lit_1758_);
lean_dec(v_letE_1757_);
lean_dec(v_forallE_1756_);
lean_dec(v_lam_1755_);
lean_dec(v_app_1754_);
lean_dec(v_const_1753_);
lean_dec(v_sort_1752_);
lean_dec(v_mvar_1751_);
lean_dec(v_fvar_1750_);
lean_dec(v_bvar_1749_);
v_typeName_1799_ = lean_ctor_get(v_t_1748_, 0);
lean_inc(v_typeName_1799_);
v_idx_1800_ = lean_ctor_get(v_t_1748_, 1);
lean_inc(v_idx_1800_);
v_struct_1801_ = lean_ctor_get(v_t_1748_, 2);
lean_inc_ref(v_struct_1801_);
lean_dec_ref_known(v_t_1748_, 3);
v___x_1802_ = lean_apply_3(v_proj_1760_, v_typeName_1799_, v_idx_1800_, v_struct_1801_);
return v___x_1802_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvar___override(lean_object* v_deBruijnIndex_1803_){
_start:
{
uint64_t v___x_1804_; uint64_t v___x_1805_; uint64_t v___x_1806_; uint32_t v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; uint32_t v___x_1810_; uint8_t v___x_1811_; uint64_t v___x_1812_; lean_object* v___x_1813_; 
v___x_1804_ = 7ULL;
v___x_1805_ = lean_uint64_of_nat(v_deBruijnIndex_1803_);
v___x_1806_ = lean_uint64_mix_hash(v___x_1804_, v___x_1805_);
v___x_1807_ = lean_uint64_to_uint32(v___x_1806_);
v___x_1808_ = lean_unsigned_to_nat(1u);
v___x_1809_ = lean_nat_add(v_deBruijnIndex_1803_, v___x_1808_);
v___x_1810_ = 0;
v___x_1811_ = 0;
v___x_1812_ = lean_expr_mk_data(v___x_1807_, v___x_1809_, v___x_1810_, v___x_1811_, v___x_1811_, v___x_1811_, v___x_1811_);
v___x_1813_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1813_, 0, v_deBruijnIndex_1803_);
lean_ctor_set_uint64(v___x_1813_, sizeof(void*)*1, v___x_1812_);
return v___x_1813_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvar___override(lean_object* v_fvarId_1814_){
_start:
{
uint64_t v___x_1815_; uint64_t v___x_1816_; uint64_t v___x_1817_; uint32_t v___x_1818_; lean_object* v___x_1819_; uint32_t v___x_1820_; uint8_t v___x_1821_; uint8_t v___x_1822_; uint64_t v___x_1823_; lean_object* v___x_1824_; 
v___x_1815_ = 13ULL;
v___x_1816_ = l_Lean_instHashableFVarId_hash(v_fvarId_1814_);
v___x_1817_ = lean_uint64_mix_hash(v___x_1815_, v___x_1816_);
v___x_1818_ = lean_uint64_to_uint32(v___x_1817_);
v___x_1819_ = lean_unsigned_to_nat(0u);
v___x_1820_ = 0;
v___x_1821_ = 1;
v___x_1822_ = 0;
v___x_1823_ = lean_expr_mk_data(v___x_1818_, v___x_1819_, v___x_1820_, v___x_1821_, v___x_1822_, v___x_1822_, v___x_1822_);
v___x_1824_ = lean_alloc_ctor(1, 1, 8);
lean_ctor_set(v___x_1824_, 0, v_fvarId_1814_);
lean_ctor_set_uint64(v___x_1824_, sizeof(void*)*1, v___x_1823_);
return v___x_1824_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvar___override(lean_object* v_mvarId_1825_){
_start:
{
uint64_t v___x_1826_; uint64_t v___x_1827_; uint64_t v___x_1828_; uint32_t v___x_1829_; lean_object* v___x_1830_; uint32_t v___x_1831_; uint8_t v___x_1832_; uint8_t v___x_1833_; uint64_t v___x_1834_; lean_object* v___x_1835_; 
v___x_1826_ = 17ULL;
v___x_1827_ = l_Lean_instHashableMVarId_hash(v_mvarId_1825_);
v___x_1828_ = lean_uint64_mix_hash(v___x_1826_, v___x_1827_);
v___x_1829_ = lean_uint64_to_uint32(v___x_1828_);
v___x_1830_ = lean_unsigned_to_nat(0u);
v___x_1831_ = 0;
v___x_1832_ = 0;
v___x_1833_ = 1;
v___x_1834_ = lean_expr_mk_data(v___x_1829_, v___x_1830_, v___x_1831_, v___x_1832_, v___x_1833_, v___x_1832_, v___x_1832_);
v___x_1835_ = lean_alloc_ctor(2, 1, 8);
lean_ctor_set(v___x_1835_, 0, v_mvarId_1825_);
lean_ctor_set_uint64(v___x_1835_, sizeof(void*)*1, v___x_1834_);
return v___x_1835_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sort___override(lean_object* v_u_1836_){
_start:
{
uint64_t v___x_1837_; uint64_t v___x_1838_; uint64_t v___x_1839_; uint32_t v___x_1840_; lean_object* v___x_1841_; uint32_t v___x_1842_; uint8_t v___x_1843_; uint8_t v___x_1844_; uint8_t v___x_1845_; uint64_t v___x_1846_; lean_object* v___x_1847_; 
v___x_1837_ = 11ULL;
v___x_1838_ = l_Lean_Level_hash(v_u_1836_);
v___x_1839_ = lean_uint64_mix_hash(v___x_1837_, v___x_1838_);
v___x_1840_ = lean_uint64_to_uint32(v___x_1839_);
v___x_1841_ = lean_unsigned_to_nat(0u);
v___x_1842_ = 0;
v___x_1843_ = 0;
v___x_1844_ = l_Lean_Level_hasMVar(v_u_1836_);
v___x_1845_ = l_Lean_Level_hasParam(v_u_1836_);
v___x_1846_ = lean_expr_mk_data(v___x_1840_, v___x_1841_, v___x_1842_, v___x_1843_, v___x_1843_, v___x_1844_, v___x_1845_);
v___x_1847_ = lean_alloc_ctor(3, 1, 8);
lean_ctor_set(v___x_1847_, 0, v_u_1836_);
lean_ctor_set_uint64(v___x_1847_, sizeof(void*)*1, v___x_1846_);
return v___x_1847_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app___override(lean_object* v_fn_1848_, lean_object* v_arg_1849_){
_start:
{
uint64_t v___x_1850_; uint64_t v___x_1851_; uint64_t v___x_1852_; lean_object* v___x_1853_; 
v___x_1850_ = lean_expr_data(v_fn_1848_);
v___x_1851_ = lean_expr_data(v_arg_1849_);
v___x_1852_ = lean_expr_mk_app_data(v___x_1850_, v___x_1851_);
v___x_1853_ = lean_alloc_ctor(5, 2, 8);
lean_ctor_set(v___x_1853_, 0, v_fn_1848_);
lean_ctor_set(v___x_1853_, 1, v_arg_1849_);
lean_ctor_set_uint64(v___x_1853_, sizeof(void*)*2, v___x_1852_);
return v___x_1853_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lam___override(lean_object* v_binderName_1854_, lean_object* v_binderType_1855_, lean_object* v_body_1856_, uint8_t v_binderInfo_1857_){
_start:
{
uint32_t v___x_1858_; uint64_t v___x_1859_; uint32_t v___x_1860_; uint32_t v___x_1861_; uint64_t v___x_1862_; uint32_t v___x_1863_; uint32_t v___x_1864_; uint8_t v___y_1866_; uint8_t v___y_1867_; uint32_t v___y_1868_; lean_object* v___y_1869_; uint8_t v___y_1870_; uint8_t v___y_1871_; uint8_t v___y_1875_; uint32_t v___y_1876_; lean_object* v___y_1877_; uint8_t v___y_1878_; uint8_t v___y_1879_; uint32_t v___y_1883_; lean_object* v___y_1884_; uint8_t v___y_1885_; uint8_t v___y_1886_; uint32_t v___y_1890_; lean_object* v___y_1891_; uint8_t v___y_1892_; lean_object* v___y_1896_; uint32_t v___y_1897_; lean_object* v___y_1903_; uint32_t v___x_1909_; lean_object* v___x_1910_; uint32_t v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; uint8_t v___x_1915_; 
v___x_1858_ = 29;
v___x_1859_ = lean_expr_data(v_binderType_1855_);
v___x_1860_ = lean_uint64_to_uint32(v___x_1859_);
v___x_1861_ = lean_uint32_mix_hash(v___x_1858_, v___x_1860_);
v___x_1862_ = lean_expr_data(v_body_1856_);
v___x_1863_ = lean_uint64_to_uint32(v___x_1862_);
v___x_1864_ = lean_uint32_mix_hash(v___x_1861_, v___x_1863_);
v___x_1909_ = l_Lean_Expr_Data_looseBVarRange(v___x_1859_);
v___x_1910_ = lean_uint32_to_nat(v___x_1909_);
v___x_1911_ = l_Lean_Expr_Data_looseBVarRange(v___x_1862_);
v___x_1912_ = lean_uint32_to_nat(v___x_1911_);
v___x_1913_ = lean_unsigned_to_nat(1u);
v___x_1914_ = lean_nat_sub(v___x_1912_, v___x_1913_);
lean_dec(v___x_1912_);
v___x_1915_ = lean_nat_dec_le(v___x_1910_, v___x_1914_);
if (v___x_1915_ == 0)
{
lean_dec(v___x_1914_);
v___y_1903_ = v___x_1910_;
goto v___jp_1902_;
}
else
{
lean_dec(v___x_1910_);
v___y_1903_ = v___x_1914_;
goto v___jp_1902_;
}
v___jp_1865_:
{
uint64_t v___x_1872_; lean_object* v___x_1873_; 
v___x_1872_ = lean_expr_mk_data(v___x_1864_, v___y_1869_, v___y_1868_, v___y_1870_, v___y_1867_, v___y_1866_, v___y_1871_);
v___x_1873_ = lean_alloc_ctor(6, 3, 9);
lean_ctor_set(v___x_1873_, 0, v_binderName_1854_);
lean_ctor_set(v___x_1873_, 1, v_binderType_1855_);
lean_ctor_set(v___x_1873_, 2, v_body_1856_);
lean_ctor_set_uint64(v___x_1873_, sizeof(void*)*3, v___x_1872_);
lean_ctor_set_uint8(v___x_1873_, sizeof(void*)*3 + 8, v_binderInfo_1857_);
return v___x_1873_;
}
v___jp_1874_:
{
uint8_t v___x_1880_; 
v___x_1880_ = l_Lean_Expr_Data_hasLevelParam(v___x_1859_);
if (v___x_1880_ == 0)
{
uint8_t v___x_1881_; 
v___x_1881_ = l_Lean_Expr_Data_hasLevelParam(v___x_1862_);
v___y_1866_ = v___y_1879_;
v___y_1867_ = v___y_1875_;
v___y_1868_ = v___y_1876_;
v___y_1869_ = v___y_1877_;
v___y_1870_ = v___y_1878_;
v___y_1871_ = v___x_1881_;
goto v___jp_1865_;
}
else
{
v___y_1866_ = v___y_1879_;
v___y_1867_ = v___y_1875_;
v___y_1868_ = v___y_1876_;
v___y_1869_ = v___y_1877_;
v___y_1870_ = v___y_1878_;
v___y_1871_ = v___x_1880_;
goto v___jp_1865_;
}
}
v___jp_1882_:
{
uint8_t v___x_1887_; 
v___x_1887_ = l_Lean_Expr_Data_hasLevelMVar(v___x_1859_);
if (v___x_1887_ == 0)
{
uint8_t v___x_1888_; 
v___x_1888_ = l_Lean_Expr_Data_hasLevelMVar(v___x_1862_);
v___y_1875_ = v___y_1886_;
v___y_1876_ = v___y_1883_;
v___y_1877_ = v___y_1884_;
v___y_1878_ = v___y_1885_;
v___y_1879_ = v___x_1888_;
goto v___jp_1874_;
}
else
{
v___y_1875_ = v___y_1886_;
v___y_1876_ = v___y_1883_;
v___y_1877_ = v___y_1884_;
v___y_1878_ = v___y_1885_;
v___y_1879_ = v___x_1887_;
goto v___jp_1874_;
}
}
v___jp_1889_:
{
uint8_t v___x_1893_; 
v___x_1893_ = l_Lean_Expr_Data_hasExprMVar(v___x_1859_);
if (v___x_1893_ == 0)
{
uint8_t v___x_1894_; 
v___x_1894_ = l_Lean_Expr_Data_hasExprMVar(v___x_1862_);
v___y_1883_ = v___y_1890_;
v___y_1884_ = v___y_1891_;
v___y_1885_ = v___y_1892_;
v___y_1886_ = v___x_1894_;
goto v___jp_1882_;
}
else
{
v___y_1883_ = v___y_1890_;
v___y_1884_ = v___y_1891_;
v___y_1885_ = v___y_1892_;
v___y_1886_ = v___x_1893_;
goto v___jp_1882_;
}
}
v___jp_1895_:
{
uint32_t v___x_1898_; uint32_t v___x_1899_; uint8_t v___x_1900_; 
v___x_1898_ = 1;
v___x_1899_ = lean_uint32_add(v___y_1897_, v___x_1898_);
v___x_1900_ = l_Lean_Expr_Data_hasFVar(v___x_1859_);
if (v___x_1900_ == 0)
{
uint8_t v___x_1901_; 
v___x_1901_ = l_Lean_Expr_Data_hasFVar(v___x_1862_);
v___y_1890_ = v___x_1899_;
v___y_1891_ = v___y_1896_;
v___y_1892_ = v___x_1901_;
goto v___jp_1889_;
}
else
{
v___y_1890_ = v___x_1899_;
v___y_1891_ = v___y_1896_;
v___y_1892_ = v___x_1900_;
goto v___jp_1889_;
}
}
v___jp_1902_:
{
uint8_t v___x_1904_; uint32_t v___x_1905_; uint8_t v___x_1906_; uint32_t v___x_1907_; uint8_t v___x_1908_; 
v___x_1904_ = l_Lean_Expr_Data_approxDepth(v___x_1859_);
v___x_1905_ = lean_uint8_to_uint32(v___x_1904_);
v___x_1906_ = l_Lean_Expr_Data_approxDepth(v___x_1862_);
v___x_1907_ = lean_uint8_to_uint32(v___x_1906_);
v___x_1908_ = lean_uint32_dec_le(v___x_1905_, v___x_1907_);
if (v___x_1908_ == 0)
{
v___y_1896_ = v___y_1903_;
v___y_1897_ = v___x_1905_;
goto v___jp_1895_;
}
else
{
v___y_1896_ = v___y_1903_;
v___y_1897_ = v___x_1907_;
goto v___jp_1895_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lam___override___boxed(lean_object* v_binderName_1916_, lean_object* v_binderType_1917_, lean_object* v_body_1918_, lean_object* v_binderInfo_1919_){
_start:
{
uint8_t v_binderInfo_boxed_1920_; lean_object* v_res_1921_; 
v_binderInfo_boxed_1920_ = lean_unbox(v_binderInfo_1919_);
v_res_1921_ = l_Lean_Expr_lam___override(v_binderName_1916_, v_binderType_1917_, v_body_1918_, v_binderInfo_boxed_1920_);
return v_res_1921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallE___override(lean_object* v_binderName_1922_, lean_object* v_binderType_1923_, lean_object* v_body_1924_, uint8_t v_binderInfo_1925_){
_start:
{
uint32_t v___x_1926_; uint64_t v___x_1927_; uint32_t v___x_1928_; uint32_t v___x_1929_; uint64_t v___x_1930_; uint32_t v___x_1931_; uint32_t v___x_1932_; uint32_t v___y_1934_; uint8_t v___y_1935_; uint8_t v___y_1936_; lean_object* v___y_1937_; uint8_t v___y_1938_; uint8_t v___y_1939_; uint32_t v___y_1943_; uint8_t v___y_1944_; uint8_t v___y_1945_; lean_object* v___y_1946_; uint8_t v___y_1947_; uint32_t v___y_1951_; uint8_t v___y_1952_; lean_object* v___y_1953_; uint8_t v___y_1954_; uint32_t v___y_1958_; lean_object* v___y_1959_; uint8_t v___y_1960_; lean_object* v___y_1964_; uint32_t v___y_1965_; lean_object* v___y_1971_; uint32_t v___x_1977_; lean_object* v___x_1978_; uint32_t v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; uint8_t v___x_1983_; 
v___x_1926_ = 31;
v___x_1927_ = lean_expr_data(v_binderType_1923_);
v___x_1928_ = lean_uint64_to_uint32(v___x_1927_);
v___x_1929_ = lean_uint32_mix_hash(v___x_1926_, v___x_1928_);
v___x_1930_ = lean_expr_data(v_body_1924_);
v___x_1931_ = lean_uint64_to_uint32(v___x_1930_);
v___x_1932_ = lean_uint32_mix_hash(v___x_1929_, v___x_1931_);
v___x_1977_ = l_Lean_Expr_Data_looseBVarRange(v___x_1927_);
v___x_1978_ = lean_uint32_to_nat(v___x_1977_);
v___x_1979_ = l_Lean_Expr_Data_looseBVarRange(v___x_1930_);
v___x_1980_ = lean_uint32_to_nat(v___x_1979_);
v___x_1981_ = lean_unsigned_to_nat(1u);
v___x_1982_ = lean_nat_sub(v___x_1980_, v___x_1981_);
lean_dec(v___x_1980_);
v___x_1983_ = lean_nat_dec_le(v___x_1978_, v___x_1982_);
if (v___x_1983_ == 0)
{
lean_dec(v___x_1982_);
v___y_1971_ = v___x_1978_;
goto v___jp_1970_;
}
else
{
lean_dec(v___x_1978_);
v___y_1971_ = v___x_1982_;
goto v___jp_1970_;
}
v___jp_1933_:
{
uint64_t v___x_1940_; lean_object* v___x_1941_; 
v___x_1940_ = lean_expr_mk_data(v___x_1932_, v___y_1937_, v___y_1934_, v___y_1936_, v___y_1935_, v___y_1938_, v___y_1939_);
v___x_1941_ = lean_alloc_ctor(7, 3, 9);
lean_ctor_set(v___x_1941_, 0, v_binderName_1922_);
lean_ctor_set(v___x_1941_, 1, v_binderType_1923_);
lean_ctor_set(v___x_1941_, 2, v_body_1924_);
lean_ctor_set_uint64(v___x_1941_, sizeof(void*)*3, v___x_1940_);
lean_ctor_set_uint8(v___x_1941_, sizeof(void*)*3 + 8, v_binderInfo_1925_);
return v___x_1941_;
}
v___jp_1942_:
{
uint8_t v___x_1948_; 
v___x_1948_ = l_Lean_Expr_Data_hasLevelParam(v___x_1927_);
if (v___x_1948_ == 0)
{
uint8_t v___x_1949_; 
v___x_1949_ = l_Lean_Expr_Data_hasLevelParam(v___x_1930_);
v___y_1934_ = v___y_1943_;
v___y_1935_ = v___y_1944_;
v___y_1936_ = v___y_1945_;
v___y_1937_ = v___y_1946_;
v___y_1938_ = v___y_1947_;
v___y_1939_ = v___x_1949_;
goto v___jp_1933_;
}
else
{
v___y_1934_ = v___y_1943_;
v___y_1935_ = v___y_1944_;
v___y_1936_ = v___y_1945_;
v___y_1937_ = v___y_1946_;
v___y_1938_ = v___y_1947_;
v___y_1939_ = v___x_1948_;
goto v___jp_1933_;
}
}
v___jp_1950_:
{
uint8_t v___x_1955_; 
v___x_1955_ = l_Lean_Expr_Data_hasLevelMVar(v___x_1927_);
if (v___x_1955_ == 0)
{
uint8_t v___x_1956_; 
v___x_1956_ = l_Lean_Expr_Data_hasLevelMVar(v___x_1930_);
v___y_1943_ = v___y_1951_;
v___y_1944_ = v___y_1954_;
v___y_1945_ = v___y_1952_;
v___y_1946_ = v___y_1953_;
v___y_1947_ = v___x_1956_;
goto v___jp_1942_;
}
else
{
v___y_1943_ = v___y_1951_;
v___y_1944_ = v___y_1954_;
v___y_1945_ = v___y_1952_;
v___y_1946_ = v___y_1953_;
v___y_1947_ = v___x_1955_;
goto v___jp_1942_;
}
}
v___jp_1957_:
{
uint8_t v___x_1961_; 
v___x_1961_ = l_Lean_Expr_Data_hasExprMVar(v___x_1927_);
if (v___x_1961_ == 0)
{
uint8_t v___x_1962_; 
v___x_1962_ = l_Lean_Expr_Data_hasExprMVar(v___x_1930_);
v___y_1951_ = v___y_1958_;
v___y_1952_ = v___y_1960_;
v___y_1953_ = v___y_1959_;
v___y_1954_ = v___x_1962_;
goto v___jp_1950_;
}
else
{
v___y_1951_ = v___y_1958_;
v___y_1952_ = v___y_1960_;
v___y_1953_ = v___y_1959_;
v___y_1954_ = v___x_1961_;
goto v___jp_1950_;
}
}
v___jp_1963_:
{
uint32_t v___x_1966_; uint32_t v___x_1967_; uint8_t v___x_1968_; 
v___x_1966_ = 1;
v___x_1967_ = lean_uint32_add(v___y_1965_, v___x_1966_);
v___x_1968_ = l_Lean_Expr_Data_hasFVar(v___x_1927_);
if (v___x_1968_ == 0)
{
uint8_t v___x_1969_; 
v___x_1969_ = l_Lean_Expr_Data_hasFVar(v___x_1930_);
v___y_1958_ = v___x_1967_;
v___y_1959_ = v___y_1964_;
v___y_1960_ = v___x_1969_;
goto v___jp_1957_;
}
else
{
v___y_1958_ = v___x_1967_;
v___y_1959_ = v___y_1964_;
v___y_1960_ = v___x_1968_;
goto v___jp_1957_;
}
}
v___jp_1970_:
{
uint8_t v___x_1972_; uint32_t v___x_1973_; uint8_t v___x_1974_; uint32_t v___x_1975_; uint8_t v___x_1976_; 
v___x_1972_ = l_Lean_Expr_Data_approxDepth(v___x_1927_);
v___x_1973_ = lean_uint8_to_uint32(v___x_1972_);
v___x_1974_ = l_Lean_Expr_Data_approxDepth(v___x_1930_);
v___x_1975_ = lean_uint8_to_uint32(v___x_1974_);
v___x_1976_ = lean_uint32_dec_le(v___x_1973_, v___x_1975_);
if (v___x_1976_ == 0)
{
v___y_1964_ = v___y_1971_;
v___y_1965_ = v___x_1973_;
goto v___jp_1963_;
}
else
{
v___y_1964_ = v___y_1971_;
v___y_1965_ = v___x_1975_;
goto v___jp_1963_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallE___override___boxed(lean_object* v_binderName_1984_, lean_object* v_binderType_1985_, lean_object* v_body_1986_, lean_object* v_binderInfo_1987_){
_start:
{
uint8_t v_binderInfo_boxed_1988_; lean_object* v_res_1989_; 
v_binderInfo_boxed_1988_ = lean_unbox(v_binderInfo_1987_);
v_res_1989_ = l_Lean_Expr_forallE___override(v_binderName_1984_, v_binderType_1985_, v_body_1986_, v_binderInfo_boxed_1988_);
return v_res_1989_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letE___override(lean_object* v_declName_1990_, lean_object* v_type_1991_, lean_object* v_value_1992_, lean_object* v_body_1993_, uint8_t v_nondep_1994_){
_start:
{
uint8_t v___y_1996_; lean_object* v___y_1997_; uint8_t v___y_1998_; uint8_t v___y_1999_; uint32_t v___y_2000_; uint32_t v___y_2001_; uint8_t v___y_2002_; uint8_t v___x_2005_; lean_object* v___y_2007_; uint64_t v___y_2008_; uint64_t v___y_2009_; uint8_t v___y_2010_; uint32_t v___y_2011_; uint8_t v___y_2012_; uint64_t v___y_2013_; uint32_t v___y_2014_; uint8_t v___y_2015_; lean_object* v___y_2020_; uint64_t v___y_2021_; uint64_t v___y_2022_; uint8_t v___y_2023_; uint32_t v___y_2024_; uint32_t v___y_2025_; uint64_t v___y_2026_; uint8_t v___y_2027_; lean_object* v___y_2032_; uint64_t v___y_2033_; uint64_t v___y_2034_; uint32_t v___y_2035_; uint64_t v___y_2036_; uint32_t v___y_2037_; uint8_t v___y_2038_; lean_object* v___y_2043_; uint64_t v___y_2044_; uint64_t v___y_2045_; uint32_t v___y_2046_; uint64_t v___y_2047_; uint32_t v___y_2048_; lean_object* v___y_2055_; uint64_t v___y_2056_; uint64_t v___y_2057_; uint32_t v___y_2058_; uint64_t v___y_2059_; uint32_t v___y_2060_; uint64_t v___y_2065_; uint64_t v___y_2066_; uint32_t v___y_2067_; uint64_t v___y_2068_; lean_object* v___y_2069_; uint64_t v___y_2076_; uint64_t v___y_2077_; uint32_t v___y_2078_; uint64_t v___y_2079_; lean_object* v___y_2080_; uint32_t v___y_2087_; 
v___x_2005_ = 1;
if (v_nondep_1994_ == 0)
{
uint32_t v___x_2102_; 
v___x_2102_ = 37;
v___y_2087_ = v___x_2102_;
goto v___jp_2086_;
}
else
{
uint32_t v___x_2103_; 
v___x_2103_ = 41;
v___y_2087_ = v___x_2103_;
goto v___jp_2086_;
}
v___jp_1995_:
{
uint64_t v___x_2003_; lean_object* v___x_2004_; 
v___x_2003_ = lean_expr_mk_data(v___y_2000_, v___y_1997_, v___y_2001_, v___y_1999_, v___y_1998_, v___y_1996_, v___y_2002_);
v___x_2004_ = lean_alloc_ctor(8, 4, 9);
lean_ctor_set(v___x_2004_, 0, v_declName_1990_);
lean_ctor_set(v___x_2004_, 1, v_type_1991_);
lean_ctor_set(v___x_2004_, 2, v_value_1992_);
lean_ctor_set(v___x_2004_, 3, v_body_1993_);
lean_ctor_set_uint64(v___x_2004_, sizeof(void*)*4, v___x_2003_);
lean_ctor_set_uint8(v___x_2004_, sizeof(void*)*4 + 8, v_nondep_1994_);
return v___x_2004_;
}
v___jp_2006_:
{
uint8_t v___x_2016_; 
v___x_2016_ = l_Lean_Expr_Data_hasLevelParam(v___y_2013_);
if (v___x_2016_ == 0)
{
uint8_t v___x_2017_; 
v___x_2017_ = l_Lean_Expr_Data_hasLevelParam(v___y_2009_);
if (v___x_2017_ == 0)
{
uint8_t v___x_2018_; 
v___x_2018_ = l_Lean_Expr_Data_hasLevelParam(v___y_2008_);
v___y_1996_ = v___y_2015_;
v___y_1997_ = v___y_2007_;
v___y_1998_ = v___y_2010_;
v___y_1999_ = v___y_2012_;
v___y_2000_ = v___y_2011_;
v___y_2001_ = v___y_2014_;
v___y_2002_ = v___x_2018_;
goto v___jp_1995_;
}
else
{
v___y_1996_ = v___y_2015_;
v___y_1997_ = v___y_2007_;
v___y_1998_ = v___y_2010_;
v___y_1999_ = v___y_2012_;
v___y_2000_ = v___y_2011_;
v___y_2001_ = v___y_2014_;
v___y_2002_ = v___x_2005_;
goto v___jp_1995_;
}
}
else
{
v___y_1996_ = v___y_2015_;
v___y_1997_ = v___y_2007_;
v___y_1998_ = v___y_2010_;
v___y_1999_ = v___y_2012_;
v___y_2000_ = v___y_2011_;
v___y_2001_ = v___y_2014_;
v___y_2002_ = v___x_2005_;
goto v___jp_1995_;
}
}
v___jp_2019_:
{
uint8_t v___x_2028_; 
v___x_2028_ = l_Lean_Expr_Data_hasLevelMVar(v___y_2026_);
if (v___x_2028_ == 0)
{
uint8_t v___x_2029_; 
v___x_2029_ = l_Lean_Expr_Data_hasLevelMVar(v___y_2022_);
if (v___x_2029_ == 0)
{
uint8_t v___x_2030_; 
v___x_2030_ = l_Lean_Expr_Data_hasLevelMVar(v___y_2021_);
v___y_2007_ = v___y_2020_;
v___y_2008_ = v___y_2021_;
v___y_2009_ = v___y_2022_;
v___y_2010_ = v___y_2027_;
v___y_2011_ = v___y_2024_;
v___y_2012_ = v___y_2023_;
v___y_2013_ = v___y_2026_;
v___y_2014_ = v___y_2025_;
v___y_2015_ = v___x_2030_;
goto v___jp_2006_;
}
else
{
v___y_2007_ = v___y_2020_;
v___y_2008_ = v___y_2021_;
v___y_2009_ = v___y_2022_;
v___y_2010_ = v___y_2027_;
v___y_2011_ = v___y_2024_;
v___y_2012_ = v___y_2023_;
v___y_2013_ = v___y_2026_;
v___y_2014_ = v___y_2025_;
v___y_2015_ = v___x_2005_;
goto v___jp_2006_;
}
}
else
{
v___y_2007_ = v___y_2020_;
v___y_2008_ = v___y_2021_;
v___y_2009_ = v___y_2022_;
v___y_2010_ = v___y_2027_;
v___y_2011_ = v___y_2024_;
v___y_2012_ = v___y_2023_;
v___y_2013_ = v___y_2026_;
v___y_2014_ = v___y_2025_;
v___y_2015_ = v___x_2005_;
goto v___jp_2006_;
}
}
v___jp_2031_:
{
uint8_t v___x_2039_; 
v___x_2039_ = l_Lean_Expr_Data_hasExprMVar(v___y_2036_);
if (v___x_2039_ == 0)
{
uint8_t v___x_2040_; 
v___x_2040_ = l_Lean_Expr_Data_hasExprMVar(v___y_2034_);
if (v___x_2040_ == 0)
{
uint8_t v___x_2041_; 
v___x_2041_ = l_Lean_Expr_Data_hasExprMVar(v___y_2033_);
v___y_2020_ = v___y_2032_;
v___y_2021_ = v___y_2033_;
v___y_2022_ = v___y_2034_;
v___y_2023_ = v___y_2038_;
v___y_2024_ = v___y_2035_;
v___y_2025_ = v___y_2037_;
v___y_2026_ = v___y_2036_;
v___y_2027_ = v___x_2041_;
goto v___jp_2019_;
}
else
{
v___y_2020_ = v___y_2032_;
v___y_2021_ = v___y_2033_;
v___y_2022_ = v___y_2034_;
v___y_2023_ = v___y_2038_;
v___y_2024_ = v___y_2035_;
v___y_2025_ = v___y_2037_;
v___y_2026_ = v___y_2036_;
v___y_2027_ = v___x_2005_;
goto v___jp_2019_;
}
}
else
{
v___y_2020_ = v___y_2032_;
v___y_2021_ = v___y_2033_;
v___y_2022_ = v___y_2034_;
v___y_2023_ = v___y_2038_;
v___y_2024_ = v___y_2035_;
v___y_2025_ = v___y_2037_;
v___y_2026_ = v___y_2036_;
v___y_2027_ = v___x_2005_;
goto v___jp_2019_;
}
}
v___jp_2042_:
{
uint32_t v___x_2049_; uint32_t v___x_2050_; uint8_t v___x_2051_; 
v___x_2049_ = 1;
v___x_2050_ = lean_uint32_add(v___y_2048_, v___x_2049_);
v___x_2051_ = l_Lean_Expr_Data_hasFVar(v___y_2047_);
if (v___x_2051_ == 0)
{
uint8_t v___x_2052_; 
v___x_2052_ = l_Lean_Expr_Data_hasFVar(v___y_2045_);
if (v___x_2052_ == 0)
{
uint8_t v___x_2053_; 
v___x_2053_ = l_Lean_Expr_Data_hasFVar(v___y_2044_);
v___y_2032_ = v___y_2043_;
v___y_2033_ = v___y_2044_;
v___y_2034_ = v___y_2045_;
v___y_2035_ = v___y_2046_;
v___y_2036_ = v___y_2047_;
v___y_2037_ = v___x_2050_;
v___y_2038_ = v___x_2053_;
goto v___jp_2031_;
}
else
{
v___y_2032_ = v___y_2043_;
v___y_2033_ = v___y_2044_;
v___y_2034_ = v___y_2045_;
v___y_2035_ = v___y_2046_;
v___y_2036_ = v___y_2047_;
v___y_2037_ = v___x_2050_;
v___y_2038_ = v___x_2005_;
goto v___jp_2031_;
}
}
else
{
v___y_2032_ = v___y_2043_;
v___y_2033_ = v___y_2044_;
v___y_2034_ = v___y_2045_;
v___y_2035_ = v___y_2046_;
v___y_2036_ = v___y_2047_;
v___y_2037_ = v___x_2050_;
v___y_2038_ = v___x_2005_;
goto v___jp_2031_;
}
}
v___jp_2054_:
{
uint8_t v___x_2061_; uint32_t v___x_2062_; uint8_t v___x_2063_; 
v___x_2061_ = l_Lean_Expr_Data_approxDepth(v___y_2056_);
v___x_2062_ = lean_uint8_to_uint32(v___x_2061_);
v___x_2063_ = lean_uint32_dec_le(v___y_2060_, v___x_2062_);
if (v___x_2063_ == 0)
{
v___y_2043_ = v___y_2055_;
v___y_2044_ = v___y_2056_;
v___y_2045_ = v___y_2057_;
v___y_2046_ = v___y_2058_;
v___y_2047_ = v___y_2059_;
v___y_2048_ = v___y_2060_;
goto v___jp_2042_;
}
else
{
v___y_2043_ = v___y_2055_;
v___y_2044_ = v___y_2056_;
v___y_2045_ = v___y_2057_;
v___y_2046_ = v___y_2058_;
v___y_2047_ = v___y_2059_;
v___y_2048_ = v___x_2062_;
goto v___jp_2042_;
}
}
v___jp_2064_:
{
uint8_t v___x_2070_; uint32_t v___x_2071_; uint8_t v___x_2072_; uint32_t v___x_2073_; uint8_t v___x_2074_; 
v___x_2070_ = l_Lean_Expr_Data_approxDepth(v___y_2068_);
v___x_2071_ = lean_uint8_to_uint32(v___x_2070_);
v___x_2072_ = l_Lean_Expr_Data_approxDepth(v___y_2066_);
v___x_2073_ = lean_uint8_to_uint32(v___x_2072_);
v___x_2074_ = lean_uint32_dec_le(v___x_2071_, v___x_2073_);
if (v___x_2074_ == 0)
{
v___y_2055_ = v___y_2069_;
v___y_2056_ = v___y_2065_;
v___y_2057_ = v___y_2066_;
v___y_2058_ = v___y_2067_;
v___y_2059_ = v___y_2068_;
v___y_2060_ = v___x_2071_;
goto v___jp_2054_;
}
else
{
v___y_2055_ = v___y_2069_;
v___y_2056_ = v___y_2065_;
v___y_2057_ = v___y_2066_;
v___y_2058_ = v___y_2067_;
v___y_2059_ = v___y_2068_;
v___y_2060_ = v___x_2073_;
goto v___jp_2054_;
}
}
v___jp_2075_:
{
uint32_t v___x_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; uint8_t v___x_2085_; 
v___x_2081_ = l_Lean_Expr_Data_looseBVarRange(v___y_2076_);
v___x_2082_ = lean_uint32_to_nat(v___x_2081_);
v___x_2083_ = lean_unsigned_to_nat(1u);
v___x_2084_ = lean_nat_sub(v___x_2082_, v___x_2083_);
lean_dec(v___x_2082_);
v___x_2085_ = lean_nat_dec_le(v___y_2080_, v___x_2084_);
if (v___x_2085_ == 0)
{
lean_dec(v___x_2084_);
v___y_2065_ = v___y_2076_;
v___y_2066_ = v___y_2077_;
v___y_2067_ = v___y_2078_;
v___y_2068_ = v___y_2079_;
v___y_2069_ = v___y_2080_;
goto v___jp_2064_;
}
else
{
lean_dec(v___y_2080_);
v___y_2065_ = v___y_2076_;
v___y_2066_ = v___y_2077_;
v___y_2067_ = v___y_2078_;
v___y_2068_ = v___y_2079_;
v___y_2069_ = v___x_2084_;
goto v___jp_2064_;
}
}
v___jp_2086_:
{
uint64_t v___x_2088_; uint32_t v___x_2089_; uint32_t v___x_2090_; uint64_t v___x_2091_; uint32_t v___x_2092_; uint32_t v___x_2093_; uint64_t v___x_2094_; uint32_t v___x_2095_; uint32_t v___x_2096_; uint32_t v___x_2097_; lean_object* v___x_2098_; uint32_t v___x_2099_; lean_object* v___x_2100_; uint8_t v___x_2101_; 
v___x_2088_ = lean_expr_data(v_type_1991_);
v___x_2089_ = lean_uint64_to_uint32(v___x_2088_);
v___x_2090_ = lean_uint32_mix_hash(v___y_2087_, v___x_2089_);
v___x_2091_ = lean_expr_data(v_value_1992_);
v___x_2092_ = lean_uint64_to_uint32(v___x_2091_);
v___x_2093_ = lean_uint32_mix_hash(v___x_2090_, v___x_2092_);
v___x_2094_ = lean_expr_data(v_body_1993_);
v___x_2095_ = lean_uint64_to_uint32(v___x_2094_);
v___x_2096_ = lean_uint32_mix_hash(v___x_2093_, v___x_2095_);
v___x_2097_ = l_Lean_Expr_Data_looseBVarRange(v___x_2088_);
v___x_2098_ = lean_uint32_to_nat(v___x_2097_);
v___x_2099_ = l_Lean_Expr_Data_looseBVarRange(v___x_2091_);
v___x_2100_ = lean_uint32_to_nat(v___x_2099_);
v___x_2101_ = lean_nat_dec_le(v___x_2098_, v___x_2100_);
if (v___x_2101_ == 0)
{
lean_dec(v___x_2100_);
v___y_2076_ = v___x_2094_;
v___y_2077_ = v___x_2091_;
v___y_2078_ = v___x_2096_;
v___y_2079_ = v___x_2088_;
v___y_2080_ = v___x_2098_;
goto v___jp_2075_;
}
else
{
lean_dec(v___x_2098_);
v___y_2076_ = v___x_2094_;
v___y_2077_ = v___x_2091_;
v___y_2078_ = v___x_2096_;
v___y_2079_ = v___x_2088_;
v___y_2080_ = v___x_2100_;
goto v___jp_2075_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letE___override___boxed(lean_object* v_declName_2104_, lean_object* v_type_2105_, lean_object* v_value_2106_, lean_object* v_body_2107_, lean_object* v_nondep_2108_){
_start:
{
uint8_t v_nondep_boxed_2109_; lean_object* v_res_2110_; 
v_nondep_boxed_2109_ = lean_unbox(v_nondep_2108_);
v_res_2110_ = l_Lean_Expr_letE___override(v_declName_2104_, v_type_2105_, v_value_2106_, v_body_2107_, v_nondep_boxed_2109_);
return v_res_2110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lit___override(lean_object* v_a_2111_){
_start:
{
uint64_t v___x_2112_; uint64_t v___x_2113_; uint64_t v___x_2114_; uint32_t v___x_2115_; lean_object* v___x_2116_; uint32_t v___x_2117_; uint8_t v___x_2118_; uint64_t v___x_2119_; lean_object* v___x_2120_; 
v___x_2112_ = 3ULL;
v___x_2113_ = l_Lean_Literal_hash(v_a_2111_);
v___x_2114_ = lean_uint64_mix_hash(v___x_2112_, v___x_2113_);
v___x_2115_ = lean_uint64_to_uint32(v___x_2114_);
v___x_2116_ = lean_unsigned_to_nat(0u);
v___x_2117_ = 0;
v___x_2118_ = 0;
v___x_2119_ = lean_expr_mk_data(v___x_2115_, v___x_2116_, v___x_2117_, v___x_2118_, v___x_2118_, v___x_2118_, v___x_2118_);
v___x_2120_ = lean_alloc_ctor(9, 1, 8);
lean_ctor_set(v___x_2120_, 0, v_a_2111_);
lean_ctor_set_uint64(v___x_2120_, sizeof(void*)*1, v___x_2119_);
return v___x_2120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdata___override(lean_object* v_data_2121_, lean_object* v_expr_2122_){
_start:
{
uint32_t v___x_2123_; uint64_t v___x_2124_; uint32_t v___x_2125_; uint32_t v___x_2126_; uint32_t v___x_2127_; lean_object* v___x_2128_; uint8_t v___x_2129_; uint32_t v___x_2130_; uint32_t v___x_2131_; uint32_t v___x_2132_; uint8_t v___x_2133_; uint8_t v___x_2134_; uint8_t v___x_2135_; uint8_t v___x_2136_; uint64_t v___x_2137_; lean_object* v___x_2138_; 
v___x_2123_ = 19;
v___x_2124_ = lean_expr_data(v_expr_2122_);
v___x_2125_ = lean_uint64_to_uint32(v___x_2124_);
v___x_2126_ = lean_uint32_mix_hash(v___x_2123_, v___x_2125_);
v___x_2127_ = l_Lean_Expr_Data_looseBVarRange(v___x_2124_);
v___x_2128_ = lean_uint32_to_nat(v___x_2127_);
v___x_2129_ = l_Lean_Expr_Data_approxDepth(v___x_2124_);
v___x_2130_ = lean_uint8_to_uint32(v___x_2129_);
v___x_2131_ = 1;
v___x_2132_ = lean_uint32_add(v___x_2130_, v___x_2131_);
v___x_2133_ = l_Lean_Expr_Data_hasFVar(v___x_2124_);
v___x_2134_ = l_Lean_Expr_Data_hasExprMVar(v___x_2124_);
v___x_2135_ = l_Lean_Expr_Data_hasLevelMVar(v___x_2124_);
v___x_2136_ = l_Lean_Expr_Data_hasLevelParam(v___x_2124_);
v___x_2137_ = lean_expr_mk_data(v___x_2126_, v___x_2128_, v___x_2132_, v___x_2133_, v___x_2134_, v___x_2135_, v___x_2136_);
v___x_2138_ = lean_alloc_ctor(10, 2, 8);
lean_ctor_set(v___x_2138_, 0, v_data_2121_);
lean_ctor_set(v___x_2138_, 1, v_expr_2122_);
lean_ctor_set_uint64(v___x_2138_, sizeof(void*)*2, v___x_2137_);
return v___x_2138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_proj___override(lean_object* v_typeName_2139_, lean_object* v_idx_2140_, lean_object* v_struct_2141_){
_start:
{
uint64_t v___x_2142_; uint64_t v___y_2144_; 
v___x_2142_ = 23ULL;
if (lean_obj_tag(v_typeName_2139_) == 0)
{
uint64_t v___x_2164_; 
v___x_2164_ = 1723ULL;
v___y_2144_ = v___x_2164_;
goto v___jp_2143_;
}
else
{
uint64_t v_hash_2165_; 
v_hash_2165_ = lean_ctor_get_uint64(v_typeName_2139_, sizeof(void*)*2);
v___y_2144_ = v_hash_2165_;
goto v___jp_2143_;
}
v___jp_2143_:
{
uint64_t v___x_2145_; uint64_t v___x_2146_; uint64_t v___x_2147_; uint32_t v___x_2148_; uint64_t v___x_2149_; uint32_t v___x_2150_; uint32_t v___x_2151_; uint32_t v___x_2152_; lean_object* v___x_2153_; uint8_t v___x_2154_; uint32_t v___x_2155_; uint32_t v___x_2156_; uint32_t v___x_2157_; uint8_t v___x_2158_; uint8_t v___x_2159_; uint8_t v___x_2160_; uint8_t v___x_2161_; uint64_t v___x_2162_; lean_object* v___x_2163_; 
v___x_2145_ = lean_uint64_of_nat(v_idx_2140_);
v___x_2146_ = lean_uint64_mix_hash(v___y_2144_, v___x_2145_);
v___x_2147_ = lean_uint64_mix_hash(v___x_2142_, v___x_2146_);
v___x_2148_ = lean_uint64_to_uint32(v___x_2147_);
v___x_2149_ = lean_expr_data(v_struct_2141_);
v___x_2150_ = lean_uint64_to_uint32(v___x_2149_);
v___x_2151_ = lean_uint32_mix_hash(v___x_2148_, v___x_2150_);
v___x_2152_ = l_Lean_Expr_Data_looseBVarRange(v___x_2149_);
v___x_2153_ = lean_uint32_to_nat(v___x_2152_);
v___x_2154_ = l_Lean_Expr_Data_approxDepth(v___x_2149_);
v___x_2155_ = lean_uint8_to_uint32(v___x_2154_);
v___x_2156_ = 1;
v___x_2157_ = lean_uint32_add(v___x_2155_, v___x_2156_);
v___x_2158_ = l_Lean_Expr_Data_hasFVar(v___x_2149_);
v___x_2159_ = l_Lean_Expr_Data_hasExprMVar(v___x_2149_);
v___x_2160_ = l_Lean_Expr_Data_hasLevelMVar(v___x_2149_);
v___x_2161_ = l_Lean_Expr_Data_hasLevelParam(v___x_2149_);
v___x_2162_ = lean_expr_mk_data(v___x_2151_, v___x_2153_, v___x_2157_, v___x_2158_, v___x_2159_, v___x_2160_, v___x_2161_);
v___x_2163_ = lean_alloc_ctor(11, 3, 8);
lean_ctor_set(v___x_2163_, 0, v_typeName_2139_);
lean_ctor_set(v___x_2163_, 1, v_idx_2140_);
lean_ctor_set(v___x_2163_, 2, v_struct_2141_);
lean_ctor_set_uint64(v___x_2163_, sizeof(void*)*3, v___x_2162_);
return v___x_2163_;
}
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Expr_const___override_spec__5(lean_object* v_x_2166_){
_start:
{
if (!lean_is_scalar(v_x_2166_))
{
lean_object* v_head_2168_; lean_object* v_tail_2169_; uint8_t v___x_2170_; 
v_head_2168_ = lean_ctor_get(v_x_2166_, 0);
v_tail_2169_ = lean_ctor_get(v_x_2166_, 1);
v___x_2170_ = l_Lean_Level_hasMVar(v_head_2168_);
if (v___x_2170_ == 0)
{
v_x_2166_ = v_tail_2169_;
goto _start;
}
else
{
return v___x_2170_;
}
}
else
{
uint8_t v___x_2167_; 
v___x_2167_ = 0;
return v___x_2167_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Expr_const___override_spec__5___boxed(lean_object* v_x_2172_){
_start:
{
uint8_t v_res_2173_; lean_object* v_r_2174_; 
v_res_2173_ = l_List_any___at___00Lean_Expr_const___override_spec__5(v_x_2172_);
lean_dec(v_x_2172_);
v_r_2174_ = lean_box(v_res_2173_);
return v_r_2174_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Expr_const___override_spec__6(lean_object* v_x_2175_){
_start:
{
if (!lean_is_scalar(v_x_2175_))
{
lean_object* v_head_2177_; lean_object* v_tail_2178_; uint8_t v___x_2179_; 
v_head_2177_ = lean_ctor_get(v_x_2175_, 0);
v_tail_2178_ = lean_ctor_get(v_x_2175_, 1);
v___x_2179_ = l_Lean_Level_hasParam(v_head_2177_);
if (v___x_2179_ == 0)
{
v_x_2175_ = v_tail_2178_;
goto _start;
}
else
{
return v___x_2179_;
}
}
else
{
uint8_t v___x_2176_; 
v___x_2176_ = 0;
return v___x_2176_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Expr_const___override_spec__6___boxed(lean_object* v_x_2181_){
_start:
{
uint8_t v_res_2182_; lean_object* v_r_2183_; 
v_res_2182_ = l_List_any___at___00Lean_Expr_const___override_spec__6(v_x_2181_);
lean_dec(v_x_2181_);
v_r_2183_ = lean_box(v_res_2182_);
return v_r_2183_;
}
}
LEAN_EXPORT uint64_t l_List_foldl___at___00Lean_Expr_const___override_spec__4(uint64_t v_x_2184_, lean_object* v_x_2185_){
_start:
{
if (!lean_is_scalar(v_x_2185_))
{
lean_object* v_head_2186_; lean_object* v_tail_2187_; uint64_t v___x_2188_; uint64_t v___x_2189_; 
v_head_2186_ = lean_ctor_get(v_x_2185_, 0);
v_tail_2187_ = lean_ctor_get(v_x_2185_, 1);
v___x_2188_ = l_Lean_Level_hash(v_head_2186_);
v___x_2189_ = lean_uint64_mix_hash(v_x_2184_, v___x_2188_);
v_x_2184_ = v___x_2189_;
v_x_2185_ = v_tail_2187_;
goto _start;
}
else
{
return v_x_2184_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Expr_const___override_spec__4___boxed(lean_object* v_x_2191_, lean_object* v_x_2192_){
_start:
{
uint64_t v_x_1721__boxed_2193_; uint64_t v_res_2194_; lean_object* v_r_2195_; 
v_x_1721__boxed_2193_ = lean_unbox_uint64(v_x_2191_);
lean_dec_ref(v_x_2191_);
v_res_2194_ = l_List_foldl___at___00Lean_Expr_const___override_spec__4(v_x_1721__boxed_2193_, v_x_2192_);
lean_dec(v_x_2192_);
v_r_2195_ = lean_box_uint64(v_res_2194_);
return v_r_2195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_const___override(lean_object* v_declName_2196_, lean_object* v_us_2197_){
_start:
{
uint64_t v___x_2198_; uint64_t v___y_2200_; 
v___x_2198_ = 5ULL;
if (lean_obj_tag(v_declName_2196_) == 0)
{
uint64_t v___x_2213_; 
v___x_2213_ = 1723ULL;
v___y_2200_ = v___x_2213_;
goto v___jp_2199_;
}
else
{
uint64_t v_hash_2214_; 
v_hash_2214_ = lean_ctor_get_uint64(v_declName_2196_, sizeof(void*)*2);
v___y_2200_ = v_hash_2214_;
goto v___jp_2199_;
}
v___jp_2199_:
{
uint64_t v___x_2201_; uint64_t v___x_2202_; uint64_t v___x_2203_; uint64_t v___x_2204_; uint32_t v___x_2205_; lean_object* v___x_2206_; uint32_t v___x_2207_; uint8_t v___x_2208_; uint8_t v___x_2209_; uint8_t v___x_2210_; uint64_t v___x_2211_; lean_object* v___x_2212_; 
v___x_2201_ = 7ULL;
v___x_2202_ = l_List_foldl___at___00Lean_Expr_const___override_spec__4(v___x_2201_, v_us_2197_);
v___x_2203_ = lean_uint64_mix_hash(v___y_2200_, v___x_2202_);
v___x_2204_ = lean_uint64_mix_hash(v___x_2198_, v___x_2203_);
v___x_2205_ = lean_uint64_to_uint32(v___x_2204_);
v___x_2206_ = lean_unsigned_to_nat(0u);
v___x_2207_ = 0;
v___x_2208_ = 0;
v___x_2209_ = l_List_any___at___00Lean_Expr_const___override_spec__5(v_us_2197_);
v___x_2210_ = l_List_any___at___00Lean_Expr_const___override_spec__6(v_us_2197_);
v___x_2211_ = lean_expr_mk_data(v___x_2205_, v___x_2206_, v___x_2207_, v___x_2208_, v___x_2208_, v___x_2209_, v___x_2210_);
v___x_2212_ = lean_alloc_ctor(4, 2, 8);
lean_ctor_set(v___x_2212_, 0, v_declName_2196_);
lean_ctor_set(v___x_2212_, 1, v_us_2197_);
lean_ctor_set_uint64(v___x_2212_, sizeof(void*)*2, v___x_2211_);
return v___x_2212_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0___lam__0(lean_object* v___y_2215_){
_start:
{
lean_object* v___x_2216_; lean_object* v___x_2217_; 
v___x_2216_ = lean_unsigned_to_nat(0u);
v___x_2217_ = l_Lean_instReprLevel_repr(v___y_2215_, v___x_2216_);
return v___x_2217_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_2218_, lean_object* v_x_2219_, lean_object* v_x_2220_){
_start:
{
if (!lean_is_scalar(v_x_2220_))
{
lean_object* v_head_2221_; lean_object* v_tail_2222_; lean_object* v___x_2224_; uint8_t v_isShared_2225_; uint8_t v_isSharedCheck_2233_; 
v_head_2221_ = lean_ctor_get(v_x_2220_, 0);
v_tail_2222_ = lean_ctor_get(v_x_2220_, 1);
v_isSharedCheck_2233_ = !lean_is_exclusive(v_x_2220_);
if (v_isSharedCheck_2233_ == 0)
{
v___x_2224_ = v_x_2220_;
v_isShared_2225_ = v_isSharedCheck_2233_;
goto v_resetjp_2223_;
}
else
{
lean_inc(v_tail_2222_);
lean_inc(v_head_2221_);
lean_dec(v_x_2220_);
v___x_2224_ = lean_box(0);
v_isShared_2225_ = v_isSharedCheck_2233_;
goto v_resetjp_2223_;
}
v_resetjp_2223_:
{
lean_object* v___x_2227_; 
lean_inc(v_x_2218_);
if (v_isShared_2225_ == 0)
{
lean_ctor_set_tag(v___x_2224_, 5);
lean_ctor_set(v___x_2224_, 1, v_x_2218_);
lean_ctor_set(v___x_2224_, 0, v_x_2219_);
v___x_2227_ = v___x_2224_;
goto v_reusejp_2226_;
}
else
{
lean_object* v_reuseFailAlloc_2232_; 
v_reuseFailAlloc_2232_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2232_, 0, v_x_2219_);
lean_ctor_set(v_reuseFailAlloc_2232_, 1, v_x_2218_);
v___x_2227_ = v_reuseFailAlloc_2232_;
goto v_reusejp_2226_;
}
v_reusejp_2226_:
{
lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; 
v___x_2228_ = lean_unsigned_to_nat(0u);
v___x_2229_ = l_Lean_instReprLevel_repr(v_head_2221_, v___x_2228_);
v___x_2230_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2230_, 0, v___x_2227_);
lean_ctor_set(v___x_2230_, 1, v___x_2229_);
v_x_2219_ = v___x_2230_;
v_x_2220_ = v_tail_2222_;
goto _start;
}
}
}
else
{
lean_dec(v_x_2218_);
return v_x_2219_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1(lean_object* v_x_2234_, lean_object* v_x_2235_, lean_object* v_x_2236_){
_start:
{
if (!lean_is_scalar(v_x_2236_))
{
lean_object* v_head_2237_; lean_object* v_tail_2238_; lean_object* v___x_2240_; uint8_t v_isShared_2241_; uint8_t v_isSharedCheck_2249_; 
v_head_2237_ = lean_ctor_get(v_x_2236_, 0);
v_tail_2238_ = lean_ctor_get(v_x_2236_, 1);
v_isSharedCheck_2249_ = !lean_is_exclusive(v_x_2236_);
if (v_isSharedCheck_2249_ == 0)
{
v___x_2240_ = v_x_2236_;
v_isShared_2241_ = v_isSharedCheck_2249_;
goto v_resetjp_2239_;
}
else
{
lean_inc(v_tail_2238_);
lean_inc(v_head_2237_);
lean_dec(v_x_2236_);
v___x_2240_ = lean_box(0);
v_isShared_2241_ = v_isSharedCheck_2249_;
goto v_resetjp_2239_;
}
v_resetjp_2239_:
{
lean_object* v___x_2243_; 
lean_inc(v_x_2234_);
if (v_isShared_2241_ == 0)
{
lean_ctor_set_tag(v___x_2240_, 5);
lean_ctor_set(v___x_2240_, 1, v_x_2234_);
lean_ctor_set(v___x_2240_, 0, v_x_2235_);
v___x_2243_ = v___x_2240_;
goto v_reusejp_2242_;
}
else
{
lean_object* v_reuseFailAlloc_2248_; 
v_reuseFailAlloc_2248_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2248_, 0, v_x_2235_);
lean_ctor_set(v_reuseFailAlloc_2248_, 1, v_x_2234_);
v___x_2243_ = v_reuseFailAlloc_2248_;
goto v_reusejp_2242_;
}
v_reusejp_2242_:
{
lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; 
v___x_2244_ = lean_unsigned_to_nat(0u);
v___x_2245_ = l_Lean_instReprLevel_repr(v_head_2237_, v___x_2244_);
v___x_2246_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2246_, 0, v___x_2243_);
lean_ctor_set(v___x_2246_, 1, v___x_2245_);
v___x_2247_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1_spec__3(v_x_2234_, v___x_2246_, v_tail_2238_);
return v___x_2247_;
}
}
}
else
{
lean_dec(v_x_2234_);
return v_x_2235_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0(lean_object* v_x_2250_, lean_object* v_x_2251_){
_start:
{
if (!lean_is_scalar(v_x_2250_))
{
lean_object* v_tail_2253_; 
v_tail_2253_ = lean_ctor_get(v_x_2250_, 1);
if (!lean_is_scalar(v_tail_2253_))
{
lean_object* v_head_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; 
lean_inc_ref(v_tail_2253_);
v_head_2256_ = lean_ctor_get(v_x_2250_, 0);
lean_inc(v_head_2256_);
lean_dec_ref_known(v_x_2250_, 2);
v___x_2257_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0___lam__0(v_head_2256_);
v___x_2258_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1(v_x_2251_, v___x_2257_, v_tail_2253_);
return v___x_2258_;
}
else
{
lean_object* v_head_2254_; lean_object* v___x_2255_; 
lean_dec(v_x_2251_);
v_head_2254_ = lean_ctor_get(v_x_2250_, 0);
lean_inc(v_head_2254_);
lean_dec_ref_known(v_x_2250_, 2);
v___x_2255_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0___lam__0(v_head_2254_);
return v___x_2255_;
}
}
else
{
lean_object* v___x_2252_; 
lean_dec(v_x_2251_);
v___x_2252_ = lean_box(0);
return v___x_2252_;
}
}
}
static lean_object* _init_l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_2270_; lean_object* v___x_2271_; 
v___x_2270_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__2));
v___x_2271_ = lean_string_length(v___x_2270_);
return v___x_2271_;
}
}
static lean_object* _init_l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_2272_; lean_object* v___x_2273_; 
v___x_2272_ = lean_obj_once(&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7, &l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7_once, _init_l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7);
v___x_2273_ = lean_nat_to_int(v___x_2272_);
return v___x_2273_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg(lean_object* v_a_2278_){
_start:
{
if (!lean_is_scalar(v_a_2278_))
{
lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; uint8_t v___x_2288_; lean_object* v___x_2289_; 
v___x_2280_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__5));
v___x_2281_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0(v_a_2278_, v___x_2280_);
v___x_2282_ = lean_obj_once(&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8, &l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8_once, _init_l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8);
v___x_2283_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__9));
v___x_2284_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2284_, 0, v___x_2283_);
lean_ctor_set(v___x_2284_, 1, v___x_2281_);
v___x_2285_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__10));
v___x_2286_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2286_, 0, v___x_2284_);
lean_ctor_set(v___x_2286_, 1, v___x_2285_);
v___x_2287_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2287_, 0, v___x_2282_);
lean_ctor_set(v___x_2287_, 1, v___x_2286_);
v___x_2288_ = 0;
v___x_2289_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2289_, 0, v___x_2287_);
lean_ctor_set_uint8(v___x_2289_, sizeof(void*)*1, v___x_2288_);
return v___x_2289_;
}
else
{
lean_object* v___x_2279_; 
v___x_2279_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__1));
return v___x_2279_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprExpr_repr(lean_object* v_x_2362_, lean_object* v_prec_2363_){
_start:
{
switch(lean_ptr_tag(v_x_2362_))
{
case 0:
{
lean_object* v_deBruijnIndex_2364_; lean_object* v___y_2366_; lean_object* v___x_2375_; uint8_t v___x_2376_; 
v_deBruijnIndex_2364_ = lean_ctor_get(v_x_2362_, 0);
lean_inc(v_deBruijnIndex_2364_);
lean_dec_ref_known(v_x_2362_, 1);
v___x_2375_ = lean_unsigned_to_nat(1024u);
v___x_2376_ = lean_nat_dec_le(v___x_2375_, v_prec_2363_);
if (v___x_2376_ == 0)
{
lean_object* v___x_2377_; 
v___x_2377_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2366_ = v___x_2377_;
goto v___jp_2365_;
}
else
{
lean_object* v___x_2378_; 
v___x_2378_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2366_ = v___x_2378_;
goto v___jp_2365_;
}
v___jp_2365_:
{
lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; uint8_t v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; 
v___x_2367_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__2));
v___x_2368_ = l_Nat_reprFast(v_deBruijnIndex_2364_);
lean_dec(v_deBruijnIndex_2364_);
v___x_2369_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2369_, 0, v___x_2368_);
v___x_2370_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2370_, 0, v___x_2367_);
lean_ctor_set(v___x_2370_, 1, v___x_2369_);
lean_inc(v___y_2366_);
v___x_2371_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2371_, 0, v___y_2366_);
lean_ctor_set(v___x_2371_, 1, v___x_2370_);
v___x_2372_ = 0;
v___x_2373_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2373_, 0, v___x_2371_);
lean_ctor_set_uint8(v___x_2373_, sizeof(void*)*1, v___x_2372_);
v___x_2374_ = l_Repr_addAppParen(v___x_2373_, v_prec_2363_);
return v___x_2374_;
}
}
case 1:
{
lean_object* v_fvarId_2379_; lean_object* v___y_2381_; lean_object* v___x_2390_; uint8_t v___x_2391_; 
v_fvarId_2379_ = lean_ctor_get(v_x_2362_, 0);
lean_inc(v_fvarId_2379_);
lean_dec_ref_known(v_x_2362_, 1);
v___x_2390_ = lean_unsigned_to_nat(1024u);
v___x_2391_ = lean_nat_dec_le(v___x_2390_, v_prec_2363_);
if (v___x_2391_ == 0)
{
lean_object* v___x_2392_; 
v___x_2392_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2381_ = v___x_2392_;
goto v___jp_2380_;
}
else
{
lean_object* v___x_2393_; 
v___x_2393_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2381_ = v___x_2393_;
goto v___jp_2380_;
}
v___jp_2380_:
{
lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; uint8_t v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; 
v___x_2382_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__5));
v___x_2383_ = lean_unsigned_to_nat(1024u);
v___x_2384_ = l_Lean_Name_reprPrec(v_fvarId_2379_, v___x_2383_);
v___x_2385_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2385_, 0, v___x_2382_);
lean_ctor_set(v___x_2385_, 1, v___x_2384_);
lean_inc(v___y_2381_);
v___x_2386_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2386_, 0, v___y_2381_);
lean_ctor_set(v___x_2386_, 1, v___x_2385_);
v___x_2387_ = 0;
v___x_2388_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2388_, 0, v___x_2386_);
lean_ctor_set_uint8(v___x_2388_, sizeof(void*)*1, v___x_2387_);
v___x_2389_ = l_Repr_addAppParen(v___x_2388_, v_prec_2363_);
return v___x_2389_;
}
}
case 2:
{
lean_object* v_mvarId_2394_; lean_object* v___y_2396_; lean_object* v___x_2405_; uint8_t v___x_2406_; 
v_mvarId_2394_ = lean_ctor_get(v_x_2362_, 0);
lean_inc(v_mvarId_2394_);
lean_dec_ref_known(v_x_2362_, 1);
v___x_2405_ = lean_unsigned_to_nat(1024u);
v___x_2406_ = lean_nat_dec_le(v___x_2405_, v_prec_2363_);
if (v___x_2406_ == 0)
{
lean_object* v___x_2407_; 
v___x_2407_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2396_ = v___x_2407_;
goto v___jp_2395_;
}
else
{
lean_object* v___x_2408_; 
v___x_2408_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2396_ = v___x_2408_;
goto v___jp_2395_;
}
v___jp_2395_:
{
lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; uint8_t v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; 
v___x_2397_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__8));
v___x_2398_ = lean_unsigned_to_nat(1024u);
v___x_2399_ = l_Lean_Name_reprPrec(v_mvarId_2394_, v___x_2398_);
v___x_2400_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2400_, 0, v___x_2397_);
lean_ctor_set(v___x_2400_, 1, v___x_2399_);
lean_inc(v___y_2396_);
v___x_2401_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2401_, 0, v___y_2396_);
lean_ctor_set(v___x_2401_, 1, v___x_2400_);
v___x_2402_ = 0;
v___x_2403_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2403_, 0, v___x_2401_);
lean_ctor_set_uint8(v___x_2403_, sizeof(void*)*1, v___x_2402_);
v___x_2404_ = l_Repr_addAppParen(v___x_2403_, v_prec_2363_);
return v___x_2404_;
}
}
case 3:
{
lean_object* v_u_2409_; lean_object* v___y_2411_; lean_object* v___x_2420_; uint8_t v___x_2421_; 
v_u_2409_ = lean_ctor_get(v_x_2362_, 0);
lean_inc(v_u_2409_);
lean_dec_ref_known(v_x_2362_, 1);
v___x_2420_ = lean_unsigned_to_nat(1024u);
v___x_2421_ = lean_nat_dec_le(v___x_2420_, v_prec_2363_);
if (v___x_2421_ == 0)
{
lean_object* v___x_2422_; 
v___x_2422_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2411_ = v___x_2422_;
goto v___jp_2410_;
}
else
{
lean_object* v___x_2423_; 
v___x_2423_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2411_ = v___x_2423_;
goto v___jp_2410_;
}
v___jp_2410_:
{
lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; uint8_t v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; 
v___x_2412_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__11));
v___x_2413_ = lean_unsigned_to_nat(1024u);
v___x_2414_ = l_Lean_instReprLevel_repr(v_u_2409_, v___x_2413_);
v___x_2415_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2415_, 0, v___x_2412_);
lean_ctor_set(v___x_2415_, 1, v___x_2414_);
lean_inc(v___y_2411_);
v___x_2416_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2416_, 0, v___y_2411_);
lean_ctor_set(v___x_2416_, 1, v___x_2415_);
v___x_2417_ = 0;
v___x_2418_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2418_, 0, v___x_2416_);
lean_ctor_set_uint8(v___x_2418_, sizeof(void*)*1, v___x_2417_);
v___x_2419_ = l_Repr_addAppParen(v___x_2418_, v_prec_2363_);
return v___x_2419_;
}
}
case 4:
{
lean_object* v_declName_2424_; lean_object* v_us_2425_; lean_object* v___y_2427_; lean_object* v___x_2440_; uint8_t v___x_2441_; 
v_declName_2424_ = lean_ctor_get(v_x_2362_, 0);
lean_inc(v_declName_2424_);
v_us_2425_ = lean_ctor_get(v_x_2362_, 1);
lean_inc(v_us_2425_);
lean_dec_ref_known(v_x_2362_, 2);
v___x_2440_ = lean_unsigned_to_nat(1024u);
v___x_2441_ = lean_nat_dec_le(v___x_2440_, v_prec_2363_);
if (v___x_2441_ == 0)
{
lean_object* v___x_2442_; 
v___x_2442_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2427_ = v___x_2442_;
goto v___jp_2426_;
}
else
{
lean_object* v___x_2443_; 
v___x_2443_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2427_ = v___x_2443_;
goto v___jp_2426_;
}
v___jp_2426_:
{
lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; uint8_t v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; 
v___x_2428_ = lean_box(1);
v___x_2429_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__14));
v___x_2430_ = lean_unsigned_to_nat(1024u);
v___x_2431_ = l_Lean_Name_reprPrec(v_declName_2424_, v___x_2430_);
v___x_2432_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2432_, 0, v___x_2429_);
lean_ctor_set(v___x_2432_, 1, v___x_2431_);
v___x_2433_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2433_, 0, v___x_2432_);
lean_ctor_set(v___x_2433_, 1, v___x_2428_);
v___x_2434_ = l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg(v_us_2425_);
v___x_2435_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2435_, 0, v___x_2433_);
lean_ctor_set(v___x_2435_, 1, v___x_2434_);
lean_inc(v___y_2427_);
v___x_2436_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2436_, 0, v___y_2427_);
lean_ctor_set(v___x_2436_, 1, v___x_2435_);
v___x_2437_ = 0;
v___x_2438_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2438_, 0, v___x_2436_);
lean_ctor_set_uint8(v___x_2438_, sizeof(void*)*1, v___x_2437_);
v___x_2439_ = l_Repr_addAppParen(v___x_2438_, v_prec_2363_);
return v___x_2439_;
}
}
case 5:
{
lean_object* v_fn_2444_; lean_object* v_arg_2445_; lean_object* v___x_2446_; lean_object* v___y_2448_; uint8_t v___x_2460_; 
v_fn_2444_ = lean_ctor_get(v_x_2362_, 0);
lean_inc_ref(v_fn_2444_);
v_arg_2445_ = lean_ctor_get(v_x_2362_, 1);
lean_inc_ref(v_arg_2445_);
lean_dec_ref_known(v_x_2362_, 2);
v___x_2446_ = lean_unsigned_to_nat(1024u);
v___x_2460_ = lean_nat_dec_le(v___x_2446_, v_prec_2363_);
if (v___x_2460_ == 0)
{
lean_object* v___x_2461_; 
v___x_2461_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2448_ = v___x_2461_;
goto v___jp_2447_;
}
else
{
lean_object* v___x_2462_; 
v___x_2462_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2448_ = v___x_2462_;
goto v___jp_2447_;
}
v___jp_2447_:
{
lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; uint8_t v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; 
v___x_2449_ = lean_box(1);
v___x_2450_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__17));
v___x_2451_ = l_Lean_instReprExpr_repr(v_fn_2444_, v___x_2446_);
v___x_2452_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2452_, 0, v___x_2450_);
lean_ctor_set(v___x_2452_, 1, v___x_2451_);
v___x_2453_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2453_, 0, v___x_2452_);
lean_ctor_set(v___x_2453_, 1, v___x_2449_);
v___x_2454_ = l_Lean_instReprExpr_repr(v_arg_2445_, v___x_2446_);
v___x_2455_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2455_, 0, v___x_2453_);
lean_ctor_set(v___x_2455_, 1, v___x_2454_);
lean_inc(v___y_2448_);
v___x_2456_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2456_, 0, v___y_2448_);
lean_ctor_set(v___x_2456_, 1, v___x_2455_);
v___x_2457_ = 0;
v___x_2458_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2458_, 0, v___x_2456_);
lean_ctor_set_uint8(v___x_2458_, sizeof(void*)*1, v___x_2457_);
v___x_2459_ = l_Repr_addAppParen(v___x_2458_, v_prec_2363_);
return v___x_2459_;
}
}
case 6:
{
lean_object* v_binderName_2463_; lean_object* v_binderType_2464_; lean_object* v_body_2465_; uint8_t v_binderInfo_2466_; lean_object* v___x_2467_; lean_object* v___y_2469_; uint8_t v___x_2487_; 
v_binderName_2463_ = lean_ctor_get(v_x_2362_, 0);
lean_inc(v_binderName_2463_);
v_binderType_2464_ = lean_ctor_get(v_x_2362_, 1);
lean_inc_ref(v_binderType_2464_);
v_body_2465_ = lean_ctor_get(v_x_2362_, 2);
lean_inc_ref(v_body_2465_);
v_binderInfo_2466_ = lean_ctor_get_uint8(v_x_2362_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_2362_, 3);
v___x_2467_ = lean_unsigned_to_nat(1024u);
v___x_2487_ = lean_nat_dec_le(v___x_2467_, v_prec_2363_);
if (v___x_2487_ == 0)
{
lean_object* v___x_2488_; 
v___x_2488_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2469_ = v___x_2488_;
goto v___jp_2468_;
}
else
{
lean_object* v___x_2489_; 
v___x_2489_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2469_ = v___x_2489_;
goto v___jp_2468_;
}
v___jp_2468_:
{
lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; uint8_t v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; 
v___x_2470_ = lean_box(1);
v___x_2471_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__20));
v___x_2472_ = l_Lean_Name_reprPrec(v_binderName_2463_, v___x_2467_);
v___x_2473_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2473_, 0, v___x_2471_);
lean_ctor_set(v___x_2473_, 1, v___x_2472_);
v___x_2474_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2474_, 0, v___x_2473_);
lean_ctor_set(v___x_2474_, 1, v___x_2470_);
v___x_2475_ = l_Lean_instReprExpr_repr(v_binderType_2464_, v___x_2467_);
v___x_2476_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2476_, 0, v___x_2474_);
lean_ctor_set(v___x_2476_, 1, v___x_2475_);
v___x_2477_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2477_, 0, v___x_2476_);
lean_ctor_set(v___x_2477_, 1, v___x_2470_);
v___x_2478_ = l_Lean_instReprExpr_repr(v_body_2465_, v___x_2467_);
v___x_2479_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2479_, 0, v___x_2477_);
lean_ctor_set(v___x_2479_, 1, v___x_2478_);
v___x_2480_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2480_, 0, v___x_2479_);
lean_ctor_set(v___x_2480_, 1, v___x_2470_);
v___x_2481_ = l_Lean_instReprBinderInfo_repr(v_binderInfo_2466_, v___x_2467_);
v___x_2482_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2482_, 0, v___x_2480_);
lean_ctor_set(v___x_2482_, 1, v___x_2481_);
lean_inc(v___y_2469_);
v___x_2483_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2483_, 0, v___y_2469_);
lean_ctor_set(v___x_2483_, 1, v___x_2482_);
v___x_2484_ = 0;
v___x_2485_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2485_, 0, v___x_2483_);
lean_ctor_set_uint8(v___x_2485_, sizeof(void*)*1, v___x_2484_);
v___x_2486_ = l_Repr_addAppParen(v___x_2485_, v_prec_2363_);
return v___x_2486_;
}
}
case 7:
{
lean_object* v_binderName_2490_; lean_object* v_binderType_2491_; lean_object* v_body_2492_; uint8_t v_binderInfo_2493_; lean_object* v___x_2494_; lean_object* v___y_2496_; uint8_t v___x_2514_; 
v_binderName_2490_ = lean_ctor_get(v_x_2362_, 0);
lean_inc(v_binderName_2490_);
v_binderType_2491_ = lean_ctor_get(v_x_2362_, 1);
lean_inc_ref(v_binderType_2491_);
v_body_2492_ = lean_ctor_get(v_x_2362_, 2);
lean_inc_ref(v_body_2492_);
v_binderInfo_2493_ = lean_ctor_get_uint8(v_x_2362_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_2362_, 3);
v___x_2494_ = lean_unsigned_to_nat(1024u);
v___x_2514_ = lean_nat_dec_le(v___x_2494_, v_prec_2363_);
if (v___x_2514_ == 0)
{
lean_object* v___x_2515_; 
v___x_2515_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2496_ = v___x_2515_;
goto v___jp_2495_;
}
else
{
lean_object* v___x_2516_; 
v___x_2516_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2496_ = v___x_2516_;
goto v___jp_2495_;
}
v___jp_2495_:
{
lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; uint8_t v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; 
v___x_2497_ = lean_box(1);
v___x_2498_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__23));
v___x_2499_ = l_Lean_Name_reprPrec(v_binderName_2490_, v___x_2494_);
v___x_2500_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2500_, 0, v___x_2498_);
lean_ctor_set(v___x_2500_, 1, v___x_2499_);
v___x_2501_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2501_, 0, v___x_2500_);
lean_ctor_set(v___x_2501_, 1, v___x_2497_);
v___x_2502_ = l_Lean_instReprExpr_repr(v_binderType_2491_, v___x_2494_);
v___x_2503_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2503_, 0, v___x_2501_);
lean_ctor_set(v___x_2503_, 1, v___x_2502_);
v___x_2504_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2504_, 0, v___x_2503_);
lean_ctor_set(v___x_2504_, 1, v___x_2497_);
v___x_2505_ = l_Lean_instReprExpr_repr(v_body_2492_, v___x_2494_);
v___x_2506_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2506_, 0, v___x_2504_);
lean_ctor_set(v___x_2506_, 1, v___x_2505_);
v___x_2507_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2507_, 0, v___x_2506_);
lean_ctor_set(v___x_2507_, 1, v___x_2497_);
v___x_2508_ = l_Lean_instReprBinderInfo_repr(v_binderInfo_2493_, v___x_2494_);
v___x_2509_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2509_, 0, v___x_2507_);
lean_ctor_set(v___x_2509_, 1, v___x_2508_);
lean_inc(v___y_2496_);
v___x_2510_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2510_, 0, v___y_2496_);
lean_ctor_set(v___x_2510_, 1, v___x_2509_);
v___x_2511_ = 0;
v___x_2512_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2512_, 0, v___x_2510_);
lean_ctor_set_uint8(v___x_2512_, sizeof(void*)*1, v___x_2511_);
v___x_2513_ = l_Repr_addAppParen(v___x_2512_, v_prec_2363_);
return v___x_2513_;
}
}
case 8:
{
lean_object* v_declName_2517_; lean_object* v_type_2518_; lean_object* v_value_2519_; lean_object* v_body_2520_; uint8_t v_nondep_2521_; lean_object* v___x_2522_; lean_object* v___y_2524_; uint8_t v___x_2545_; 
v_declName_2517_ = lean_ctor_get(v_x_2362_, 0);
lean_inc(v_declName_2517_);
v_type_2518_ = lean_ctor_get(v_x_2362_, 1);
lean_inc_ref(v_type_2518_);
v_value_2519_ = lean_ctor_get(v_x_2362_, 2);
lean_inc_ref(v_value_2519_);
v_body_2520_ = lean_ctor_get(v_x_2362_, 3);
lean_inc_ref(v_body_2520_);
v_nondep_2521_ = lean_ctor_get_uint8(v_x_2362_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_x_2362_, 4);
v___x_2522_ = lean_unsigned_to_nat(1024u);
v___x_2545_ = lean_nat_dec_le(v___x_2522_, v_prec_2363_);
if (v___x_2545_ == 0)
{
lean_object* v___x_2546_; 
v___x_2546_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2524_ = v___x_2546_;
goto v___jp_2523_;
}
else
{
lean_object* v___x_2547_; 
v___x_2547_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2524_ = v___x_2547_;
goto v___jp_2523_;
}
v___jp_2523_:
{
lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; uint8_t v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; 
v___x_2525_ = lean_box(1);
v___x_2526_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__26));
v___x_2527_ = l_Lean_Name_reprPrec(v_declName_2517_, v___x_2522_);
v___x_2528_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2528_, 0, v___x_2526_);
lean_ctor_set(v___x_2528_, 1, v___x_2527_);
v___x_2529_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2529_, 0, v___x_2528_);
lean_ctor_set(v___x_2529_, 1, v___x_2525_);
v___x_2530_ = l_Lean_instReprExpr_repr(v_type_2518_, v___x_2522_);
v___x_2531_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2531_, 0, v___x_2529_);
lean_ctor_set(v___x_2531_, 1, v___x_2530_);
v___x_2532_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2532_, 0, v___x_2531_);
lean_ctor_set(v___x_2532_, 1, v___x_2525_);
v___x_2533_ = l_Lean_instReprExpr_repr(v_value_2519_, v___x_2522_);
v___x_2534_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2534_, 0, v___x_2532_);
lean_ctor_set(v___x_2534_, 1, v___x_2533_);
v___x_2535_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2535_, 0, v___x_2534_);
lean_ctor_set(v___x_2535_, 1, v___x_2525_);
v___x_2536_ = l_Lean_instReprExpr_repr(v_body_2520_, v___x_2522_);
v___x_2537_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2537_, 0, v___x_2535_);
lean_ctor_set(v___x_2537_, 1, v___x_2536_);
v___x_2538_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2538_, 0, v___x_2537_);
lean_ctor_set(v___x_2538_, 1, v___x_2525_);
v___x_2539_ = l_Bool_repr___redArg(v_nondep_2521_);
v___x_2540_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2540_, 0, v___x_2538_);
lean_ctor_set(v___x_2540_, 1, v___x_2539_);
lean_inc(v___y_2524_);
v___x_2541_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2541_, 0, v___y_2524_);
lean_ctor_set(v___x_2541_, 1, v___x_2540_);
v___x_2542_ = 0;
v___x_2543_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2543_, 0, v___x_2541_);
lean_ctor_set_uint8(v___x_2543_, sizeof(void*)*1, v___x_2542_);
v___x_2544_ = l_Repr_addAppParen(v___x_2543_, v_prec_2363_);
return v___x_2544_;
}
}
case 9:
{
lean_object* v_a_2548_; lean_object* v___y_2550_; lean_object* v___x_2559_; uint8_t v___x_2560_; 
v_a_2548_ = lean_ctor_get(v_x_2362_, 0);
lean_inc_ref(v_a_2548_);
lean_dec_ref_known(v_x_2362_, 1);
v___x_2559_ = lean_unsigned_to_nat(1024u);
v___x_2560_ = lean_nat_dec_le(v___x_2559_, v_prec_2363_);
if (v___x_2560_ == 0)
{
lean_object* v___x_2561_; 
v___x_2561_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2550_ = v___x_2561_;
goto v___jp_2549_;
}
else
{
lean_object* v___x_2562_; 
v___x_2562_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2550_ = v___x_2562_;
goto v___jp_2549_;
}
v___jp_2549_:
{
lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; uint8_t v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; 
v___x_2551_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__29));
v___x_2552_ = lean_unsigned_to_nat(1024u);
v___x_2553_ = l_Lean_instReprLiteral_repr(v_a_2548_, v___x_2552_);
v___x_2554_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2554_, 0, v___x_2551_);
lean_ctor_set(v___x_2554_, 1, v___x_2553_);
lean_inc(v___y_2550_);
v___x_2555_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2555_, 0, v___y_2550_);
lean_ctor_set(v___x_2555_, 1, v___x_2554_);
v___x_2556_ = 0;
v___x_2557_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2557_, 0, v___x_2555_);
lean_ctor_set_uint8(v___x_2557_, sizeof(void*)*1, v___x_2556_);
v___x_2558_ = l_Repr_addAppParen(v___x_2557_, v_prec_2363_);
return v___x_2558_;
}
}
case 10:
{
lean_object* v_data_2563_; lean_object* v_expr_2564_; lean_object* v___x_2565_; lean_object* v___y_2567_; uint8_t v___x_2579_; 
v_data_2563_ = lean_ctor_get(v_x_2362_, 0);
lean_inc(v_data_2563_);
v_expr_2564_ = lean_ctor_get(v_x_2362_, 1);
lean_inc_ref(v_expr_2564_);
lean_dec_ref_known(v_x_2362_, 2);
v___x_2565_ = lean_unsigned_to_nat(1024u);
v___x_2579_ = lean_nat_dec_le(v___x_2565_, v_prec_2363_);
if (v___x_2579_ == 0)
{
lean_object* v___x_2580_; 
v___x_2580_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2567_ = v___x_2580_;
goto v___jp_2566_;
}
else
{
lean_object* v___x_2581_; 
v___x_2581_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2567_ = v___x_2581_;
goto v___jp_2566_;
}
v___jp_2566_:
{
lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; uint8_t v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; 
v___x_2568_ = lean_box(1);
v___x_2569_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__32));
v___x_2570_ = l_Lean_instReprKVMap_repr___redArg(v_data_2563_);
v___x_2571_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2571_, 0, v___x_2569_);
lean_ctor_set(v___x_2571_, 1, v___x_2570_);
v___x_2572_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2572_, 0, v___x_2571_);
lean_ctor_set(v___x_2572_, 1, v___x_2568_);
v___x_2573_ = l_Lean_instReprExpr_repr(v_expr_2564_, v___x_2565_);
v___x_2574_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2574_, 0, v___x_2572_);
lean_ctor_set(v___x_2574_, 1, v___x_2573_);
lean_inc(v___y_2567_);
v___x_2575_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2575_, 0, v___y_2567_);
lean_ctor_set(v___x_2575_, 1, v___x_2574_);
v___x_2576_ = 0;
v___x_2577_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2577_, 0, v___x_2575_);
lean_ctor_set_uint8(v___x_2577_, sizeof(void*)*1, v___x_2576_);
v___x_2578_ = l_Repr_addAppParen(v___x_2577_, v_prec_2363_);
return v___x_2578_;
}
}
case 11:
{
lean_object* v_typeName_2582_; lean_object* v_idx_2583_; lean_object* v_struct_2584_; lean_object* v___x_2585_; lean_object* v___y_2587_; uint8_t v___x_2603_; 
v_typeName_2582_ = lean_ctor_get(v_x_2362_, 0);
lean_inc(v_typeName_2582_);
v_idx_2583_ = lean_ctor_get(v_x_2362_, 1);
lean_inc(v_idx_2583_);
v_struct_2584_ = lean_ctor_get(v_x_2362_, 2);
lean_inc_ref(v_struct_2584_);
lean_dec_ref_known(v_x_2362_, 3);
v___x_2585_ = lean_unsigned_to_nat(1024u);
v___x_2603_ = lean_nat_dec_le(v___x_2585_, v_prec_2363_);
if (v___x_2603_ == 0)
{
lean_object* v___x_2604_; 
v___x_2604_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2587_ = v___x_2604_;
goto v___jp_2586_;
}
else
{
lean_object* v___x_2605_; 
v___x_2605_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2587_ = v___x_2605_;
goto v___jp_2586_;
}
v___jp_2586_:
{
lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___x_2599_; uint8_t v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; 
v___x_2588_ = lean_box(1);
v___x_2589_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__35));
v___x_2590_ = l_Lean_Name_reprPrec(v_typeName_2582_, v___x_2585_);
v___x_2591_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2591_, 0, v___x_2589_);
lean_ctor_set(v___x_2591_, 1, v___x_2590_);
v___x_2592_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2592_, 0, v___x_2591_);
lean_ctor_set(v___x_2592_, 1, v___x_2588_);
v___x_2593_ = l_Nat_reprFast(v_idx_2583_);
lean_dec(v_idx_2583_);
v___x_2594_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2594_, 0, v___x_2593_);
v___x_2595_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2595_, 0, v___x_2592_);
lean_ctor_set(v___x_2595_, 1, v___x_2594_);
v___x_2596_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2596_, 0, v___x_2595_);
lean_ctor_set(v___x_2596_, 1, v___x_2588_);
v___x_2597_ = l_Lean_instReprExpr_repr(v_struct_2584_, v___x_2585_);
v___x_2598_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2598_, 0, v___x_2596_);
lean_ctor_set(v___x_2598_, 1, v___x_2597_);
lean_inc(v___y_2587_);
v___x_2599_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2599_, 0, v___y_2587_);
lean_ctor_set(v___x_2599_, 1, v___x_2598_);
v___x_2600_ = 0;
v___x_2601_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2601_, 0, v___x_2599_);
lean_ctor_set_uint8(v___x_2601_, sizeof(void*)*1, v___x_2600_);
v___x_2602_ = l_Repr_addAppParen(v___x_2601_, v_prec_2363_);
return v___x_2602_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprExpr_repr___boxed(lean_object* v_x_2606_, lean_object* v_prec_2607_){
_start:
{
lean_object* v_res_2608_; 
v_res_2608_ = l_Lean_instReprExpr_repr(v_x_2606_, v_prec_2607_);
lean_dec(v_prec_2607_);
return v_res_2608_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__1(lean_object* v_a_2609_){
_start:
{
lean_object* v___x_2610_; 
v___x_2610_ = lean_nat_to_int(v_a_2609_);
return v___x_2610_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0(lean_object* v_a_2611_, lean_object* v_n_2612_){
_start:
{
lean_object* v___x_2613_; 
v___x_2613_ = l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg(v_a_2611_);
return v___x_2613_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___boxed(lean_object* v_a_2614_, lean_object* v_n_2615_){
_start:
{
lean_object* v_res_2616_; 
v_res_2616_ = l_List_repr___at___00Lean_instReprExpr_repr_spec__0(v_a_2614_, v_n_2615_);
lean_dec(v_n_2615_);
return v_res_2616_;
}
}
static lean_object* _init_l_Lean_instInhabitedExpr___closed__2(void){
_start:
{
lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; 
v___x_2622_ = lean_box(0);
v___x_2623_ = ((lean_object*)(l_Lean_instInhabitedExpr___closed__1));
v___x_2624_ = l_Lean_Expr_const___override(v___x_2623_, v___x_2622_);
return v___x_2624_;
}
}
static lean_object* _init_l_Lean_instInhabitedExpr(void){
_start:
{
lean_object* v___x_2625_; 
v___x_2625_ = lean_obj_once(&l_Lean_instInhabitedExpr___closed__2, &l_Lean_instInhabitedExpr___closed__2_once, _init_l_Lean_instInhabitedExpr___closed__2);
return v___x_2625_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorName(lean_object* v_x_2638_){
_start:
{
switch(lean_ptr_tag(v_x_2638_))
{
case 0:
{
lean_object* v___x_2639_; 
v___x_2639_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__0));
return v___x_2639_;
}
case 1:
{
lean_object* v___x_2640_; 
v___x_2640_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__1));
return v___x_2640_;
}
case 2:
{
lean_object* v___x_2641_; 
v___x_2641_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__2));
return v___x_2641_;
}
case 3:
{
lean_object* v___x_2642_; 
v___x_2642_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__3));
return v___x_2642_;
}
case 4:
{
lean_object* v___x_2643_; 
v___x_2643_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__4));
return v___x_2643_;
}
case 5:
{
lean_object* v___x_2644_; 
v___x_2644_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__5));
return v___x_2644_;
}
case 6:
{
lean_object* v___x_2645_; 
v___x_2645_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__6));
return v___x_2645_;
}
case 7:
{
lean_object* v___x_2646_; 
v___x_2646_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__7));
return v___x_2646_;
}
case 8:
{
lean_object* v___x_2647_; 
v___x_2647_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__8));
return v___x_2647_;
}
case 9:
{
lean_object* v___x_2648_; 
v___x_2648_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__9));
return v___x_2648_;
}
case 10:
{
lean_object* v___x_2649_; 
v___x_2649_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__10));
return v___x_2649_;
}
case 11:
{
lean_object* v___x_2650_; 
v___x_2650_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__11));
return v___x_2650_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorName___boxed(lean_object* v_x_2651_){
_start:
{
lean_object* v_res_2652_; 
v_res_2652_ = l_Lean_Expr_ctorName(v_x_2651_);
lean_dec_ref(v_x_2651_);
return v_res_2652_;
}
}
LEAN_EXPORT uint64_t l_Lean_Expr_hash(lean_object* v_e_2653_){
_start:
{
uint64_t v___x_2654_; uint32_t v___x_2655_; uint64_t v___x_2656_; 
v___x_2654_ = lean_expr_data(v_e_2653_);
v___x_2655_ = lean_uint64_to_uint32(v___x_2654_);
v___x_2656_ = lean_uint32_to_uint64(v___x_2655_);
return v___x_2656_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hash___boxed(lean_object* v_e_2657_){
_start:
{
uint64_t v_res_2658_; lean_object* v_r_2659_; 
v_res_2658_ = l_Lean_Expr_hash(v_e_2657_);
lean_dec_ref(v_e_2657_);
v_r_2659_ = lean_box_uint64(v_res_2658_);
return v_r_2659_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasFVar(lean_object* v_e_2662_){
_start:
{
uint64_t v___x_2663_; uint8_t v___x_2664_; 
v___x_2663_ = lean_expr_data(v_e_2662_);
v___x_2664_ = l_Lean_Expr_Data_hasFVar(v___x_2663_);
return v___x_2664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasFVar___boxed(lean_object* v_e_2665_){
_start:
{
uint8_t v_res_2666_; lean_object* v_r_2667_; 
v_res_2666_ = l_Lean_Expr_hasFVar(v_e_2665_);
lean_dec_ref(v_e_2665_);
v_r_2667_ = lean_box(v_res_2666_);
return v_r_2667_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasExprMVar(lean_object* v_e_2668_){
_start:
{
uint64_t v___x_2669_; uint8_t v___x_2670_; 
v___x_2669_ = lean_expr_data(v_e_2668_);
v___x_2670_ = l_Lean_Expr_Data_hasExprMVar(v___x_2669_);
return v___x_2670_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasExprMVar___boxed(lean_object* v_e_2671_){
_start:
{
uint8_t v_res_2672_; lean_object* v_r_2673_; 
v_res_2672_ = l_Lean_Expr_hasExprMVar(v_e_2671_);
lean_dec_ref(v_e_2671_);
v_r_2673_ = lean_box(v_res_2672_);
return v_r_2673_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasLevelMVar(lean_object* v_e_2674_){
_start:
{
uint64_t v___x_2675_; uint8_t v___x_2676_; 
v___x_2675_ = lean_expr_data(v_e_2674_);
v___x_2676_ = l_Lean_Expr_Data_hasLevelMVar(v___x_2675_);
return v___x_2676_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelMVar___boxed(lean_object* v_e_2677_){
_start:
{
uint8_t v_res_2678_; lean_object* v_r_2679_; 
v_res_2678_ = l_Lean_Expr_hasLevelMVar(v_e_2677_);
lean_dec_ref(v_e_2677_);
v_r_2679_ = lean_box(v_res_2678_);
return v_r_2679_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasMVar(lean_object* v_e_2680_){
_start:
{
uint64_t v_d_2681_; uint8_t v___x_2682_; 
v_d_2681_ = lean_expr_data(v_e_2680_);
v___x_2682_ = l_Lean_Expr_Data_hasExprMVar(v_d_2681_);
if (v___x_2682_ == 0)
{
uint8_t v___x_2683_; 
v___x_2683_ = l_Lean_Expr_Data_hasLevelMVar(v_d_2681_);
return v___x_2683_;
}
else
{
return v___x_2682_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasMVar___boxed(lean_object* v_e_2684_){
_start:
{
uint8_t v_res_2685_; lean_object* v_r_2686_; 
v_res_2685_ = l_Lean_Expr_hasMVar(v_e_2684_);
lean_dec_ref(v_e_2684_);
v_r_2686_ = lean_box(v_res_2685_);
return v_r_2686_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasLevelParam(lean_object* v_e_2687_){
_start:
{
uint64_t v___x_2688_; uint8_t v___x_2689_; 
v___x_2688_ = lean_expr_data(v_e_2687_);
v___x_2689_ = l_Lean_Expr_Data_hasLevelParam(v___x_2688_);
return v___x_2689_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelParam___boxed(lean_object* v_e_2690_){
_start:
{
uint8_t v_res_2691_; lean_object* v_r_2692_; 
v_res_2691_ = l_Lean_Expr_hasLevelParam(v_e_2690_);
lean_dec_ref(v_e_2690_);
v_r_2692_ = lean_box(v_res_2691_);
return v_r_2692_;
}
}
LEAN_EXPORT uint32_t l_Lean_Expr_approxDepth(lean_object* v_e_2693_){
_start:
{
uint64_t v___x_2694_; uint8_t v___x_2695_; uint32_t v___x_2696_; 
v___x_2694_ = lean_expr_data(v_e_2693_);
v___x_2695_ = l_Lean_Expr_Data_approxDepth(v___x_2694_);
v___x_2696_ = lean_uint8_to_uint32(v___x_2695_);
return v___x_2696_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_approxDepth___boxed(lean_object* v_e_2697_){
_start:
{
uint32_t v_res_2698_; lean_object* v_r_2699_; 
v_res_2698_ = l_Lean_Expr_approxDepth(v_e_2697_);
lean_dec_ref(v_e_2697_);
v_r_2699_ = lean_box_uint32(v_res_2698_);
return v_r_2699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarRange(lean_object* v_e_2700_){
_start:
{
uint64_t v___x_2701_; uint32_t v___x_2702_; lean_object* v___x_2703_; 
v___x_2701_ = lean_expr_data(v_e_2700_);
v___x_2702_ = l_Lean_Expr_Data_looseBVarRange(v___x_2701_);
v___x_2703_ = lean_uint32_to_nat(v___x_2702_);
return v___x_2703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarRange___boxed(lean_object* v_e_2704_){
_start:
{
lean_object* v_res_2705_; 
v_res_2705_ = l_Lean_Expr_looseBVarRange(v_e_2704_);
lean_dec_ref(v_e_2704_);
return v_res_2705_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_binderInfo(lean_object* v_e_2706_){
_start:
{
switch(lean_ptr_tag(v_e_2706_))
{
case 7:
{
uint8_t v_binderInfo_2707_; 
v_binderInfo_2707_ = lean_ctor_get_uint8(v_e_2706_, sizeof(void*)*3 + 8);
return v_binderInfo_2707_;
}
case 6:
{
uint8_t v_binderInfo_2708_; 
v_binderInfo_2708_ = lean_ctor_get_uint8(v_e_2706_, sizeof(void*)*3 + 8);
return v_binderInfo_2708_;
}
default: 
{
uint8_t v___x_2709_; 
v___x_2709_ = 0;
return v___x_2709_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_binderInfo___boxed(lean_object* v_e_2710_){
_start:
{
uint8_t v_res_2711_; lean_object* v_r_2712_; 
v_res_2711_ = l_Lean_Expr_binderInfo(v_e_2710_);
lean_dec_ref(v_e_2710_);
v_r_2712_ = lean_box(v_res_2711_);
return v_r_2712_;
}
}
LEAN_EXPORT uint64_t lean_expr_hash(lean_object* v_a_2713_){
_start:
{
uint64_t v___x_2714_; 
v___x_2714_ = l_Lean_Expr_hash(v_a_2713_);
lean_dec_ref(v_a_2713_);
return v___x_2714_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hashEx___boxed(lean_object* v_a_2715_){
_start:
{
uint64_t v_res_2716_; lean_object* v_r_2717_; 
v_res_2716_ = lean_expr_hash(v_a_2715_);
v_r_2717_ = lean_box_uint64(v_res_2716_);
return v_r_2717_;
}
}
LEAN_EXPORT uint8_t lean_expr_has_fvar(lean_object* v_e_2718_){
_start:
{
uint8_t v___x_2719_; 
v___x_2719_ = l_Lean_Expr_hasFVar(v_e_2718_);
lean_dec_ref(v_e_2718_);
return v___x_2719_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasFVarEx___boxed(lean_object* v_e_2720_){
_start:
{
uint8_t v_res_2721_; lean_object* v_r_2722_; 
v_res_2721_ = lean_expr_has_fvar(v_e_2720_);
v_r_2722_ = lean_box(v_res_2721_);
return v_r_2722_;
}
}
LEAN_EXPORT uint8_t lean_expr_has_expr_mvar(lean_object* v_e_2723_){
_start:
{
uint8_t v___x_2724_; 
v___x_2724_ = l_Lean_Expr_hasExprMVar(v_e_2723_);
lean_dec_ref(v_e_2723_);
return v___x_2724_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasExprMVarEx___boxed(lean_object* v_e_2725_){
_start:
{
uint8_t v_res_2726_; lean_object* v_r_2727_; 
v_res_2726_ = lean_expr_has_expr_mvar(v_e_2725_);
v_r_2727_ = lean_box(v_res_2726_);
return v_r_2727_;
}
}
LEAN_EXPORT uint8_t lean_expr_has_level_mvar(lean_object* v_e_2728_){
_start:
{
uint8_t v___x_2729_; 
v___x_2729_ = l_Lean_Expr_hasLevelMVar(v_e_2728_);
lean_dec_ref(v_e_2728_);
return v___x_2729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelMVarEx___boxed(lean_object* v_e_2730_){
_start:
{
uint8_t v_res_2731_; lean_object* v_r_2732_; 
v_res_2731_ = lean_expr_has_level_mvar(v_e_2730_);
v_r_2732_ = lean_box(v_res_2731_);
return v_r_2732_;
}
}
LEAN_EXPORT uint8_t lean_expr_has_level_param(lean_object* v_e_2733_){
_start:
{
uint8_t v___x_2734_; 
v___x_2734_ = l_Lean_Expr_hasLevelParam(v_e_2733_);
lean_dec_ref(v_e_2733_);
return v___x_2734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelParamEx___boxed(lean_object* v_e_2735_){
_start:
{
uint8_t v_res_2736_; lean_object* v_r_2737_; 
v_res_2736_ = lean_expr_has_level_param(v_e_2735_);
v_r_2737_ = lean_box(v_res_2736_);
return v_r_2737_;
}
}
LEAN_EXPORT uint32_t lean_expr_loose_bvar_range(lean_object* v_e_2738_){
_start:
{
uint64_t v___x_2739_; uint32_t v___x_2740_; 
v___x_2739_ = lean_expr_data(v_e_2738_);
lean_dec_ref(v_e_2738_);
v___x_2740_ = l_Lean_Expr_Data_looseBVarRange(v___x_2739_);
return v___x_2740_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarRangeEx___boxed(lean_object* v_e_2741_){
_start:
{
uint32_t v_res_2742_; lean_object* v_r_2743_; 
v_res_2742_ = lean_expr_loose_bvar_range(v_e_2741_);
v_r_2743_ = lean_box_uint32(v_res_2742_);
return v_r_2743_;
}
}
LEAN_EXPORT uint8_t lean_expr_binder_info(lean_object* v_e_2744_){
_start:
{
uint8_t v___x_2745_; 
v___x_2745_ = l_Lean_Expr_binderInfo(v_e_2744_);
lean_dec_ref(v_e_2744_);
return v___x_2745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_binderInfoEx___boxed(lean_object* v_e_2746_){
_start:
{
uint8_t v_res_2747_; lean_object* v_r_2748_; 
v_res_2747_ = lean_expr_binder_info(v_e_2746_);
v_r_2748_ = lean_box(v_res_2747_);
return v_r_2748_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkConst(lean_object* v_declName_2749_, lean_object* v_us_2750_){
_start:
{
lean_object* v___x_2751_; 
v___x_2751_ = l_Lean_Expr_const___override(v_declName_2749_, v_us_2750_);
return v___x_2751_;
}
}
static lean_object* _init_l_Lean_Literal_type___closed__2(void){
_start:
{
lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; 
v___x_2755_ = lean_box(0);
v___x_2756_ = ((lean_object*)(l_Lean_Literal_type___closed__1));
v___x_2757_ = l_Lean_Expr_const___override(v___x_2756_, v___x_2755_);
return v___x_2757_;
}
}
static lean_object* _init_l_Lean_Literal_type___closed__5(void){
_start:
{
lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; 
v___x_2761_ = lean_box(0);
v___x_2762_ = ((lean_object*)(l_Lean_Literal_type___closed__4));
v___x_2763_ = l_Lean_Expr_const___override(v___x_2762_, v___x_2761_);
return v___x_2763_;
}
}
static lean_object* _init_l_Lean_Literal_type___closed__8(void){
_start:
{
lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; 
v___x_2767_ = lean_box(0);
v___x_2768_ = ((lean_object*)(l_Lean_Literal_type___closed__7));
v___x_2769_ = l_Lean_Expr_const___override(v___x_2768_, v___x_2767_);
return v___x_2769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_type(lean_object* v_x_2770_){
_start:
{
switch(lean_ptr_tag(v_x_2770_))
{
case 0:
{
lean_object* v___x_2771_; 
v___x_2771_ = lean_obj_once(&l_Lean_Literal_type___closed__2, &l_Lean_Literal_type___closed__2_once, _init_l_Lean_Literal_type___closed__2);
return v___x_2771_;
}
case 1:
{
lean_object* v___x_2772_; 
v___x_2772_ = lean_obj_once(&l_Lean_Literal_type___closed__5, &l_Lean_Literal_type___closed__5_once, _init_l_Lean_Literal_type___closed__5);
return v___x_2772_;
}
case 2:
{
lean_object* v___x_2773_; 
v___x_2773_ = lean_obj_once(&l_Lean_Literal_type___closed__8, &l_Lean_Literal_type___closed__8_once, _init_l_Lean_Literal_type___closed__8);
return v___x_2773_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_type___boxed(lean_object* v_x_2774_){
_start:
{
lean_object* v_res_2775_; 
v_res_2775_ = l_Lean_Literal_type(v_x_2774_);
lean_dec_ref(v_x_2774_);
return v_res_2775_;
}
}
LEAN_EXPORT lean_object* lean_lit_type(lean_object* v_a_2776_){
_start:
{
lean_object* v___x_2777_; 
v___x_2777_ = l_Lean_Literal_type(v_a_2776_);
return v___x_2777_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_typeEx___boxed(lean_object* v_a_2778_){
_start:
{
lean_object* v_res_2779_; 
v_res_2779_ = lean_lit_type(v_a_2778_);
lean_dec_ref(v_a_2778_);
return v_res_2779_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkBVar(lean_object* v_idx_2780_){
_start:
{
lean_object* v___x_2781_; 
v___x_2781_ = l_Lean_Expr_bvar___override(v_idx_2780_);
return v___x_2781_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSort(lean_object* v_u_2782_){
_start:
{
lean_object* v___x_2783_; 
v___x_2783_ = l_Lean_Expr_sort___override(v_u_2782_);
return v___x_2783_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFVar(lean_object* v_fvarId_2784_){
_start:
{
lean_object* v___x_2785_; 
v___x_2785_ = l_Lean_Expr_fvar___override(v_fvarId_2784_);
return v___x_2785_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMVar(lean_object* v_mvarId_2786_){
_start:
{
lean_object* v___x_2787_; 
v___x_2787_ = l_Lean_Expr_mvar___override(v_mvarId_2786_);
return v___x_2787_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMData(lean_object* v_m_2788_, lean_object* v_e_2789_){
_start:
{
lean_object* v___x_2790_; 
v___x_2790_ = l_Lean_Expr_mdata___override(v_m_2788_, v_e_2789_);
return v___x_2790_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkProj(lean_object* v_structName_2791_, lean_object* v_idx_2792_, lean_object* v_struct_2793_){
_start:
{
lean_object* v___x_2794_; 
v___x_2794_ = l_Lean_Expr_proj___override(v_structName_2791_, v_idx_2792_, v_struct_2793_);
return v___x_2794_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp(lean_object* v_f_2795_, lean_object* v_a_2796_){
_start:
{
lean_object* v___x_2797_; 
v___x_2797_ = l_Lean_Expr_app___override(v_f_2795_, v_a_2796_);
return v___x_2797_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLambda(lean_object* v_x_2798_, uint8_t v_bi_2799_, lean_object* v_t_2800_, lean_object* v_b_2801_){
_start:
{
lean_object* v___x_2802_; 
v___x_2802_ = l_Lean_Expr_lam___override(v_x_2798_, v_t_2800_, v_b_2801_, v_bi_2799_);
return v___x_2802_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLambda___boxed(lean_object* v_x_2803_, lean_object* v_bi_2804_, lean_object* v_t_2805_, lean_object* v_b_2806_){
_start:
{
uint8_t v_bi_boxed_2807_; lean_object* v_res_2808_; 
v_bi_boxed_2807_ = lean_unbox(v_bi_2804_);
v_res_2808_ = l_Lean_mkLambda(v_x_2803_, v_bi_boxed_2807_, v_t_2805_, v_b_2806_);
return v_res_2808_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkForall(lean_object* v_x_2809_, uint8_t v_bi_2810_, lean_object* v_t_2811_, lean_object* v_b_2812_){
_start:
{
lean_object* v___x_2813_; 
v___x_2813_ = l_Lean_Expr_forallE___override(v_x_2809_, v_t_2811_, v_b_2812_, v_bi_2810_);
return v___x_2813_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkForall___boxed(lean_object* v_x_2814_, lean_object* v_bi_2815_, lean_object* v_t_2816_, lean_object* v_b_2817_){
_start:
{
uint8_t v_bi_boxed_2818_; lean_object* v_res_2819_; 
v_bi_boxed_2818_ = lean_unbox(v_bi_2815_);
v_res_2819_ = l_Lean_mkForall(v_x_2814_, v_bi_boxed_2818_, v_t_2816_, v_b_2817_);
return v_res_2819_;
}
}
static lean_object* _init_l_Lean_mkSimpleThunkType___closed__4(void){
_start:
{
lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; 
v___x_2826_ = lean_box(0);
v___x_2827_ = ((lean_object*)(l_Lean_mkSimpleThunkType___closed__3));
v___x_2828_ = l_Lean_Expr_const___override(v___x_2827_, v___x_2826_);
return v___x_2828_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSimpleThunkType(lean_object* v_type_2829_){
_start:
{
lean_object* v___x_2830_; uint8_t v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; 
v___x_2830_ = ((lean_object*)(l_Lean_mkSimpleThunkType___closed__1));
v___x_2831_ = 0;
v___x_2832_ = lean_obj_once(&l_Lean_mkSimpleThunkType___closed__4, &l_Lean_mkSimpleThunkType___closed__4_once, _init_l_Lean_mkSimpleThunkType___closed__4);
v___x_2833_ = l_Lean_Expr_forallE___override(v___x_2830_, v___x_2832_, v_type_2829_, v___x_2831_);
return v___x_2833_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSimpleThunk(lean_object* v_type_2834_){
_start:
{
lean_object* v___x_2835_; uint8_t v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; 
v___x_2835_ = ((lean_object*)(l_Lean_mkSimpleThunkType___closed__1));
v___x_2836_ = 0;
v___x_2837_ = lean_obj_once(&l_Lean_mkSimpleThunkType___closed__4, &l_Lean_mkSimpleThunkType___closed__4_once, _init_l_Lean_mkSimpleThunkType___closed__4);
v___x_2838_ = l_Lean_Expr_lam___override(v___x_2835_, v___x_2837_, v_type_2834_, v___x_2836_);
return v___x_2838_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLet(lean_object* v_x_2839_, lean_object* v_t_2840_, lean_object* v_v_2841_, lean_object* v_b_2842_, uint8_t v_nondep_2843_){
_start:
{
lean_object* v___x_2844_; 
v___x_2844_ = l_Lean_Expr_letE___override(v_x_2839_, v_t_2840_, v_v_2841_, v_b_2842_, v_nondep_2843_);
return v___x_2844_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLet___boxed(lean_object* v_x_2845_, lean_object* v_t_2846_, lean_object* v_v_2847_, lean_object* v_b_2848_, lean_object* v_nondep_2849_){
_start:
{
uint8_t v_nondep_boxed_2850_; lean_object* v_res_2851_; 
v_nondep_boxed_2850_ = lean_unbox(v_nondep_2849_);
v_res_2851_ = l_Lean_mkLet(v_x_2845_, v_t_2846_, v_v_2847_, v_b_2848_, v_nondep_boxed_2850_);
return v_res_2851_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkHave(lean_object* v_x_2852_, lean_object* v_t_2853_, lean_object* v_v_2854_, lean_object* v_b_2855_){
_start:
{
uint8_t v___x_2856_; lean_object* v___x_2857_; 
v___x_2856_ = 1;
v___x_2857_ = l_Lean_Expr_letE___override(v_x_2852_, v_t_2853_, v_v_2854_, v_b_2855_, v___x_2856_);
return v___x_2857_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppB(lean_object* v_f_2858_, lean_object* v_a_2859_, lean_object* v_b_2860_){
_start:
{
lean_object* v___x_2861_; lean_object* v___x_2862_; 
v___x_2861_ = l_Lean_Expr_app___override(v_f_2858_, v_a_2859_);
v___x_2862_ = l_Lean_Expr_app___override(v___x_2861_, v_b_2860_);
return v___x_2862_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp2(lean_object* v_f_2863_, lean_object* v_a_2864_, lean_object* v_b_2865_){
_start:
{
lean_object* v___x_2866_; 
v___x_2866_ = l_Lean_mkAppB(v_f_2863_, v_a_2864_, v_b_2865_);
return v___x_2866_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp3(lean_object* v_f_2867_, lean_object* v_a_2868_, lean_object* v_b_2869_, lean_object* v_c_2870_){
_start:
{
lean_object* v___x_2871_; lean_object* v___x_2872_; 
v___x_2871_ = l_Lean_mkAppB(v_f_2867_, v_a_2868_, v_b_2869_);
v___x_2872_ = l_Lean_Expr_app___override(v___x_2871_, v_c_2870_);
return v___x_2872_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp4(lean_object* v_f_2873_, lean_object* v_a_2874_, lean_object* v_b_2875_, lean_object* v_c_2876_, lean_object* v_d_2877_){
_start:
{
lean_object* v___x_2878_; lean_object* v___x_2879_; 
v___x_2878_ = l_Lean_mkAppB(v_f_2873_, v_a_2874_, v_b_2875_);
v___x_2879_ = l_Lean_mkAppB(v___x_2878_, v_c_2876_, v_d_2877_);
return v___x_2879_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp5(lean_object* v_f_2880_, lean_object* v_a_2881_, lean_object* v_b_2882_, lean_object* v_c_2883_, lean_object* v_d_2884_, lean_object* v_e_2885_){
_start:
{
lean_object* v___x_2886_; lean_object* v___x_2887_; 
v___x_2886_ = l_Lean_mkApp4(v_f_2880_, v_a_2881_, v_b_2882_, v_c_2883_, v_d_2884_);
v___x_2887_ = l_Lean_Expr_app___override(v___x_2886_, v_e_2885_);
return v___x_2887_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp6(lean_object* v_f_2888_, lean_object* v_a_2889_, lean_object* v_b_2890_, lean_object* v_c_2891_, lean_object* v_d_2892_, lean_object* v_e_u2081_2893_, lean_object* v_e_u2082_2894_){
_start:
{
lean_object* v___x_2895_; lean_object* v___x_2896_; 
v___x_2895_ = l_Lean_mkApp4(v_f_2888_, v_a_2889_, v_b_2890_, v_c_2891_, v_d_2892_);
v___x_2896_ = l_Lean_mkAppB(v___x_2895_, v_e_u2081_2893_, v_e_u2082_2894_);
return v___x_2896_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp7(lean_object* v_f_2897_, lean_object* v_a_2898_, lean_object* v_b_2899_, lean_object* v_c_2900_, lean_object* v_d_2901_, lean_object* v_e_u2081_2902_, lean_object* v_e_u2082_2903_, lean_object* v_e_u2083_2904_){
_start:
{
lean_object* v___x_2905_; lean_object* v___x_2906_; 
v___x_2905_ = l_Lean_mkApp4(v_f_2897_, v_a_2898_, v_b_2899_, v_c_2900_, v_d_2901_);
v___x_2906_ = l_Lean_mkApp3(v___x_2905_, v_e_u2081_2902_, v_e_u2082_2903_, v_e_u2083_2904_);
return v___x_2906_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp8(lean_object* v_f_2907_, lean_object* v_a_2908_, lean_object* v_b_2909_, lean_object* v_c_2910_, lean_object* v_d_2911_, lean_object* v_e_u2081_2912_, lean_object* v_e_u2082_2913_, lean_object* v_e_u2083_2914_, lean_object* v_e_u2084_2915_){
_start:
{
lean_object* v___x_2916_; lean_object* v___x_2917_; 
v___x_2916_ = l_Lean_mkApp4(v_f_2907_, v_a_2908_, v_b_2909_, v_c_2910_, v_d_2911_);
v___x_2917_ = l_Lean_mkApp4(v___x_2916_, v_e_u2081_2912_, v_e_u2082_2913_, v_e_u2083_2914_, v_e_u2084_2915_);
return v___x_2917_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp9(lean_object* v_f_2918_, lean_object* v_a_2919_, lean_object* v_b_2920_, lean_object* v_c_2921_, lean_object* v_d_2922_, lean_object* v_e_u2081_2923_, lean_object* v_e_u2082_2924_, lean_object* v_e_u2083_2925_, lean_object* v_e_u2084_2926_, lean_object* v_e_u2085_2927_){
_start:
{
lean_object* v___x_2928_; lean_object* v___x_2929_; 
v___x_2928_ = l_Lean_mkApp4(v_f_2918_, v_a_2919_, v_b_2920_, v_c_2921_, v_d_2922_);
v___x_2929_ = l_Lean_mkApp5(v___x_2928_, v_e_u2081_2923_, v_e_u2082_2924_, v_e_u2083_2925_, v_e_u2084_2926_, v_e_u2085_2927_);
return v___x_2929_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp10(lean_object* v_f_2930_, lean_object* v_a_2931_, lean_object* v_b_2932_, lean_object* v_c_2933_, lean_object* v_d_2934_, lean_object* v_e_u2081_2935_, lean_object* v_e_u2082_2936_, lean_object* v_e_u2083_2937_, lean_object* v_e_u2084_2938_, lean_object* v_e_u2085_2939_, lean_object* v_e_u2086_2940_){
_start:
{
lean_object* v___x_2941_; lean_object* v___x_2942_; 
v___x_2941_ = l_Lean_mkApp4(v_f_2930_, v_a_2931_, v_b_2932_, v_c_2933_, v_d_2934_);
v___x_2942_ = l_Lean_mkApp6(v___x_2941_, v_e_u2081_2935_, v_e_u2082_2936_, v_e_u2083_2937_, v_e_u2084_2938_, v_e_u2085_2939_, v_e_u2086_2940_);
return v___x_2942_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLit(lean_object* v_l_2943_){
_start:
{
lean_object* v___x_2944_; 
v___x_2944_ = l_Lean_Expr_lit___override(v_l_2943_);
return v___x_2944_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkRawNatLit(lean_object* v_n_2945_){
_start:
{
lean_object* v___x_2946_; lean_object* v___x_2947_; 
v___x_2946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2946_, 0, v_n_2945_);
v___x_2947_ = l_Lean_Expr_lit___override(v___x_2946_);
return v___x_2947_;
}
}
static lean_object* _init_l_Lean_mkInstOfNatNat___closed__2(void){
_start:
{
lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; 
v___x_2951_ = lean_box(0);
v___x_2952_ = ((lean_object*)(l_Lean_mkInstOfNatNat___closed__1));
v___x_2953_ = l_Lean_Expr_const___override(v___x_2952_, v___x_2951_);
return v___x_2953_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkInstOfNatNat(lean_object* v_n_2954_){
_start:
{
lean_object* v___x_2955_; lean_object* v___x_2956_; 
v___x_2955_ = lean_obj_once(&l_Lean_mkInstOfNatNat___closed__2, &l_Lean_mkInstOfNatNat___closed__2_once, _init_l_Lean_mkInstOfNatNat___closed__2);
v___x_2956_ = l_Lean_Expr_app___override(v___x_2955_, v_n_2954_);
return v___x_2956_;
}
}
static lean_object* _init_l_Lean_mkNatLitCore___closed__4(void){
_start:
{
lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; 
v___x_2965_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_2966_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__2));
v___x_2967_ = l_Lean_Expr_const___override(v___x_2966_, v___x_2965_);
return v___x_2967_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatLitCore(lean_object* v_n_2968_){
_start:
{
lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; 
v___x_2969_ = lean_obj_once(&l_Lean_mkNatLitCore___closed__4, &l_Lean_mkNatLitCore___closed__4_once, _init_l_Lean_mkNatLitCore___closed__4);
v___x_2970_ = lean_obj_once(&l_Lean_Literal_type___closed__2, &l_Lean_Literal_type___closed__2_once, _init_l_Lean_Literal_type___closed__2);
lean_inc_ref(v_n_2968_);
v___x_2971_ = l_Lean_mkInstOfNatNat(v_n_2968_);
v___x_2972_ = l_Lean_mkApp3(v___x_2969_, v___x_2970_, v_n_2968_, v___x_2971_);
return v___x_2972_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatLit(lean_object* v_n_2973_){
_start:
{
lean_object* v___x_2974_; lean_object* v___x_2975_; 
v___x_2974_ = l_Lean_mkRawNatLit(v_n_2973_);
v___x_2975_ = l_Lean_mkNatLitCore(v___x_2974_);
return v___x_2975_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkStrLit(lean_object* v_s_2976_){
_start:
{
lean_object* v___x_2977_; lean_object* v___x_2978_; 
v___x_2977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2977_, 0, v_s_2976_);
v___x_2978_ = l_Lean_Expr_lit___override(v___x_2977_);
return v___x_2978_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_bvar(lean_object* v_idx_2979_){
_start:
{
lean_object* v___x_2980_; 
v___x_2980_ = l_Lean_Expr_bvar___override(v_idx_2979_);
return v___x_2980_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_fvar(lean_object* v_fvarId_2981_){
_start:
{
lean_object* v___x_2982_; 
v___x_2982_ = l_Lean_Expr_fvar___override(v_fvarId_2981_);
return v___x_2982_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_sort(lean_object* v_u_2983_){
_start:
{
lean_object* v___x_2984_; 
v___x_2984_ = l_Lean_Expr_sort___override(v_u_2983_);
return v___x_2984_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_const(lean_object* v_c_2985_, lean_object* v_lvls_2986_){
_start:
{
lean_object* v___x_2987_; 
v___x_2987_ = l_Lean_Expr_const___override(v_c_2985_, v_lvls_2986_);
return v___x_2987_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_app(lean_object* v_f_2988_, lean_object* v_a_2989_){
_start:
{
lean_object* v___x_2990_; 
v___x_2990_ = l_Lean_Expr_app___override(v_f_2988_, v_a_2989_);
return v___x_2990_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_lambda(lean_object* v_n_2991_, lean_object* v_d_2992_, lean_object* v_b_2993_, uint8_t v_bi_2994_){
_start:
{
lean_object* v___x_2995_; 
v___x_2995_ = l_Lean_Expr_lam___override(v_n_2991_, v_d_2992_, v_b_2993_, v_bi_2994_);
return v___x_2995_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLambdaEx___boxed(lean_object* v_n_2996_, lean_object* v_d_2997_, lean_object* v_b_2998_, lean_object* v_bi_2999_){
_start:
{
uint8_t v_bi_boxed_3000_; lean_object* v_res_3001_; 
v_bi_boxed_3000_ = lean_unbox(v_bi_2999_);
v_res_3001_ = lean_expr_mk_lambda(v_n_2996_, v_d_2997_, v_b_2998_, v_bi_boxed_3000_);
return v_res_3001_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_forall(lean_object* v_n_3002_, lean_object* v_d_3003_, lean_object* v_b_3004_, uint8_t v_bi_3005_){
_start:
{
lean_object* v___x_3006_; 
v___x_3006_ = l_Lean_Expr_forallE___override(v_n_3002_, v_d_3003_, v_b_3004_, v_bi_3005_);
return v___x_3006_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkForallEx___boxed(lean_object* v_n_3007_, lean_object* v_d_3008_, lean_object* v_b_3009_, lean_object* v_bi_3010_){
_start:
{
uint8_t v_bi_boxed_3011_; lean_object* v_res_3012_; 
v_bi_boxed_3011_ = lean_unbox(v_bi_3010_);
v_res_3012_ = lean_expr_mk_forall(v_n_3007_, v_d_3008_, v_b_3009_, v_bi_boxed_3011_);
return v_res_3012_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_let(lean_object* v_n_3013_, lean_object* v_t_3014_, lean_object* v_v_3015_, lean_object* v_b_3016_, uint8_t v_nondep_3017_){
_start:
{
lean_object* v___x_3018_; 
v___x_3018_ = l_Lean_Expr_letE___override(v_n_3013_, v_t_3014_, v_v_3015_, v_b_3016_, v_nondep_3017_);
return v___x_3018_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLetEx___boxed(lean_object* v_n_3019_, lean_object* v_t_3020_, lean_object* v_v_3021_, lean_object* v_b_3022_, lean_object* v_nondep_3023_){
_start:
{
uint8_t v_nondep_boxed_3024_; lean_object* v_res_3025_; 
v_nondep_boxed_3024_ = lean_unbox(v_nondep_3023_);
v_res_3025_ = lean_expr_mk_let(v_n_3019_, v_t_3020_, v_v_3021_, v_b_3022_, v_nondep_boxed_3024_);
return v_res_3025_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_lit(lean_object* v_l_3026_){
_start:
{
lean_object* v___x_3027_; 
v___x_3027_ = l_Lean_Expr_lit___override(v_l_3026_);
return v___x_3027_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_mdata(lean_object* v_m_3028_, lean_object* v_e_3029_){
_start:
{
lean_object* v___x_3030_; 
v___x_3030_ = l_Lean_Expr_mdata___override(v_m_3028_, v_e_3029_);
return v___x_3030_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_proj(lean_object* v_structName_3031_, lean_object* v_idx_3032_, lean_object* v_struct_3033_){
_start:
{
lean_object* v___x_3034_; 
v___x_3034_ = l_Lean_Expr_proj___override(v_structName_3031_, v_idx_3032_, v_struct_3033_);
return v___x_3034_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0(lean_object* v_as_3035_, size_t v_i_3036_, size_t v_stop_3037_, lean_object* v_b_3038_){
_start:
{
uint8_t v___x_3039_; 
v___x_3039_ = lean_usize_dec_eq(v_i_3036_, v_stop_3037_);
if (v___x_3039_ == 0)
{
lean_object* v___x_3040_; lean_object* v___x_3041_; size_t v___x_3042_; size_t v___x_3043_; 
v___x_3040_ = lean_array_uget_borrowed(v_as_3035_, v_i_3036_);
lean_inc(v___x_3040_);
v___x_3041_ = l_Lean_Expr_app___override(v_b_3038_, v___x_3040_);
v___x_3042_ = ((size_t)1ULL);
v___x_3043_ = lean_usize_add(v_i_3036_, v___x_3042_);
v_i_3036_ = v___x_3043_;
v_b_3038_ = v___x_3041_;
goto _start;
}
else
{
return v_b_3038_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0___boxed(lean_object* v_as_3045_, lean_object* v_i_3046_, lean_object* v_stop_3047_, lean_object* v_b_3048_){
_start:
{
size_t v_i_boxed_3049_; size_t v_stop_boxed_3050_; lean_object* v_res_3051_; 
v_i_boxed_3049_ = lean_unbox_usize(v_i_3046_);
lean_dec(v_i_3046_);
v_stop_boxed_3050_ = lean_unbox_usize(v_stop_3047_);
lean_dec(v_stop_3047_);
v_res_3051_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0(v_as_3045_, v_i_boxed_3049_, v_stop_boxed_3050_, v_b_3048_);
lean_dec_ref(v_as_3045_);
return v_res_3051_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppN(lean_object* v_f_3052_, lean_object* v_args_3053_){
_start:
{
lean_object* v___x_3054_; lean_object* v___x_3055_; uint8_t v___x_3056_; 
v___x_3054_ = lean_unsigned_to_nat(0u);
v___x_3055_ = lean_array_get_size(v_args_3053_);
v___x_3056_ = lean_nat_dec_lt(v___x_3054_, v___x_3055_);
if (v___x_3056_ == 0)
{
return v_f_3052_;
}
else
{
size_t v___x_3057_; size_t v___x_3058_; lean_object* v___x_3059_; 
v___x_3057_ = ((size_t)0ULL);
v___x_3058_ = lean_usize_of_nat(v___x_3055_);
v___x_3059_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0(v_args_3053_, v___x_3057_, v___x_3058_, v_f_3052_);
return v___x_3059_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppN___boxed(lean_object* v_f_3060_, lean_object* v_args_3061_){
_start:
{
lean_object* v_res_3062_; 
v_res_3062_ = l_Lean_mkAppN(v_f_3060_, v_args_3061_);
lean_dec_ref(v_args_3061_);
return v_res_3062_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_mkAppRangeAux(lean_object* v_n_3063_, lean_object* v_args_3064_, lean_object* v_i_3065_, lean_object* v_e_3066_){
_start:
{
uint8_t v___x_3067_; 
v___x_3067_ = lean_nat_dec_lt(v_i_3065_, v_n_3063_);
if (v___x_3067_ == 0)
{
lean_dec(v_i_3065_);
return v_e_3066_;
}
else
{
lean_object* v___x_3068_; lean_object* v___x_3069_; lean_object* v___x_3070_; lean_object* v___x_3071_; lean_object* v___x_3072_; 
v___x_3068_ = l_Lean_instInhabitedExpr;
v___x_3069_ = lean_unsigned_to_nat(1u);
v___x_3070_ = lean_nat_add(v_i_3065_, v___x_3069_);
v___x_3071_ = lean_array_get_borrowed(v___x_3068_, v_args_3064_, v_i_3065_);
lean_dec(v_i_3065_);
lean_inc(v___x_3071_);
v___x_3072_ = l_Lean_Expr_app___override(v_e_3066_, v___x_3071_);
v_i_3065_ = v___x_3070_;
v_e_3066_ = v___x_3072_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_mkAppRangeAux___boxed(lean_object* v_n_3074_, lean_object* v_args_3075_, lean_object* v_i_3076_, lean_object* v_e_3077_){
_start:
{
lean_object* v_res_3078_; 
v_res_3078_ = l___private_Lean_Expr_0__Lean_mkAppRangeAux(v_n_3074_, v_args_3075_, v_i_3076_, v_e_3077_);
lean_dec_ref(v_args_3075_);
lean_dec(v_n_3074_);
return v_res_3078_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppRange(lean_object* v_f_3079_, lean_object* v_i_3080_, lean_object* v_j_3081_, lean_object* v_args_3082_){
_start:
{
lean_object* v___x_3083_; 
v___x_3083_ = l___private_Lean_Expr_0__Lean_mkAppRangeAux(v_j_3081_, v_args_3082_, v_i_3080_, v_f_3079_);
return v___x_3083_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppRange___boxed(lean_object* v_f_3084_, lean_object* v_i_3085_, lean_object* v_j_3086_, lean_object* v_args_3087_){
_start:
{
lean_object* v_res_3088_; 
v_res_3088_ = l_Lean_mkAppRange(v_f_3084_, v_i_3085_, v_j_3086_, v_args_3087_);
lean_dec_ref(v_args_3087_);
lean_dec(v_j_3086_);
return v_res_3088_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0(lean_object* v_as_3089_, size_t v_i_3090_, size_t v_stop_3091_, lean_object* v_b_3092_){
_start:
{
uint8_t v___x_3093_; 
v___x_3093_ = lean_usize_dec_eq(v_i_3090_, v_stop_3091_);
if (v___x_3093_ == 0)
{
size_t v___x_3094_; size_t v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; 
v___x_3094_ = ((size_t)1ULL);
v___x_3095_ = lean_usize_sub(v_i_3090_, v___x_3094_);
v___x_3096_ = lean_array_uget_borrowed(v_as_3089_, v___x_3095_);
lean_inc(v___x_3096_);
v___x_3097_ = l_Lean_Expr_app___override(v_b_3092_, v___x_3096_);
v_i_3090_ = v___x_3095_;
v_b_3092_ = v___x_3097_;
goto _start;
}
else
{
return v_b_3092_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0___boxed(lean_object* v_as_3099_, lean_object* v_i_3100_, lean_object* v_stop_3101_, lean_object* v_b_3102_){
_start:
{
size_t v_i_boxed_3103_; size_t v_stop_boxed_3104_; lean_object* v_res_3105_; 
v_i_boxed_3103_ = lean_unbox_usize(v_i_3100_);
lean_dec(v_i_3100_);
v_stop_boxed_3104_ = lean_unbox_usize(v_stop_3101_);
lean_dec(v_stop_3101_);
v_res_3105_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0(v_as_3099_, v_i_boxed_3103_, v_stop_boxed_3104_, v_b_3102_);
lean_dec_ref(v_as_3099_);
return v_res_3105_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppRev(lean_object* v_fn_3106_, lean_object* v_revArgs_3107_){
_start:
{
lean_object* v___x_3108_; lean_object* v___x_3109_; uint8_t v___x_3110_; 
v___x_3108_ = lean_array_get_size(v_revArgs_3107_);
v___x_3109_ = lean_unsigned_to_nat(0u);
v___x_3110_ = lean_nat_dec_lt(v___x_3109_, v___x_3108_);
if (v___x_3110_ == 0)
{
return v_fn_3106_;
}
else
{
size_t v___x_3111_; size_t v___x_3112_; lean_object* v___x_3113_; 
v___x_3111_ = lean_usize_of_nat(v___x_3108_);
v___x_3112_ = ((size_t)0ULL);
v___x_3113_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0(v_revArgs_3107_, v___x_3111_, v___x_3112_, v_fn_3106_);
return v___x_3113_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppRev___boxed(lean_object* v_fn_3114_, lean_object* v_revArgs_3115_){
_start:
{
lean_object* v_res_3116_; 
v_res_3116_ = l_Lean_mkAppRev(v_fn_3114_, v_revArgs_3115_);
lean_dec_ref(v_revArgs_3115_);
return v_res_3116_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_dbgToString___boxed(lean_object* v_e_3118_){
_start:
{
lean_object* v_res_3119_; 
v_res_3119_ = lean_expr_dbg_to_string(v_e_3118_);
lean_dec_ref(v_e_3118_);
return v_res_3119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_quickLt___boxed(lean_object* v_a_3122_, lean_object* v_b_3123_){
_start:
{
uint8_t v_res_3124_; lean_object* v_r_3125_; 
v_res_3124_ = lean_expr_quick_lt(v_a_3122_, v_b_3123_);
lean_dec_ref(v_b_3123_);
lean_dec_ref(v_a_3122_);
v_r_3125_ = lean_box(v_res_3124_);
return v_r_3125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lt___boxed(lean_object* v_a_3128_, lean_object* v_b_3129_){
_start:
{
uint8_t v_res_3130_; lean_object* v_r_3131_; 
v_res_3130_ = lean_expr_lt(v_a_3128_, v_b_3129_);
lean_dec_ref(v_b_3129_);
lean_dec_ref(v_a_3128_);
v_r_3131_ = lean_box(v_res_3130_);
return v_r_3131_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_quickComp(lean_object* v_a_3132_, lean_object* v_b_3133_){
_start:
{
uint8_t v___x_3134_; 
v___x_3134_ = lean_expr_quick_lt(v_a_3132_, v_b_3133_);
if (v___x_3134_ == 0)
{
uint8_t v___x_3135_; 
v___x_3135_ = lean_expr_quick_lt(v_b_3133_, v_a_3132_);
if (v___x_3135_ == 0)
{
uint8_t v___x_3136_; 
v___x_3136_ = 1;
return v___x_3136_;
}
else
{
uint8_t v___x_3137_; 
v___x_3137_ = 2;
return v___x_3137_;
}
}
else
{
uint8_t v___x_3138_; 
v___x_3138_ = 0;
return v___x_3138_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_quickComp___boxed(lean_object* v_a_3139_, lean_object* v_b_3140_){
_start:
{
uint8_t v_res_3141_; lean_object* v_r_3142_; 
v_res_3141_ = l_Lean_Expr_quickComp(v_a_3139_, v_b_3140_);
lean_dec_ref(v_b_3140_);
lean_dec_ref(v_a_3139_);
v_r_3142_ = lean_box(v_res_3141_);
return v_r_3142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_eqv___boxed(lean_object* v_a_3145_, lean_object* v_b_3146_){
_start:
{
uint8_t v_res_3147_; lean_object* v_r_3148_; 
v_res_3147_ = lean_expr_eqv(v_a_3145_, v_b_3146_);
lean_dec_ref(v_b_3146_);
lean_dec_ref(v_a_3145_);
v_r_3148_ = lean_box(v_res_3147_);
return v_r_3148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_equal___boxed(lean_object* v_a_3153_, lean_object* v_b_3154_){
_start:
{
uint8_t v_res_3155_; lean_object* v_r_3156_; 
v_res_3155_ = lean_expr_equal(v_a_3153_, v_b_3154_);
lean_dec_ref(v_b_3154_);
lean_dec_ref(v_a_3153_);
v_r_3156_ = lean_box(v_res_3155_);
return v_r_3156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_eqvBudgeted___boxed(lean_object* v_a_3161_, lean_object* v_b_3162_, lean_object* v_budget_3163_, lean_object* v_a_00___x40___internal___hyg_3164_){
_start:
{
size_t v_budget_boxed_3165_; uint8_t v_res_3166_; lean_object* v_r_3167_; 
v_budget_boxed_3165_ = lean_unbox_usize(v_budget_3163_);
lean_dec(v_budget_3163_);
v_res_3166_ = lean_expr_eqv_budgeted(v_a_3161_, v_b_3162_, v_budget_boxed_3165_);
lean_dec_ref(v_b_3162_);
lean_dec_ref(v_a_3161_);
v_r_3167_ = lean_box(v_res_3166_);
return v_r_3167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_equalBudgeted___boxed(lean_object* v_a_3172_, lean_object* v_b_3173_, lean_object* v_budget_3174_, lean_object* v_a_00___x40___internal___hyg_3175_){
_start:
{
size_t v_budget_boxed_3176_; uint8_t v_res_3177_; lean_object* v_r_3178_; 
v_budget_boxed_3176_ = lean_unbox_usize(v_budget_3174_);
lean_dec(v_budget_3174_);
v_res_3177_ = lean_expr_equal_budgeted(v_a_3172_, v_b_3173_, v_budget_boxed_3176_);
lean_dec_ref(v_b_3173_);
lean_dec_ref(v_a_3172_);
v_r_3178_ = lean_box(v_res_3177_);
return v_r_3178_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isSort(lean_object* v_x_3179_){
_start:
{
if (lean_ptr_tag(v_x_3179_) == 3)
{
uint8_t v___x_3180_; 
v___x_3180_ = 1;
return v___x_3180_;
}
else
{
uint8_t v___x_3181_; 
v___x_3181_ = 0;
return v___x_3181_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isSort___boxed(lean_object* v_x_3182_){
_start:
{
uint8_t v_res_3183_; lean_object* v_r_3184_; 
v_res_3183_ = l_Lean_Expr_isSort(v_x_3182_);
lean_dec_ref(v_x_3182_);
v_r_3184_ = lean_box(v_res_3183_);
return v_r_3184_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isType(lean_object* v_x_3185_){
_start:
{
if (lean_ptr_tag(v_x_3185_) == 3)
{
lean_object* v_u_3186_; 
v_u_3186_ = lean_ctor_get(v_x_3185_, 0);
if (lean_obj_tag(v_u_3186_) == 1)
{
uint8_t v___x_3187_; 
v___x_3187_ = 1;
return v___x_3187_;
}
else
{
uint8_t v___x_3188_; 
v___x_3188_ = 0;
return v___x_3188_;
}
}
else
{
uint8_t v___x_3189_; 
v___x_3189_ = 0;
return v___x_3189_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isType___boxed(lean_object* v_x_3190_){
_start:
{
uint8_t v_res_3191_; lean_object* v_r_3192_; 
v_res_3191_ = l_Lean_Expr_isType(v_x_3190_);
lean_dec_ref(v_x_3190_);
v_r_3192_ = lean_box(v_res_3191_);
return v_r_3192_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isType0(lean_object* v_x_3193_){
_start:
{
if (lean_ptr_tag(v_x_3193_) == 3)
{
lean_object* v_u_3194_; 
v_u_3194_ = lean_ctor_get(v_x_3193_, 0);
if (lean_obj_tag(v_u_3194_) == 1)
{
lean_object* v_a_3195_; 
v_a_3195_ = lean_ctor_get(v_u_3194_, 0);
if (lean_obj_tag(v_a_3195_) == 0)
{
uint8_t v___x_3196_; 
v___x_3196_ = 1;
return v___x_3196_;
}
else
{
uint8_t v___x_3197_; 
v___x_3197_ = 0;
return v___x_3197_;
}
}
else
{
uint8_t v___x_3198_; 
v___x_3198_ = 0;
return v___x_3198_;
}
}
else
{
uint8_t v___x_3199_; 
v___x_3199_ = 0;
return v___x_3199_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isType0___boxed(lean_object* v_x_3200_){
_start:
{
uint8_t v_res_3201_; lean_object* v_r_3202_; 
v_res_3201_ = l_Lean_Expr_isType0(v_x_3200_);
lean_dec_ref(v_x_3200_);
v_r_3202_ = lean_box(v_res_3201_);
return v_r_3202_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isProp(lean_object* v_x_3203_){
_start:
{
if (lean_ptr_tag(v_x_3203_) == 3)
{
lean_object* v_u_3204_; 
v_u_3204_ = lean_ctor_get(v_x_3203_, 0);
if (lean_obj_tag(v_u_3204_) == 0)
{
uint8_t v___x_3205_; 
v___x_3205_ = 1;
return v___x_3205_;
}
else
{
uint8_t v___x_3206_; 
v___x_3206_ = 0;
return v___x_3206_;
}
}
else
{
uint8_t v___x_3207_; 
v___x_3207_ = 0;
return v___x_3207_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isProp___boxed(lean_object* v_x_3208_){
_start:
{
uint8_t v_res_3209_; lean_object* v_r_3210_; 
v_res_3209_ = l_Lean_Expr_isProp(v_x_3208_);
lean_dec_ref(v_x_3208_);
v_r_3210_ = lean_box(v_res_3209_);
return v_r_3210_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isBVar(lean_object* v_x_3211_){
_start:
{
if (lean_ptr_tag(v_x_3211_) == 0)
{
uint8_t v___x_3212_; 
v___x_3212_ = 1;
return v___x_3212_;
}
else
{
uint8_t v___x_3213_; 
v___x_3213_ = 0;
return v___x_3213_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isBVar___boxed(lean_object* v_x_3214_){
_start:
{
uint8_t v_res_3215_; lean_object* v_r_3216_; 
v_res_3215_ = l_Lean_Expr_isBVar(v_x_3214_);
lean_dec_ref(v_x_3214_);
v_r_3216_ = lean_box(v_res_3215_);
return v_r_3216_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isMVar(lean_object* v_x_3217_){
_start:
{
if (lean_ptr_tag(v_x_3217_) == 2)
{
uint8_t v___x_3218_; 
v___x_3218_ = 1;
return v___x_3218_;
}
else
{
uint8_t v___x_3219_; 
v___x_3219_ = 0;
return v___x_3219_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isMVar___boxed(lean_object* v_x_3220_){
_start:
{
uint8_t v_res_3221_; lean_object* v_r_3222_; 
v_res_3221_ = l_Lean_Expr_isMVar(v_x_3220_);
lean_dec_ref(v_x_3220_);
v_r_3222_ = lean_box(v_res_3221_);
return v_r_3222_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isFVar(lean_object* v_x_3223_){
_start:
{
if (lean_ptr_tag(v_x_3223_) == 1)
{
uint8_t v___x_3224_; 
v___x_3224_ = 1;
return v___x_3224_;
}
else
{
uint8_t v___x_3225_; 
v___x_3225_ = 0;
return v___x_3225_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isFVar___boxed(lean_object* v_x_3226_){
_start:
{
uint8_t v_res_3227_; lean_object* v_r_3228_; 
v_res_3227_ = l_Lean_Expr_isFVar(v_x_3226_);
lean_dec_ref(v_x_3226_);
v_r_3228_ = lean_box(v_res_3227_);
return v_r_3228_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isApp(lean_object* v_x_3229_){
_start:
{
if (lean_ptr_tag(v_x_3229_) == 5)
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
LEAN_EXPORT lean_object* l_Lean_Expr_isApp___boxed(lean_object* v_x_3232_){
_start:
{
uint8_t v_res_3233_; lean_object* v_r_3234_; 
v_res_3233_ = l_Lean_Expr_isApp(v_x_3232_);
lean_dec_ref(v_x_3232_);
v_r_3234_ = lean_box(v_res_3233_);
return v_r_3234_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isProj(lean_object* v_x_3235_){
_start:
{
if (lean_ptr_tag(v_x_3235_) == 11)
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
LEAN_EXPORT lean_object* l_Lean_Expr_isProj___boxed(lean_object* v_x_3238_){
_start:
{
uint8_t v_res_3239_; lean_object* v_r_3240_; 
v_res_3239_ = l_Lean_Expr_isProj(v_x_3238_);
lean_dec_ref(v_x_3238_);
v_r_3240_ = lean_box(v_res_3239_);
return v_r_3240_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isConst(lean_object* v_x_3241_){
_start:
{
if (lean_ptr_tag(v_x_3241_) == 4)
{
uint8_t v___x_3242_; 
v___x_3242_ = 1;
return v___x_3242_;
}
else
{
uint8_t v___x_3243_; 
v___x_3243_ = 0;
return v___x_3243_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isConst___boxed(lean_object* v_x_3244_){
_start:
{
uint8_t v_res_3245_; lean_object* v_r_3246_; 
v_res_3245_ = l_Lean_Expr_isConst(v_x_3244_);
lean_dec_ref(v_x_3244_);
v_r_3246_ = lean_box(v_res_3245_);
return v_r_3246_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isConstOf(lean_object* v_x_3247_, lean_object* v_x_3248_){
_start:
{
if (lean_ptr_tag(v_x_3247_) == 4)
{
lean_object* v_declName_3249_; uint8_t v___x_3250_; 
v_declName_3249_ = lean_ctor_get(v_x_3247_, 0);
v___x_3250_ = lean_name_eq(v_declName_3249_, v_x_3248_);
return v___x_3250_;
}
else
{
uint8_t v___x_3251_; 
v___x_3251_ = 0;
return v___x_3251_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isConstOf___boxed(lean_object* v_x_3252_, lean_object* v_x_3253_){
_start:
{
uint8_t v_res_3254_; lean_object* v_r_3255_; 
v_res_3254_ = l_Lean_Expr_isConstOf(v_x_3252_, v_x_3253_);
lean_dec(v_x_3253_);
lean_dec_ref(v_x_3252_);
v_r_3255_ = lean_box(v_res_3254_);
return v_r_3255_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isFVarOf(lean_object* v_x_3256_, lean_object* v_x_3257_){
_start:
{
if (lean_ptr_tag(v_x_3256_) == 1)
{
lean_object* v_fvarId_3258_; uint8_t v___x_3259_; 
v_fvarId_3258_ = lean_ctor_get(v_x_3256_, 0);
v___x_3259_ = lean_name_eq(v_fvarId_3258_, v_x_3257_);
return v___x_3259_;
}
else
{
uint8_t v___x_3260_; 
v___x_3260_ = 0;
return v___x_3260_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isFVarOf___boxed(lean_object* v_x_3261_, lean_object* v_x_3262_){
_start:
{
uint8_t v_res_3263_; lean_object* v_r_3264_; 
v_res_3263_ = l_Lean_Expr_isFVarOf(v_x_3261_, v_x_3262_);
lean_dec(v_x_3262_);
lean_dec_ref(v_x_3261_);
v_r_3264_ = lean_box(v_res_3263_);
return v_r_3264_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isForall(lean_object* v_x_3265_){
_start:
{
if (lean_ptr_tag(v_x_3265_) == 7)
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
LEAN_EXPORT lean_object* l_Lean_Expr_isForall___boxed(lean_object* v_x_3268_){
_start:
{
uint8_t v_res_3269_; lean_object* v_r_3270_; 
v_res_3269_ = l_Lean_Expr_isForall(v_x_3268_);
lean_dec_ref(v_x_3268_);
v_r_3270_ = lean_box(v_res_3269_);
return v_r_3270_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isLambda(lean_object* v_x_3271_){
_start:
{
if (lean_ptr_tag(v_x_3271_) == 6)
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
LEAN_EXPORT lean_object* l_Lean_Expr_isLambda___boxed(lean_object* v_x_3274_){
_start:
{
uint8_t v_res_3275_; lean_object* v_r_3276_; 
v_res_3275_ = l_Lean_Expr_isLambda(v_x_3274_);
lean_dec_ref(v_x_3274_);
v_r_3276_ = lean_box(v_res_3275_);
return v_r_3276_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isBinding(lean_object* v_x_3277_){
_start:
{
switch(lean_ptr_tag(v_x_3277_))
{
case 6:
{
uint8_t v___x_3278_; 
v___x_3278_ = 1;
return v___x_3278_;
}
case 7:
{
uint8_t v___x_3279_; 
v___x_3279_ = 1;
return v___x_3279_;
}
default: 
{
uint8_t v___x_3280_; 
v___x_3280_ = 0;
return v___x_3280_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isBinding___boxed(lean_object* v_x_3281_){
_start:
{
uint8_t v_res_3282_; lean_object* v_r_3283_; 
v_res_3282_ = l_Lean_Expr_isBinding(v_x_3281_);
lean_dec_ref(v_x_3281_);
v_r_3283_ = lean_box(v_res_3282_);
return v_r_3283_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isLet(lean_object* v_x_3284_){
_start:
{
if (lean_ptr_tag(v_x_3284_) == 8)
{
uint8_t v___x_3285_; 
v___x_3285_ = 1;
return v___x_3285_;
}
else
{
uint8_t v___x_3286_; 
v___x_3286_ = 0;
return v___x_3286_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isLet___boxed(lean_object* v_x_3287_){
_start:
{
uint8_t v_res_3288_; lean_object* v_r_3289_; 
v_res_3288_ = l_Lean_Expr_isLet(v_x_3287_);
lean_dec_ref(v_x_3287_);
v_r_3289_ = lean_box(v_res_3288_);
return v_r_3289_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isHave(lean_object* v_x_3290_){
_start:
{
if (lean_ptr_tag(v_x_3290_) == 8)
{
uint8_t v_nondep_3291_; 
v_nondep_3291_ = lean_ctor_get_uint8(v_x_3290_, sizeof(void*)*4 + 8);
return v_nondep_3291_;
}
else
{
uint8_t v___x_3292_; 
v___x_3292_ = 0;
return v___x_3292_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isHave___boxed(lean_object* v_x_3293_){
_start:
{
uint8_t v_res_3294_; lean_object* v_r_3295_; 
v_res_3294_ = l_Lean_Expr_isHave(v_x_3293_);
lean_dec_ref(v_x_3293_);
v_r_3295_ = lean_box(v_res_3294_);
return v_r_3295_;
}
}
LEAN_EXPORT uint8_t lean_expr_is_have(lean_object* v_a_3296_){
_start:
{
uint8_t v___x_3297_; 
v___x_3297_ = l_Lean_Expr_isHave(v_a_3296_);
lean_dec_ref(v_a_3296_);
return v___x_3297_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isHaveEx___boxed(lean_object* v_a_3298_){
_start:
{
uint8_t v_res_3299_; lean_object* v_r_3300_; 
v_res_3299_ = lean_expr_is_have(v_a_3298_);
v_r_3300_ = lean_box(v_res_3299_);
return v_r_3300_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isMData(lean_object* v_x_3301_){
_start:
{
if (lean_ptr_tag(v_x_3301_) == 10)
{
uint8_t v___x_3302_; 
v___x_3302_ = 1;
return v___x_3302_;
}
else
{
uint8_t v___x_3303_; 
v___x_3303_ = 0;
return v___x_3303_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isMData___boxed(lean_object* v_x_3304_){
_start:
{
uint8_t v_res_3305_; lean_object* v_r_3306_; 
v_res_3305_ = l_Lean_Expr_isMData(v_x_3304_);
lean_dec_ref(v_x_3304_);
v_r_3306_ = lean_box(v_res_3305_);
return v_r_3306_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isLit(lean_object* v_x_3307_){
_start:
{
if (lean_ptr_tag(v_x_3307_) == 9)
{
uint8_t v___x_3308_; 
v___x_3308_ = 1;
return v___x_3308_;
}
else
{
uint8_t v___x_3309_; 
v___x_3309_ = 0;
return v___x_3309_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isLit___boxed(lean_object* v_x_3310_){
_start:
{
uint8_t v_res_3311_; lean_object* v_r_3312_; 
v_res_3311_ = l_Lean_Expr_isLit(v_x_3310_);
lean_dec_ref(v_x_3310_);
v_r_3312_ = lean_box(v_res_3311_);
return v_r_3312_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_appFn_x21_spec__0(lean_object* v_msg_3313_){
_start:
{
lean_object* v___x_3314_; lean_object* v___x_3315_; 
v___x_3314_ = l_Lean_instInhabitedExpr;
v___x_3315_ = lean_panic_fn_borrowed(v___x_3314_, v_msg_3313_);
return v___x_3315_;
}
}
static lean_object* _init_l_Lean_Expr_appFn_x21___closed__3(void){
_start:
{
lean_object* v___x_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; 
v___x_3319_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_3320_ = lean_unsigned_to_nat(15u);
v___x_3321_ = lean_unsigned_to_nat(984u);
v___x_3322_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__1));
v___x_3323_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3324_ = l_mkPanicMessageWithDecl(v___x_3323_, v___x_3322_, v___x_3321_, v___x_3320_, v___x_3319_);
return v___x_3324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21(lean_object* v_x_3325_){
_start:
{
if (lean_ptr_tag(v_x_3325_) == 5)
{
lean_object* v_fn_3326_; 
v_fn_3326_ = lean_ctor_get(v_x_3325_, 0);
lean_inc_ref(v_fn_3326_);
return v_fn_3326_;
}
else
{
lean_object* v___x_3327_; lean_object* v___x_3328_; 
v___x_3327_ = lean_obj_once(&l_Lean_Expr_appFn_x21___closed__3, &l_Lean_Expr_appFn_x21___closed__3_once, _init_l_Lean_Expr_appFn_x21___closed__3);
v___x_3328_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3327_);
return v___x_3328_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21___boxed(lean_object* v_x_3329_){
_start:
{
lean_object* v_res_3330_; 
v_res_3330_ = l_Lean_Expr_appFn_x21(v_x_3329_);
lean_dec_ref(v_x_3329_);
return v_res_3330_;
}
}
static lean_object* _init_l_Lean_Expr_appArg_x21___closed__1(void){
_start:
{
lean_object* v___x_3332_; lean_object* v___x_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; 
v___x_3332_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_3333_ = lean_unsigned_to_nat(15u);
v___x_3334_ = lean_unsigned_to_nat(988u);
v___x_3335_ = ((lean_object*)(l_Lean_Expr_appArg_x21___closed__0));
v___x_3336_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3337_ = l_mkPanicMessageWithDecl(v___x_3336_, v___x_3335_, v___x_3334_, v___x_3333_, v___x_3332_);
return v___x_3337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21(lean_object* v_x_3338_){
_start:
{
if (lean_ptr_tag(v_x_3338_) == 5)
{
lean_object* v_arg_3339_; 
v_arg_3339_ = lean_ctor_get(v_x_3338_, 1);
lean_inc_ref(v_arg_3339_);
return v_arg_3339_;
}
else
{
lean_object* v___x_3340_; lean_object* v___x_3341_; 
v___x_3340_ = lean_obj_once(&l_Lean_Expr_appArg_x21___closed__1, &l_Lean_Expr_appArg_x21___closed__1_once, _init_l_Lean_Expr_appArg_x21___closed__1);
v___x_3341_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3340_);
return v___x_3341_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21___boxed(lean_object* v_x_3342_){
_start:
{
lean_object* v_res_3343_; 
v_res_3343_ = l_Lean_Expr_appArg_x21(v_x_3342_);
lean_dec_ref(v_x_3342_);
return v_res_3343_;
}
}
static lean_object* _init_l_Lean_Expr_appFn_x21_x27___closed__1(void){
_start:
{
lean_object* v___x_3345_; lean_object* v___x_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; lean_object* v___x_3350_; 
v___x_3345_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_3346_ = lean_unsigned_to_nat(17u);
v___x_3347_ = lean_unsigned_to_nat(993u);
v___x_3348_ = ((lean_object*)(l_Lean_Expr_appFn_x21_x27___closed__0));
v___x_3349_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3350_ = l_mkPanicMessageWithDecl(v___x_3349_, v___x_3348_, v___x_3347_, v___x_3346_, v___x_3345_);
return v___x_3350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21_x27(lean_object* v_x_3351_){
_start:
{
switch(lean_ptr_tag(v_x_3351_))
{
case 10:
{
lean_object* v_expr_3352_; 
v_expr_3352_ = lean_ctor_get(v_x_3351_, 1);
v_x_3351_ = v_expr_3352_;
goto _start;
}
case 5:
{
lean_object* v_fn_3354_; 
v_fn_3354_ = lean_ctor_get(v_x_3351_, 0);
lean_inc_ref(v_fn_3354_);
return v_fn_3354_;
}
default: 
{
lean_object* v___x_3355_; lean_object* v___x_3356_; 
v___x_3355_ = lean_obj_once(&l_Lean_Expr_appFn_x21_x27___closed__1, &l_Lean_Expr_appFn_x21_x27___closed__1_once, _init_l_Lean_Expr_appFn_x21_x27___closed__1);
v___x_3356_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3355_);
return v___x_3356_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21_x27___boxed(lean_object* v_x_3357_){
_start:
{
lean_object* v_res_3358_; 
v_res_3358_ = l_Lean_Expr_appFn_x21_x27(v_x_3357_);
lean_dec_ref(v_x_3357_);
return v_res_3358_;
}
}
static lean_object* _init_l_Lean_Expr_appArg_x21_x27___closed__1(void){
_start:
{
lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; 
v___x_3360_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_3361_ = lean_unsigned_to_nat(17u);
v___x_3362_ = lean_unsigned_to_nat(998u);
v___x_3363_ = ((lean_object*)(l_Lean_Expr_appArg_x21_x27___closed__0));
v___x_3364_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3365_ = l_mkPanicMessageWithDecl(v___x_3364_, v___x_3363_, v___x_3362_, v___x_3361_, v___x_3360_);
return v___x_3365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21_x27(lean_object* v_x_3366_){
_start:
{
switch(lean_ptr_tag(v_x_3366_))
{
case 10:
{
lean_object* v_expr_3367_; 
v_expr_3367_ = lean_ctor_get(v_x_3366_, 1);
v_x_3366_ = v_expr_3367_;
goto _start;
}
case 5:
{
lean_object* v_arg_3369_; 
v_arg_3369_ = lean_ctor_get(v_x_3366_, 1);
lean_inc_ref(v_arg_3369_);
return v_arg_3369_;
}
default: 
{
lean_object* v___x_3370_; lean_object* v___x_3371_; 
v___x_3370_ = lean_obj_once(&l_Lean_Expr_appArg_x21_x27___closed__1, &l_Lean_Expr_appArg_x21_x27___closed__1_once, _init_l_Lean_Expr_appArg_x21_x27___closed__1);
v___x_3371_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3370_);
return v___x_3371_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21_x27___boxed(lean_object* v_x_3372_){
_start:
{
lean_object* v_res_3373_; 
v_res_3373_ = l_Lean_Expr_appArg_x21_x27(v_x_3372_);
lean_dec_ref(v_x_3372_);
return v_res_3373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg___redArg(lean_object* v_e_3374_){
_start:
{
lean_object* v_arg_3375_; 
v_arg_3375_ = lean_ctor_get(v_e_3374_, 1);
lean_inc_ref(v_arg_3375_);
return v_arg_3375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg___redArg___boxed(lean_object* v_e_3376_){
_start:
{
lean_object* v_res_3377_; 
v_res_3377_ = l_Lean_Expr_appArg___redArg(v_e_3376_);
lean_dec_ref(v_e_3376_);
return v_res_3377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg(lean_object* v_e_3378_, lean_object* v_h_3379_){
_start:
{
lean_object* v_arg_3380_; 
v_arg_3380_ = lean_ctor_get(v_e_3378_, 1);
lean_inc_ref(v_arg_3380_);
return v_arg_3380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg___boxed(lean_object* v_e_3381_, lean_object* v_h_3382_){
_start:
{
lean_object* v_res_3383_; 
v_res_3383_ = l_Lean_Expr_appArg(v_e_3381_, v_h_3382_);
lean_dec_ref(v_e_3381_);
return v_res_3383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn___redArg(lean_object* v_e_3384_){
_start:
{
lean_object* v_fn_3385_; 
v_fn_3385_ = lean_ctor_get(v_e_3384_, 0);
lean_inc_ref(v_fn_3385_);
return v_fn_3385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn___redArg___boxed(lean_object* v_e_3386_){
_start:
{
lean_object* v_res_3387_; 
v_res_3387_ = l_Lean_Expr_appFn___redArg(v_e_3386_);
lean_dec_ref(v_e_3386_);
return v_res_3387_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn(lean_object* v_e_3388_, lean_object* v_h_3389_){
_start:
{
lean_object* v_fn_3390_; 
v_fn_3390_ = lean_ctor_get(v_e_3388_, 0);
lean_inc_ref(v_fn_3390_);
return v_fn_3390_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn___boxed(lean_object* v_e_3391_, lean_object* v_h_3392_){
_start:
{
lean_object* v_res_3393_; 
v_res_3393_ = l_Lean_Expr_appFn(v_e_3391_, v_h_3392_);
lean_dec_ref(v_e_3391_);
return v_res_3393_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_sortLevel_x21_spec__0(lean_object* v_msg_3394_){
_start:
{
lean_object* v___x_3395_; lean_object* v___x_3396_; 
v___x_3395_ = lean_box(0);
v___x_3396_ = lean_panic_fn_borrowed(v___x_3395_, v_msg_3394_);
return v___x_3396_;
}
}
static lean_object* _init_l_Lean_Expr_sortLevel_x21___closed__2(void){
_start:
{
lean_object* v___x_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; 
v___x_3399_ = ((lean_object*)(l_Lean_Expr_sortLevel_x21___closed__1));
v___x_3400_ = lean_unsigned_to_nat(14u);
v___x_3401_ = lean_unsigned_to_nat(1010u);
v___x_3402_ = ((lean_object*)(l_Lean_Expr_sortLevel_x21___closed__0));
v___x_3403_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3404_ = l_mkPanicMessageWithDecl(v___x_3403_, v___x_3402_, v___x_3401_, v___x_3400_, v___x_3399_);
return v___x_3404_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sortLevel_x21(lean_object* v_x_3405_){
_start:
{
if (lean_ptr_tag(v_x_3405_) == 3)
{
lean_object* v_u_3406_; 
v_u_3406_ = lean_ctor_get(v_x_3405_, 0);
lean_inc(v_u_3406_);
return v_u_3406_;
}
else
{
lean_object* v___x_3407_; lean_object* v___x_3408_; 
v___x_3407_ = lean_obj_once(&l_Lean_Expr_sortLevel_x21___closed__2, &l_Lean_Expr_sortLevel_x21___closed__2_once, _init_l_Lean_Expr_sortLevel_x21___closed__2);
v___x_3408_ = l_panic___at___00Lean_Expr_sortLevel_x21_spec__0(v___x_3407_);
return v___x_3408_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sortLevel_x21___boxed(lean_object* v_x_3409_){
_start:
{
lean_object* v_res_3410_; 
v_res_3410_ = l_Lean_Expr_sortLevel_x21(v_x_3409_);
lean_dec_ref(v_x_3409_);
return v_res_3410_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_litValue_x21_spec__0(lean_object* v_msg_3411_){
_start:
{
lean_object* v___x_3412_; lean_object* v___x_3413_; 
v___x_3412_ = ((lean_object*)(l_Lean_instInhabitedLiteral_default));
v___x_3413_ = lean_panic_fn_borrowed(v___x_3412_, v_msg_3411_);
return v___x_3413_;
}
}
static lean_object* _init_l_Lean_Expr_litValue_x21___closed__2(void){
_start:
{
lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; 
v___x_3416_ = ((lean_object*)(l_Lean_Expr_litValue_x21___closed__1));
v___x_3417_ = lean_unsigned_to_nat(13u);
v___x_3418_ = lean_unsigned_to_nat(1014u);
v___x_3419_ = ((lean_object*)(l_Lean_Expr_litValue_x21___closed__0));
v___x_3420_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3421_ = l_mkPanicMessageWithDecl(v___x_3420_, v___x_3419_, v___x_3418_, v___x_3417_, v___x_3416_);
return v___x_3421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_litValue_x21(lean_object* v_x_3422_){
_start:
{
if (lean_ptr_tag(v_x_3422_) == 9)
{
lean_object* v_a_3423_; 
v_a_3423_ = lean_ctor_get(v_x_3422_, 0);
lean_inc_ref(v_a_3423_);
return v_a_3423_;
}
else
{
lean_object* v___x_3424_; lean_object* v___x_3425_; 
v___x_3424_ = lean_obj_once(&l_Lean_Expr_litValue_x21___closed__2, &l_Lean_Expr_litValue_x21___closed__2_once, _init_l_Lean_Expr_litValue_x21___closed__2);
v___x_3425_ = l_panic___at___00Lean_Expr_litValue_x21_spec__0(v___x_3424_);
return v___x_3425_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_litValue_x21___boxed(lean_object* v_x_3426_){
_start:
{
lean_object* v_res_3427_; 
v_res_3427_ = l_Lean_Expr_litValue_x21(v_x_3426_);
lean_dec_ref(v_x_3426_);
return v_res_3427_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isRawNatLit(lean_object* v_x_3428_){
_start:
{
if (lean_ptr_tag(v_x_3428_) == 9)
{
lean_object* v_a_3429_; 
v_a_3429_ = lean_ctor_get(v_x_3428_, 0);
if (lean_ptr_tag(v_a_3429_) == 0)
{
uint8_t v___x_3430_; 
v___x_3430_ = 1;
return v___x_3430_;
}
else
{
uint8_t v___x_3431_; 
v___x_3431_ = 0;
return v___x_3431_;
}
}
else
{
uint8_t v___x_3432_; 
v___x_3432_ = 0;
return v___x_3432_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isRawNatLit___boxed(lean_object* v_x_3433_){
_start:
{
uint8_t v_res_3434_; lean_object* v_r_3435_; 
v_res_3434_ = l_Lean_Expr_isRawNatLit(v_x_3433_);
lean_dec_ref(v_x_3433_);
v_r_3435_ = lean_box(v_res_3434_);
return v_r_3435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_rawNatLit_x3f(lean_object* v_x_3436_){
_start:
{
if (lean_ptr_tag(v_x_3436_) == 9)
{
lean_object* v_a_3437_; 
v_a_3437_ = lean_ctor_get(v_x_3436_, 0);
lean_inc_ref(v_a_3437_);
lean_dec_ref_known(v_x_3436_, 1);
if (lean_ptr_tag(v_a_3437_) == 0)
{
lean_object* v_val_3438_; lean_object* v___x_3440_; uint8_t v_isShared_3441_; uint8_t v_isSharedCheck_3445_; 
v_val_3438_ = lean_ctor_get(v_a_3437_, 0);
v_isSharedCheck_3445_ = !lean_is_exclusive(v_a_3437_);
if (v_isSharedCheck_3445_ == 0)
{
v___x_3440_ = v_a_3437_;
v_isShared_3441_ = v_isSharedCheck_3445_;
goto v_resetjp_3439_;
}
else
{
lean_inc(v_val_3438_);
lean_dec(v_a_3437_);
v___x_3440_ = lean_box(0);
v_isShared_3441_ = v_isSharedCheck_3445_;
goto v_resetjp_3439_;
}
v_resetjp_3439_:
{
lean_object* v___x_3443_; 
if (v_isShared_3441_ == 0)
{
lean_ctor_set_tag(v___x_3440_, 1);
v___x_3443_ = v___x_3440_;
goto v_reusejp_3442_;
}
else
{
lean_object* v_reuseFailAlloc_3444_; 
v_reuseFailAlloc_3444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3444_, 0, v_val_3438_);
v___x_3443_ = v_reuseFailAlloc_3444_;
goto v_reusejp_3442_;
}
v_reusejp_3442_:
{
return v___x_3443_;
}
}
}
else
{
lean_object* v___x_3446_; 
lean_dec_ref(v_a_3437_);
v___x_3446_ = lean_box(0);
return v___x_3446_;
}
}
else
{
lean_object* v___x_3447_; 
lean_dec_ref(v_x_3436_);
v___x_3447_ = lean_box(0);
return v___x_3447_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isStringLit(lean_object* v_x_3448_){
_start:
{
if (lean_ptr_tag(v_x_3448_) == 9)
{
lean_object* v_a_3449_; 
v_a_3449_ = lean_ctor_get(v_x_3448_, 0);
if (lean_ptr_tag(v_a_3449_) == 1)
{
uint8_t v___x_3450_; 
v___x_3450_ = 1;
return v___x_3450_;
}
else
{
uint8_t v___x_3451_; 
v___x_3451_ = 0;
return v___x_3451_;
}
}
else
{
uint8_t v___x_3452_; 
v___x_3452_ = 0;
return v___x_3452_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isStringLit___boxed(lean_object* v_x_3453_){
_start:
{
uint8_t v_res_3454_; lean_object* v_r_3455_; 
v_res_3454_ = l_Lean_Expr_isStringLit(v_x_3453_);
lean_dec_ref(v_x_3453_);
v_r_3455_ = lean_box(v_res_3454_);
return v_r_3455_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isByteArrayLit(lean_object* v_x_3456_){
_start:
{
if (lean_ptr_tag(v_x_3456_) == 9)
{
lean_object* v_a_3457_; 
v_a_3457_ = lean_ctor_get(v_x_3456_, 0);
if (lean_ptr_tag(v_a_3457_) == 2)
{
uint8_t v___x_3458_; 
v___x_3458_ = 1;
return v___x_3458_;
}
else
{
uint8_t v___x_3459_; 
v___x_3459_ = 0;
return v___x_3459_;
}
}
else
{
uint8_t v___x_3460_; 
v___x_3460_ = 0;
return v___x_3460_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isByteArrayLit___boxed(lean_object* v_x_3461_){
_start:
{
uint8_t v_res_3462_; lean_object* v_r_3463_; 
v_res_3462_ = l_Lean_Expr_isByteArrayLit(v_x_3461_);
lean_dec_ref(v_x_3461_);
v_r_3463_ = lean_box(v_res_3462_);
return v_r_3463_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isCharLit(lean_object* v_x_3468_){
_start:
{
if (lean_ptr_tag(v_x_3468_) == 5)
{
lean_object* v_fn_3469_; 
v_fn_3469_ = lean_ctor_get(v_x_3468_, 0);
if (lean_ptr_tag(v_fn_3469_) == 4)
{
lean_object* v_arg_3470_; lean_object* v_declName_3471_; lean_object* v___x_3472_; uint8_t v___x_3473_; 
v_arg_3470_ = lean_ctor_get(v_x_3468_, 1);
v_declName_3471_ = lean_ctor_get(v_fn_3469_, 0);
v___x_3472_ = ((lean_object*)(l_Lean_Expr_isCharLit___closed__1));
v___x_3473_ = lean_name_eq(v_declName_3471_, v___x_3472_);
if (v___x_3473_ == 0)
{
return v___x_3473_;
}
else
{
uint8_t v___x_3474_; 
v___x_3474_ = l_Lean_Expr_isRawNatLit(v_arg_3470_);
return v___x_3474_;
}
}
else
{
uint8_t v___x_3475_; 
v___x_3475_ = 0;
return v___x_3475_;
}
}
else
{
uint8_t v___x_3476_; 
v___x_3476_ = 0;
return v___x_3476_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isCharLit___boxed(lean_object* v_x_3477_){
_start:
{
uint8_t v_res_3478_; lean_object* v_r_3479_; 
v_res_3478_ = l_Lean_Expr_isCharLit(v_x_3477_);
lean_dec_ref(v_x_3477_);
v_r_3479_ = lean_box(v_res_3478_);
return v_r_3479_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_constName_x21_spec__0(lean_object* v_msg_3480_){
_start:
{
lean_object* v___x_3481_; lean_object* v___x_3482_; 
v___x_3481_ = lean_box(0);
v___x_3482_ = lean_panic_fn_borrowed(v___x_3481_, v_msg_3480_);
return v___x_3482_;
}
}
static lean_object* _init_l_Lean_Expr_constName_x21___closed__2(void){
_start:
{
lean_object* v___x_3485_; lean_object* v___x_3486_; lean_object* v___x_3487_; lean_object* v___x_3488_; lean_object* v___x_3489_; lean_object* v___x_3490_; 
v___x_3485_ = ((lean_object*)(l_Lean_Expr_constName_x21___closed__1));
v___x_3486_ = lean_unsigned_to_nat(17u);
v___x_3487_ = lean_unsigned_to_nat(1042u);
v___x_3488_ = ((lean_object*)(l_Lean_Expr_constName_x21___closed__0));
v___x_3489_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3490_ = l_mkPanicMessageWithDecl(v___x_3489_, v___x_3488_, v___x_3487_, v___x_3486_, v___x_3485_);
return v___x_3490_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x21(lean_object* v_x_3491_){
_start:
{
if (lean_ptr_tag(v_x_3491_) == 4)
{
lean_object* v_declName_3492_; 
v_declName_3492_ = lean_ctor_get(v_x_3491_, 0);
lean_inc(v_declName_3492_);
return v_declName_3492_;
}
else
{
lean_object* v___x_3493_; lean_object* v___x_3494_; 
v___x_3493_ = lean_obj_once(&l_Lean_Expr_constName_x21___closed__2, &l_Lean_Expr_constName_x21___closed__2_once, _init_l_Lean_Expr_constName_x21___closed__2);
v___x_3494_ = l_panic___at___00Lean_Expr_constName_x21_spec__0(v___x_3493_);
return v___x_3494_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x21___boxed(lean_object* v_x_3495_){
_start:
{
lean_object* v_res_3496_; 
v_res_3496_ = l_Lean_Expr_constName_x21(v_x_3495_);
lean_dec_ref(v_x_3495_);
return v_res_3496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x3f(lean_object* v_x_3497_){
_start:
{
if (lean_ptr_tag(v_x_3497_) == 4)
{
lean_object* v_declName_3498_; lean_object* v___x_3499_; 
v_declName_3498_ = lean_ctor_get(v_x_3497_, 0);
lean_inc(v_declName_3498_);
v___x_3499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3499_, 0, v_declName_3498_);
return v___x_3499_;
}
else
{
lean_object* v___x_3500_; 
v___x_3500_ = lean_box(0);
return v___x_3500_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x3f___boxed(lean_object* v_x_3501_){
_start:
{
lean_object* v_res_3502_; 
v_res_3502_ = l_Lean_Expr_constName_x3f(v_x_3501_);
lean_dec_ref(v_x_3501_);
return v_res_3502_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName(lean_object* v_e_3503_){
_start:
{
lean_object* v___x_3504_; 
v___x_3504_ = l_Lean_Expr_constName_x3f(v_e_3503_);
if (!lean_is_scalar(v___x_3504_))
{
lean_object* v_val_3506_; 
v_val_3506_ = lean_ctor_get(v___x_3504_, 0);
lean_inc(v_val_3506_);
lean_dec_ref_known(v___x_3504_, 1);
return v_val_3506_;
}
else
{
lean_object* v___x_3505_; 
v___x_3505_ = lean_box(0);
return v___x_3505_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName___boxed(lean_object* v_e_3507_){
_start:
{
lean_object* v_res_3508_; 
v_res_3508_ = l_Lean_Expr_constName(v_e_3507_);
lean_dec_ref(v_e_3507_);
return v_res_3508_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_constLevels_x21_spec__0(lean_object* v_msg_3509_){
_start:
{
lean_object* v___x_3510_; lean_object* v___x_3511_; 
v___x_3510_ = lean_box(0);
v___x_3511_ = lean_panic_fn_borrowed(v___x_3510_, v_msg_3509_);
return v___x_3511_;
}
}
static lean_object* _init_l_Lean_Expr_constLevels_x21___closed__1(void){
_start:
{
lean_object* v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3515_; lean_object* v___x_3516_; lean_object* v___x_3517_; lean_object* v___x_3518_; 
v___x_3513_ = ((lean_object*)(l_Lean_Expr_constName_x21___closed__1));
v___x_3514_ = lean_unsigned_to_nat(18u);
v___x_3515_ = lean_unsigned_to_nat(1062u);
v___x_3516_ = ((lean_object*)(l_Lean_Expr_constLevels_x21___closed__0));
v___x_3517_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3518_ = l_mkPanicMessageWithDecl(v___x_3517_, v___x_3516_, v___x_3515_, v___x_3514_, v___x_3513_);
return v___x_3518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constLevels_x21(lean_object* v_x_3519_){
_start:
{
if (lean_ptr_tag(v_x_3519_) == 4)
{
lean_object* v_us_3520_; 
v_us_3520_ = lean_ctor_get(v_x_3519_, 1);
lean_inc(v_us_3520_);
return v_us_3520_;
}
else
{
lean_object* v___x_3521_; lean_object* v___x_3522_; 
v___x_3521_ = lean_obj_once(&l_Lean_Expr_constLevels_x21___closed__1, &l_Lean_Expr_constLevels_x21___closed__1_once, _init_l_Lean_Expr_constLevels_x21___closed__1);
v___x_3522_ = l_panic___at___00Lean_Expr_constLevels_x21_spec__0(v___x_3521_);
return v___x_3522_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constLevels_x21___boxed(lean_object* v_x_3523_){
_start:
{
lean_object* v_res_3524_; 
v_res_3524_ = l_Lean_Expr_constLevels_x21(v_x_3523_);
lean_dec_ref(v_x_3523_);
return v_res_3524_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_bvarIdx_x21_spec__0(lean_object* v_msg_3525_){
_start:
{
lean_object* v___x_3526_; lean_object* v___x_3527_; 
v___x_3526_ = lean_unsigned_to_nat(0u);
v___x_3527_ = lean_panic_fn_borrowed(v___x_3526_, v_msg_3525_);
return v___x_3527_;
}
}
static lean_object* _init_l_Lean_Expr_bvarIdx_x21___closed__2(void){
_start:
{
lean_object* v___x_3530_; lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; lean_object* v___x_3534_; lean_object* v___x_3535_; 
v___x_3530_ = ((lean_object*)(l_Lean_Expr_bvarIdx_x21___closed__1));
v___x_3531_ = lean_unsigned_to_nat(16u);
v___x_3532_ = lean_unsigned_to_nat(1066u);
v___x_3533_ = ((lean_object*)(l_Lean_Expr_bvarIdx_x21___closed__0));
v___x_3534_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3535_ = l_mkPanicMessageWithDecl(v___x_3534_, v___x_3533_, v___x_3532_, v___x_3531_, v___x_3530_);
return v___x_3535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvarIdx_x21(lean_object* v_x_3536_){
_start:
{
if (lean_ptr_tag(v_x_3536_) == 0)
{
lean_object* v_deBruijnIndex_3537_; 
v_deBruijnIndex_3537_ = lean_ctor_get(v_x_3536_, 0);
lean_inc(v_deBruijnIndex_3537_);
return v_deBruijnIndex_3537_;
}
else
{
lean_object* v___x_3538_; lean_object* v___x_3539_; 
v___x_3538_ = lean_obj_once(&l_Lean_Expr_bvarIdx_x21___closed__2, &l_Lean_Expr_bvarIdx_x21___closed__2_once, _init_l_Lean_Expr_bvarIdx_x21___closed__2);
v___x_3539_ = l_panic___at___00Lean_Expr_bvarIdx_x21_spec__0(v___x_3538_);
return v___x_3539_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvarIdx_x21___boxed(lean_object* v_x_3540_){
_start:
{
lean_object* v_res_3541_; 
v_res_3541_ = l_Lean_Expr_bvarIdx_x21(v_x_3540_);
lean_dec_ref(v_x_3540_);
return v_res_3541_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_fvarId_x21_spec__0(lean_object* v_msg_3542_){
_start:
{
lean_object* v___x_3543_; lean_object* v___x_3544_; 
v___x_3543_ = lean_box(0);
v___x_3544_ = lean_panic_fn_borrowed(v___x_3543_, v_msg_3542_);
return v___x_3544_;
}
}
static lean_object* _init_l_Lean_Expr_fvarId_x21___closed__2(void){
_start:
{
lean_object* v___x_3547_; lean_object* v___x_3548_; lean_object* v___x_3549_; lean_object* v___x_3550_; lean_object* v___x_3551_; lean_object* v___x_3552_; 
v___x_3547_ = ((lean_object*)(l_Lean_Expr_fvarId_x21___closed__1));
v___x_3548_ = lean_unsigned_to_nat(14u);
v___x_3549_ = lean_unsigned_to_nat(1070u);
v___x_3550_ = ((lean_object*)(l_Lean_Expr_fvarId_x21___closed__0));
v___x_3551_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3552_ = l_mkPanicMessageWithDecl(v___x_3551_, v___x_3550_, v___x_3549_, v___x_3548_, v___x_3547_);
return v___x_3552_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x21(lean_object* v_x_3553_){
_start:
{
if (lean_ptr_tag(v_x_3553_) == 1)
{
lean_object* v_fvarId_3554_; 
v_fvarId_3554_ = lean_ctor_get(v_x_3553_, 0);
lean_inc(v_fvarId_3554_);
return v_fvarId_3554_;
}
else
{
lean_object* v___x_3555_; lean_object* v___x_3556_; 
v___x_3555_ = lean_obj_once(&l_Lean_Expr_fvarId_x21___closed__2, &l_Lean_Expr_fvarId_x21___closed__2_once, _init_l_Lean_Expr_fvarId_x21___closed__2);
v___x_3556_ = l_panic___at___00Lean_Expr_fvarId_x21_spec__0(v___x_3555_);
return v___x_3556_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x21___boxed(lean_object* v_x_3557_){
_start:
{
lean_object* v_res_3558_; 
v_res_3558_ = l_Lean_Expr_fvarId_x21(v_x_3557_);
lean_dec_ref(v_x_3557_);
return v_res_3558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x3f(lean_object* v_x_3559_){
_start:
{
if (lean_ptr_tag(v_x_3559_) == 1)
{
lean_object* v_fvarId_3560_; lean_object* v___x_3561_; 
v_fvarId_3560_ = lean_ctor_get(v_x_3559_, 0);
lean_inc(v_fvarId_3560_);
v___x_3561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3561_, 0, v_fvarId_3560_);
return v___x_3561_;
}
else
{
lean_object* v___x_3562_; 
v___x_3562_ = lean_box(0);
return v___x_3562_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x3f___boxed(lean_object* v_x_3563_){
_start:
{
lean_object* v_res_3564_; 
v_res_3564_ = l_Lean_Expr_fvarId_x3f(v_x_3563_);
lean_dec_ref(v_x_3563_);
return v_res_3564_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_mvarId_x21_spec__0(lean_object* v_msg_3565_){
_start:
{
lean_object* v___x_3566_; lean_object* v___x_3567_; 
v___x_3566_ = lean_box(0);
v___x_3567_ = lean_panic_fn_borrowed(v___x_3566_, v_msg_3565_);
return v___x_3567_;
}
}
static lean_object* _init_l_Lean_Expr_mvarId_x21___closed__2(void){
_start:
{
lean_object* v___x_3570_; lean_object* v___x_3571_; lean_object* v___x_3572_; lean_object* v___x_3573_; lean_object* v___x_3574_; lean_object* v___x_3575_; 
v___x_3570_ = ((lean_object*)(l_Lean_Expr_mvarId_x21___closed__1));
v___x_3571_ = lean_unsigned_to_nat(14u);
v___x_3572_ = lean_unsigned_to_nat(1078u);
v___x_3573_ = ((lean_object*)(l_Lean_Expr_mvarId_x21___closed__0));
v___x_3574_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3575_ = l_mkPanicMessageWithDecl(v___x_3574_, v___x_3573_, v___x_3572_, v___x_3571_, v___x_3570_);
return v___x_3575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvarId_x21(lean_object* v_x_3576_){
_start:
{
if (lean_ptr_tag(v_x_3576_) == 2)
{
lean_object* v_mvarId_3577_; 
v_mvarId_3577_ = lean_ctor_get(v_x_3576_, 0);
lean_inc(v_mvarId_3577_);
return v_mvarId_3577_;
}
else
{
lean_object* v___x_3578_; lean_object* v___x_3579_; 
v___x_3578_ = lean_obj_once(&l_Lean_Expr_mvarId_x21___closed__2, &l_Lean_Expr_mvarId_x21___closed__2_once, _init_l_Lean_Expr_mvarId_x21___closed__2);
v___x_3579_ = l_panic___at___00Lean_Expr_mvarId_x21_spec__0(v___x_3578_);
return v___x_3579_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvarId_x21___boxed(lean_object* v_x_3580_){
_start:
{
lean_object* v_res_3581_; 
v_res_3581_ = l_Lean_Expr_mvarId_x21(v_x_3580_);
lean_dec_ref(v_x_3580_);
return v_res_3581_;
}
}
static lean_object* _init_l_Lean_Expr_bindingName_x21___closed__2(void){
_start:
{
lean_object* v___x_3584_; lean_object* v___x_3585_; lean_object* v___x_3586_; lean_object* v___x_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; 
v___x_3584_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__1));
v___x_3585_ = lean_unsigned_to_nat(23u);
v___x_3586_ = lean_unsigned_to_nat(1083u);
v___x_3587_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__0));
v___x_3588_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3589_ = l_mkPanicMessageWithDecl(v___x_3588_, v___x_3587_, v___x_3586_, v___x_3585_, v___x_3584_);
return v___x_3589_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingName_x21(lean_object* v_x_3590_){
_start:
{
switch(lean_ptr_tag(v_x_3590_))
{
case 7:
{
lean_object* v_binderName_3591_; 
v_binderName_3591_ = lean_ctor_get(v_x_3590_, 0);
lean_inc(v_binderName_3591_);
return v_binderName_3591_;
}
case 6:
{
lean_object* v_binderName_3592_; 
v_binderName_3592_ = lean_ctor_get(v_x_3590_, 0);
lean_inc(v_binderName_3592_);
return v_binderName_3592_;
}
default: 
{
lean_object* v___x_3593_; lean_object* v___x_3594_; 
v___x_3593_ = lean_obj_once(&l_Lean_Expr_bindingName_x21___closed__2, &l_Lean_Expr_bindingName_x21___closed__2_once, _init_l_Lean_Expr_bindingName_x21___closed__2);
v___x_3594_ = l_panic___at___00Lean_Expr_constName_x21_spec__0(v___x_3593_);
return v___x_3594_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingName_x21___boxed(lean_object* v_x_3595_){
_start:
{
lean_object* v_res_3596_; 
v_res_3596_ = l_Lean_Expr_bindingName_x21(v_x_3595_);
lean_dec_ref(v_x_3595_);
return v_res_3596_;
}
}
static lean_object* _init_l_Lean_Expr_bindingDomain_x21___closed__1(void){
_start:
{
lean_object* v___x_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; lean_object* v___x_3603_; 
v___x_3598_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__1));
v___x_3599_ = lean_unsigned_to_nat(23u);
v___x_3600_ = lean_unsigned_to_nat(1088u);
v___x_3601_ = ((lean_object*)(l_Lean_Expr_bindingDomain_x21___closed__0));
v___x_3602_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3603_ = l_mkPanicMessageWithDecl(v___x_3602_, v___x_3601_, v___x_3600_, v___x_3599_, v___x_3598_);
return v___x_3603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingDomain_x21(lean_object* v_x_3604_){
_start:
{
switch(lean_ptr_tag(v_x_3604_))
{
case 7:
{
lean_object* v_binderType_3605_; 
v_binderType_3605_ = lean_ctor_get(v_x_3604_, 1);
lean_inc_ref(v_binderType_3605_);
return v_binderType_3605_;
}
case 6:
{
lean_object* v_binderType_3606_; 
v_binderType_3606_ = lean_ctor_get(v_x_3604_, 1);
lean_inc_ref(v_binderType_3606_);
return v_binderType_3606_;
}
default: 
{
lean_object* v___x_3607_; lean_object* v___x_3608_; 
v___x_3607_ = lean_obj_once(&l_Lean_Expr_bindingDomain_x21___closed__1, &l_Lean_Expr_bindingDomain_x21___closed__1_once, _init_l_Lean_Expr_bindingDomain_x21___closed__1);
v___x_3608_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3607_);
return v___x_3608_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingDomain_x21___boxed(lean_object* v_x_3609_){
_start:
{
lean_object* v_res_3610_; 
v_res_3610_ = l_Lean_Expr_bindingDomain_x21(v_x_3609_);
lean_dec_ref(v_x_3609_);
return v_res_3610_;
}
}
static lean_object* _init_l_Lean_Expr_bindingBody_x21___closed__1(void){
_start:
{
lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; 
v___x_3612_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__1));
v___x_3613_ = lean_unsigned_to_nat(23u);
v___x_3614_ = lean_unsigned_to_nat(1093u);
v___x_3615_ = ((lean_object*)(l_Lean_Expr_bindingBody_x21___closed__0));
v___x_3616_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3617_ = l_mkPanicMessageWithDecl(v___x_3616_, v___x_3615_, v___x_3614_, v___x_3613_, v___x_3612_);
return v___x_3617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingBody_x21(lean_object* v_x_3618_){
_start:
{
switch(lean_ptr_tag(v_x_3618_))
{
case 7:
{
lean_object* v_body_3619_; 
v_body_3619_ = lean_ctor_get(v_x_3618_, 2);
lean_inc_ref(v_body_3619_);
return v_body_3619_;
}
case 6:
{
lean_object* v_body_3620_; 
v_body_3620_ = lean_ctor_get(v_x_3618_, 2);
lean_inc_ref(v_body_3620_);
return v_body_3620_;
}
default: 
{
lean_object* v___x_3621_; lean_object* v___x_3622_; 
v___x_3621_ = lean_obj_once(&l_Lean_Expr_bindingBody_x21___closed__1, &l_Lean_Expr_bindingBody_x21___closed__1_once, _init_l_Lean_Expr_bindingBody_x21___closed__1);
v___x_3622_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3621_);
return v___x_3622_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingBody_x21___boxed(lean_object* v_x_3623_){
_start:
{
lean_object* v_res_3624_; 
v_res_3624_ = l_Lean_Expr_bindingBody_x21(v_x_3623_);
lean_dec_ref(v_x_3623_);
return v_res_3624_;
}
}
LEAN_EXPORT uint8_t l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0(lean_object* v_msg_3625_){
_start:
{
uint8_t v___x_3626_; lean_object* v___x_3627_; lean_object* v___x_3628_; uint8_t v___x_3629_; 
v___x_3626_ = 0;
v___x_3627_ = lean_box(v___x_3626_);
v___x_3628_ = lean_panic_fn_borrowed(v___x_3627_, v_msg_3625_);
lean_dec(v___x_3627_);
v___x_3629_ = lean_unbox(v___x_3628_);
lean_dec(v___x_3628_);
return v___x_3629_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0___boxed(lean_object* v_msg_3630_){
_start:
{
uint8_t v_res_3631_; lean_object* v_r_3632_; 
v_res_3631_ = l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0(v_msg_3630_);
v_r_3632_ = lean_box(v_res_3631_);
return v_r_3632_;
}
}
static lean_object* _init_l_Lean_Expr_bindingInfo_x21___closed__1(void){
_start:
{
lean_object* v___x_3634_; lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3639_; 
v___x_3634_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__1));
v___x_3635_ = lean_unsigned_to_nat(24u);
v___x_3636_ = lean_unsigned_to_nat(1098u);
v___x_3637_ = ((lean_object*)(l_Lean_Expr_bindingInfo_x21___closed__0));
v___x_3638_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3639_ = l_mkPanicMessageWithDecl(v___x_3638_, v___x_3637_, v___x_3636_, v___x_3635_, v___x_3634_);
return v___x_3639_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_bindingInfo_x21(lean_object* v_x_3640_){
_start:
{
switch(lean_ptr_tag(v_x_3640_))
{
case 7:
{
uint8_t v_binderInfo_3641_; 
v_binderInfo_3641_ = lean_ctor_get_uint8(v_x_3640_, sizeof(void*)*3 + 8);
return v_binderInfo_3641_;
}
case 6:
{
uint8_t v_binderInfo_3642_; 
v_binderInfo_3642_ = lean_ctor_get_uint8(v_x_3640_, sizeof(void*)*3 + 8);
return v_binderInfo_3642_;
}
default: 
{
lean_object* v___x_3643_; uint8_t v___x_3644_; 
v___x_3643_ = lean_obj_once(&l_Lean_Expr_bindingInfo_x21___closed__1, &l_Lean_Expr_bindingInfo_x21___closed__1_once, _init_l_Lean_Expr_bindingInfo_x21___closed__1);
v___x_3644_ = l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0(v___x_3643_);
return v___x_3644_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingInfo_x21___boxed(lean_object* v_x_3645_){
_start:
{
uint8_t v_res_3646_; lean_object* v_r_3647_; 
v_res_3646_ = l_Lean_Expr_bindingInfo_x21(v_x_3645_);
lean_dec_ref(v_x_3645_);
v_r_3647_ = lean_box(v_res_3646_);
return v_r_3647_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallName___redArg(lean_object* v_x_3648_){
_start:
{
lean_object* v_binderName_3649_; 
v_binderName_3649_ = lean_ctor_get(v_x_3648_, 0);
lean_inc(v_binderName_3649_);
return v_binderName_3649_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallName___redArg___boxed(lean_object* v_x_3650_){
_start:
{
lean_object* v_res_3651_; 
v_res_3651_ = l_Lean_Expr_forallName___redArg(v_x_3650_);
lean_dec_ref(v_x_3650_);
return v_res_3651_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallName(lean_object* v_x_3652_, lean_object* v_x_3653_){
_start:
{
lean_object* v_binderName_3654_; 
v_binderName_3654_ = lean_ctor_get(v_x_3652_, 0);
lean_inc(v_binderName_3654_);
return v_binderName_3654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallName___boxed(lean_object* v_x_3655_, lean_object* v_x_3656_){
_start:
{
lean_object* v_res_3657_; 
v_res_3657_ = l_Lean_Expr_forallName(v_x_3655_, v_x_3656_);
lean_dec_ref(v_x_3655_);
return v_res_3657_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain___redArg(lean_object* v_x_3658_){
_start:
{
lean_object* v_binderType_3659_; 
v_binderType_3659_ = lean_ctor_get(v_x_3658_, 1);
lean_inc_ref(v_binderType_3659_);
return v_binderType_3659_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain___redArg___boxed(lean_object* v_x_3660_){
_start:
{
lean_object* v_res_3661_; 
v_res_3661_ = l_Lean_Expr_forallDomain___redArg(v_x_3660_);
lean_dec_ref(v_x_3660_);
return v_res_3661_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain(lean_object* v_x_3662_, lean_object* v_x_3663_){
_start:
{
lean_object* v_binderType_3664_; 
v_binderType_3664_ = lean_ctor_get(v_x_3662_, 1);
lean_inc_ref(v_binderType_3664_);
return v_binderType_3664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain___boxed(lean_object* v_x_3665_, lean_object* v_x_3666_){
_start:
{
lean_object* v_res_3667_; 
v_res_3667_ = l_Lean_Expr_forallDomain(v_x_3665_, v_x_3666_);
lean_dec_ref(v_x_3665_);
return v_res_3667_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody___redArg(lean_object* v_x_3668_){
_start:
{
lean_object* v_body_3669_; 
v_body_3669_ = lean_ctor_get(v_x_3668_, 2);
lean_inc_ref(v_body_3669_);
return v_body_3669_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody___redArg___boxed(lean_object* v_x_3670_){
_start:
{
lean_object* v_res_3671_; 
v_res_3671_ = l_Lean_Expr_forallBody___redArg(v_x_3670_);
lean_dec_ref(v_x_3670_);
return v_res_3671_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody(lean_object* v_x_3672_, lean_object* v_x_3673_){
_start:
{
lean_object* v_body_3674_; 
v_body_3674_ = lean_ctor_get(v_x_3672_, 2);
lean_inc_ref(v_body_3674_);
return v_body_3674_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody___boxed(lean_object* v_x_3675_, lean_object* v_x_3676_){
_start:
{
lean_object* v_res_3677_; 
v_res_3677_ = l_Lean_Expr_forallBody(v_x_3675_, v_x_3676_);
lean_dec_ref(v_x_3675_);
return v_res_3677_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_forallInfo___redArg(lean_object* v_x_3678_){
_start:
{
uint8_t v_binderInfo_3679_; 
v_binderInfo_3679_ = lean_ctor_get_uint8(v_x_3678_, sizeof(void*)*3 + 8);
return v_binderInfo_3679_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallInfo___redArg___boxed(lean_object* v_x_3680_){
_start:
{
uint8_t v_res_3681_; lean_object* v_r_3682_; 
v_res_3681_ = l_Lean_Expr_forallInfo___redArg(v_x_3680_);
lean_dec_ref(v_x_3680_);
v_r_3682_ = lean_box(v_res_3681_);
return v_r_3682_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_forallInfo(lean_object* v_x_3683_, lean_object* v_x_3684_){
_start:
{
uint8_t v_binderInfo_3685_; 
v_binderInfo_3685_ = lean_ctor_get_uint8(v_x_3683_, sizeof(void*)*3 + 8);
return v_binderInfo_3685_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallInfo___boxed(lean_object* v_x_3686_, lean_object* v_x_3687_){
_start:
{
uint8_t v_res_3688_; lean_object* v_r_3689_; 
v_res_3688_ = l_Lean_Expr_forallInfo(v_x_3686_, v_x_3687_);
lean_dec_ref(v_x_3686_);
v_r_3689_ = lean_box(v_res_3688_);
return v_r_3689_;
}
}
static lean_object* _init_l_Lean_Expr_letName_x21___closed__2(void){
_start:
{
lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; 
v___x_3692_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3693_ = lean_unsigned_to_nat(17u);
v___x_3694_ = lean_unsigned_to_nat(1114u);
v___x_3695_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__0));
v___x_3696_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3697_ = l_mkPanicMessageWithDecl(v___x_3696_, v___x_3695_, v___x_3694_, v___x_3693_, v___x_3692_);
return v___x_3697_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letName_x21(lean_object* v_x_3698_){
_start:
{
if (lean_ptr_tag(v_x_3698_) == 8)
{
lean_object* v_declName_3699_; 
v_declName_3699_ = lean_ctor_get(v_x_3698_, 0);
lean_inc(v_declName_3699_);
return v_declName_3699_;
}
else
{
lean_object* v___x_3700_; lean_object* v___x_3701_; 
v___x_3700_ = lean_obj_once(&l_Lean_Expr_letName_x21___closed__2, &l_Lean_Expr_letName_x21___closed__2_once, _init_l_Lean_Expr_letName_x21___closed__2);
v___x_3701_ = l_panic___at___00Lean_Expr_constName_x21_spec__0(v___x_3700_);
return v___x_3701_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letName_x21___boxed(lean_object* v_x_3702_){
_start:
{
lean_object* v_res_3703_; 
v_res_3703_ = l_Lean_Expr_letName_x21(v_x_3702_);
lean_dec_ref(v_x_3702_);
return v_res_3703_;
}
}
static lean_object* _init_l_Lean_Expr_letType_x21___closed__1(void){
_start:
{
lean_object* v___x_3705_; lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; 
v___x_3705_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3706_ = lean_unsigned_to_nat(19u);
v___x_3707_ = lean_unsigned_to_nat(1118u);
v___x_3708_ = ((lean_object*)(l_Lean_Expr_letType_x21___closed__0));
v___x_3709_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3710_ = l_mkPanicMessageWithDecl(v___x_3709_, v___x_3708_, v___x_3707_, v___x_3706_, v___x_3705_);
return v___x_3710_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letType_x21(lean_object* v_x_3711_){
_start:
{
if (lean_ptr_tag(v_x_3711_) == 8)
{
lean_object* v_type_3712_; 
v_type_3712_ = lean_ctor_get(v_x_3711_, 1);
lean_inc_ref(v_type_3712_);
return v_type_3712_;
}
else
{
lean_object* v___x_3713_; lean_object* v___x_3714_; 
v___x_3713_ = lean_obj_once(&l_Lean_Expr_letType_x21___closed__1, &l_Lean_Expr_letType_x21___closed__1_once, _init_l_Lean_Expr_letType_x21___closed__1);
v___x_3714_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3713_);
return v___x_3714_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letType_x21___boxed(lean_object* v_x_3715_){
_start:
{
lean_object* v_res_3716_; 
v_res_3716_ = l_Lean_Expr_letType_x21(v_x_3715_);
lean_dec_ref(v_x_3715_);
return v_res_3716_;
}
}
static lean_object* _init_l_Lean_Expr_letValue_x21___closed__1(void){
_start:
{
lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; lean_object* v___x_3722_; lean_object* v___x_3723_; 
v___x_3718_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3719_ = lean_unsigned_to_nat(21u);
v___x_3720_ = lean_unsigned_to_nat(1122u);
v___x_3721_ = ((lean_object*)(l_Lean_Expr_letValue_x21___closed__0));
v___x_3722_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3723_ = l_mkPanicMessageWithDecl(v___x_3722_, v___x_3721_, v___x_3720_, v___x_3719_, v___x_3718_);
return v___x_3723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letValue_x21(lean_object* v_x_3724_){
_start:
{
if (lean_ptr_tag(v_x_3724_) == 8)
{
lean_object* v_value_3725_; 
v_value_3725_ = lean_ctor_get(v_x_3724_, 2);
lean_inc_ref(v_value_3725_);
return v_value_3725_;
}
else
{
lean_object* v___x_3726_; lean_object* v___x_3727_; 
v___x_3726_ = lean_obj_once(&l_Lean_Expr_letValue_x21___closed__1, &l_Lean_Expr_letValue_x21___closed__1_once, _init_l_Lean_Expr_letValue_x21___closed__1);
v___x_3727_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3726_);
return v___x_3727_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letValue_x21___boxed(lean_object* v_x_3728_){
_start:
{
lean_object* v_res_3729_; 
v_res_3729_ = l_Lean_Expr_letValue_x21(v_x_3728_);
lean_dec_ref(v_x_3728_);
return v_res_3729_;
}
}
static lean_object* _init_l_Lean_Expr_letBody_x21___closed__1(void){
_start:
{
lean_object* v___x_3731_; lean_object* v___x_3732_; lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; lean_object* v___x_3736_; 
v___x_3731_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3732_ = lean_unsigned_to_nat(23u);
v___x_3733_ = lean_unsigned_to_nat(1126u);
v___x_3734_ = ((lean_object*)(l_Lean_Expr_letBody_x21___closed__0));
v___x_3735_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3736_ = l_mkPanicMessageWithDecl(v___x_3735_, v___x_3734_, v___x_3733_, v___x_3732_, v___x_3731_);
return v___x_3736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letBody_x21(lean_object* v_x_3737_){
_start:
{
if (lean_ptr_tag(v_x_3737_) == 8)
{
lean_object* v_body_3738_; 
v_body_3738_ = lean_ctor_get(v_x_3737_, 3);
lean_inc_ref(v_body_3738_);
return v_body_3738_;
}
else
{
lean_object* v___x_3739_; lean_object* v___x_3740_; 
v___x_3739_ = lean_obj_once(&l_Lean_Expr_letBody_x21___closed__1, &l_Lean_Expr_letBody_x21___closed__1_once, _init_l_Lean_Expr_letBody_x21___closed__1);
v___x_3740_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3739_);
return v___x_3740_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letBody_x21___boxed(lean_object* v_x_3741_){
_start:
{
lean_object* v_res_3742_; 
v_res_3742_ = l_Lean_Expr_letBody_x21(v_x_3741_);
lean_dec_ref(v_x_3741_);
return v_res_3742_;
}
}
LEAN_EXPORT uint8_t l_panic___at___00Lean_Expr_letNondep_x21_spec__0(lean_object* v_msg_3743_){
_start:
{
uint8_t v___x_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; uint8_t v___x_3747_; 
v___x_3744_ = 0;
v___x_3745_ = lean_box(v___x_3744_);
v___x_3746_ = lean_panic_fn_borrowed(v___x_3745_, v_msg_3743_);
lean_dec(v___x_3745_);
v___x_3747_ = lean_unbox(v___x_3746_);
lean_dec(v___x_3746_);
return v___x_3747_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_letNondep_x21_spec__0___boxed(lean_object* v_msg_3748_){
_start:
{
uint8_t v_res_3749_; lean_object* v_r_3750_; 
v_res_3749_ = l_panic___at___00Lean_Expr_letNondep_x21_spec__0(v_msg_3748_);
v_r_3750_ = lean_box(v_res_3749_);
return v_r_3750_;
}
}
static lean_object* _init_l_Lean_Expr_letNondep_x21___closed__1(void){
_start:
{
lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; lean_object* v___x_3755_; lean_object* v___x_3756_; lean_object* v___x_3757_; 
v___x_3752_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3753_ = lean_unsigned_to_nat(27u);
v___x_3754_ = lean_unsigned_to_nat(1130u);
v___x_3755_ = ((lean_object*)(l_Lean_Expr_letNondep_x21___closed__0));
v___x_3756_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3757_ = l_mkPanicMessageWithDecl(v___x_3756_, v___x_3755_, v___x_3754_, v___x_3753_, v___x_3752_);
return v___x_3757_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_letNondep_x21(lean_object* v_x_3758_){
_start:
{
if (lean_ptr_tag(v_x_3758_) == 8)
{
uint8_t v_nondep_3759_; 
v_nondep_3759_ = lean_ctor_get_uint8(v_x_3758_, sizeof(void*)*4 + 8);
return v_nondep_3759_;
}
else
{
lean_object* v___x_3760_; uint8_t v___x_3761_; 
v___x_3760_ = lean_obj_once(&l_Lean_Expr_letNondep_x21___closed__1, &l_Lean_Expr_letNondep_x21___closed__1_once, _init_l_Lean_Expr_letNondep_x21___closed__1);
v___x_3761_ = l_panic___at___00Lean_Expr_letNondep_x21_spec__0(v___x_3760_);
return v___x_3761_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letNondep_x21___boxed(lean_object* v_x_3762_){
_start:
{
uint8_t v_res_3763_; lean_object* v_r_3764_; 
v_res_3763_ = l_Lean_Expr_letNondep_x21(v_x_3762_);
lean_dec_ref(v_x_3762_);
v_r_3764_ = lean_box(v_res_3763_);
return v_r_3764_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_consumeMData(lean_object* v_x_3765_){
_start:
{
if (lean_ptr_tag(v_x_3765_) == 10)
{
lean_object* v_expr_3766_; 
v_expr_3766_ = lean_ctor_get(v_x_3765_, 1);
v_x_3765_ = v_expr_3766_;
goto _start;
}
else
{
lean_inc_ref(v_x_3765_);
return v_x_3765_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_consumeMData___boxed(lean_object* v_x_3768_){
_start:
{
lean_object* v_res_3769_; 
v_res_3769_ = l_Lean_Expr_consumeMData(v_x_3768_);
lean_dec_ref(v_x_3768_);
return v_res_3769_;
}
}
static lean_object* _init_l_Lean_Expr_mdataExpr_x21___closed__2(void){
_start:
{
lean_object* v___x_3772_; lean_object* v___x_3773_; lean_object* v___x_3774_; lean_object* v___x_3775_; lean_object* v___x_3776_; lean_object* v___x_3777_; 
v___x_3772_ = ((lean_object*)(l_Lean_Expr_mdataExpr_x21___closed__1));
v___x_3773_ = lean_unsigned_to_nat(17u);
v___x_3774_ = lean_unsigned_to_nat(1138u);
v___x_3775_ = ((lean_object*)(l_Lean_Expr_mdataExpr_x21___closed__0));
v___x_3776_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3777_ = l_mkPanicMessageWithDecl(v___x_3776_, v___x_3775_, v___x_3774_, v___x_3773_, v___x_3772_);
return v___x_3777_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdataExpr_x21(lean_object* v_x_3778_){
_start:
{
if (lean_ptr_tag(v_x_3778_) == 10)
{
lean_object* v_expr_3779_; 
v_expr_3779_ = lean_ctor_get(v_x_3778_, 1);
lean_inc_ref(v_expr_3779_);
return v_expr_3779_;
}
else
{
lean_object* v___x_3780_; lean_object* v___x_3781_; 
v___x_3780_ = lean_obj_once(&l_Lean_Expr_mdataExpr_x21___closed__2, &l_Lean_Expr_mdataExpr_x21___closed__2_once, _init_l_Lean_Expr_mdataExpr_x21___closed__2);
v___x_3781_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3780_);
return v___x_3781_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdataExpr_x21___boxed(lean_object* v_x_3782_){
_start:
{
lean_object* v_res_3783_; 
v_res_3783_ = l_Lean_Expr_mdataExpr_x21(v_x_3782_);
lean_dec_ref(v_x_3782_);
return v_res_3783_;
}
}
static lean_object* _init_l_Lean_Expr_projExpr_x21___closed__2(void){
_start:
{
lean_object* v___x_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; 
v___x_3786_ = ((lean_object*)(l_Lean_Expr_projExpr_x21___closed__1));
v___x_3787_ = lean_unsigned_to_nat(18u);
v___x_3788_ = lean_unsigned_to_nat(1142u);
v___x_3789_ = ((lean_object*)(l_Lean_Expr_projExpr_x21___closed__0));
v___x_3790_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3791_ = l_mkPanicMessageWithDecl(v___x_3790_, v___x_3789_, v___x_3788_, v___x_3787_, v___x_3786_);
return v___x_3791_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_projExpr_x21(lean_object* v_x_3792_){
_start:
{
if (lean_ptr_tag(v_x_3792_) == 11)
{
lean_object* v_struct_3793_; 
v_struct_3793_ = lean_ctor_get(v_x_3792_, 2);
lean_inc_ref(v_struct_3793_);
return v_struct_3793_;
}
else
{
lean_object* v___x_3794_; lean_object* v___x_3795_; 
v___x_3794_ = lean_obj_once(&l_Lean_Expr_projExpr_x21___closed__2, &l_Lean_Expr_projExpr_x21___closed__2_once, _init_l_Lean_Expr_projExpr_x21___closed__2);
v___x_3795_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3794_);
return v___x_3795_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_projExpr_x21___boxed(lean_object* v_x_3796_){
_start:
{
lean_object* v_res_3797_; 
v_res_3797_ = l_Lean_Expr_projExpr_x21(v_x_3796_);
lean_dec_ref(v_x_3796_);
return v_res_3797_;
}
}
static lean_object* _init_l_Lean_Expr_projIdx_x21___closed__1(void){
_start:
{
lean_object* v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; lean_object* v___x_3802_; lean_object* v___x_3803_; lean_object* v___x_3804_; 
v___x_3799_ = ((lean_object*)(l_Lean_Expr_projExpr_x21___closed__1));
v___x_3800_ = lean_unsigned_to_nat(18u);
v___x_3801_ = lean_unsigned_to_nat(1146u);
v___x_3802_ = ((lean_object*)(l_Lean_Expr_projIdx_x21___closed__0));
v___x_3803_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3804_ = l_mkPanicMessageWithDecl(v___x_3803_, v___x_3802_, v___x_3801_, v___x_3800_, v___x_3799_);
return v___x_3804_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_projIdx_x21(lean_object* v_x_3805_){
_start:
{
if (lean_ptr_tag(v_x_3805_) == 11)
{
lean_object* v_idx_3806_; 
v_idx_3806_ = lean_ctor_get(v_x_3805_, 1);
lean_inc(v_idx_3806_);
return v_idx_3806_;
}
else
{
lean_object* v___x_3807_; lean_object* v___x_3808_; 
v___x_3807_ = lean_obj_once(&l_Lean_Expr_projIdx_x21___closed__1, &l_Lean_Expr_projIdx_x21___closed__1_once, _init_l_Lean_Expr_projIdx_x21___closed__1);
v___x_3808_ = l_panic___at___00Lean_Expr_bvarIdx_x21_spec__0(v___x_3807_);
return v___x_3808_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_projIdx_x21___boxed(lean_object* v_x_3809_){
_start:
{
lean_object* v_res_3810_; 
v_res_3810_ = l_Lean_Expr_projIdx_x21(v_x_3809_);
lean_dec_ref(v_x_3809_);
return v_res_3810_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBody(lean_object* v_x_3811_){
_start:
{
if (lean_ptr_tag(v_x_3811_) == 7)
{
lean_object* v_body_3812_; 
v_body_3812_ = lean_ctor_get(v_x_3811_, 2);
v_x_3811_ = v_body_3812_;
goto _start;
}
else
{
lean_inc_ref(v_x_3811_);
return v_x_3811_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBody___boxed(lean_object* v_x_3814_){
_start:
{
lean_object* v_res_3815_; 
v_res_3815_ = l_Lean_Expr_getForallBody(v_x_3814_);
lean_dec_ref(v_x_3814_);
return v_res_3815_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBodyMaxDepth(lean_object* v_x_3816_, lean_object* v_x_3817_){
_start:
{
lean_object* v_zero_3818_; uint8_t v_isZero_3819_; 
v_zero_3818_ = lean_unsigned_to_nat(0u);
v_isZero_3819_ = lean_nat_dec_eq(v_x_3816_, v_zero_3818_);
if (v_isZero_3819_ == 1)
{
lean_dec(v_x_3816_);
lean_inc_ref(v_x_3817_);
return v_x_3817_;
}
else
{
if (lean_ptr_tag(v_x_3817_) == 7)
{
lean_object* v_body_3820_; lean_object* v_one_3821_; lean_object* v_n_3822_; 
v_body_3820_ = lean_ctor_get(v_x_3817_, 2);
v_one_3821_ = lean_unsigned_to_nat(1u);
v_n_3822_ = lean_nat_sub(v_x_3816_, v_one_3821_);
lean_dec(v_x_3816_);
v_x_3816_ = v_n_3822_;
v_x_3817_ = v_body_3820_;
goto _start;
}
else
{
lean_dec(v_x_3816_);
lean_inc_ref(v_x_3817_);
return v_x_3817_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBodyMaxDepth___boxed(lean_object* v_x_3824_, lean_object* v_x_3825_){
_start:
{
lean_object* v_res_3826_; 
v_res_3826_ = l_Lean_Expr_getForallBodyMaxDepth(v_x_3824_, v_x_3825_);
lean_dec_ref(v_x_3825_);
return v_res_3826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBinderNames(lean_object* v_x_3827_){
_start:
{
if (lean_ptr_tag(v_x_3827_) == 7)
{
lean_object* v_binderName_3828_; lean_object* v_body_3829_; lean_object* v___x_3830_; lean_object* v___x_3831_; 
v_binderName_3828_ = lean_ctor_get(v_x_3827_, 0);
v_body_3829_ = lean_ctor_get(v_x_3827_, 2);
v___x_3830_ = l_Lean_Expr_getForallBinderNames(v_body_3829_);
lean_inc(v_binderName_3828_);
v___x_3831_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3831_, 0, v_binderName_3828_);
lean_ctor_set(v___x_3831_, 1, v___x_3830_);
return v___x_3831_;
}
else
{
lean_object* v___x_3832_; 
v___x_3832_ = lean_box(0);
return v___x_3832_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBinderNames___boxed(lean_object* v_x_3833_){
_start:
{
lean_object* v_res_3834_; 
v_res_3834_ = l_Lean_Expr_getForallBinderNames(v_x_3833_);
lean_dec_ref(v_x_3833_);
return v_res_3834_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadForalls(lean_object* v_x_3835_){
_start:
{
switch(lean_ptr_tag(v_x_3835_))
{
case 10:
{
lean_object* v_expr_3836_; 
v_expr_3836_ = lean_ctor_get(v_x_3835_, 1);
v_x_3835_ = v_expr_3836_;
goto _start;
}
case 7:
{
lean_object* v_body_3838_; lean_object* v___x_3839_; lean_object* v___x_3840_; lean_object* v___x_3841_; 
v_body_3838_ = lean_ctor_get(v_x_3835_, 2);
v___x_3839_ = l_Lean_Expr_getNumHeadForalls(v_body_3838_);
v___x_3840_ = lean_unsigned_to_nat(1u);
v___x_3841_ = lean_nat_add(v___x_3839_, v___x_3840_);
lean_dec(v___x_3839_);
return v___x_3841_;
}
default: 
{
lean_object* v___x_3842_; 
v___x_3842_ = lean_unsigned_to_nat(0u);
return v___x_3842_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadForalls___boxed(lean_object* v_x_3843_){
_start:
{
lean_object* v_res_3844_; 
v_res_3844_ = l_Lean_Expr_getNumHeadForalls(v_x_3843_);
lean_dec_ref(v_x_3843_);
return v_res_3844_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn(lean_object* v_x_3845_){
_start:
{
if (lean_ptr_tag(v_x_3845_) == 5)
{
lean_object* v_fn_3846_; 
v_fn_3846_ = lean_ctor_get(v_x_3845_, 0);
v_x_3845_ = v_fn_3846_;
goto _start;
}
else
{
lean_inc_ref(v_x_3845_);
return v_x_3845_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn___boxed(lean_object* v_x_3848_){
_start:
{
lean_object* v_res_3849_; 
v_res_3849_ = l_Lean_Expr_getAppFn(v_x_3848_);
lean_dec_ref(v_x_3848_);
return v_res_3849_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn_x27(lean_object* v_x_3850_){
_start:
{
switch(lean_ptr_tag(v_x_3850_))
{
case 5:
{
lean_object* v_fn_3851_; 
v_fn_3851_ = lean_ctor_get(v_x_3850_, 0);
v_x_3850_ = v_fn_3851_;
goto _start;
}
case 10:
{
lean_object* v_expr_3853_; 
v_expr_3853_ = lean_ctor_get(v_x_3850_, 1);
v_x_3850_ = v_expr_3853_;
goto _start;
}
default: 
{
lean_inc_ref(v_x_3850_);
return v_x_3850_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn_x27___boxed(lean_object* v_x_3855_){
_start:
{
lean_object* v_res_3856_; 
v_res_3856_ = l_Lean_Expr_getAppFn_x27(v_x_3855_);
lean_dec_ref(v_x_3855_);
return v_res_3856_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAppOf(lean_object* v_e_3857_, lean_object* v_n_3858_){
_start:
{
lean_object* v___x_3859_; 
v___x_3859_ = l_Lean_Expr_getAppFn(v_e_3857_);
if (lean_ptr_tag(v___x_3859_) == 4)
{
lean_object* v_declName_3860_; uint8_t v___x_3861_; 
v_declName_3860_ = lean_ctor_get(v___x_3859_, 0);
lean_inc(v_declName_3860_);
lean_dec_ref_known(v___x_3859_, 2);
v___x_3861_ = lean_name_eq(v_declName_3860_, v_n_3858_);
lean_dec(v_declName_3860_);
return v___x_3861_;
}
else
{
uint8_t v___x_3862_; 
lean_dec_ref(v___x_3859_);
v___x_3862_ = 0;
return v___x_3862_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAppOf___boxed(lean_object* v_e_3863_, lean_object* v_n_3864_){
_start:
{
uint8_t v_res_3865_; lean_object* v_r_3866_; 
v_res_3865_ = l_Lean_Expr_isAppOf(v_e_3863_, v_n_3864_);
lean_dec(v_n_3864_);
lean_dec_ref(v_e_3863_);
v_r_3866_ = lean_box(v_res_3865_);
return v_r_3866_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAppOfArity(lean_object* v_x_3867_, lean_object* v_x_3868_, lean_object* v_x_3869_){
_start:
{
switch(lean_ptr_tag(v_x_3867_))
{
case 4:
{
lean_object* v_declName_3870_; lean_object* v___x_3871_; uint8_t v___x_3872_; 
v_declName_3870_ = lean_ctor_get(v_x_3867_, 0);
v___x_3871_ = lean_unsigned_to_nat(0u);
v___x_3872_ = lean_nat_dec_eq(v_x_3869_, v___x_3871_);
lean_dec(v_x_3869_);
if (v___x_3872_ == 0)
{
return v___x_3872_;
}
else
{
uint8_t v___x_3873_; 
v___x_3873_ = lean_name_eq(v_declName_3870_, v_x_3868_);
return v___x_3873_;
}
}
case 5:
{
lean_object* v_fn_3874_; lean_object* v_zero_3875_; uint8_t v_isZero_3876_; 
v_fn_3874_ = lean_ctor_get(v_x_3867_, 0);
v_zero_3875_ = lean_unsigned_to_nat(0u);
v_isZero_3876_ = lean_nat_dec_eq(v_x_3869_, v_zero_3875_);
if (v_isZero_3876_ == 0)
{
lean_object* v_one_3877_; lean_object* v_n_3878_; 
v_one_3877_ = lean_unsigned_to_nat(1u);
v_n_3878_ = lean_nat_sub(v_x_3869_, v_one_3877_);
lean_dec(v_x_3869_);
v_x_3867_ = v_fn_3874_;
v_x_3869_ = v_n_3878_;
goto _start;
}
else
{
uint8_t v___x_3880_; 
lean_dec(v_x_3869_);
v___x_3880_ = 0;
return v___x_3880_;
}
}
default: 
{
uint8_t v___x_3881_; 
lean_dec(v_x_3869_);
v___x_3881_ = 0;
return v___x_3881_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAppOfArity___boxed(lean_object* v_x_3882_, lean_object* v_x_3883_, lean_object* v_x_3884_){
_start:
{
uint8_t v_res_3885_; lean_object* v_r_3886_; 
v_res_3885_ = l_Lean_Expr_isAppOfArity(v_x_3882_, v_x_3883_, v_x_3884_);
lean_dec(v_x_3883_);
lean_dec_ref(v_x_3882_);
v_r_3886_ = lean_box(v_res_3885_);
return v_r_3886_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAppOfArity_x27(lean_object* v_x_3887_, lean_object* v_x_3888_, lean_object* v_x_3889_){
_start:
{
switch(lean_ptr_tag(v_x_3887_))
{
case 10:
{
lean_object* v_expr_3890_; 
v_expr_3890_ = lean_ctor_get(v_x_3887_, 1);
v_x_3887_ = v_expr_3890_;
goto _start;
}
case 4:
{
lean_object* v_declName_3892_; lean_object* v___x_3893_; uint8_t v___x_3894_; 
v_declName_3892_ = lean_ctor_get(v_x_3887_, 0);
v___x_3893_ = lean_unsigned_to_nat(0u);
v___x_3894_ = lean_nat_dec_eq(v_x_3889_, v___x_3893_);
lean_dec(v_x_3889_);
if (v___x_3894_ == 0)
{
return v___x_3894_;
}
else
{
uint8_t v___x_3895_; 
v___x_3895_ = lean_name_eq(v_declName_3892_, v_x_3888_);
return v___x_3895_;
}
}
case 5:
{
lean_object* v_fn_3896_; lean_object* v_zero_3897_; uint8_t v_isZero_3898_; 
v_fn_3896_ = lean_ctor_get(v_x_3887_, 0);
v_zero_3897_ = lean_unsigned_to_nat(0u);
v_isZero_3898_ = lean_nat_dec_eq(v_x_3889_, v_zero_3897_);
if (v_isZero_3898_ == 0)
{
lean_object* v_one_3899_; lean_object* v_n_3900_; 
v_one_3899_ = lean_unsigned_to_nat(1u);
v_n_3900_ = lean_nat_sub(v_x_3889_, v_one_3899_);
lean_dec(v_x_3889_);
v_x_3887_ = v_fn_3896_;
v_x_3889_ = v_n_3900_;
goto _start;
}
else
{
uint8_t v___x_3902_; 
lean_dec(v_x_3889_);
v___x_3902_ = 0;
return v___x_3902_;
}
}
default: 
{
uint8_t v___x_3903_; 
lean_dec(v_x_3889_);
v___x_3903_ = 0;
return v___x_3903_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAppOfArity_x27___boxed(lean_object* v_x_3904_, lean_object* v_x_3905_, lean_object* v_x_3906_){
_start:
{
uint8_t v_res_3907_; lean_object* v_r_3908_; 
v_res_3907_ = l_Lean_Expr_isAppOfArity_x27(v_x_3904_, v_x_3905_, v_x_3906_);
lean_dec(v_x_3905_);
lean_dec_ref(v_x_3904_);
v_r_3908_ = lean_box(v_res_3907_);
return v_r_3908_;
}
}
LEAN_EXPORT uint64_t l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux(lean_object* v_x_3909_, uint64_t v_x_3910_){
_start:
{
if (lean_ptr_tag(v_x_3909_) == 5)
{
lean_object* v_fn_3911_; uint64_t v___x_3912_; uint64_t v___x_3913_; 
v_fn_3911_ = lean_ctor_get(v_x_3909_, 0);
v___x_3912_ = 1ULL;
v___x_3913_ = lean_uint64_add(v_x_3910_, v___x_3912_);
v_x_3909_ = v_fn_3911_;
v_x_3910_ = v___x_3913_;
goto _start;
}
else
{
return v_x_3910_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux___boxed(lean_object* v_x_3915_, lean_object* v_x_3916_){
_start:
{
uint64_t v_x_38__boxed_3917_; uint64_t v_res_3918_; lean_object* v_r_3919_; 
v_x_38__boxed_3917_ = lean_unbox_uint64(v_x_3916_);
lean_dec_ref(v_x_3916_);
v_res_3918_ = l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux(v_x_3915_, v_x_38__boxed_3917_);
lean_dec_ref(v_x_3915_);
v_r_3919_ = lean_box_uint64(v_res_3918_);
return v_r_3919_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs(lean_object* v_e_3920_){
_start:
{
uint64_t v___x_3921_; uint64_t v___x_3922_; lean_object* v___x_3923_; 
v___x_3921_ = 0ULL;
v___x_3922_ = l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux(v_e_3920_, v___x_3921_);
v___x_3923_ = lean_uint64_to_nat(v___x_3922_);
return v___x_3923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs___boxed(lean_object* v_e_3924_){
_start:
{
lean_object* v_res_3925_; 
v_res_3925_ = l_Lean_Expr_getAppNumArgs(v_e_3924_);
lean_dec_ref(v_e_3924_);
return v_res_3925_;
}
}
LEAN_EXPORT uint64_t l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go(lean_object* v_a_3926_, uint64_t v_a_3927_){
_start:
{
switch(lean_ptr_tag(v_a_3926_))
{
case 10:
{
lean_object* v_expr_3928_; 
v_expr_3928_ = lean_ctor_get(v_a_3926_, 1);
v_a_3926_ = v_expr_3928_;
goto _start;
}
case 5:
{
lean_object* v_fn_3930_; uint64_t v___x_3931_; uint64_t v___x_3932_; 
v_fn_3930_ = lean_ctor_get(v_a_3926_, 0);
v___x_3931_ = 1ULL;
v___x_3932_ = lean_uint64_add(v_a_3927_, v___x_3931_);
v_a_3926_ = v_fn_3930_;
v_a_3927_ = v___x_3932_;
goto _start;
}
default: 
{
return v_a_3927_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go___boxed(lean_object* v_a_3934_, lean_object* v_a_3935_){
_start:
{
uint64_t v_a_46__boxed_3936_; uint64_t v_res_3937_; lean_object* v_r_3938_; 
v_a_46__boxed_3936_ = lean_unbox_uint64(v_a_3935_);
lean_dec_ref(v_a_3935_);
v_res_3937_ = l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go(v_a_3934_, v_a_46__boxed_3936_);
lean_dec_ref(v_a_3934_);
v_r_3938_ = lean_box_uint64(v_res_3937_);
return v_r_3938_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs_x27(lean_object* v_e_3939_){
_start:
{
uint64_t v___x_3940_; uint64_t v___x_3941_; lean_object* v___x_3942_; 
v___x_3940_ = 0ULL;
v___x_3941_ = l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go(v_e_3939_, v___x_3940_);
v___x_3942_ = lean_uint64_to_nat(v___x_3941_);
return v___x_3942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs_x27___boxed(lean_object* v_e_3943_){
_start:
{
lean_object* v_res_3944_; 
v_res_3944_ = l_Lean_Expr_getAppNumArgs_x27(v_e_3943_);
lean_dec_ref(v_e_3943_);
return v_res_3944_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppFn(lean_object* v_x_3945_, lean_object* v_x_3946_){
_start:
{
lean_object* v_zero_3947_; uint8_t v_isZero_3948_; 
v_zero_3947_ = lean_unsigned_to_nat(0u);
v_isZero_3948_ = lean_nat_dec_eq(v_x_3945_, v_zero_3947_);
if (v_isZero_3948_ == 0)
{
if (lean_ptr_tag(v_x_3946_) == 5)
{
lean_object* v_fn_3949_; lean_object* v_one_3950_; lean_object* v_n_3951_; 
v_fn_3949_ = lean_ctor_get(v_x_3946_, 0);
v_one_3950_ = lean_unsigned_to_nat(1u);
v_n_3951_ = lean_nat_sub(v_x_3945_, v_one_3950_);
lean_dec(v_x_3945_);
v_x_3945_ = v_n_3951_;
v_x_3946_ = v_fn_3949_;
goto _start;
}
else
{
lean_dec(v_x_3945_);
lean_inc_ref(v_x_3946_);
return v_x_3946_;
}
}
else
{
lean_dec(v_x_3945_);
lean_inc_ref(v_x_3946_);
return v_x_3946_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppFn___boxed(lean_object* v_x_3953_, lean_object* v_x_3954_){
_start:
{
lean_object* v_res_3955_; 
v_res_3955_ = l_Lean_Expr_getBoundedAppFn(v_x_3953_, v_x_3954_);
lean_dec_ref(v_x_3954_);
return v_res_3955_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object* v_cap_3956_, lean_object* v_x_3957_){
_start:
{
if (lean_ptr_tag(v_x_3957_) == 5)
{
lean_object* v_fn_3958_; lean_object* v_arg_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; 
v_fn_3958_ = lean_ctor_get(v_x_3957_, 0);
v_arg_3959_ = lean_ctor_get(v_x_3957_, 1);
v___x_3960_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_cap_3956_, v_fn_3958_);
lean_inc_ref(v_arg_3959_);
v___x_3961_ = lean_array_push(v___x_3960_, v_arg_3959_);
return v___x_3961_;
}
else
{
lean_object* v___x_3962_; 
v___x_3962_ = lean_mk_empty_array_with_capacity(v_cap_3956_);
return v___x_3962_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux___boxed(lean_object* v_cap_3963_, lean_object* v_x_3964_){
_start:
{
lean_object* v_res_3965_; 
v_res_3965_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_cap_3963_, v_x_3964_);
lean_dec_ref(v_x_3964_);
lean_dec(v_cap_3963_);
return v_res_3965_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgs(lean_object* v_e_3968_){
_start:
{
uint8_t v___x_3969_; 
v___x_3969_ = l_Lean_Expr_isApp(v_e_3968_);
if (v___x_3969_ == 0)
{
lean_object* v___x_3970_; 
v___x_3970_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
return v___x_3970_;
}
else
{
lean_object* v___x_3971_; lean_object* v___x_3972_; 
v___x_3971_ = l_Lean_Expr_getAppNumArgs(v_e_3968_);
v___x_3972_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3971_, v_e_3968_);
lean_dec(v___x_3971_);
return v___x_3972_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgs___boxed(lean_object* v_e_3973_){
_start:
{
lean_object* v_res_3974_; 
v_res_3974_ = l_Lean_Expr_getAppArgs(v_e_3973_);
lean_dec_ref(v_e_3973_);
return v_res_3974_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(lean_object* v_x_3975_, lean_object* v_x_3976_){
_start:
{
if (lean_ptr_tag(v_x_3975_) == 5)
{
lean_object* v_fn_3977_; lean_object* v_arg_3978_; lean_object* v___x_3979_; 
v_fn_3977_ = lean_ctor_get(v_x_3975_, 0);
v_arg_3978_ = lean_ctor_get(v_x_3975_, 1);
lean_inc_ref(v_arg_3978_);
v___x_3979_ = lean_array_push(v_x_3976_, v_arg_3978_);
v_x_3975_ = v_fn_3977_;
v_x_3976_ = v___x_3979_;
goto _start;
}
else
{
return v_x_3976_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux___boxed(lean_object* v_x_3981_, lean_object* v_x_3982_){
_start:
{
lean_object* v_res_3983_; 
v_res_3983_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_x_3981_, v_x_3982_);
lean_dec_ref(v_x_3981_);
return v_res_3983_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppRevArgs(lean_object* v_e_3984_){
_start:
{
uint8_t v___x_3985_; 
v___x_3985_ = l_Lean_Expr_isApp(v_e_3984_);
if (v___x_3985_ == 0)
{
lean_object* v___x_3986_; 
v___x_3986_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
return v___x_3986_;
}
else
{
lean_object* v___x_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; 
v___x_3987_ = l_Lean_Expr_getAppNumArgs(v_e_3984_);
v___x_3988_ = lean_mk_empty_array_with_capacity(v___x_3987_);
lean_dec(v___x_3987_);
v___x_3989_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_e_3984_, v___x_3988_);
return v___x_3989_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppRevArgs___boxed(lean_object* v_e_3990_){
_start:
{
lean_object* v_res_3991_; 
v_res_3991_ = l_Lean_Expr_getAppRevArgs(v_e_3990_);
lean_dec_ref(v_e_3990_);
return v_res_3991_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withApp___redArg(lean_object* v_e_3992_, lean_object* v_k_3993_){
_start:
{
lean_object* v___x_3994_; uint8_t v___x_3995_; 
v___x_3994_ = l_Lean_Expr_getAppFn(v_e_3992_);
v___x_3995_ = l_Lean_Expr_isApp(v_e_3992_);
if (v___x_3995_ == 0)
{
lean_object* v___x_3996_; lean_object* v___x_3997_; 
v___x_3996_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v___x_3997_ = lean_apply_2(v_k_3993_, v___x_3994_, v___x_3996_);
return v___x_3997_;
}
else
{
lean_object* v___x_3998_; lean_object* v___x_3999_; lean_object* v___x_4000_; 
v___x_3998_ = l_Lean_Expr_getAppNumArgs(v_e_3992_);
v___x_3999_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3998_, v_e_3992_);
lean_dec(v___x_3998_);
v___x_4000_ = lean_apply_2(v_k_3993_, v___x_3994_, v___x_3999_);
return v___x_4000_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withApp___redArg___boxed(lean_object* v_e_4001_, lean_object* v_k_4002_){
_start:
{
lean_object* v_res_4003_; 
v_res_4003_ = l_Lean_Expr_withApp___redArg(v_e_4001_, v_k_4002_);
lean_dec_ref(v_e_4001_);
return v_res_4003_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withApp(lean_object* v_00_u03b1_4004_, lean_object* v_e_4005_, lean_object* v_k_4006_){
_start:
{
lean_object* v___x_4007_; uint8_t v___x_4008_; 
v___x_4007_ = l_Lean_Expr_getAppFn(v_e_4005_);
v___x_4008_ = l_Lean_Expr_isApp(v_e_4005_);
if (v___x_4008_ == 0)
{
lean_object* v___x_4009_; lean_object* v___x_4010_; 
v___x_4009_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v___x_4010_ = lean_apply_2(v_k_4006_, v___x_4007_, v___x_4009_);
return v___x_4010_;
}
else
{
lean_object* v___x_4011_; lean_object* v___x_4012_; lean_object* v___x_4013_; 
v___x_4011_ = l_Lean_Expr_getAppNumArgs(v_e_4005_);
v___x_4012_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4011_, v_e_4005_);
lean_dec(v___x_4011_);
v___x_4013_ = lean_apply_2(v_k_4006_, v___x_4007_, v___x_4012_);
return v___x_4013_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withApp___boxed(lean_object* v_00_u03b1_4014_, lean_object* v_e_4015_, lean_object* v_k_4016_){
_start:
{
lean_object* v_res_4017_; 
v_res_4017_ = l_Lean_Expr_withApp(v_00_u03b1_4014_, v_e_4015_, v_k_4016_);
lean_dec_ref(v_e_4015_);
return v_res_4017_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFnArgs(lean_object* v_e_4018_){
_start:
{
lean_object* v_e_4020_; lean_object* v_a_4021_; lean_object* v___x_4024_; uint8_t v___x_4025_; 
v___x_4024_ = l_Lean_Expr_getAppFn(v_e_4018_);
v___x_4025_ = l_Lean_Expr_isApp(v_e_4018_);
if (v___x_4025_ == 0)
{
lean_object* v___x_4026_; 
v___x_4026_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v_e_4020_ = v___x_4024_;
v_a_4021_ = v___x_4026_;
goto v___jp_4019_;
}
else
{
lean_object* v___x_4027_; lean_object* v___x_4028_; 
v___x_4027_ = l_Lean_Expr_getAppNumArgs(v_e_4018_);
v___x_4028_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4027_, v_e_4018_);
lean_dec(v___x_4027_);
v_e_4020_ = v___x_4024_;
v_a_4021_ = v___x_4028_;
goto v___jp_4019_;
}
v___jp_4019_:
{
lean_object* v___x_4022_; lean_object* v___x_4023_; 
v___x_4022_ = l_Lean_Expr_constName(v_e_4020_);
lean_dec_ref(v_e_4020_);
v___x_4023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4023_, 0, v___x_4022_);
lean_ctor_set(v___x_4023_, 1, v_a_4021_);
return v___x_4023_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFnArgs___boxed(lean_object* v_e_4029_){
_start:
{
lean_object* v_res_4030_; 
v_res_4030_ = l_Lean_Expr_getAppFnArgs(v_e_4029_);
lean_dec_ref(v_e_4029_);
return v_res_4030_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0(void){
_start:
{
lean_object* v___x_4031_; 
v___x_4031_ = l_Array_instInhabited___redArg();
return v___x_4031_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0(lean_object* v_msg_4032_){
_start:
{
lean_object* v___x_4033_; lean_object* v___x_4034_; 
v___x_4033_ = lean_obj_once(&l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0, &l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0);
v___x_4034_ = lean_panic_fn_borrowed(v___x_4033_, v_msg_4032_);
return v___x_4034_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2(void){
_start:
{
lean_object* v___x_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; lean_object* v___x_4041_; lean_object* v___x_4042_; 
v___x_4037_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__1));
v___x_4038_ = lean_unsigned_to_nat(20u);
v___x_4039_ = lean_unsigned_to_nat(1297u);
v___x_4040_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__0));
v___x_4041_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_4042_ = l_mkPanicMessageWithDecl(v___x_4041_, v___x_4040_, v___x_4039_, v___x_4038_, v___x_4037_);
return v___x_4042_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(uint64_t v_cap_4043_, uint64_t v_i_4044_, lean_object* v_e_4045_){
_start:
{
uint64_t v___x_4046_; uint8_t v___x_4047_; 
v___x_4046_ = 0ULL;
v___x_4047_ = lean_uint64_dec_eq(v_i_4044_, v___x_4046_);
if (v___x_4047_ == 0)
{
if (lean_ptr_tag(v_e_4045_) == 5)
{
lean_object* v_fn_4048_; lean_object* v_arg_4049_; uint64_t v___x_4050_; uint64_t v___x_4051_; lean_object* v___x_4052_; lean_object* v___x_4053_; 
v_fn_4048_ = lean_ctor_get(v_e_4045_, 0);
v_arg_4049_ = lean_ctor_get(v_e_4045_, 1);
v___x_4050_ = 1ULL;
v___x_4051_ = lean_uint64_sub(v_i_4044_, v___x_4050_);
v___x_4052_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(v_cap_4043_, v___x_4051_, v_fn_4048_);
lean_inc_ref(v_arg_4049_);
v___x_4053_ = lean_array_push(v___x_4052_, v_arg_4049_);
return v___x_4053_;
}
else
{
lean_object* v___x_4054_; lean_object* v___x_4055_; 
v___x_4054_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2, &l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2);
v___x_4055_ = l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0(v___x_4054_);
return v___x_4055_;
}
}
else
{
lean_object* v___x_4056_; lean_object* v___x_4057_; 
v___x_4056_ = lean_uint64_to_nat(v_cap_4043_);
v___x_4057_ = lean_mk_empty_array_with_capacity(v___x_4056_);
lean_dec(v___x_4056_);
return v___x_4057_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___boxed(lean_object* v_cap_4058_, lean_object* v_i_4059_, lean_object* v_e_4060_){
_start:
{
uint64_t v_cap_boxed_4061_; uint64_t v_i_boxed_4062_; lean_object* v_res_4063_; 
v_cap_boxed_4061_ = lean_unbox_uint64(v_cap_4058_);
lean_dec_ref(v_cap_4058_);
v_i_boxed_4062_ = lean_unbox_uint64(v_i_4059_);
lean_dec_ref(v_i_4059_);
v_res_4063_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(v_cap_boxed_4061_, v_i_boxed_4062_, v_e_4060_);
lean_dec_ref(v_e_4060_);
return v_res_4063_;
}
}
static lean_object* _init_l_Lean_Expr_getAppArgsN___closed__0(void){
_start:
{
lean_object* v___x_4064_; 
v___x_4064_ = lean_cstr_to_nat("18446744073709551616");
return v___x_4064_;
}
}
static lean_object* _init_l_Lean_Expr_getAppArgsN___closed__2(void){
_start:
{
lean_object* v___x_4066_; lean_object* v___x_4067_; lean_object* v___x_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; lean_object* v___x_4071_; 
v___x_4066_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__1));
v___x_4067_ = lean_unsigned_to_nat(4u);
v___x_4068_ = lean_unsigned_to_nat(1290u);
v___x_4069_ = ((lean_object*)(l_Lean_Expr_getAppArgsN___closed__1));
v___x_4070_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_4071_ = l_mkPanicMessageWithDecl(v___x_4070_, v___x_4069_, v___x_4068_, v___x_4067_, v___x_4066_);
return v___x_4071_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgsN(lean_object* v_e_4072_, lean_object* v_n_4073_){
_start:
{
lean_object* v___x_4074_; uint8_t v___x_4075_; 
v___x_4074_ = lean_unsigned_to_nat(0u);
v___x_4075_ = lean_nat_dec_eq(v_n_4073_, v___x_4074_);
if (v___x_4075_ == 0)
{
lean_object* v___x_4076_; uint8_t v___x_4077_; 
v___x_4076_ = lean_obj_once(&l_Lean_Expr_getAppArgsN___closed__0, &l_Lean_Expr_getAppArgsN___closed__0_once, _init_l_Lean_Expr_getAppArgsN___closed__0);
v___x_4077_ = lean_nat_dec_lt(v_n_4073_, v___x_4076_);
if (v___x_4077_ == 0)
{
lean_object* v___x_4078_; lean_object* v___x_4079_; lean_object* v___x_4080_; 
v___x_4078_ = lean_obj_once(&l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0, &l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0);
v___x_4079_ = lean_obj_once(&l_Lean_Expr_getAppArgsN___closed__2, &l_Lean_Expr_getAppArgsN___closed__2_once, _init_l_Lean_Expr_getAppArgsN___closed__2);
v___x_4080_ = l_panic___redArg(v___x_4078_, v___x_4079_);
return v___x_4080_;
}
else
{
uint64_t v_n_4081_; lean_object* v___x_4082_; 
v_n_4081_ = lean_uint64_of_nat(v_n_4073_);
v___x_4082_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(v_n_4081_, v_n_4081_, v_e_4072_);
return v___x_4082_;
}
}
else
{
lean_object* v___x_4083_; 
v___x_4083_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
return v___x_4083_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgsN___boxed(lean_object* v_e_4084_, lean_object* v_n_4085_){
_start:
{
lean_object* v_res_4086_; 
v_res_4086_ = l_Lean_Expr_getAppArgsN(v_e_4084_, v_n_4085_);
lean_dec(v_n_4085_);
lean_dec_ref(v_e_4084_);
return v_res_4086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppArgs(lean_object* v_maxArgs_4087_, lean_object* v_e_4088_){
_start:
{
lean_object* v___y_4090_; lean_object* v___x_4101_; uint8_t v___x_4102_; 
v___x_4101_ = l_Lean_Expr_getAppNumArgs(v_e_4088_);
v___x_4102_ = lean_nat_dec_le(v_maxArgs_4087_, v___x_4101_);
if (v___x_4102_ == 0)
{
lean_dec(v_maxArgs_4087_);
v___y_4090_ = v___x_4101_;
goto v___jp_4089_;
}
else
{
lean_dec(v___x_4101_);
v___y_4090_ = v_maxArgs_4087_;
goto v___jp_4089_;
}
v___jp_4089_:
{
lean_object* v___x_4091_; uint8_t v___x_4092_; 
v___x_4091_ = lean_unsigned_to_nat(0u);
v___x_4092_ = lean_nat_dec_eq(v___y_4090_, v___x_4091_);
if (v___x_4092_ == 0)
{
lean_object* v___x_4093_; uint8_t v___x_4094_; 
v___x_4093_ = lean_obj_once(&l_Lean_Expr_getAppArgsN___closed__0, &l_Lean_Expr_getAppArgsN___closed__0_once, _init_l_Lean_Expr_getAppArgsN___closed__0);
v___x_4094_ = lean_nat_dec_lt(v___y_4090_, v___x_4093_);
if (v___x_4094_ == 0)
{
lean_object* v___x_4095_; lean_object* v___x_4096_; lean_object* v___x_4097_; 
lean_dec(v___y_4090_);
v___x_4095_ = lean_obj_once(&l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0, &l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0);
v___x_4096_ = lean_obj_once(&l_Lean_Expr_getAppArgsN___closed__2, &l_Lean_Expr_getAppArgsN___closed__2_once, _init_l_Lean_Expr_getAppArgsN___closed__2);
v___x_4097_ = l_panic___redArg(v___x_4095_, v___x_4096_);
return v___x_4097_;
}
else
{
uint64_t v_n_4098_; lean_object* v___x_4099_; 
v_n_4098_ = lean_uint64_of_nat(v___y_4090_);
lean_dec(v___y_4090_);
v___x_4099_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(v_n_4098_, v_n_4098_, v_e_4088_);
return v___x_4099_;
}
}
else
{
lean_object* v___x_4100_; 
lean_dec(v___y_4090_);
v___x_4100_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
return v___x_4100_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppArgs___boxed(lean_object* v_maxArgs_4103_, lean_object* v_e_4104_){
_start:
{
lean_object* v_res_4105_; 
v_res_4105_ = l_Lean_Expr_getBoundedAppArgs(v_maxArgs_4103_, v_e_4104_);
lean_dec_ref(v_e_4104_);
return v_res_4105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_stripArgsN(lean_object* v_e_4106_, lean_object* v_n_4107_){
_start:
{
lean_object* v_zero_4108_; uint8_t v_isZero_4109_; 
v_zero_4108_ = lean_unsigned_to_nat(0u);
v_isZero_4109_ = lean_nat_dec_eq(v_n_4107_, v_zero_4108_);
if (v_isZero_4109_ == 1)
{
lean_dec(v_n_4107_);
lean_inc_ref(v_e_4106_);
return v_e_4106_;
}
else
{
if (lean_ptr_tag(v_e_4106_) == 5)
{
lean_object* v_fn_4110_; lean_object* v_one_4111_; lean_object* v_n_4112_; 
v_fn_4110_ = lean_ctor_get(v_e_4106_, 0);
v_one_4111_ = lean_unsigned_to_nat(1u);
v_n_4112_ = lean_nat_sub(v_n_4107_, v_one_4111_);
lean_dec(v_n_4107_);
v_e_4106_ = v_fn_4110_;
v_n_4107_ = v_n_4112_;
goto _start;
}
else
{
lean_dec(v_n_4107_);
lean_inc_ref(v_e_4106_);
return v_e_4106_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_stripArgsN___boxed(lean_object* v_e_4114_, lean_object* v_n_4115_){
_start:
{
lean_object* v_res_4116_; 
v_res_4116_ = l_Lean_Expr_stripArgsN(v_e_4114_, v_n_4115_);
lean_dec_ref(v_e_4114_);
return v_res_4116_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppPrefix(lean_object* v_e_4117_, lean_object* v_n_4118_){
_start:
{
lean_object* v___x_4119_; lean_object* v___x_4120_; lean_object* v___x_4121_; 
v___x_4119_ = l_Lean_Expr_getAppNumArgs(v_e_4117_);
v___x_4120_ = lean_nat_sub(v___x_4119_, v_n_4118_);
lean_dec(v___x_4119_);
v___x_4121_ = l_Lean_Expr_stripArgsN(v_e_4117_, v___x_4120_);
return v___x_4121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppPrefix___boxed(lean_object* v_e_4122_, lean_object* v_n_4123_){
_start:
{
lean_object* v_res_4124_; 
v_res_4124_ = l_Lean_Expr_getAppPrefix(v_e_4122_, v_n_4123_);
lean_dec(v_n_4123_);
lean_dec_ref(v_e_4122_);
return v_res_4124_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg___lam__0(lean_object* v_args_4125_, lean_object* v_inst_4126_, lean_object* v_f_4127_, lean_object* v_x_4128_){
_start:
{
size_t v_sz_4129_; size_t v___x_4130_; lean_object* v___x_4131_; 
v_sz_4129_ = lean_array_size(v_args_4125_);
v___x_4130_ = ((size_t)0ULL);
v___x_4131_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_4126_, v_f_4127_, v_sz_4129_, v___x_4130_, v_args_4125_);
return v___x_4131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg(lean_object* v_inst_4133_, lean_object* v_f_4134_, lean_object* v_e_4135_){
_start:
{
lean_object* v_toApplicative_4136_; lean_object* v_toFunctor_4137_; lean_object* v_toSeq_4138_; lean_object* v_fn_4140_; lean_object* v_args_4141_; lean_object* v___x_4148_; uint8_t v___x_4149_; 
v_toApplicative_4136_ = lean_ctor_get(v_inst_4133_, 0);
v_toFunctor_4137_ = lean_ctor_get(v_toApplicative_4136_, 0);
v_toSeq_4138_ = lean_ctor_get(v_toApplicative_4136_, 2);
lean_inc(v_toSeq_4138_);
v___x_4148_ = l_Lean_Expr_getAppFn(v_e_4135_);
v___x_4149_ = l_Lean_Expr_isApp(v_e_4135_);
if (v___x_4149_ == 0)
{
lean_object* v___x_4150_; 
v___x_4150_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v_fn_4140_ = v___x_4148_;
v_args_4141_ = v___x_4150_;
goto v___jp_4139_;
}
else
{
lean_object* v___x_4151_; lean_object* v___x_4152_; 
v___x_4151_ = l_Lean_Expr_getAppNumArgs(v_e_4135_);
v___x_4152_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4151_, v_e_4135_);
lean_dec(v___x_4151_);
v_fn_4140_ = v___x_4148_;
v_args_4141_ = v___x_4152_;
goto v___jp_4139_;
}
v___jp_4139_:
{
lean_object* v_map_4142_; lean_object* v___f_4143_; lean_object* v___x_4144_; lean_object* v___x_4145_; lean_object* v___x_4146_; lean_object* v___x_4147_; 
v_map_4142_ = lean_ctor_get(v_toFunctor_4137_, 0);
lean_inc(v_map_4142_);
lean_inc(v_f_4134_);
v___f_4143_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseApp___redArg___lam__0), 4, 3);
lean_closure_set(v___f_4143_, 0, v_args_4141_);
lean_closure_set(v___f_4143_, 1, v_inst_4133_);
lean_closure_set(v___f_4143_, 2, v_f_4134_);
v___x_4144_ = ((lean_object*)(l_Lean_Expr_traverseApp___redArg___closed__0));
v___x_4145_ = lean_apply_1(v_f_4134_, v_fn_4140_);
v___x_4146_ = lean_apply_4(v_map_4142_, lean_box(0), lean_box(0), v___x_4144_, v___x_4145_);
v___x_4147_ = lean_apply_4(v_toSeq_4138_, lean_box(0), lean_box(0), v___x_4146_, v___f_4143_);
return v___x_4147_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg___boxed(lean_object* v_inst_4153_, lean_object* v_f_4154_, lean_object* v_e_4155_){
_start:
{
lean_object* v_res_4156_; 
v_res_4156_ = l_Lean_Expr_traverseApp___redArg(v_inst_4153_, v_f_4154_, v_e_4155_);
lean_dec_ref(v_e_4155_);
return v_res_4156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp(lean_object* v_M_4157_, lean_object* v_inst_4158_, lean_object* v_f_4159_, lean_object* v_e_4160_){
_start:
{
lean_object* v___x_4161_; 
v___x_4161_ = l_Lean_Expr_traverseApp___redArg(v_inst_4158_, v_f_4159_, v_e_4160_);
return v___x_4161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___boxed(lean_object* v_M_4162_, lean_object* v_inst_4163_, lean_object* v_f_4164_, lean_object* v_e_4165_){
_start:
{
lean_object* v_res_4166_; 
v_res_4166_ = l_Lean_Expr_traverseApp(v_M_4162_, v_inst_4163_, v_f_4164_, v_e_4165_);
lean_dec_ref(v_e_4165_);
return v_res_4166_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(lean_object* v_k_4167_, lean_object* v_x_4168_, lean_object* v_x_4169_){
_start:
{
if (lean_ptr_tag(v_x_4168_) == 5)
{
lean_object* v_fn_4170_; lean_object* v_arg_4171_; lean_object* v___x_4172_; 
v_fn_4170_ = lean_ctor_get(v_x_4168_, 0);
v_arg_4171_ = lean_ctor_get(v_x_4168_, 1);
lean_inc_ref(v_arg_4171_);
v___x_4172_ = lean_array_push(v_x_4169_, v_arg_4171_);
v_x_4168_ = v_fn_4170_;
v_x_4169_ = v___x_4172_;
goto _start;
}
else
{
lean_object* v___x_4174_; 
lean_inc_ref(v_x_4168_);
v___x_4174_ = lean_apply_2(v_k_4167_, v_x_4168_, v_x_4169_);
return v___x_4174_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg___boxed(lean_object* v_k_4175_, lean_object* v_x_4176_, lean_object* v_x_4177_){
_start:
{
lean_object* v_res_4178_; 
v_res_4178_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(v_k_4175_, v_x_4176_, v_x_4177_);
lean_dec_ref(v_x_4176_);
return v_res_4178_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux(lean_object* v_00_u03b1_4179_, lean_object* v_k_4180_, lean_object* v_x_4181_, lean_object* v_x_4182_){
_start:
{
lean_object* v___x_4183_; 
v___x_4183_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(v_k_4180_, v_x_4181_, v_x_4182_);
return v___x_4183_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___boxed(lean_object* v_00_u03b1_4184_, lean_object* v_k_4185_, lean_object* v_x_4186_, lean_object* v_x_4187_){
_start:
{
lean_object* v_res_4188_; 
v_res_4188_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux(v_00_u03b1_4184_, v_k_4185_, v_x_4186_, v_x_4187_);
lean_dec_ref(v_x_4186_);
return v_res_4188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppRev___redArg(lean_object* v_e_4189_, lean_object* v_k_4190_){
_start:
{
uint8_t v___x_4191_; 
v___x_4191_ = l_Lean_Expr_isApp(v_e_4189_);
if (v___x_4191_ == 0)
{
lean_object* v___x_4192_; lean_object* v___x_4193_; 
v___x_4192_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v___x_4193_ = lean_apply_2(v_k_4190_, v_e_4189_, v___x_4192_);
return v___x_4193_;
}
else
{
lean_object* v___x_4194_; lean_object* v___x_4195_; lean_object* v___x_4196_; 
v___x_4194_ = l_Lean_Expr_getAppNumArgs(v_e_4189_);
v___x_4195_ = lean_mk_empty_array_with_capacity(v___x_4194_);
lean_dec(v___x_4194_);
v___x_4196_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(v_k_4190_, v_e_4189_, v___x_4195_);
lean_dec_ref(v_e_4189_);
return v___x_4196_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppRev(lean_object* v_00_u03b1_4197_, lean_object* v_e_4198_, lean_object* v_k_4199_){
_start:
{
uint8_t v___x_4200_; 
v___x_4200_ = l_Lean_Expr_isApp(v_e_4198_);
if (v___x_4200_ == 0)
{
lean_object* v___x_4201_; lean_object* v___x_4202_; 
v___x_4201_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v___x_4202_ = lean_apply_2(v_k_4199_, v_e_4198_, v___x_4201_);
return v___x_4202_;
}
else
{
lean_object* v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; 
v___x_4203_ = l_Lean_Expr_getAppNumArgs(v_e_4198_);
v___x_4204_ = lean_mk_empty_array_with_capacity(v___x_4203_);
lean_dec(v___x_4203_);
v___x_4205_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(v_k_4199_, v_e_4198_, v___x_4204_);
lean_dec_ref(v_e_4198_);
return v___x_4205_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArgD(lean_object* v_x_4206_, lean_object* v_x_4207_, lean_object* v_x_4208_){
_start:
{
if (lean_ptr_tag(v_x_4206_) == 5)
{
lean_object* v_fn_4209_; lean_object* v_arg_4210_; lean_object* v_zero_4211_; uint8_t v_isZero_4212_; 
v_fn_4209_ = lean_ctor_get(v_x_4206_, 0);
v_arg_4210_ = lean_ctor_get(v_x_4206_, 1);
v_zero_4211_ = lean_unsigned_to_nat(0u);
v_isZero_4212_ = lean_nat_dec_eq(v_x_4207_, v_zero_4211_);
if (v_isZero_4212_ == 1)
{
lean_dec(v_x_4207_);
lean_inc_ref(v_arg_4210_);
return v_arg_4210_;
}
else
{
lean_object* v_one_4213_; lean_object* v_n_4214_; 
v_one_4213_ = lean_unsigned_to_nat(1u);
v_n_4214_ = lean_nat_sub(v_x_4207_, v_one_4213_);
lean_dec(v_x_4207_);
v_x_4206_ = v_fn_4209_;
v_x_4207_ = v_n_4214_;
goto _start;
}
}
else
{
lean_dec(v_x_4207_);
lean_inc_ref(v_x_4208_);
return v_x_4208_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArgD___boxed(lean_object* v_x_4216_, lean_object* v_x_4217_, lean_object* v_x_4218_){
_start:
{
lean_object* v_res_4219_; 
v_res_4219_ = l_Lean_Expr_getRevArgD(v_x_4216_, v_x_4217_, v_x_4218_);
lean_dec_ref(v_x_4218_);
lean_dec_ref(v_x_4216_);
return v_res_4219_;
}
}
static lean_object* _init_l_Lean_Expr_getRevArg_x21___closed__2(void){
_start:
{
lean_object* v___x_4222_; lean_object* v___x_4223_; lean_object* v___x_4224_; lean_object* v___x_4225_; lean_object* v___x_4226_; lean_object* v___x_4227_; 
v___x_4222_ = ((lean_object*)(l_Lean_Expr_getRevArg_x21___closed__1));
v___x_4223_ = lean_unsigned_to_nat(20u);
v___x_4224_ = lean_unsigned_to_nat(1347u);
v___x_4225_ = ((lean_object*)(l_Lean_Expr_getRevArg_x21___closed__0));
v___x_4226_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_4227_ = l_mkPanicMessageWithDecl(v___x_4226_, v___x_4225_, v___x_4224_, v___x_4223_, v___x_4222_);
return v___x_4227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21(lean_object* v_x_4228_, lean_object* v_x_4229_){
_start:
{
if (lean_ptr_tag(v_x_4228_) == 5)
{
lean_object* v_fn_4230_; lean_object* v_arg_4231_; lean_object* v_zero_4232_; uint8_t v_isZero_4233_; 
v_fn_4230_ = lean_ctor_get(v_x_4228_, 0);
v_arg_4231_ = lean_ctor_get(v_x_4228_, 1);
v_zero_4232_ = lean_unsigned_to_nat(0u);
v_isZero_4233_ = lean_nat_dec_eq(v_x_4229_, v_zero_4232_);
if (v_isZero_4233_ == 1)
{
lean_dec(v_x_4229_);
lean_inc_ref(v_arg_4231_);
return v_arg_4231_;
}
else
{
lean_object* v_one_4234_; lean_object* v_n_4235_; 
v_one_4234_ = lean_unsigned_to_nat(1u);
v_n_4235_ = lean_nat_sub(v_x_4229_, v_one_4234_);
lean_dec(v_x_4229_);
v_x_4228_ = v_fn_4230_;
v_x_4229_ = v_n_4235_;
goto _start;
}
}
else
{
lean_object* v___x_4237_; lean_object* v___x_4238_; 
lean_dec(v_x_4229_);
v___x_4237_ = lean_obj_once(&l_Lean_Expr_getRevArg_x21___closed__2, &l_Lean_Expr_getRevArg_x21___closed__2_once, _init_l_Lean_Expr_getRevArg_x21___closed__2);
v___x_4238_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_4237_);
return v___x_4238_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21___boxed(lean_object* v_x_4239_, lean_object* v_x_4240_){
_start:
{
lean_object* v_res_4241_; 
v_res_4241_ = l_Lean_Expr_getRevArg_x21(v_x_4239_, v_x_4240_);
lean_dec_ref(v_x_4239_);
return v_res_4241_;
}
}
static lean_object* _init_l_Lean_Expr_getRevArg_x21_x27___closed__1(void){
_start:
{
lean_object* v___x_4243_; lean_object* v___x_4244_; lean_object* v___x_4245_; lean_object* v___x_4246_; lean_object* v___x_4247_; lean_object* v___x_4248_; 
v___x_4243_ = ((lean_object*)(l_Lean_Expr_getRevArg_x21___closed__1));
v___x_4244_ = lean_unsigned_to_nat(20u);
v___x_4245_ = lean_unsigned_to_nat(1354u);
v___x_4246_ = ((lean_object*)(l_Lean_Expr_getRevArg_x21_x27___closed__0));
v___x_4247_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_4248_ = l_mkPanicMessageWithDecl(v___x_4247_, v___x_4246_, v___x_4245_, v___x_4244_, v___x_4243_);
return v___x_4248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21_x27(lean_object* v_x_4249_, lean_object* v_x_4250_){
_start:
{
switch(lean_ptr_tag(v_x_4249_))
{
case 10:
{
lean_object* v_expr_4251_; 
v_expr_4251_ = lean_ctor_get(v_x_4249_, 1);
v_x_4249_ = v_expr_4251_;
goto _start;
}
case 5:
{
lean_object* v_fn_4253_; lean_object* v_arg_4254_; lean_object* v_zero_4255_; uint8_t v_isZero_4256_; 
v_fn_4253_ = lean_ctor_get(v_x_4249_, 0);
v_arg_4254_ = lean_ctor_get(v_x_4249_, 1);
v_zero_4255_ = lean_unsigned_to_nat(0u);
v_isZero_4256_ = lean_nat_dec_eq(v_x_4250_, v_zero_4255_);
if (v_isZero_4256_ == 1)
{
lean_dec(v_x_4250_);
lean_inc_ref(v_arg_4254_);
return v_arg_4254_;
}
else
{
lean_object* v_one_4257_; lean_object* v_n_4258_; 
v_one_4257_ = lean_unsigned_to_nat(1u);
v_n_4258_ = lean_nat_sub(v_x_4250_, v_one_4257_);
lean_dec(v_x_4250_);
v_x_4249_ = v_fn_4253_;
v_x_4250_ = v_n_4258_;
goto _start;
}
}
default: 
{
lean_object* v___x_4260_; lean_object* v___x_4261_; 
lean_dec(v_x_4250_);
v___x_4260_ = lean_obj_once(&l_Lean_Expr_getRevArg_x21_x27___closed__1, &l_Lean_Expr_getRevArg_x21_x27___closed__1_once, _init_l_Lean_Expr_getRevArg_x21_x27___closed__1);
v___x_4261_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_4260_);
return v___x_4261_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21_x27___boxed(lean_object* v_x_4262_, lean_object* v_x_4263_){
_start:
{
lean_object* v_res_4264_; 
v_res_4264_ = l_Lean_Expr_getRevArg_x21_x27(v_x_4262_, v_x_4263_);
lean_dec_ref(v_x_4262_);
return v_res_4264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21(lean_object* v_e_4265_, lean_object* v_i_4266_, lean_object* v_n_4267_){
_start:
{
lean_object* v___x_4268_; lean_object* v___x_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; 
v___x_4268_ = lean_nat_sub(v_n_4267_, v_i_4266_);
v___x_4269_ = lean_unsigned_to_nat(1u);
v___x_4270_ = lean_nat_sub(v___x_4268_, v___x_4269_);
lean_dec(v___x_4268_);
v___x_4271_ = l_Lean_Expr_getRevArg_x21(v_e_4265_, v___x_4270_);
return v___x_4271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21___boxed(lean_object* v_e_4272_, lean_object* v_i_4273_, lean_object* v_n_4274_){
_start:
{
lean_object* v_res_4275_; 
v_res_4275_ = l_Lean_Expr_getArg_x21(v_e_4272_, v_i_4273_, v_n_4274_);
lean_dec(v_n_4274_);
lean_dec(v_i_4273_);
lean_dec_ref(v_e_4272_);
return v_res_4275_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21_x27(lean_object* v_e_4276_, lean_object* v_i_4277_, lean_object* v_n_4278_){
_start:
{
lean_object* v___x_4279_; lean_object* v___x_4280_; lean_object* v___x_4281_; lean_object* v___x_4282_; 
v___x_4279_ = lean_nat_sub(v_n_4278_, v_i_4277_);
v___x_4280_ = lean_unsigned_to_nat(1u);
v___x_4281_ = lean_nat_sub(v___x_4279_, v___x_4280_);
lean_dec(v___x_4279_);
v___x_4282_ = l_Lean_Expr_getRevArg_x21_x27(v_e_4276_, v___x_4281_);
return v___x_4282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21_x27___boxed(lean_object* v_e_4283_, lean_object* v_i_4284_, lean_object* v_n_4285_){
_start:
{
lean_object* v_res_4286_; 
v_res_4286_ = l_Lean_Expr_getArg_x21_x27(v_e_4283_, v_i_4284_, v_n_4285_);
lean_dec(v_n_4285_);
lean_dec(v_i_4284_);
lean_dec_ref(v_e_4283_);
return v_res_4286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArgD(lean_object* v_e_4287_, lean_object* v_i_4288_, lean_object* v_v_u2080_4289_, lean_object* v_n_4290_){
_start:
{
lean_object* v___x_4291_; lean_object* v___x_4292_; lean_object* v___x_4293_; lean_object* v___x_4294_; 
v___x_4291_ = lean_nat_sub(v_n_4290_, v_i_4288_);
v___x_4292_ = lean_unsigned_to_nat(1u);
v___x_4293_ = lean_nat_sub(v___x_4291_, v___x_4292_);
lean_dec(v___x_4291_);
v___x_4294_ = l_Lean_Expr_getRevArgD(v_e_4287_, v___x_4293_, v_v_u2080_4289_);
return v___x_4294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArgD___boxed(lean_object* v_e_4295_, lean_object* v_i_4296_, lean_object* v_v_u2080_4297_, lean_object* v_n_4298_){
_start:
{
lean_object* v_res_4299_; 
v_res_4299_ = l_Lean_Expr_getArgD(v_e_4295_, v_i_4296_, v_v_u2080_4297_, v_n_4298_);
lean_dec(v_n_4298_);
lean_dec_ref(v_v_u2080_4297_);
lean_dec(v_i_4296_);
lean_dec_ref(v_e_4295_);
return v_res_4299_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasLooseBVars(lean_object* v_e_4300_){
_start:
{
lean_object* v___x_4301_; lean_object* v___x_4302_; uint8_t v___x_4303_; 
v___x_4301_ = lean_unsigned_to_nat(0u);
v___x_4302_ = l_Lean_Expr_looseBVarRange(v_e_4300_);
v___x_4303_ = lean_nat_dec_lt(v___x_4301_, v___x_4302_);
lean_dec(v___x_4302_);
return v___x_4303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLooseBVars___boxed(lean_object* v_e_4304_){
_start:
{
uint8_t v_res_4305_; lean_object* v_r_4306_; 
v_res_4305_ = l_Lean_Expr_hasLooseBVars(v_e_4304_);
lean_dec_ref(v_e_4304_);
v_r_4306_ = lean_box(v_res_4305_);
return v_r_4306_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isArrow(lean_object* v_e_4307_){
_start:
{
if (lean_ptr_tag(v_e_4307_) == 7)
{
lean_object* v_body_4308_; uint8_t v___x_4309_; 
v_body_4308_ = lean_ctor_get(v_e_4307_, 2);
v___x_4309_ = l_Lean_Expr_hasLooseBVars(v_body_4308_);
if (v___x_4309_ == 0)
{
uint8_t v___x_4310_; 
v___x_4310_ = 1;
return v___x_4310_;
}
else
{
uint8_t v___x_4311_; 
v___x_4311_ = 0;
return v___x_4311_;
}
}
else
{
uint8_t v___x_4312_; 
v___x_4312_ = 0;
return v___x_4312_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isArrow___boxed(lean_object* v_e_4313_){
_start:
{
uint8_t v_res_4314_; lean_object* v_r_4315_; 
v_res_4314_ = l_Lean_Expr_isArrow(v_e_4313_);
lean_dec_ref(v_e_4313_);
v_r_4315_ = lean_box(v_res_4314_);
return v_r_4315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLooseBVar___boxed(lean_object* v_e_4318_, lean_object* v_bvarIdx_4319_){
_start:
{
uint8_t v_res_4320_; lean_object* v_r_4321_; 
v_res_4320_ = lean_expr_has_loose_bvar(v_e_4318_, v_bvarIdx_4319_);
lean_dec(v_bvarIdx_4319_);
lean_dec_ref(v_e_4318_);
v_r_4321_ = lean_box(v_res_4320_);
return v_r_4321_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasLooseBVarInExplicitDomain(lean_object* v_e_4322_, lean_object* v_bvarIdx_4323_, uint8_t v_considerRange_4324_){
_start:
{
if (lean_ptr_tag(v_e_4322_) == 7)
{
lean_object* v_binderType_4325_; lean_object* v_body_4326_; uint8_t v_binderInfo_4327_; uint8_t v___x_4332_; 
v_binderType_4325_ = lean_ctor_get(v_e_4322_, 1);
v_body_4326_ = lean_ctor_get(v_e_4322_, 2);
v_binderInfo_4327_ = lean_ctor_get_uint8(v_e_4322_, sizeof(void*)*3 + 8);
v___x_4332_ = lean_expr_has_loose_bvar(v_binderType_4325_, v_bvarIdx_4323_);
if (v___x_4332_ == 0)
{
goto v___jp_4328_;
}
else
{
uint8_t v___x_4333_; 
v___x_4333_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_4327_);
if (v___x_4333_ == 0)
{
lean_object* v___x_4334_; uint8_t v___x_4335_; 
v___x_4334_ = lean_unsigned_to_nat(0u);
v___x_4335_ = l_Lean_Expr_hasLooseBVarInExplicitDomain(v_body_4326_, v___x_4334_, v_considerRange_4324_);
if (v___x_4335_ == 0)
{
goto v___jp_4328_;
}
else
{
lean_dec(v_bvarIdx_4323_);
return v___x_4335_;
}
}
else
{
lean_dec(v_bvarIdx_4323_);
return v___x_4333_;
}
}
v___jp_4328_:
{
lean_object* v___x_4329_; lean_object* v___x_4330_; 
v___x_4329_ = lean_unsigned_to_nat(1u);
v___x_4330_ = lean_nat_add(v_bvarIdx_4323_, v___x_4329_);
lean_dec(v_bvarIdx_4323_);
v_e_4322_ = v_body_4326_;
v_bvarIdx_4323_ = v___x_4330_;
goto _start;
}
}
else
{
if (v_considerRange_4324_ == 0)
{
lean_dec(v_bvarIdx_4323_);
return v_considerRange_4324_;
}
else
{
uint8_t v___x_4336_; 
v___x_4336_ = lean_expr_has_loose_bvar(v_e_4322_, v_bvarIdx_4323_);
lean_dec(v_bvarIdx_4323_);
return v___x_4336_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLooseBVarInExplicitDomain___boxed(lean_object* v_e_4337_, lean_object* v_bvarIdx_4338_, lean_object* v_considerRange_4339_){
_start:
{
uint8_t v_considerRange_boxed_4340_; uint8_t v_res_4341_; lean_object* v_r_4342_; 
v_considerRange_boxed_4340_ = lean_unbox(v_considerRange_4339_);
v_res_4341_ = l_Lean_Expr_hasLooseBVarInExplicitDomain(v_e_4337_, v_bvarIdx_4338_, v_considerRange_boxed_4340_);
lean_dec_ref(v_e_4337_);
v_r_4342_ = lean_box(v_res_4341_);
return v_r_4342_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lowerLooseBVars___boxed(lean_object* v_e_4346_, lean_object* v_s_4347_, lean_object* v_d_4348_){
_start:
{
lean_object* v_res_4349_; 
v_res_4349_ = lean_expr_lower_loose_bvars(v_e_4346_, v_s_4347_, v_d_4348_);
lean_dec(v_d_4348_);
lean_dec(v_s_4347_);
lean_dec_ref(v_e_4346_);
return v_res_4349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_liftLooseBVars___boxed(lean_object* v_e_4353_, lean_object* v_s_4354_, lean_object* v_d_4355_){
_start:
{
lean_object* v_res_4356_; 
v_res_4356_ = lean_expr_lift_loose_bvars(v_e_4353_, v_s_4354_, v_d_4355_);
lean_dec(v_d_4355_);
lean_dec(v_s_4354_);
lean_dec_ref(v_e_4353_);
return v_res_4356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_inferImplicit(lean_object* v_e_4357_, lean_object* v_numParams_4358_, uint8_t v_considerRange_4359_){
_start:
{
if (lean_ptr_tag(v_e_4357_) == 7)
{
lean_object* v_binderName_4360_; lean_object* v_binderType_4361_; lean_object* v_body_4362_; uint8_t v_binderInfo_4363_; lean_object* v_zero_4364_; uint8_t v_isZero_4365_; 
v_binderName_4360_ = lean_ctor_get(v_e_4357_, 0);
v_binderType_4361_ = lean_ctor_get(v_e_4357_, 1);
v_body_4362_ = lean_ctor_get(v_e_4357_, 2);
v_binderInfo_4363_ = lean_ctor_get_uint8(v_e_4357_, sizeof(void*)*3 + 8);
v_zero_4364_ = lean_unsigned_to_nat(0u);
v_isZero_4365_ = lean_nat_dec_eq(v_numParams_4358_, v_zero_4364_);
if (v_isZero_4365_ == 0)
{
lean_object* v_one_4366_; lean_object* v_n_4367_; lean_object* v_b_4368_; uint8_t v___x_4369_; 
lean_inc_ref(v_body_4362_);
lean_inc_ref(v_binderType_4361_);
lean_inc(v_binderName_4360_);
lean_dec_ref_known(v_e_4357_, 3);
v_one_4366_ = lean_unsigned_to_nat(1u);
v_n_4367_ = lean_nat_sub(v_numParams_4358_, v_one_4366_);
v_b_4368_ = l_Lean_Expr_inferImplicit(v_body_4362_, v_n_4367_, v_considerRange_4359_);
lean_dec(v_n_4367_);
v___x_4369_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_4363_);
if (v___x_4369_ == 0)
{
lean_object* v___x_4370_; 
v___x_4370_ = l_Lean_Expr_forallE___override(v_binderName_4360_, v_binderType_4361_, v_b_4368_, v_binderInfo_4363_);
return v___x_4370_;
}
else
{
uint8_t v___x_4371_; 
v___x_4371_ = l_Lean_Expr_hasLooseBVarInExplicitDomain(v_b_4368_, v_zero_4364_, v_considerRange_4359_);
if (v___x_4371_ == 0)
{
lean_object* v___x_4372_; 
v___x_4372_ = l_Lean_Expr_forallE___override(v_binderName_4360_, v_binderType_4361_, v_b_4368_, v_binderInfo_4363_);
return v___x_4372_;
}
else
{
uint8_t v___x_4373_; lean_object* v___x_4374_; 
v___x_4373_ = 1;
v___x_4374_ = l_Lean_Expr_forallE___override(v_binderName_4360_, v_binderType_4361_, v_b_4368_, v___x_4373_);
return v___x_4374_;
}
}
}
else
{
return v_e_4357_;
}
}
else
{
return v_e_4357_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_inferImplicit___boxed(lean_object* v_e_4375_, lean_object* v_numParams_4376_, lean_object* v_considerRange_4377_){
_start:
{
uint8_t v_considerRange_boxed_4378_; lean_object* v_res_4379_; 
v_considerRange_boxed_4378_ = lean_unbox(v_considerRange_4377_);
v_res_4379_ = l_Lean_Expr_inferImplicit(v_e_4375_, v_numParams_4376_, v_considerRange_boxed_4378_);
lean_dec(v_numParams_4376_);
return v_res_4379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_explicitToImplicit(lean_object* v_x_4380_){
_start:
{
switch(lean_ptr_tag(v_x_4380_))
{
case 7:
{
lean_object* v_binderName_4381_; lean_object* v_binderType_4382_; lean_object* v_body_4383_; uint8_t v_binderInfo_4384_; lean_object* v___x_4385_; uint8_t v___x_4386_; 
v_binderName_4381_ = lean_ctor_get(v_x_4380_, 0);
lean_inc(v_binderName_4381_);
v_binderType_4382_ = lean_ctor_get(v_x_4380_, 1);
lean_inc_ref(v_binderType_4382_);
v_body_4383_ = lean_ctor_get(v_x_4380_, 2);
lean_inc_ref(v_body_4383_);
v_binderInfo_4384_ = lean_ctor_get_uint8(v_x_4380_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_4380_, 3);
v___x_4385_ = l_Lean_Expr_explicitToImplicit(v_body_4383_);
v___x_4386_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_4384_);
if (v___x_4386_ == 0)
{
lean_object* v___x_4387_; 
v___x_4387_ = l_Lean_Expr_forallE___override(v_binderName_4381_, v_binderType_4382_, v___x_4385_, v_binderInfo_4384_);
return v___x_4387_;
}
else
{
uint8_t v___x_4388_; lean_object* v___x_4389_; 
v___x_4388_ = 1;
v___x_4389_ = l_Lean_Expr_forallE___override(v_binderName_4381_, v_binderType_4382_, v___x_4385_, v___x_4388_);
return v___x_4389_;
}
}
case 6:
{
lean_object* v_binderName_4390_; lean_object* v_binderType_4391_; lean_object* v_body_4392_; uint8_t v_binderInfo_4393_; lean_object* v___x_4394_; uint8_t v___x_4395_; 
v_binderName_4390_ = lean_ctor_get(v_x_4380_, 0);
lean_inc(v_binderName_4390_);
v_binderType_4391_ = lean_ctor_get(v_x_4380_, 1);
lean_inc_ref(v_binderType_4391_);
v_body_4392_ = lean_ctor_get(v_x_4380_, 2);
lean_inc_ref(v_body_4392_);
v_binderInfo_4393_ = lean_ctor_get_uint8(v_x_4380_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_4380_, 3);
v___x_4394_ = l_Lean_Expr_explicitToImplicit(v_body_4392_);
v___x_4395_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_4393_);
if (v___x_4395_ == 0)
{
lean_object* v___x_4396_; 
v___x_4396_ = l_Lean_Expr_lam___override(v_binderName_4390_, v_binderType_4391_, v___x_4394_, v_binderInfo_4393_);
return v___x_4396_;
}
else
{
uint8_t v___x_4397_; lean_object* v___x_4398_; 
v___x_4397_ = 1;
v___x_4398_ = l_Lean_Expr_lam___override(v_binderName_4390_, v_binderType_4391_, v___x_4394_, v___x_4397_);
return v___x_4398_;
}
}
default: 
{
return v_x_4380_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallBinderInfos(lean_object* v_e_4399_, lean_object* v_binderInfos_x3f_4400_){
_start:
{
if (lean_ptr_tag(v_e_4399_) == 7)
{
if (lean_obj_tag(v_binderInfos_x3f_4400_) == 1)
{
lean_object* v_binderName_4401_; lean_object* v_binderType_4402_; lean_object* v_body_4403_; uint8_t v_binderInfo_4404_; lean_object* v_head_4405_; lean_object* v_tail_4406_; lean_object* v_b_4407_; 
v_binderName_4401_ = lean_ctor_get(v_e_4399_, 0);
lean_inc(v_binderName_4401_);
v_binderType_4402_ = lean_ctor_get(v_e_4399_, 1);
lean_inc_ref(v_binderType_4402_);
v_body_4403_ = lean_ctor_get(v_e_4399_, 2);
lean_inc_ref(v_body_4403_);
v_binderInfo_4404_ = lean_ctor_get_uint8(v_e_4399_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_4399_, 3);
v_head_4405_ = lean_ctor_get(v_binderInfos_x3f_4400_, 0);
v_tail_4406_ = lean_ctor_get(v_binderInfos_x3f_4400_, 1);
v_b_4407_ = l_Lean_Expr_updateForallBinderInfos(v_body_4403_, v_tail_4406_);
if (!lean_is_scalar(v_head_4405_))
{
lean_object* v_val_4409_; uint8_t v___x_4410_; lean_object* v___x_4411_; 
v_val_4409_ = lean_ctor_get(v_head_4405_, 0);
v___x_4410_ = lean_unbox(v_val_4409_);
v___x_4411_ = l_Lean_Expr_forallE___override(v_binderName_4401_, v_binderType_4402_, v_b_4407_, v___x_4410_);
return v___x_4411_;
}
else
{
lean_object* v___x_4408_; 
v___x_4408_ = l_Lean_Expr_forallE___override(v_binderName_4401_, v_binderType_4402_, v_b_4407_, v_binderInfo_4404_);
return v___x_4408_;
}
}
else
{
return v_e_4399_;
}
}
else
{
return v_e_4399_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallBinderInfos___boxed(lean_object* v_e_4412_, lean_object* v_binderInfos_x3f_4413_){
_start:
{
lean_object* v_res_4414_; 
v_res_4414_ = l_Lean_Expr_updateForallBinderInfos(v_e_4412_, v_binderInfos_x3f_4413_);
lean_dec(v_binderInfos_x3f_4413_);
return v_res_4414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateBinderNames(lean_object* v_e_4415_, lean_object* v_binderNames_x3f_4416_){
_start:
{
switch(lean_ptr_tag(v_e_4415_))
{
case 7:
{
if (lean_obj_tag(v_binderNames_x3f_4416_) == 1)
{
lean_object* v_binderName_4417_; lean_object* v_binderType_4418_; lean_object* v_body_4419_; uint8_t v_binderInfo_4420_; lean_object* v_head_4421_; lean_object* v_tail_4422_; lean_object* v_b_4423_; 
v_binderName_4417_ = lean_ctor_get(v_e_4415_, 0);
lean_inc(v_binderName_4417_);
v_binderType_4418_ = lean_ctor_get(v_e_4415_, 1);
lean_inc_ref(v_binderType_4418_);
v_body_4419_ = lean_ctor_get(v_e_4415_, 2);
lean_inc_ref(v_body_4419_);
v_binderInfo_4420_ = lean_ctor_get_uint8(v_e_4415_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_4415_, 3);
v_head_4421_ = lean_ctor_get(v_binderNames_x3f_4416_, 0);
lean_inc(v_head_4421_);
v_tail_4422_ = lean_ctor_get(v_binderNames_x3f_4416_, 1);
lean_inc(v_tail_4422_);
lean_dec_ref_known(v_binderNames_x3f_4416_, 2);
v_b_4423_ = l_Lean_Expr_updateBinderNames(v_body_4419_, v_tail_4422_);
if (!lean_is_scalar(v_head_4421_))
{
lean_object* v_val_4425_; lean_object* v___x_4426_; 
lean_dec(v_binderName_4417_);
v_val_4425_ = lean_ctor_get(v_head_4421_, 0);
lean_inc(v_val_4425_);
lean_dec_ref_known(v_head_4421_, 1);
v___x_4426_ = l_Lean_Expr_forallE___override(v_val_4425_, v_binderType_4418_, v_b_4423_, v_binderInfo_4420_);
return v___x_4426_;
}
else
{
lean_object* v___x_4424_; 
v___x_4424_ = l_Lean_Expr_forallE___override(v_binderName_4417_, v_binderType_4418_, v_b_4423_, v_binderInfo_4420_);
return v___x_4424_;
}
}
else
{
lean_dec(v_binderNames_x3f_4416_);
return v_e_4415_;
}
}
case 6:
{
if (lean_obj_tag(v_binderNames_x3f_4416_) == 1)
{
lean_object* v_binderName_4427_; lean_object* v_binderType_4428_; lean_object* v_body_4429_; uint8_t v_binderInfo_4430_; lean_object* v_head_4431_; lean_object* v_tail_4432_; lean_object* v_b_4433_; 
v_binderName_4427_ = lean_ctor_get(v_e_4415_, 0);
lean_inc(v_binderName_4427_);
v_binderType_4428_ = lean_ctor_get(v_e_4415_, 1);
lean_inc_ref(v_binderType_4428_);
v_body_4429_ = lean_ctor_get(v_e_4415_, 2);
lean_inc_ref(v_body_4429_);
v_binderInfo_4430_ = lean_ctor_get_uint8(v_e_4415_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_4415_, 3);
v_head_4431_ = lean_ctor_get(v_binderNames_x3f_4416_, 0);
lean_inc(v_head_4431_);
v_tail_4432_ = lean_ctor_get(v_binderNames_x3f_4416_, 1);
lean_inc(v_tail_4432_);
lean_dec_ref_known(v_binderNames_x3f_4416_, 2);
v_b_4433_ = l_Lean_Expr_updateBinderNames(v_body_4429_, v_tail_4432_);
if (!lean_is_scalar(v_head_4431_))
{
lean_object* v_val_4435_; lean_object* v___x_4436_; 
lean_dec(v_binderName_4427_);
v_val_4435_ = lean_ctor_get(v_head_4431_, 0);
lean_inc(v_val_4435_);
lean_dec_ref_known(v_head_4431_, 1);
v___x_4436_ = l_Lean_Expr_lam___override(v_val_4435_, v_binderType_4428_, v_b_4433_, v_binderInfo_4430_);
return v___x_4436_;
}
else
{
lean_object* v___x_4434_; 
v___x_4434_ = l_Lean_Expr_lam___override(v_binderName_4427_, v_binderType_4428_, v_b_4433_, v_binderInfo_4430_);
return v___x_4434_;
}
}
else
{
lean_dec(v_binderNames_x3f_4416_);
return v_e_4415_;
}
}
default: 
{
lean_dec(v_binderNames_x3f_4416_);
return v_e_4415_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiate___boxed(lean_object* v_e_4439_, lean_object* v_subst_4440_){
_start:
{
lean_object* v_res_4441_; 
v_res_4441_ = lean_expr_instantiate(v_e_4439_, v_subst_4440_);
lean_dec_ref(v_subst_4440_);
lean_dec_ref(v_e_4439_);
return v_res_4441_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiate1___boxed(lean_object* v_e_4444_, lean_object* v_subst_4445_){
_start:
{
lean_object* v_res_4446_; 
v_res_4446_ = lean_expr_instantiate1(v_e_4444_, v_subst_4445_);
lean_dec_ref(v_subst_4445_);
lean_dec_ref(v_e_4444_);
return v_res_4446_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateRev___boxed(lean_object* v_e_4449_, lean_object* v_subst_4450_){
_start:
{
lean_object* v_res_4451_; 
v_res_4451_ = lean_expr_instantiate_rev(v_e_4449_, v_subst_4450_);
lean_dec_ref(v_subst_4450_);
lean_dec_ref(v_e_4449_);
return v_res_4451_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateRange___boxed(lean_object* v_e_4456_, lean_object* v_beginIdx_4457_, lean_object* v_endIdx_4458_, lean_object* v_subst_4459_){
_start:
{
lean_object* v_res_4460_; 
v_res_4460_ = lean_expr_instantiate_range(v_e_4456_, v_beginIdx_4457_, v_endIdx_4458_, v_subst_4459_);
lean_dec_ref(v_subst_4459_);
lean_dec(v_endIdx_4458_);
lean_dec(v_beginIdx_4457_);
lean_dec_ref(v_e_4456_);
return v_res_4460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateRevRange___boxed(lean_object* v_e_4465_, lean_object* v_beginIdx_4466_, lean_object* v_endIdx_4467_, lean_object* v_subst_4468_){
_start:
{
lean_object* v_res_4469_; 
v_res_4469_ = lean_expr_instantiate_rev_range(v_e_4465_, v_beginIdx_4466_, v_endIdx_4467_, v_subst_4468_);
lean_dec_ref(v_subst_4468_);
lean_dec(v_endIdx_4467_);
lean_dec(v_beginIdx_4466_);
lean_dec_ref(v_e_4465_);
return v_res_4469_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_abstract___boxed(lean_object* v_e_4472_, lean_object* v_xs_4473_){
_start:
{
lean_object* v_res_4474_; 
v_res_4474_ = lean_expr_abstract(v_e_4472_, v_xs_4473_);
lean_dec_ref(v_xs_4473_);
lean_dec_ref(v_e_4472_);
return v_res_4474_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_abstractRange___boxed(lean_object* v_e_4478_, lean_object* v_n_4479_, lean_object* v_xs_4480_){
_start:
{
lean_object* v_res_4481_; 
v_res_4481_ = lean_expr_abstract_range(v_e_4478_, v_n_4479_, v_xs_4480_);
lean_dec_ref(v_xs_4480_);
lean_dec(v_n_4479_);
lean_dec_ref(v_e_4478_);
return v_res_4481_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVar(lean_object* v_e_4482_, lean_object* v_fvar_4483_, lean_object* v_v_4484_){
_start:
{
lean_object* v___x_4485_; lean_object* v___x_4486_; lean_object* v___x_4487_; lean_object* v___x_4488_; lean_object* v___x_4489_; 
v___x_4485_ = lean_unsigned_to_nat(1u);
v___x_4486_ = lean_mk_empty_array_with_capacity(v___x_4485_);
v___x_4487_ = lean_array_push(v___x_4486_, v_fvar_4483_);
v___x_4488_ = lean_expr_abstract(v_e_4482_, v___x_4487_);
lean_dec_ref(v___x_4487_);
v___x_4489_ = lean_expr_instantiate1(v___x_4488_, v_v_4484_);
lean_dec_ref(v___x_4488_);
return v___x_4489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVar___boxed(lean_object* v_e_4490_, lean_object* v_fvar_4491_, lean_object* v_v_4492_){
_start:
{
lean_object* v_res_4493_; 
v_res_4493_ = l_Lean_Expr_replaceFVar(v_e_4490_, v_fvar_4491_, v_v_4492_);
lean_dec_ref(v_v_4492_);
lean_dec_ref(v_e_4490_);
return v_res_4493_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVarId(lean_object* v_e_4494_, lean_object* v_fvarId_4495_, lean_object* v_v_4496_){
_start:
{
lean_object* v___x_4497_; lean_object* v___x_4498_; 
v___x_4497_ = l_Lean_Expr_fvar___override(v_fvarId_4495_);
v___x_4498_ = l_Lean_Expr_replaceFVar(v_e_4494_, v___x_4497_, v_v_4496_);
return v___x_4498_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVarId___boxed(lean_object* v_e_4499_, lean_object* v_fvarId_4500_, lean_object* v_v_4501_){
_start:
{
lean_object* v_res_4502_; 
v_res_4502_ = l_Lean_Expr_replaceFVarId(v_e_4499_, v_fvarId_4500_, v_v_4501_);
lean_dec_ref(v_v_4501_);
lean_dec_ref(v_e_4499_);
return v_res_4502_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVars(lean_object* v_e_4503_, lean_object* v_fvars_4504_, lean_object* v_vs_4505_){
_start:
{
lean_object* v___x_4506_; lean_object* v___x_4507_; 
v___x_4506_ = lean_expr_abstract(v_e_4503_, v_fvars_4504_);
v___x_4507_ = lean_expr_instantiate_rev(v___x_4506_, v_vs_4505_);
lean_dec_ref(v___x_4506_);
return v___x_4507_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVars___boxed(lean_object* v_e_4508_, lean_object* v_fvars_4509_, lean_object* v_vs_4510_){
_start:
{
lean_object* v_res_4511_; 
v_res_4511_ = l_Lean_Expr_replaceFVars(v_e_4508_, v_fvars_4509_, v_vs_4510_);
lean_dec_ref(v_vs_4510_);
lean_dec_ref(v_fvars_4509_);
lean_dec_ref(v_e_4508_);
return v_res_4511_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAtomic(lean_object* v_x_4514_){
_start:
{
switch(lean_ptr_tag(v_x_4514_))
{
case 4:
{
uint8_t v___x_4515_; 
v___x_4515_ = 1;
return v___x_4515_;
}
case 3:
{
uint8_t v___x_4516_; 
v___x_4516_ = 1;
return v___x_4516_;
}
case 0:
{
uint8_t v___x_4517_; 
v___x_4517_ = 1;
return v___x_4517_;
}
case 9:
{
uint8_t v___x_4518_; 
v___x_4518_ = 1;
return v___x_4518_;
}
case 2:
{
uint8_t v___x_4519_; 
v___x_4519_ = 1;
return v___x_4519_;
}
case 1:
{
uint8_t v___x_4520_; 
v___x_4520_ = 1;
return v___x_4520_;
}
default: 
{
uint8_t v___x_4521_; 
v___x_4521_ = 0;
return v___x_4521_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAtomic___boxed(lean_object* v_x_4522_){
_start:
{
uint8_t v_res_4523_; lean_object* v_r_4524_; 
v_res_4523_ = l_Lean_Expr_isAtomic(v_x_4522_);
lean_dec_ref(v_x_4522_);
v_r_4524_ = lean_box(v_res_4523_);
return v_r_4524_;
}
}
static lean_object* _init_l_Lean_mkDecIsTrue___closed__3(void){
_start:
{
lean_object* v___x_4530_; lean_object* v___x_4531_; lean_object* v___x_4532_; 
v___x_4530_ = lean_box(0);
v___x_4531_ = ((lean_object*)(l_Lean_mkDecIsTrue___closed__2));
v___x_4532_ = l_Lean_Expr_const___override(v___x_4531_, v___x_4530_);
return v___x_4532_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDecIsTrue(lean_object* v_pred_4533_, lean_object* v_proof_4534_){
_start:
{
lean_object* v___x_4535_; lean_object* v___x_4536_; 
v___x_4535_ = lean_obj_once(&l_Lean_mkDecIsTrue___closed__3, &l_Lean_mkDecIsTrue___closed__3_once, _init_l_Lean_mkDecIsTrue___closed__3);
v___x_4536_ = l_Lean_mkAppB(v___x_4535_, v_pred_4533_, v_proof_4534_);
return v___x_4536_;
}
}
static lean_object* _init_l_Lean_mkDecIsFalse___closed__2(void){
_start:
{
lean_object* v___x_4541_; lean_object* v___x_4542_; lean_object* v___x_4543_; 
v___x_4541_ = lean_box(0);
v___x_4542_ = ((lean_object*)(l_Lean_mkDecIsFalse___closed__1));
v___x_4543_ = l_Lean_Expr_const___override(v___x_4542_, v___x_4541_);
return v___x_4543_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDecIsFalse(lean_object* v_pred_4544_, lean_object* v_proof_4545_){
_start:
{
lean_object* v___x_4546_; lean_object* v___x_4547_; 
v___x_4546_ = lean_obj_once(&l_Lean_mkDecIsFalse___closed__2, &l_Lean_mkDecIsFalse___closed__2_once, _init_l_Lean_mkDecIsFalse___closed__2);
v___x_4547_ = l_Lean_mkAppB(v___x_4546_, v_pred_4544_, v_proof_4545_);
return v___x_4547_;
}
}
static lean_object* _init_l_Lean_instInhabitedExprStructEq_default(void){
_start:
{
lean_object* v___x_4548_; 
v___x_4548_ = lean_obj_once(&l_Lean_instInhabitedExpr___closed__2, &l_Lean_instInhabitedExpr___closed__2_once, _init_l_Lean_instInhabitedExpr___closed__2);
return v___x_4548_;
}
}
static lean_object* _init_l_Lean_instInhabitedExprStructEq(void){
_start:
{
lean_object* v___x_4549_; 
v___x_4549_ = l_Lean_instInhabitedExprStructEq_default;
return v___x_4549_;
}
}
LEAN_EXPORT lean_object* l_Lean_instCoeExprExprStructEq___lam__0(lean_object* v_val_4550_){
_start:
{
lean_inc_ref(v_val_4550_);
return v_val_4550_;
}
}
LEAN_EXPORT lean_object* l_Lean_instCoeExprExprStructEq___lam__0___boxed(lean_object* v_val_4551_){
_start:
{
lean_object* v_res_4552_; 
v_res_4552_ = l_Lean_instCoeExprExprStructEq___lam__0(v_val_4551_);
lean_dec_ref(v_val_4551_);
return v_res_4552_;
}
}
LEAN_EXPORT uint8_t l_Lean_ExprStructEq_beq(lean_object* v_x_4555_, lean_object* v_x_4556_){
_start:
{
uint8_t v___x_4557_; 
v___x_4557_ = lean_expr_equal(v_x_4555_, v_x_4556_);
return v___x_4557_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExprStructEq_beq___boxed(lean_object* v_x_4558_, lean_object* v_x_4559_){
_start:
{
uint8_t v_res_4560_; lean_object* v_r_4561_; 
v_res_4560_ = l_Lean_ExprStructEq_beq(v_x_4558_, v_x_4559_);
lean_dec_ref(v_x_4559_);
lean_dec_ref(v_x_4558_);
v_r_4561_ = lean_box(v_res_4560_);
return v_r_4561_;
}
}
LEAN_EXPORT uint64_t l_Lean_ExprStructEq_hash(lean_object* v_x_4562_){
_start:
{
uint64_t v___x_4563_; 
v___x_4563_ = l_Lean_Expr_hash(v_x_4562_);
return v___x_4563_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExprStructEq_hash___boxed(lean_object* v_x_4564_){
_start:
{
uint64_t v_res_4565_; lean_object* v_r_4566_; 
v_res_4565_ = l_Lean_ExprStructEq_hash(v_x_4564_);
lean_dec_ref(v_x_4564_);
v_r_4566_ = lean_box_uint64(v_res_4565_);
return v_r_4566_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux(lean_object* v_revArgs_4573_, lean_object* v_start_4574_, lean_object* v_b_4575_, lean_object* v_i_4576_){
_start:
{
uint8_t v___x_4577_; 
v___x_4577_ = lean_nat_dec_le(v_i_4576_, v_start_4574_);
if (v___x_4577_ == 0)
{
lean_object* v___x_4578_; lean_object* v___x_4579_; lean_object* v_i_4580_; lean_object* v___x_4581_; lean_object* v___x_4582_; 
v___x_4578_ = l_Lean_instInhabitedExpr;
v___x_4579_ = lean_unsigned_to_nat(1u);
v_i_4580_ = lean_nat_sub(v_i_4576_, v___x_4579_);
lean_dec(v_i_4576_);
v___x_4581_ = lean_array_get_borrowed(v___x_4578_, v_revArgs_4573_, v_i_4580_);
lean_inc(v___x_4581_);
v___x_4582_ = l_Lean_Expr_app___override(v_b_4575_, v___x_4581_);
v_b_4575_ = v___x_4582_;
v_i_4576_ = v_i_4580_;
goto _start;
}
else
{
lean_dec(v_i_4576_);
return v_b_4575_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux___boxed(lean_object* v_revArgs_4584_, lean_object* v_start_4585_, lean_object* v_b_4586_, lean_object* v_i_4587_){
_start:
{
lean_object* v_res_4588_; 
v_res_4588_ = l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux(v_revArgs_4584_, v_start_4585_, v_b_4586_, v_i_4587_);
lean_dec(v_start_4585_);
lean_dec_ref(v_revArgs_4584_);
return v_res_4588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkAppRevRange(lean_object* v_f_4589_, lean_object* v_beginIdx_4590_, lean_object* v_endIdx_4591_, lean_object* v_revArgs_4592_){
_start:
{
lean_object* v___x_4593_; 
v___x_4593_ = l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux(v_revArgs_4592_, v_beginIdx_4590_, v_f_4589_, v_endIdx_4591_);
return v___x_4593_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkAppRevRange___boxed(lean_object* v_f_4594_, lean_object* v_beginIdx_4595_, lean_object* v_endIdx_4596_, lean_object* v_revArgs_4597_){
_start:
{
lean_object* v_res_4598_; 
v_res_4598_ = l_Lean_Expr_mkAppRevRange(v_f_4594_, v_beginIdx_4595_, v_endIdx_4596_, v_revArgs_4597_);
lean_dec_ref(v_revArgs_4597_);
lean_dec(v_beginIdx_4595_);
return v_res_4598_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_betaRev_go(lean_object* v_revArgs_4599_, uint8_t v_useZeta_4600_, uint8_t v_preserveMData_4601_, lean_object* v_sz_4602_, lean_object* v_e_4603_, lean_object* v_i_4604_){
_start:
{
switch(lean_ptr_tag(v_e_4603_))
{
case 6:
{
lean_object* v_body_4610_; lean_object* v___x_4611_; lean_object* v___x_4612_; uint8_t v___x_4613_; 
v_body_4610_ = lean_ctor_get(v_e_4603_, 2);
lean_inc_ref(v_body_4610_);
lean_dec_ref_known(v_e_4603_, 3);
v___x_4611_ = lean_unsigned_to_nat(1u);
v___x_4612_ = lean_nat_add(v_i_4604_, v___x_4611_);
lean_dec(v_i_4604_);
v___x_4613_ = lean_nat_dec_lt(v___x_4612_, v_sz_4602_);
if (v___x_4613_ == 0)
{
lean_object* v___x_4614_; 
lean_dec(v___x_4612_);
v___x_4614_ = lean_expr_instantiate(v_body_4610_, v_revArgs_4599_);
lean_dec_ref(v_body_4610_);
return v___x_4614_;
}
else
{
v_e_4603_ = v_body_4610_;
v_i_4604_ = v___x_4612_;
goto _start;
}
}
case 8:
{
if (v_useZeta_4600_ == 0)
{
goto v___jp_4605_;
}
else
{
lean_object* v_value_4616_; lean_object* v_body_4617_; uint8_t v___x_4618_; 
v_value_4616_ = lean_ctor_get(v_e_4603_, 2);
v_body_4617_ = lean_ctor_get(v_e_4603_, 3);
v___x_4618_ = lean_nat_dec_lt(v_i_4604_, v_sz_4602_);
if (v___x_4618_ == 0)
{
goto v___jp_4605_;
}
else
{
lean_object* v___x_4619_; 
lean_inc_ref(v_body_4617_);
lean_inc_ref(v_value_4616_);
lean_dec_ref_known(v_e_4603_, 4);
v___x_4619_ = lean_expr_instantiate1(v_body_4617_, v_value_4616_);
lean_dec_ref(v_value_4616_);
lean_dec_ref(v_body_4617_);
v_e_4603_ = v___x_4619_;
goto _start;
}
}
}
case 10:
{
if (v_preserveMData_4601_ == 0)
{
lean_object* v_expr_4621_; 
v_expr_4621_ = lean_ctor_get(v_e_4603_, 1);
lean_inc_ref(v_expr_4621_);
lean_dec_ref_known(v_e_4603_, 2);
v_e_4603_ = v_expr_4621_;
goto _start;
}
else
{
goto v___jp_4605_;
}
}
default: 
{
goto v___jp_4605_;
}
}
v___jp_4605_:
{
lean_object* v_n_4606_; lean_object* v___x_4607_; lean_object* v___x_4608_; lean_object* v___x_4609_; 
v_n_4606_ = lean_nat_sub(v_sz_4602_, v_i_4604_);
lean_dec(v_i_4604_);
v___x_4607_ = lean_expr_instantiate_range(v_e_4603_, v_n_4606_, v_sz_4602_, v_revArgs_4599_);
lean_dec_ref(v_e_4603_);
v___x_4608_ = lean_unsigned_to_nat(0u);
v___x_4609_ = l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux(v_revArgs_4599_, v___x_4608_, v___x_4607_, v_n_4606_);
return v___x_4609_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_betaRev_go___boxed(lean_object* v_revArgs_4623_, lean_object* v_useZeta_4624_, lean_object* v_preserveMData_4625_, lean_object* v_sz_4626_, lean_object* v_e_4627_, lean_object* v_i_4628_){
_start:
{
uint8_t v_useZeta_boxed_4629_; uint8_t v_preserveMData_boxed_4630_; lean_object* v_res_4631_; 
v_useZeta_boxed_4629_ = lean_unbox(v_useZeta_4624_);
v_preserveMData_boxed_4630_ = lean_unbox(v_preserveMData_4625_);
v_res_4631_ = l___private_Lean_Expr_0__Lean_Expr_betaRev_go(v_revArgs_4623_, v_useZeta_boxed_4629_, v_preserveMData_boxed_4630_, v_sz_4626_, v_e_4627_, v_i_4628_);
lean_dec(v_sz_4626_);
lean_dec_ref(v_revArgs_4623_);
return v_res_4631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_betaRev(lean_object* v_f_4632_, lean_object* v_revArgs_4633_, uint8_t v_useZeta_4634_, uint8_t v_preserveMData_4635_){
_start:
{
lean_object* v_sz_4636_; lean_object* v___x_4637_; uint8_t v___x_4638_; 
v_sz_4636_ = lean_array_get_size(v_revArgs_4633_);
v___x_4637_ = lean_unsigned_to_nat(0u);
v___x_4638_ = lean_nat_dec_eq(v_sz_4636_, v___x_4637_);
if (v___x_4638_ == 0)
{
lean_object* v___x_4639_; 
v___x_4639_ = l___private_Lean_Expr_0__Lean_Expr_betaRev_go(v_revArgs_4633_, v_useZeta_4634_, v_preserveMData_4635_, v_sz_4636_, v_f_4632_, v___x_4637_);
return v___x_4639_;
}
else
{
return v_f_4632_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_betaRev___boxed(lean_object* v_f_4640_, lean_object* v_revArgs_4641_, lean_object* v_useZeta_4642_, lean_object* v_preserveMData_4643_){
_start:
{
uint8_t v_useZeta_boxed_4644_; uint8_t v_preserveMData_boxed_4645_; lean_object* v_res_4646_; 
v_useZeta_boxed_4644_ = lean_unbox(v_useZeta_4642_);
v_preserveMData_boxed_4645_ = lean_unbox(v_preserveMData_4643_);
v_res_4646_ = l_Lean_Expr_betaRev(v_f_4640_, v_revArgs_4641_, v_useZeta_boxed_4644_, v_preserveMData_boxed_4645_);
lean_dec_ref(v_revArgs_4641_);
return v_res_4646_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_beta(lean_object* v_f_4647_, lean_object* v_args_4648_){
_start:
{
lean_object* v___x_4649_; uint8_t v___x_4650_; lean_object* v___x_4651_; 
v___x_4649_ = l_Array_reverse___redArg(v_args_4648_);
v___x_4650_ = 0;
v___x_4651_ = l_Lean_Expr_betaRev(v_f_4647_, v___x_4649_, v___x_4650_, v___x_4650_);
lean_dec_ref(v___x_4649_);
return v___x_4651_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadLambdas(lean_object* v_x_4652_){
_start:
{
switch(lean_ptr_tag(v_x_4652_))
{
case 6:
{
lean_object* v_body_4653_; lean_object* v___x_4654_; lean_object* v___x_4655_; lean_object* v___x_4656_; 
v_body_4653_ = lean_ctor_get(v_x_4652_, 2);
v___x_4654_ = l_Lean_Expr_getNumHeadLambdas(v_body_4653_);
v___x_4655_ = lean_unsigned_to_nat(1u);
v___x_4656_ = lean_nat_add(v___x_4654_, v___x_4655_);
lean_dec(v___x_4654_);
return v___x_4656_;
}
case 10:
{
lean_object* v_expr_4657_; 
v_expr_4657_ = lean_ctor_get(v_x_4652_, 1);
v_x_4652_ = v_expr_4657_;
goto _start;
}
default: 
{
lean_object* v___x_4659_; 
v___x_4659_ = lean_unsigned_to_nat(0u);
return v___x_4659_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadLambdas___boxed(lean_object* v_x_4660_){
_start:
{
lean_object* v_res_4661_; 
v_res_4661_ = l_Lean_Expr_getNumHeadLambdas(v_x_4660_);
lean_dec_ref(v_x_4660_);
return v_res_4661_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getLambdaBody(lean_object* v_x_4662_){
_start:
{
switch(lean_ptr_tag(v_x_4662_))
{
case 6:
{
lean_object* v_body_4663_; 
v_body_4663_ = lean_ctor_get(v_x_4662_, 2);
v_x_4662_ = v_body_4663_;
goto _start;
}
case 10:
{
lean_object* v_expr_4665_; 
v_expr_4665_ = lean_ctor_get(v_x_4662_, 1);
v_x_4662_ = v_expr_4665_;
goto _start;
}
default: 
{
lean_inc_ref(v_x_4662_);
return v_x_4662_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getLambdaBody___boxed(lean_object* v_x_4667_){
_start:
{
lean_object* v_res_4668_; 
v_res_4668_ = l_Lean_Expr_getLambdaBody(v_x_4667_);
lean_dec_ref(v_x_4667_);
return v_res_4668_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isHeadBetaTargetFn(uint8_t v_useZeta_4669_, lean_object* v_x_4670_){
_start:
{
switch(lean_ptr_tag(v_x_4670_))
{
case 6:
{
uint8_t v___x_4671_; 
v___x_4671_ = 1;
return v___x_4671_;
}
case 8:
{
if (v_useZeta_4669_ == 0)
{
return v_useZeta_4669_;
}
else
{
lean_object* v_body_4672_; 
v_body_4672_ = lean_ctor_get(v_x_4670_, 3);
v_x_4670_ = v_body_4672_;
goto _start;
}
}
case 10:
{
lean_object* v_expr_4674_; 
v_expr_4674_ = lean_ctor_get(v_x_4670_, 1);
v_x_4670_ = v_expr_4674_;
goto _start;
}
default: 
{
uint8_t v___x_4676_; 
v___x_4676_ = 0;
return v___x_4676_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isHeadBetaTargetFn___boxed(lean_object* v_useZeta_4677_, lean_object* v_x_4678_){
_start:
{
uint8_t v_useZeta_boxed_4679_; uint8_t v_res_4680_; lean_object* v_r_4681_; 
v_useZeta_boxed_4679_ = lean_unbox(v_useZeta_4677_);
v_res_4680_ = l_Lean_Expr_isHeadBetaTargetFn(v_useZeta_boxed_4679_, v_x_4678_);
lean_dec_ref(v_x_4678_);
v_r_4681_ = lean_box(v_res_4680_);
return v_r_4681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_headBeta(lean_object* v_e_4682_){
_start:
{
lean_object* v_f_4683_; uint8_t v___x_4684_; uint8_t v___x_4685_; 
v_f_4683_ = l_Lean_Expr_getAppFn(v_e_4682_);
v___x_4684_ = 0;
v___x_4685_ = l_Lean_Expr_isHeadBetaTargetFn(v___x_4684_, v_f_4683_);
if (v___x_4685_ == 0)
{
lean_dec_ref(v_f_4683_);
lean_inc_ref(v_e_4682_);
return v_e_4682_;
}
else
{
uint8_t v___x_4686_; 
v___x_4686_ = l_Lean_Expr_isApp(v_e_4682_);
if (v___x_4686_ == 0)
{
lean_object* v___x_4687_; lean_object* v___x_4688_; 
v___x_4687_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v___x_4688_ = l_Lean_Expr_betaRev(v_f_4683_, v___x_4687_, v___x_4684_, v___x_4684_);
return v___x_4688_;
}
else
{
lean_object* v___x_4689_; lean_object* v___x_4690_; lean_object* v___x_4691_; lean_object* v___x_4692_; 
v___x_4689_ = l_Lean_Expr_getAppNumArgs(v_e_4682_);
v___x_4690_ = lean_mk_empty_array_with_capacity(v___x_4689_);
lean_dec(v___x_4689_);
v___x_4691_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_e_4682_, v___x_4690_);
v___x_4692_ = l_Lean_Expr_betaRev(v_f_4683_, v___x_4691_, v___x_4684_, v___x_4684_);
lean_dec_ref(v___x_4691_);
return v___x_4692_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_headBeta___boxed(lean_object* v_e_4693_){
_start:
{
lean_object* v_res_4694_; 
v_res_4694_ = l_Lean_Expr_headBeta(v_e_4693_);
lean_dec_ref(v_e_4693_);
return v_res_4694_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isHeadBetaTarget(lean_object* v_e_4695_, uint8_t v_useZeta_4696_){
_start:
{
uint8_t v___x_4697_; 
v___x_4697_ = l_Lean_Expr_isApp(v_e_4695_);
if (v___x_4697_ == 0)
{
return v___x_4697_;
}
else
{
lean_object* v___x_4698_; uint8_t v___x_4699_; 
v___x_4698_ = l_Lean_Expr_getAppFn(v_e_4695_);
v___x_4699_ = l_Lean_Expr_isHeadBetaTargetFn(v_useZeta_4696_, v___x_4698_);
lean_dec_ref(v___x_4698_);
return v___x_4699_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isHeadBetaTarget___boxed(lean_object* v_e_4700_, lean_object* v_useZeta_4701_){
_start:
{
uint8_t v_useZeta_boxed_4702_; uint8_t v_res_4703_; lean_object* v_r_4704_; 
v_useZeta_boxed_4702_ = lean_unbox(v_useZeta_4701_);
v_res_4703_ = l_Lean_Expr_isHeadBetaTarget(v_e_4700_, v_useZeta_boxed_4702_);
lean_dec_ref(v_e_4700_);
v_r_4704_ = lean_box(v_res_4703_);
return v_r_4704_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_etaExpandedBody(lean_object* v_x_4705_, lean_object* v_x_4706_, lean_object* v_x_4707_){
_start:
{
lean_object* v_f_4709_; 
if (lean_ptr_tag(v_x_4705_) == 5)
{
lean_object* v_arg_4713_; 
v_arg_4713_ = lean_ctor_get(v_x_4705_, 1);
if (lean_ptr_tag(v_arg_4713_) == 0)
{
lean_object* v_fn_4714_; lean_object* v_deBruijnIndex_4715_; lean_object* v_zero_4716_; uint8_t v_isZero_4717_; 
v_fn_4714_ = lean_ctor_get(v_x_4705_, 0);
v_deBruijnIndex_4715_ = lean_ctor_get(v_arg_4713_, 0);
v_zero_4716_ = lean_unsigned_to_nat(0u);
v_isZero_4717_ = lean_nat_dec_eq(v_x_4706_, v_zero_4716_);
if (v_isZero_4717_ == 1)
{
lean_dec(v_x_4707_);
lean_dec(v_x_4706_);
v_f_4709_ = v_x_4705_;
goto v___jp_4708_;
}
else
{
uint8_t v___x_4718_; 
lean_inc(v_deBruijnIndex_4715_);
lean_inc_ref(v_fn_4714_);
lean_dec_ref_known(v_x_4705_, 2);
v___x_4718_ = lean_nat_dec_eq(v_deBruijnIndex_4715_, v_x_4707_);
lean_dec(v_deBruijnIndex_4715_);
if (v___x_4718_ == 0)
{
lean_object* v___x_4719_; 
lean_dec_ref(v_fn_4714_);
lean_dec(v_x_4707_);
lean_dec(v_x_4706_);
v___x_4719_ = lean_box(0);
return v___x_4719_;
}
else
{
lean_object* v_one_4720_; lean_object* v_n_4721_; lean_object* v___x_4722_; 
v_one_4720_ = lean_unsigned_to_nat(1u);
v_n_4721_ = lean_nat_sub(v_x_4706_, v_one_4720_);
lean_dec(v_x_4706_);
v___x_4722_ = lean_nat_add(v_x_4707_, v_one_4720_);
lean_dec(v_x_4707_);
v_x_4705_ = v_fn_4714_;
v_x_4706_ = v_n_4721_;
v_x_4707_ = v___x_4722_;
goto _start;
}
}
}
else
{
lean_object* v_zero_4724_; uint8_t v_isZero_4725_; 
lean_dec(v_x_4707_);
v_zero_4724_ = lean_unsigned_to_nat(0u);
v_isZero_4725_ = lean_nat_dec_eq(v_x_4706_, v_zero_4724_);
lean_dec(v_x_4706_);
if (v_isZero_4725_ == 1)
{
v_f_4709_ = v_x_4705_;
goto v___jp_4708_;
}
else
{
lean_object* v___x_4726_; 
lean_dec_ref_known(v_x_4705_, 2);
v___x_4726_ = lean_box(0);
return v___x_4726_;
}
}
}
else
{
lean_object* v_zero_4727_; uint8_t v_isZero_4728_; 
lean_dec(v_x_4707_);
v_zero_4727_ = lean_unsigned_to_nat(0u);
v_isZero_4728_ = lean_nat_dec_eq(v_x_4706_, v_zero_4727_);
lean_dec(v_x_4706_);
if (v_isZero_4728_ == 1)
{
v_f_4709_ = v_x_4705_;
goto v___jp_4708_;
}
else
{
lean_object* v___x_4729_; 
lean_dec_ref(v_x_4705_);
v___x_4729_ = lean_box(0);
return v___x_4729_;
}
}
v___jp_4708_:
{
uint8_t v___x_4710_; 
v___x_4710_ = l_Lean_Expr_hasLooseBVars(v_f_4709_);
if (v___x_4710_ == 0)
{
lean_object* v___x_4711_; 
v___x_4711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4711_, 0, v_f_4709_);
return v___x_4711_;
}
else
{
lean_object* v___x_4712_; 
lean_dec_ref(v_f_4709_);
v___x_4712_ = lean_box(0);
return v___x_4712_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_etaExpandedAux(lean_object* v_x_4730_, lean_object* v_x_4731_){
_start:
{
if (lean_ptr_tag(v_x_4730_) == 6)
{
lean_object* v_body_4732_; lean_object* v___x_4733_; lean_object* v___x_4734_; 
v_body_4732_ = lean_ctor_get(v_x_4730_, 2);
lean_inc_ref(v_body_4732_);
lean_dec_ref_known(v_x_4730_, 3);
v___x_4733_ = lean_unsigned_to_nat(1u);
v___x_4734_ = lean_nat_add(v_x_4731_, v___x_4733_);
lean_dec(v_x_4731_);
v_x_4730_ = v_body_4732_;
v_x_4731_ = v___x_4734_;
goto _start;
}
else
{
lean_object* v___x_4736_; lean_object* v___x_4737_; 
v___x_4736_ = lean_unsigned_to_nat(0u);
v___x_4737_ = l___private_Lean_Expr_0__Lean_Expr_etaExpandedBody(v_x_4730_, v_x_4731_, v___x_4736_);
return v___x_4737_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_etaExpanded_x3f(lean_object* v_e_4738_){
_start:
{
lean_object* v___x_4739_; lean_object* v___x_4740_; 
v___x_4739_ = lean_unsigned_to_nat(0u);
v___x_4740_ = l___private_Lean_Expr_0__Lean_Expr_etaExpandedAux(v_e_4738_, v___x_4739_);
return v___x_4740_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_etaExpandedStrict_x3f(lean_object* v_x_4741_){
_start:
{
if (lean_ptr_tag(v_x_4741_) == 6)
{
lean_object* v_body_4742_; lean_object* v___x_4743_; lean_object* v___x_4744_; 
v_body_4742_ = lean_ctor_get(v_x_4741_, 2);
lean_inc_ref(v_body_4742_);
lean_dec_ref_known(v_x_4741_, 3);
v___x_4743_ = lean_unsigned_to_nat(1u);
v___x_4744_ = l___private_Lean_Expr_0__Lean_Expr_etaExpandedAux(v_body_4742_, v___x_4743_);
return v___x_4744_;
}
else
{
lean_object* v___x_4745_; 
lean_dec_ref(v_x_4741_);
v___x_4745_ = lean_box(0);
return v___x_4745_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getOptParamDefault_x3f(lean_object* v_e_4749_){
_start:
{
lean_object* v___x_4750_; lean_object* v___x_4751_; uint8_t v___x_4752_; 
v___x_4750_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4751_ = lean_unsigned_to_nat(2u);
v___x_4752_ = l_Lean_Expr_isAppOfArity(v_e_4749_, v___x_4750_, v___x_4751_);
if (v___x_4752_ == 0)
{
lean_object* v___x_4753_; 
v___x_4753_ = lean_box(0);
return v___x_4753_;
}
else
{
lean_object* v___x_4754_; lean_object* v___x_4755_; 
v___x_4754_ = l_Lean_Expr_appArg_x21(v_e_4749_);
v___x_4755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4755_, 0, v___x_4754_);
return v___x_4755_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getOptParamDefault_x3f___boxed(lean_object* v_e_4756_){
_start:
{
lean_object* v_res_4757_; 
v_res_4757_ = l_Lean_Expr_getOptParamDefault_x3f(v_e_4756_);
lean_dec_ref(v_e_4756_);
return v_res_4757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAutoParamTactic_x3f(lean_object* v_e_4761_){
_start:
{
lean_object* v___x_4762_; lean_object* v___x_4763_; uint8_t v___x_4764_; 
v___x_4762_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4763_ = lean_unsigned_to_nat(2u);
v___x_4764_ = l_Lean_Expr_isAppOfArity(v_e_4761_, v___x_4762_, v___x_4763_);
if (v___x_4764_ == 0)
{
lean_object* v___x_4765_; 
v___x_4765_ = lean_box(0);
return v___x_4765_;
}
else
{
lean_object* v___x_4766_; lean_object* v___x_4767_; 
v___x_4766_ = l_Lean_Expr_appArg_x21(v_e_4761_);
v___x_4767_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4767_, 0, v___x_4766_);
return v___x_4767_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAutoParamTactic_x3f___boxed(lean_object* v_e_4768_){
_start:
{
lean_object* v_res_4769_; 
v_res_4769_ = l_Lean_Expr_getAutoParamTactic_x3f(v_e_4768_);
lean_dec_ref(v_e_4768_);
return v_res_4769_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isOutParam(lean_object* v_e_4773_){
_start:
{
lean_object* v___x_4774_; lean_object* v___x_4775_; uint8_t v___x_4776_; 
v___x_4774_ = ((lean_object*)(l_Lean_Expr_isOutParam___closed__1));
v___x_4775_ = lean_unsigned_to_nat(1u);
v___x_4776_ = l_Lean_Expr_isAppOfArity(v_e_4773_, v___x_4774_, v___x_4775_);
return v___x_4776_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isOutParam___boxed(lean_object* v_e_4777_){
_start:
{
uint8_t v_res_4778_; lean_object* v_r_4779_; 
v_res_4778_ = l_Lean_Expr_isOutParam(v_e_4777_);
lean_dec_ref(v_e_4777_);
v_r_4779_ = lean_box(v_res_4778_);
return v_r_4779_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isSemiOutParam(lean_object* v_e_4783_){
_start:
{
lean_object* v___x_4784_; lean_object* v___x_4785_; uint8_t v___x_4786_; 
v___x_4784_ = ((lean_object*)(l_Lean_Expr_isSemiOutParam___closed__1));
v___x_4785_ = lean_unsigned_to_nat(1u);
v___x_4786_ = l_Lean_Expr_isAppOfArity(v_e_4783_, v___x_4784_, v___x_4785_);
return v___x_4786_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isSemiOutParam___boxed(lean_object* v_e_4787_){
_start:
{
uint8_t v_res_4788_; lean_object* v_r_4789_; 
v_res_4788_ = l_Lean_Expr_isSemiOutParam(v_e_4787_);
lean_dec_ref(v_e_4787_);
v_r_4789_ = lean_box(v_res_4788_);
return v_r_4789_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isOptParam(lean_object* v_e_4790_){
_start:
{
lean_object* v___x_4791_; lean_object* v___x_4792_; uint8_t v___x_4793_; 
v___x_4791_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4792_ = lean_unsigned_to_nat(2u);
v___x_4793_ = l_Lean_Expr_isAppOfArity(v_e_4790_, v___x_4791_, v___x_4792_);
return v___x_4793_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isOptParam___boxed(lean_object* v_e_4794_){
_start:
{
uint8_t v_res_4795_; lean_object* v_r_4796_; 
v_res_4795_ = l_Lean_Expr_isOptParam(v_e_4794_);
lean_dec_ref(v_e_4794_);
v_r_4796_ = lean_box(v_res_4795_);
return v_r_4796_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAutoParam(lean_object* v_e_4797_){
_start:
{
lean_object* v___x_4798_; lean_object* v___x_4799_; uint8_t v___x_4800_; 
v___x_4798_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4799_ = lean_unsigned_to_nat(2u);
v___x_4800_ = l_Lean_Expr_isAppOfArity(v_e_4797_, v___x_4798_, v___x_4799_);
return v___x_4800_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAutoParam___boxed(lean_object* v_e_4801_){
_start:
{
uint8_t v_res_4802_; lean_object* v_r_4803_; 
v_res_4802_ = l_Lean_Expr_isAutoParam(v_e_4801_);
lean_dec_ref(v_e_4801_);
v_r_4803_ = lean_box(v_res_4802_);
return v_r_4803_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isTypeAnnotation(lean_object* v_e_4804_){
_start:
{
lean_object* v___x_4805_; 
v___x_4805_ = l_Lean_Expr_getAppFn(v_e_4804_);
if (lean_ptr_tag(v___x_4805_) == 4)
{
lean_object* v_declName_4806_; lean_object* v___x_4807_; uint8_t v___x_4808_; 
v_declName_4806_ = lean_ctor_get(v___x_4805_, 0);
lean_inc(v_declName_4806_);
lean_dec_ref_known(v___x_4805_, 2);
v___x_4807_ = ((lean_object*)(l_Lean_Expr_isOutParam___closed__1));
v___x_4808_ = lean_name_eq(v_declName_4806_, v___x_4807_);
if (v___x_4808_ == 0)
{
lean_object* v___x_4809_; uint8_t v___x_4810_; 
v___x_4809_ = ((lean_object*)(l_Lean_Expr_isSemiOutParam___closed__1));
v___x_4810_ = lean_name_eq(v_declName_4806_, v___x_4809_);
if (v___x_4810_ == 0)
{
lean_object* v___x_4811_; uint8_t v___x_4812_; 
v___x_4811_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4812_ = lean_name_eq(v_declName_4806_, v___x_4811_);
if (v___x_4812_ == 0)
{
lean_object* v___x_4813_; uint8_t v___x_4814_; 
v___x_4813_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4814_ = lean_name_eq(v_declName_4806_, v___x_4813_);
lean_dec(v_declName_4806_);
return v___x_4814_;
}
else
{
lean_dec(v_declName_4806_);
return v___x_4812_;
}
}
else
{
lean_dec(v_declName_4806_);
return v___x_4810_;
}
}
else
{
lean_dec(v_declName_4806_);
return v___x_4808_;
}
}
else
{
uint8_t v___x_4815_; 
lean_dec_ref(v___x_4805_);
v___x_4815_ = 0;
return v___x_4815_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isTypeAnnotation___boxed(lean_object* v_e_4816_){
_start:
{
uint8_t v_res_4817_; lean_object* v_r_4818_; 
v_res_4817_ = l_Lean_Expr_isTypeAnnotation(v_e_4816_);
lean_dec_ref(v_e_4816_);
v_r_4818_ = lean_box(v_res_4817_);
return v_r_4818_;
}
}
LEAN_EXPORT lean_object* lean_expr_consume_type_annotations(lean_object* v_e_4819_){
_start:
{
if (lean_ptr_tag(v_e_4819_) == 5)
{
lean_object* v_fn_4820_; 
v_fn_4820_ = lean_ctor_get(v_e_4819_, 0);
switch(lean_ptr_tag(v_fn_4820_))
{
case 4:
{
lean_object* v_arg_4821_; lean_object* v_declName_4822_; lean_object* v___x_4823_; uint8_t v___x_4824_; 
v_arg_4821_ = lean_ctor_get(v_e_4819_, 1);
v_declName_4822_ = lean_ctor_get(v_fn_4820_, 0);
v___x_4823_ = ((lean_object*)(l_Lean_Expr_isOutParam___closed__1));
v___x_4824_ = lean_name_eq(v_declName_4822_, v___x_4823_);
if (v___x_4824_ == 0)
{
lean_object* v___x_4825_; uint8_t v___x_4826_; 
v___x_4825_ = ((lean_object*)(l_Lean_Expr_isSemiOutParam___closed__1));
v___x_4826_ = lean_name_eq(v_declName_4822_, v___x_4825_);
if (v___x_4826_ == 0)
{
return v_e_4819_;
}
else
{
lean_inc_ref(v_arg_4821_);
lean_dec_ref_known(v_e_4819_, 2);
v_e_4819_ = v_arg_4821_;
goto _start;
}
}
else
{
lean_inc_ref(v_arg_4821_);
lean_dec_ref_known(v_e_4819_, 2);
v_e_4819_ = v_arg_4821_;
goto _start;
}
}
case 5:
{
lean_object* v_fn_4829_; 
v_fn_4829_ = lean_ctor_get(v_fn_4820_, 0);
if (lean_ptr_tag(v_fn_4829_) == 4)
{
lean_object* v_arg_4830_; lean_object* v_declName_4831_; lean_object* v___x_4832_; uint8_t v___x_4833_; 
v_arg_4830_ = lean_ctor_get(v_fn_4820_, 1);
v_declName_4831_ = lean_ctor_get(v_fn_4829_, 0);
v___x_4832_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4833_ = lean_name_eq(v_declName_4831_, v___x_4832_);
if (v___x_4833_ == 0)
{
lean_object* v___x_4834_; uint8_t v___x_4835_; 
v___x_4834_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4835_ = lean_name_eq(v_declName_4831_, v___x_4834_);
if (v___x_4835_ == 0)
{
return v_e_4819_;
}
else
{
lean_inc_ref(v_arg_4830_);
lean_dec_ref_known(v_e_4819_, 2);
v_e_4819_ = v_arg_4830_;
goto _start;
}
}
else
{
lean_inc_ref(v_arg_4830_);
lean_dec_ref_known(v_e_4819_, 2);
v_e_4819_ = v_arg_4830_;
goto _start;
}
}
else
{
return v_e_4819_;
}
}
default: 
{
return v_e_4819_;
}
}
}
else
{
return v_e_4819_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_cleanupAnnotations(lean_object* v_e_4838_){
_start:
{
switch(lean_ptr_tag(v_e_4838_))
{
case 10:
{
lean_object* v_expr_4839_; 
v_expr_4839_ = lean_ctor_get(v_e_4838_, 1);
v_e_4838_ = v_expr_4839_;
goto _start;
}
case 5:
{
lean_object* v_fn_4841_; 
v_fn_4841_ = lean_ctor_get(v_e_4838_, 0);
switch(lean_ptr_tag(v_fn_4841_))
{
case 4:
{
lean_object* v_arg_4842_; lean_object* v_declName_4843_; lean_object* v___x_4844_; uint8_t v___x_4845_; 
v_arg_4842_ = lean_ctor_get(v_e_4838_, 1);
v_declName_4843_ = lean_ctor_get(v_fn_4841_, 0);
v___x_4844_ = ((lean_object*)(l_Lean_Expr_isOutParam___closed__1));
v___x_4845_ = lean_name_eq(v_declName_4843_, v___x_4844_);
if (v___x_4845_ == 0)
{
lean_object* v___x_4846_; uint8_t v___x_4847_; 
v___x_4846_ = ((lean_object*)(l_Lean_Expr_isSemiOutParam___closed__1));
v___x_4847_ = lean_name_eq(v_declName_4843_, v___x_4846_);
if (v___x_4847_ == 0)
{
lean_inc_ref(v_e_4838_);
return v_e_4838_;
}
else
{
v_e_4838_ = v_arg_4842_;
goto _start;
}
}
else
{
v_e_4838_ = v_arg_4842_;
goto _start;
}
}
case 5:
{
lean_object* v_fn_4850_; 
v_fn_4850_ = lean_ctor_get(v_fn_4841_, 0);
if (lean_ptr_tag(v_fn_4850_) == 4)
{
lean_object* v_arg_4851_; lean_object* v_declName_4852_; lean_object* v___x_4853_; uint8_t v___x_4854_; 
v_arg_4851_ = lean_ctor_get(v_fn_4841_, 1);
v_declName_4852_ = lean_ctor_get(v_fn_4850_, 0);
v___x_4853_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4854_ = lean_name_eq(v_declName_4852_, v___x_4853_);
if (v___x_4854_ == 0)
{
lean_object* v___x_4855_; uint8_t v___x_4856_; 
v___x_4855_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4856_ = lean_name_eq(v_declName_4852_, v___x_4855_);
if (v___x_4856_ == 0)
{
lean_inc_ref(v_e_4838_);
return v_e_4838_;
}
else
{
v_e_4838_ = v_arg_4851_;
goto _start;
}
}
else
{
v_e_4838_ = v_arg_4851_;
goto _start;
}
}
else
{
lean_inc_ref(v_e_4838_);
return v_e_4838_;
}
}
default: 
{
lean_inc_ref(v_e_4838_);
return v_e_4838_;
}
}
}
default: 
{
lean_inc_ref(v_e_4838_);
return v_e_4838_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_cleanupAnnotations___boxed(lean_object* v_e_4859_){
_start:
{
lean_object* v_res_4860_; 
v_res_4860_ = l_Lean_Expr_cleanupAnnotations(v_e_4859_);
lean_dec_ref(v_e_4859_);
return v_res_4860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object* v_e_4861_){
_start:
{
lean_object* v_fn_4862_; lean_object* v___x_4863_; 
v_fn_4862_ = lean_ctor_get(v_e_4861_, 0);
v___x_4863_ = l_Lean_Expr_cleanupAnnotations(v_fn_4862_);
return v___x_4863_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup___redArg___boxed(lean_object* v_e_4864_){
_start:
{
lean_object* v_res_4865_; 
v_res_4865_ = l_Lean_Expr_appFnCleanup___redArg(v_e_4864_);
lean_dec_ref(v_e_4864_);
return v_res_4865_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup(lean_object* v_e_4866_, lean_object* v_h_4867_){
_start:
{
lean_object* v___x_4868_; 
v___x_4868_ = l_Lean_Expr_appFnCleanup___redArg(v_e_4866_);
return v___x_4868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup___boxed(lean_object* v_e_4869_, lean_object* v_h_4870_){
_start:
{
lean_object* v_res_4871_; 
v_res_4871_ = l_Lean_Expr_appFnCleanup(v_e_4869_, v_h_4870_);
lean_dec_ref(v_e_4869_);
return v_res_4871_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isFalse(lean_object* v_e_4875_){
_start:
{
lean_object* v___x_4876_; lean_object* v___x_4877_; uint8_t v___x_4878_; 
v___x_4876_ = l_Lean_Expr_cleanupAnnotations(v_e_4875_);
v___x_4877_ = ((lean_object*)(l_Lean_Expr_isFalse___closed__1));
v___x_4878_ = l_Lean_Expr_isConstOf(v___x_4876_, v___x_4877_);
lean_dec_ref(v___x_4876_);
return v___x_4878_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isFalse___boxed(lean_object* v_e_4879_){
_start:
{
uint8_t v_res_4880_; lean_object* v_r_4881_; 
v_res_4880_ = l_Lean_Expr_isFalse(v_e_4879_);
lean_dec_ref(v_e_4879_);
v_r_4881_ = lean_box(v_res_4880_);
return v_r_4881_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isTrue(lean_object* v_e_4885_){
_start:
{
lean_object* v___x_4886_; lean_object* v___x_4887_; uint8_t v___x_4888_; 
v___x_4886_ = l_Lean_Expr_cleanupAnnotations(v_e_4885_);
v___x_4887_ = ((lean_object*)(l_Lean_Expr_isTrue___closed__1));
v___x_4888_ = l_Lean_Expr_isConstOf(v___x_4886_, v___x_4887_);
lean_dec_ref(v___x_4886_);
return v___x_4888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isTrue___boxed(lean_object* v_e_4889_){
_start:
{
uint8_t v_res_4890_; lean_object* v_r_4891_; 
v_res_4890_ = l_Lean_Expr_isTrue(v_e_4889_);
lean_dec_ref(v_e_4889_);
v_r_4891_ = lean_box(v_res_4890_);
return v_r_4891_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isBoolFalse(lean_object* v_e_4897_){
_start:
{
lean_object* v___x_4898_; lean_object* v___x_4899_; uint8_t v___x_4900_; 
v___x_4898_ = l_Lean_Expr_cleanupAnnotations(v_e_4897_);
v___x_4899_ = ((lean_object*)(l_Lean_Expr_isBoolFalse___closed__2));
v___x_4900_ = l_Lean_Expr_isConstOf(v___x_4898_, v___x_4899_);
lean_dec_ref(v___x_4898_);
return v___x_4900_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isBoolFalse___boxed(lean_object* v_e_4901_){
_start:
{
uint8_t v_res_4902_; lean_object* v_r_4903_; 
v_res_4902_ = l_Lean_Expr_isBoolFalse(v_e_4901_);
lean_dec_ref(v_e_4901_);
v_r_4903_ = lean_box(v_res_4902_);
return v_r_4903_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isBoolTrue(lean_object* v_e_4907_){
_start:
{
lean_object* v___x_4908_; lean_object* v___x_4909_; uint8_t v___x_4910_; 
v___x_4908_ = l_Lean_Expr_cleanupAnnotations(v_e_4907_);
v___x_4909_ = ((lean_object*)(l_Lean_Expr_isBoolTrue___closed__0));
v___x_4910_ = l_Lean_Expr_isConstOf(v___x_4908_, v___x_4909_);
lean_dec_ref(v___x_4908_);
return v___x_4910_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isBoolTrue___boxed(lean_object* v_e_4911_){
_start:
{
uint8_t v_res_4912_; lean_object* v_r_4913_; 
v_res_4912_ = l_Lean_Expr_isBoolTrue(v_e_4911_);
lean_dec_ref(v_e_4911_);
v_r_4913_ = lean_box(v_res_4912_);
return v_r_4913_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallArity(lean_object* v_x_4914_){
_start:
{
switch(lean_ptr_tag(v_x_4914_))
{
case 10:
{
lean_object* v_expr_4915_; 
v_expr_4915_ = lean_ctor_get(v_x_4914_, 1);
lean_inc_ref(v_expr_4915_);
lean_dec_ref_known(v_x_4914_, 2);
v_x_4914_ = v_expr_4915_;
goto _start;
}
case 7:
{
lean_object* v_body_4917_; lean_object* v___x_4918_; lean_object* v___x_4919_; lean_object* v___x_4920_; 
v_body_4917_ = lean_ctor_get(v_x_4914_, 2);
lean_inc_ref(v_body_4917_);
lean_dec_ref_known(v_x_4914_, 3);
v___x_4918_ = l_Lean_Expr_getForallArity(v_body_4917_);
v___x_4919_ = lean_unsigned_to_nat(1u);
v___x_4920_ = lean_nat_add(v___x_4918_, v___x_4919_);
lean_dec(v___x_4918_);
return v___x_4920_;
}
default: 
{
uint8_t v___x_4921_; uint8_t v___x_4922_; 
v___x_4921_ = 0;
v___x_4922_ = l_Lean_Expr_isHeadBetaTarget(v_x_4914_, v___x_4921_);
if (v___x_4922_ == 0)
{
lean_object* v_e_x27_4923_; uint8_t v___x_4924_; 
v_e_x27_4923_ = l_Lean_Expr_cleanupAnnotations(v_x_4914_);
v___x_4924_ = lean_expr_eqv(v_x_4914_, v_e_x27_4923_);
lean_dec_ref(v_x_4914_);
if (v___x_4924_ == 0)
{
v_x_4914_ = v_e_x27_4923_;
goto _start;
}
else
{
lean_object* v___x_4926_; 
lean_dec_ref(v_e_x27_4923_);
v___x_4926_ = lean_unsigned_to_nat(0u);
return v___x_4926_;
}
}
else
{
lean_object* v___x_4927_; 
v___x_4927_ = l_Lean_Expr_headBeta(v_x_4914_);
lean_dec_ref(v_x_4914_);
v_x_4914_ = v___x_4927_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_nat_x3f(lean_object* v_e_4929_){
_start:
{
lean_object* v___x_4930_; uint8_t v___x_4931_; 
v___x_4930_ = l_Lean_Expr_cleanupAnnotations(v_e_4929_);
v___x_4931_ = l_Lean_Expr_isApp(v___x_4930_);
if (v___x_4931_ == 0)
{
lean_object* v___x_4932_; 
lean_dec_ref(v___x_4930_);
v___x_4932_ = lean_box(0);
return v___x_4932_;
}
else
{
lean_object* v___x_4933_; uint8_t v___x_4934_; 
v___x_4933_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4930_);
lean_dec_ref(v___x_4930_);
v___x_4934_ = l_Lean_Expr_isApp(v___x_4933_);
if (v___x_4934_ == 0)
{
lean_object* v___x_4935_; 
lean_dec_ref(v___x_4933_);
v___x_4935_ = lean_box(0);
return v___x_4935_;
}
else
{
lean_object* v_arg_4936_; lean_object* v___x_4937_; uint8_t v___x_4938_; 
v_arg_4936_ = lean_ctor_get(v___x_4933_, 1);
lean_inc_ref(v_arg_4936_);
v___x_4937_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4933_);
lean_dec_ref(v___x_4933_);
v___x_4938_ = l_Lean_Expr_isApp(v___x_4937_);
if (v___x_4938_ == 0)
{
lean_object* v___x_4939_; 
lean_dec_ref(v___x_4937_);
lean_dec_ref(v_arg_4936_);
v___x_4939_ = lean_box(0);
return v___x_4939_;
}
else
{
lean_object* v___x_4940_; lean_object* v___x_4941_; uint8_t v___x_4942_; 
v___x_4940_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4937_);
lean_dec_ref(v___x_4937_);
v___x_4941_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__2));
v___x_4942_ = l_Lean_Expr_isConstOf(v___x_4940_, v___x_4941_);
lean_dec_ref(v___x_4940_);
if (v___x_4942_ == 0)
{
lean_object* v___x_4943_; 
lean_dec_ref(v_arg_4936_);
v___x_4943_ = lean_box(0);
return v___x_4943_;
}
else
{
if (lean_ptr_tag(v_arg_4936_) == 9)
{
lean_object* v_a_4944_; 
v_a_4944_ = lean_ctor_get(v_arg_4936_, 0);
lean_inc_ref(v_a_4944_);
lean_dec_ref_known(v_arg_4936_, 1);
if (lean_ptr_tag(v_a_4944_) == 0)
{
lean_object* v_val_4945_; lean_object* v___x_4947_; uint8_t v_isShared_4948_; uint8_t v_isSharedCheck_4952_; 
v_val_4945_ = lean_ctor_get(v_a_4944_, 0);
v_isSharedCheck_4952_ = !lean_is_exclusive(v_a_4944_);
if (v_isSharedCheck_4952_ == 0)
{
v___x_4947_ = v_a_4944_;
v_isShared_4948_ = v_isSharedCheck_4952_;
goto v_resetjp_4946_;
}
else
{
lean_inc(v_val_4945_);
lean_dec(v_a_4944_);
v___x_4947_ = lean_box(0);
v_isShared_4948_ = v_isSharedCheck_4952_;
goto v_resetjp_4946_;
}
v_resetjp_4946_:
{
lean_object* v___x_4950_; 
if (v_isShared_4948_ == 0)
{
lean_ctor_set_tag(v___x_4947_, 1);
v___x_4950_ = v___x_4947_;
goto v_reusejp_4949_;
}
else
{
lean_object* v_reuseFailAlloc_4951_; 
v_reuseFailAlloc_4951_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4951_, 0, v_val_4945_);
v___x_4950_ = v_reuseFailAlloc_4951_;
goto v_reusejp_4949_;
}
v_reusejp_4949_:
{
return v___x_4950_;
}
}
}
else
{
lean_object* v___x_4953_; 
lean_dec_ref(v_a_4944_);
v___x_4953_ = lean_box(0);
return v___x_4953_;
}
}
else
{
lean_object* v___x_4954_; 
lean_dec_ref(v_arg_4936_);
v___x_4954_ = lean_box(0);
return v___x_4954_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_nat_x3f___boxed(lean_object* v_e_4955_){
_start:
{
lean_object* v_res_4956_; 
v_res_4956_ = l_Lean_Expr_nat_x3f(v_e_4955_);
lean_dec_ref(v_e_4955_);
return v_res_4956_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_int_x3f(lean_object* v_e_4962_){
_start:
{
lean_object* v___x_4975_; uint8_t v___x_4976_; 
v___x_4975_ = l_Lean_Expr_cleanupAnnotations(v_e_4962_);
v___x_4976_ = l_Lean_Expr_isApp(v___x_4975_);
if (v___x_4976_ == 0)
{
lean_dec_ref(v___x_4975_);
goto v___jp_4963_;
}
else
{
lean_object* v_arg_4977_; lean_object* v___x_4978_; uint8_t v___x_4979_; 
v_arg_4977_ = lean_ctor_get(v___x_4975_, 1);
lean_inc_ref(v_arg_4977_);
v___x_4978_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4975_);
lean_dec_ref(v___x_4975_);
v___x_4979_ = l_Lean_Expr_isApp(v___x_4978_);
if (v___x_4979_ == 0)
{
lean_dec_ref(v___x_4978_);
lean_dec_ref(v_arg_4977_);
goto v___jp_4963_;
}
else
{
lean_object* v___x_4980_; uint8_t v___x_4981_; 
v___x_4980_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4978_);
lean_dec_ref(v___x_4978_);
v___x_4981_ = l_Lean_Expr_isApp(v___x_4980_);
if (v___x_4981_ == 0)
{
lean_dec_ref(v___x_4980_);
lean_dec_ref(v_arg_4977_);
goto v___jp_4963_;
}
else
{
lean_object* v___x_4982_; lean_object* v___x_4983_; uint8_t v___x_4984_; 
v___x_4982_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4980_);
lean_dec_ref(v___x_4980_);
v___x_4983_ = ((lean_object*)(l_Lean_Expr_int_x3f___closed__2));
v___x_4984_ = l_Lean_Expr_isConstOf(v___x_4982_, v___x_4983_);
lean_dec_ref(v___x_4982_);
if (v___x_4984_ == 0)
{
lean_dec_ref(v_arg_4977_);
goto v___jp_4963_;
}
else
{
lean_object* v___x_4985_; 
v___x_4985_ = l_Lean_Expr_nat_x3f(v_arg_4977_);
lean_dec_ref(v_arg_4977_);
if (!lean_is_scalar(v___x_4985_))
{
lean_object* v_val_4987_; lean_object* v___x_4989_; uint8_t v_isShared_4990_; uint8_t v_isSharedCheck_4999_; 
v_val_4987_ = lean_ctor_get(v___x_4985_, 0);
v_isSharedCheck_4999_ = !lean_is_exclusive(v___x_4985_);
if (v_isSharedCheck_4999_ == 0)
{
v___x_4989_ = v___x_4985_;
v_isShared_4990_ = v_isSharedCheck_4999_;
goto v_resetjp_4988_;
}
else
{
lean_inc(v_val_4987_);
lean_dec(v___x_4985_);
v___x_4989_ = lean_box(0);
v_isShared_4990_ = v_isSharedCheck_4999_;
goto v_resetjp_4988_;
}
v_resetjp_4988_:
{
lean_object* v___x_4991_; uint8_t v___x_4992_; 
v___x_4991_ = lean_unsigned_to_nat(0u);
v___x_4992_ = lean_nat_dec_eq(v_val_4987_, v___x_4991_);
if (v___x_4992_ == 0)
{
lean_object* v___x_4993_; lean_object* v___x_4994_; lean_object* v___x_4996_; 
v___x_4993_ = lean_nat_to_int(v_val_4987_);
v___x_4994_ = lean_int_neg(v___x_4993_);
lean_dec(v___x_4993_);
if (v_isShared_4990_ == 0)
{
lean_ctor_set(v___x_4989_, 0, v___x_4994_);
v___x_4996_ = v___x_4989_;
goto v_reusejp_4995_;
}
else
{
lean_object* v_reuseFailAlloc_4997_; 
v_reuseFailAlloc_4997_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4997_, 0, v___x_4994_);
v___x_4996_ = v_reuseFailAlloc_4997_;
goto v_reusejp_4995_;
}
v_reusejp_4995_:
{
return v___x_4996_;
}
}
else
{
lean_object* v___x_4998_; 
lean_del_object(v___x_4989_);
lean_dec(v_val_4987_);
v___x_4998_ = lean_box(0);
return v___x_4998_;
}
}
}
else
{
lean_object* v___x_4986_; 
v___x_4986_ = lean_box(0);
return v___x_4986_;
}
}
}
}
}
v___jp_4963_:
{
lean_object* v___x_4964_; 
v___x_4964_ = l_Lean_Expr_nat_x3f(v_e_4962_);
if (!lean_is_scalar(v___x_4964_))
{
lean_object* v_val_4966_; lean_object* v___x_4968_; uint8_t v_isShared_4969_; uint8_t v_isSharedCheck_4974_; 
v_val_4966_ = lean_ctor_get(v___x_4964_, 0);
v_isSharedCheck_4974_ = !lean_is_exclusive(v___x_4964_);
if (v_isSharedCheck_4974_ == 0)
{
v___x_4968_ = v___x_4964_;
v_isShared_4969_ = v_isSharedCheck_4974_;
goto v_resetjp_4967_;
}
else
{
lean_inc(v_val_4966_);
lean_dec(v___x_4964_);
v___x_4968_ = lean_box(0);
v_isShared_4969_ = v_isSharedCheck_4974_;
goto v_resetjp_4967_;
}
v_resetjp_4967_:
{
lean_object* v___x_4970_; lean_object* v___x_4972_; 
v___x_4970_ = lean_nat_to_int(v_val_4966_);
if (v_isShared_4969_ == 0)
{
lean_ctor_set(v___x_4968_, 0, v___x_4970_);
v___x_4972_ = v___x_4968_;
goto v_reusejp_4971_;
}
else
{
lean_object* v_reuseFailAlloc_4973_; 
v_reuseFailAlloc_4973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4973_, 0, v___x_4970_);
v___x_4972_ = v_reuseFailAlloc_4973_;
goto v_reusejp_4971_;
}
v_reusejp_4971_:
{
return v___x_4972_;
}
}
}
else
{
lean_object* v___x_4965_; 
v___x_4965_ = lean_box(0);
return v___x_4965_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_int_x3f___boxed(lean_object* v_e_5000_){
_start:
{
lean_object* v_res_5001_; 
v_res_5001_ = l_Lean_Expr_int_x3f(v_e_5000_);
lean_dec_ref(v_e_5000_);
return v_res_5001_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_findImpl_x3f___boxed(lean_object* v_p_5004_, lean_object* v_e_5005_){
_start:
{
lean_object* v_res_5006_; 
v_res_5006_ = lean_find_expr(v_p_5004_, v_e_5005_);
lean_dec_ref(v_e_5005_);
lean_dec_ref(v_p_5004_);
return v_res_5006_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_find_x3f(lean_object* v_p_5007_, lean_object* v_e_5008_){
_start:
{
lean_object* v___x_5009_; 
v___x_5009_ = lean_find_expr(v_p_5007_, v_e_5008_);
return v___x_5009_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_find_x3f___boxed(lean_object* v_p_5010_, lean_object* v_e_5011_){
_start:
{
lean_object* v_res_5012_; 
v_res_5012_ = l_Lean_Expr_find_x3f(v_p_5010_, v_e_5011_);
lean_dec_ref(v_e_5011_);
lean_dec_ref(v_p_5010_);
return v_res_5012_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_ctorIdx___impl(uint8_t v_x_5013_){
_start:
{
lean_object* v___x_5014_; lean_object* v___x_5015_; 
v___x_5014_ = lean_box(v_x_5013_);
v___x_5015_ = lean_obj_tag_nat(v___x_5014_);
lean_dec(v___x_5014_);
return v___x_5015_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_ctorIdx___impl___boxed(lean_object* v_x_5016_){
_start:
{
uint8_t v_x_4__boxed_5017_; lean_object* v_res_5018_; 
v_x_4__boxed_5017_ = lean_unbox(v_x_5016_);
v_res_5018_ = l_Lean_Expr_FindStep_ctorIdx___impl(v_x_4__boxed_5017_);
return v_res_5018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_ctorElim___redArg(lean_object* v_k_5019_){
_start:
{
lean_inc(v_k_5019_);
return v_k_5019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_ctorElim___redArg___boxed(lean_object* v_k_5020_){
_start:
{
lean_object* v_res_5021_; 
v_res_5021_ = l_Lean_Expr_FindStep_ctorElim___redArg(v_k_5020_);
lean_dec(v_k_5020_);
return v_res_5021_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_ctorElim(lean_object* v_motive_5022_, lean_object* v_ctorIdx_5023_, uint8_t v_t_5024_, lean_object* v_h_5025_, lean_object* v_k_5026_){
_start:
{
lean_inc(v_k_5026_);
return v_k_5026_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_ctorElim___boxed(lean_object* v_motive_5027_, lean_object* v_ctorIdx_5028_, lean_object* v_t_5029_, lean_object* v_h_5030_, lean_object* v_k_5031_){
_start:
{
uint8_t v_t_boxed_5032_; lean_object* v_res_5033_; 
v_t_boxed_5032_ = lean_unbox(v_t_5029_);
v_res_5033_ = l_Lean_Expr_FindStep_ctorElim(v_motive_5027_, v_ctorIdx_5028_, v_t_boxed_5032_, v_h_5030_, v_k_5031_);
lean_dec(v_k_5031_);
lean_dec(v_ctorIdx_5028_);
return v_res_5033_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_found_elim___redArg(lean_object* v_found_5034_){
_start:
{
lean_inc(v_found_5034_);
return v_found_5034_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_found_elim___redArg___boxed(lean_object* v_found_5035_){
_start:
{
lean_object* v_res_5036_; 
v_res_5036_ = l_Lean_Expr_FindStep_found_elim___redArg(v_found_5035_);
lean_dec(v_found_5035_);
return v_res_5036_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_found_elim(lean_object* v_motive_5037_, uint8_t v_t_5038_, lean_object* v_h_5039_, lean_object* v_found_5040_){
_start:
{
lean_inc(v_found_5040_);
return v_found_5040_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_found_elim___boxed(lean_object* v_motive_5041_, lean_object* v_t_5042_, lean_object* v_h_5043_, lean_object* v_found_5044_){
_start:
{
uint8_t v_t_boxed_5045_; lean_object* v_res_5046_; 
v_t_boxed_5045_ = lean_unbox(v_t_5042_);
v_res_5046_ = l_Lean_Expr_FindStep_found_elim(v_motive_5041_, v_t_boxed_5045_, v_h_5043_, v_found_5044_);
lean_dec(v_found_5044_);
return v_res_5046_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_visit_elim___redArg(lean_object* v_visit_5047_){
_start:
{
lean_inc(v_visit_5047_);
return v_visit_5047_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_visit_elim___redArg___boxed(lean_object* v_visit_5048_){
_start:
{
lean_object* v_res_5049_; 
v_res_5049_ = l_Lean_Expr_FindStep_visit_elim___redArg(v_visit_5048_);
lean_dec(v_visit_5048_);
return v_res_5049_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_visit_elim(lean_object* v_motive_5050_, uint8_t v_t_5051_, lean_object* v_h_5052_, lean_object* v_visit_5053_){
_start:
{
lean_inc(v_visit_5053_);
return v_visit_5053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_visit_elim___boxed(lean_object* v_motive_5054_, lean_object* v_t_5055_, lean_object* v_h_5056_, lean_object* v_visit_5057_){
_start:
{
uint8_t v_t_boxed_5058_; lean_object* v_res_5059_; 
v_t_boxed_5058_ = lean_unbox(v_t_5055_);
v_res_5059_ = l_Lean_Expr_FindStep_visit_elim(v_motive_5054_, v_t_boxed_5058_, v_h_5056_, v_visit_5057_);
lean_dec(v_visit_5057_);
return v_res_5059_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_done_elim___redArg(lean_object* v_done_5060_){
_start:
{
lean_inc(v_done_5060_);
return v_done_5060_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_done_elim___redArg___boxed(lean_object* v_done_5061_){
_start:
{
lean_object* v_res_5062_; 
v_res_5062_ = l_Lean_Expr_FindStep_done_elim___redArg(v_done_5061_);
lean_dec(v_done_5061_);
return v_res_5062_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_done_elim(lean_object* v_motive_5063_, uint8_t v_t_5064_, lean_object* v_h_5065_, lean_object* v_done_5066_){
_start:
{
lean_inc(v_done_5066_);
return v_done_5066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_FindStep_done_elim___boxed(lean_object* v_motive_5067_, lean_object* v_t_5068_, lean_object* v_h_5069_, lean_object* v_done_5070_){
_start:
{
uint8_t v_t_boxed_5071_; lean_object* v_res_5072_; 
v_t_boxed_5071_ = lean_unbox(v_t_5068_);
v_res_5072_ = l_Lean_Expr_FindStep_done_elim(v_motive_5067_, v_t_boxed_5071_, v_h_5069_, v_done_5070_);
lean_dec(v_done_5070_);
return v_res_5072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_findExtImpl_x3f___boxed(lean_object* v_p_5075_, lean_object* v_e_5076_){
_start:
{
lean_object* v_res_5077_; 
v_res_5077_ = lean_find_ext_expr(v_p_5075_, v_e_5076_);
lean_dec_ref(v_e_5076_);
lean_dec_ref(v_p_5075_);
return v_res_5077_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_findExt_x3f(lean_object* v_p_5078_, lean_object* v_e_5079_){
_start:
{
lean_object* v___x_5080_; 
v___x_5080_ = lean_find_ext_expr(v_p_5078_, v_e_5079_);
return v___x_5080_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_findExt_x3f___boxed(lean_object* v_p_5081_, lean_object* v_e_5082_){
_start:
{
lean_object* v_res_5083_; 
v_res_5083_ = l_Lean_Expr_findExt_x3f(v_p_5081_, v_e_5082_);
lean_dec_ref(v_e_5082_);
lean_dec_ref(v_p_5081_);
return v_res_5083_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_occurs___lam__0(lean_object* v_e_5084_, lean_object* v_s_5085_){
_start:
{
uint8_t v___x_5086_; 
v___x_5086_ = lean_expr_eqv(v_s_5085_, v_e_5084_);
return v___x_5086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_occurs___lam__0___boxed(lean_object* v_e_5087_, lean_object* v_s_5088_){
_start:
{
uint8_t v_res_5089_; lean_object* v_r_5090_; 
v_res_5089_ = l_Lean_Expr_occurs___lam__0(v_e_5087_, v_s_5088_);
lean_dec_ref(v_s_5088_);
lean_dec_ref(v_e_5087_);
v_r_5090_ = lean_box(v_res_5089_);
return v_r_5090_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_occurs(lean_object* v_e_5091_, lean_object* v_t_5092_){
_start:
{
lean_object* v___f_5093_; lean_object* v___x_5094_; 
v___f_5093_ = lean_alloc_closure((void*)(l_Lean_Expr_occurs___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5093_, 0, v_e_5091_);
v___x_5094_ = lean_find_expr(v___f_5093_, v_t_5092_);
lean_dec_ref(v___f_5093_);
if (!lean_is_scalar(v___x_5094_))
{
uint8_t v___x_5096_; 
lean_dec_ref_known(v___x_5094_, 1);
v___x_5096_ = 1;
return v___x_5096_;
}
else
{
uint8_t v___x_5095_; 
v___x_5095_ = 0;
return v___x_5095_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_occurs___boxed(lean_object* v_e_5097_, lean_object* v_t_5098_){
_start:
{
uint8_t v_res_5099_; lean_object* v_r_5100_; 
v_res_5099_ = l_Lean_Expr_occurs(v_e_5097_, v_t_5098_);
lean_dec_ref(v_t_5098_);
v_r_5100_ = lean_box(v_res_5099_);
return v_r_5100_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(lean_object* v_hasVar_5101_, lean_object* v_test_5102_, lean_object* v_e_5103_){
_start:
{
lean_object* v___x_5104_; lean_object* v_d_5106_; lean_object* v_b_5107_; uint8_t v___x_5111_; 
lean_inc_ref(v_hasVar_5101_);
lean_inc_ref(v_e_5103_);
v___x_5104_ = lean_apply_1(v_hasVar_5101_, v_e_5103_);
v___x_5111_ = lean_unbox(v___x_5104_);
if (v___x_5111_ == 0)
{
uint8_t v___x_5112_; 
lean_dec_ref(v_e_5103_);
lean_dec_ref(v_test_5102_);
lean_dec_ref(v_hasVar_5101_);
v___x_5112_ = lean_unbox(v___x_5104_);
return v___x_5112_;
}
else
{
switch(lean_ptr_tag(v_e_5103_))
{
case 7:
{
lean_object* v_binderType_5113_; lean_object* v_body_5114_; 
v_binderType_5113_ = lean_ctor_get(v_e_5103_, 1);
lean_inc_ref(v_binderType_5113_);
v_body_5114_ = lean_ctor_get(v_e_5103_, 2);
lean_inc_ref(v_body_5114_);
lean_dec_ref_known(v_e_5103_, 3);
v_d_5106_ = v_binderType_5113_;
v_b_5107_ = v_body_5114_;
goto v___jp_5105_;
}
case 6:
{
lean_object* v_binderType_5115_; lean_object* v_body_5116_; 
v_binderType_5115_ = lean_ctor_get(v_e_5103_, 1);
lean_inc_ref(v_binderType_5115_);
v_body_5116_ = lean_ctor_get(v_e_5103_, 2);
lean_inc_ref(v_body_5116_);
lean_dec_ref_known(v_e_5103_, 3);
v_d_5106_ = v_binderType_5115_;
v_b_5107_ = v_body_5116_;
goto v___jp_5105_;
}
case 10:
{
lean_object* v_expr_5117_; 
v_expr_5117_ = lean_ctor_get(v_e_5103_, 1);
lean_inc_ref(v_expr_5117_);
lean_dec_ref_known(v_e_5103_, 2);
v_e_5103_ = v_expr_5117_;
goto _start;
}
case 11:
{
lean_object* v_struct_5119_; 
v_struct_5119_ = lean_ctor_get(v_e_5103_, 2);
lean_inc_ref(v_struct_5119_);
lean_dec_ref_known(v_e_5103_, 3);
v_e_5103_ = v_struct_5119_;
goto _start;
}
case 8:
{
lean_object* v_type_5121_; lean_object* v_value_5122_; lean_object* v_body_5123_; uint8_t v___x_5124_; 
v_type_5121_ = lean_ctor_get(v_e_5103_, 1);
lean_inc_ref(v_type_5121_);
v_value_5122_ = lean_ctor_get(v_e_5103_, 2);
lean_inc_ref(v_value_5122_);
v_body_5123_ = lean_ctor_get(v_e_5103_, 3);
lean_inc_ref(v_body_5123_);
lean_dec_ref_known(v_e_5103_, 4);
lean_inc_ref(v_test_5102_);
lean_inc_ref(v_hasVar_5101_);
v___x_5124_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(v_hasVar_5101_, v_test_5102_, v_type_5121_);
if (v___x_5124_ == 0)
{
uint8_t v___x_5125_; 
lean_inc_ref(v_test_5102_);
lean_inc_ref(v_hasVar_5101_);
v___x_5125_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(v_hasVar_5101_, v_test_5102_, v_value_5122_);
if (v___x_5125_ == 0)
{
v_e_5103_ = v_body_5123_;
goto _start;
}
else
{
uint8_t v___x_5127_; 
lean_dec_ref(v_body_5123_);
lean_dec_ref(v_test_5102_);
lean_dec_ref(v_hasVar_5101_);
v___x_5127_ = lean_unbox(v___x_5104_);
return v___x_5127_;
}
}
else
{
uint8_t v___x_5128_; 
lean_dec_ref(v_body_5123_);
lean_dec_ref(v_value_5122_);
lean_dec_ref(v_test_5102_);
lean_dec_ref(v_hasVar_5101_);
v___x_5128_ = lean_unbox(v___x_5104_);
return v___x_5128_;
}
}
case 5:
{
lean_object* v_fn_5129_; lean_object* v_arg_5130_; uint8_t v___x_5131_; 
v_fn_5129_ = lean_ctor_get(v_e_5103_, 0);
lean_inc_ref(v_fn_5129_);
v_arg_5130_ = lean_ctor_get(v_e_5103_, 1);
lean_inc_ref(v_arg_5130_);
lean_dec_ref_known(v_e_5103_, 2);
lean_inc_ref(v_test_5102_);
lean_inc_ref(v_hasVar_5101_);
v___x_5131_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(v_hasVar_5101_, v_test_5102_, v_fn_5129_);
if (v___x_5131_ == 0)
{
v_e_5103_ = v_arg_5130_;
goto _start;
}
else
{
uint8_t v___x_5133_; 
lean_dec_ref(v_arg_5130_);
lean_dec_ref(v_test_5102_);
lean_dec_ref(v_hasVar_5101_);
v___x_5133_ = lean_unbox(v___x_5104_);
return v___x_5133_;
}
}
default: 
{
lean_object* v___x_5134_; uint8_t v___x_5135_; 
lean_dec_ref(v_hasVar_5101_);
v___x_5134_ = lean_apply_1(v_test_5102_, v_e_5103_);
v___x_5135_ = lean_unbox(v___x_5134_);
return v___x_5135_;
}
}
}
v___jp_5105_:
{
uint8_t v___x_5108_; 
lean_inc_ref(v_test_5102_);
lean_inc_ref(v_hasVar_5101_);
v___x_5108_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(v_hasVar_5101_, v_test_5102_, v_d_5106_);
if (v___x_5108_ == 0)
{
v_e_5103_ = v_b_5107_;
goto _start;
}
else
{
uint8_t v___x_5110_; 
lean_dec_ref(v_b_5107_);
lean_dec_ref(v_test_5102_);
lean_dec_ref(v_hasVar_5101_);
v___x_5110_ = lean_unbox(v___x_5104_);
return v___x_5110_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___boxed(lean_object* v_hasVar_5136_, lean_object* v_test_5137_, lean_object* v_e_5138_){
_start:
{
uint8_t v_res_5139_; lean_object* v_r_5140_; 
v_res_5139_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(v_hasVar_5136_, v_test_5137_, v_e_5138_);
v_r_5140_ = lean_box(v_res_5139_);
return v_r_5140_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar___lam__0(lean_object* v_hasVar_5141_, lean_object* v_test_5142_, lean_object* v_e_5143_){
_start:
{
lean_object* v___x_5144_; uint8_t v___x_5145_; 
lean_inc_ref(v_e_5143_);
v___x_5144_ = lean_apply_1(v_hasVar_5141_, v_e_5143_);
v___x_5145_ = lean_unbox(v___x_5144_);
if (v___x_5145_ == 0)
{
uint8_t v___x_5146_; 
lean_dec_ref(v_e_5143_);
lean_dec_ref(v_test_5142_);
v___x_5146_ = 2;
return v___x_5146_;
}
else
{
lean_object* v___x_5147_; uint8_t v___x_5148_; 
v___x_5147_ = lean_apply_1(v_test_5142_, v_e_5143_);
v___x_5148_ = lean_unbox(v___x_5147_);
if (v___x_5148_ == 0)
{
uint8_t v___x_5149_; 
v___x_5149_ = 1;
return v___x_5149_;
}
else
{
uint8_t v___x_5150_; 
v___x_5150_ = 0;
return v___x_5150_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar___lam__0___boxed(lean_object* v_hasVar_5151_, lean_object* v_test_5152_, lean_object* v_e_5153_){
_start:
{
uint8_t v_res_5154_; lean_object* v_r_5155_; 
v_res_5154_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar___lam__0(v_hasVar_5151_, v_test_5152_, v_e_5153_);
v_r_5155_ = lean_box(v_res_5154_);
return v_r_5155_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar(lean_object* v_e_5156_, lean_object* v_hasVar_5157_, lean_object* v_test_5158_){
_start:
{
lean_object* v___x_5159_; uint8_t v___x_5160_; 
lean_inc_ref(v_hasVar_5157_);
lean_inc_ref(v_e_5156_);
v___x_5159_ = lean_apply_1(v_hasVar_5157_, v_e_5156_);
v___x_5160_ = lean_unbox(v___x_5159_);
if (v___x_5160_ == 0)
{
uint8_t v___x_5161_; 
lean_dec_ref(v_test_5158_);
lean_dec_ref(v_hasVar_5157_);
lean_dec_ref(v_e_5156_);
v___x_5161_ = lean_unbox(v___x_5159_);
return v___x_5161_;
}
else
{
uint32_t v___x_5162_; uint32_t v___x_5163_; uint8_t v___x_5164_; 
v___x_5162_ = l_Lean_Expr_approxDepth(v_e_5156_);
v___x_5163_ = 6;
v___x_5164_ = lean_uint32_dec_lt(v___x_5162_, v___x_5163_);
if (v___x_5164_ == 0)
{
lean_object* v___f_5165_; lean_object* v___x_5166_; 
v___f_5165_ = lean_alloc_closure((void*)(l___private_Lean_Expr_0__Lean_Expr_hasAnyVar___lam__0___boxed), 3, 2);
lean_closure_set(v___f_5165_, 0, v_hasVar_5157_);
lean_closure_set(v___f_5165_, 1, v_test_5158_);
v___x_5166_ = lean_find_ext_expr(v___f_5165_, v_e_5156_);
lean_dec_ref(v_e_5156_);
lean_dec_ref(v___f_5165_);
if (!lean_is_scalar(v___x_5166_))
{
uint8_t v___x_5167_; 
lean_dec_ref_known(v___x_5166_, 1);
v___x_5167_ = lean_unbox(v___x_5159_);
return v___x_5167_;
}
else
{
return v___x_5164_;
}
}
else
{
uint8_t v___x_5168_; 
v___x_5168_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(v_hasVar_5157_, v_test_5158_, v_e_5156_);
return v___x_5168_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar___boxed(lean_object* v_e_5169_, lean_object* v_hasVar_5170_, lean_object* v_test_5171_){
_start:
{
uint8_t v_res_5172_; lean_object* v_r_5173_; 
v_res_5172_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar(v_e_5169_, v_hasVar_5170_, v_test_5171_);
v_r_5173_ = lean_box(v_res_5172_);
return v_r_5173_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyFVar___lam__0(lean_object* v_p_5174_, lean_object* v_x_5175_){
_start:
{
if (lean_ptr_tag(v_x_5175_) == 1)
{
lean_object* v_fvarId_5176_; lean_object* v___x_5177_; uint8_t v___x_5178_; 
v_fvarId_5176_ = lean_ctor_get(v_x_5175_, 0);
lean_inc(v_fvarId_5176_);
lean_dec_ref_known(v_x_5175_, 1);
v___x_5177_ = lean_apply_1(v_p_5174_, v_fvarId_5176_);
v___x_5178_ = lean_unbox(v___x_5177_);
return v___x_5178_;
}
else
{
uint8_t v___x_5179_; 
lean_dec_ref(v_x_5175_);
lean_dec_ref(v_p_5174_);
v___x_5179_ = 0;
return v___x_5179_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyFVar___lam__0___boxed(lean_object* v_p_5180_, lean_object* v_x_5181_){
_start:
{
uint8_t v_res_5182_; lean_object* v_r_5183_; 
v_res_5182_ = l_Lean_Expr_hasAnyFVar___lam__0(v_p_5180_, v_x_5181_);
v_r_5183_ = lean_box(v_res_5182_);
return v_r_5183_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyFVar___lam__1(lean_object* v___f_5184_, lean_object* v_e_5185_){
_start:
{
uint8_t v___x_5186_; 
v___x_5186_ = l_Lean_Expr_hasFVar(v_e_5185_);
if (v___x_5186_ == 0)
{
uint8_t v___x_5187_; 
lean_dec_ref(v_e_5185_);
lean_dec_ref(v___f_5184_);
v___x_5187_ = 2;
return v___x_5187_;
}
else
{
lean_object* v___x_5188_; uint8_t v___x_5189_; 
v___x_5188_ = lean_apply_1(v___f_5184_, v_e_5185_);
v___x_5189_ = lean_unbox(v___x_5188_);
if (v___x_5189_ == 0)
{
uint8_t v___x_5190_; 
v___x_5190_ = 1;
return v___x_5190_;
}
else
{
uint8_t v___x_5191_; 
v___x_5191_ = 0;
return v___x_5191_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyFVar___lam__1___boxed(lean_object* v___f_5192_, lean_object* v_e_5193_){
_start:
{
uint8_t v_res_5194_; lean_object* v_r_5195_; 
v_res_5194_ = l_Lean_Expr_hasAnyFVar___lam__1(v___f_5192_, v_e_5193_);
v_r_5195_ = lean_box(v_res_5194_);
return v_r_5195_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyFVar(lean_object* v_e_5197_, lean_object* v_p_5198_){
_start:
{
uint8_t v___x_5199_; 
v___x_5199_ = l_Lean_Expr_hasFVar(v_e_5197_);
if (v___x_5199_ == 0)
{
lean_dec_ref(v_p_5198_);
lean_dec_ref(v_e_5197_);
return v___x_5199_;
}
else
{
lean_object* v___f_5200_; uint32_t v___x_5201_; uint32_t v___x_5202_; uint8_t v___x_5203_; 
v___f_5200_ = lean_alloc_closure((void*)(l_Lean_Expr_hasAnyFVar___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5200_, 0, v_p_5198_);
v___x_5201_ = l_Lean_Expr_approxDepth(v_e_5197_);
v___x_5202_ = 6;
v___x_5203_ = lean_uint32_dec_lt(v___x_5201_, v___x_5202_);
if (v___x_5203_ == 0)
{
lean_object* v___f_5204_; lean_object* v___x_5205_; 
v___f_5204_ = lean_alloc_closure((void*)(l_Lean_Expr_hasAnyFVar___lam__1___boxed), 2, 1);
lean_closure_set(v___f_5204_, 0, v___f_5200_);
v___x_5205_ = lean_find_ext_expr(v___f_5204_, v_e_5197_);
lean_dec_ref(v_e_5197_);
lean_dec_ref(v___f_5204_);
if (!lean_is_scalar(v___x_5205_))
{
lean_dec_ref_known(v___x_5205_, 1);
return v___x_5199_;
}
else
{
return v___x_5203_;
}
}
else
{
lean_object* v___x_5206_; uint8_t v___x_5207_; 
v___x_5206_ = ((lean_object*)(l_Lean_Expr_hasAnyFVar___closed__0));
v___x_5207_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(v___x_5206_, v___f_5200_, v_e_5197_);
return v___x_5207_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyFVar___boxed(lean_object* v_e_5208_, lean_object* v_p_5209_){
_start:
{
uint8_t v_res_5210_; lean_object* v_r_5211_; 
v_res_5210_ = l_Lean_Expr_hasAnyFVar(v_e_5208_, v_p_5209_);
v_r_5211_ = lean_box(v_res_5210_);
return v_r_5211_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_containsFVar___lam__0(lean_object* v_fvarId_5212_, lean_object* v_e_5213_){
_start:
{
uint8_t v___x_5214_; 
v___x_5214_ = l_Lean_Expr_hasFVar(v_e_5213_);
if (v___x_5214_ == 0)
{
uint8_t v___x_5215_; 
v___x_5215_ = 2;
return v___x_5215_;
}
else
{
if (lean_ptr_tag(v_e_5213_) == 1)
{
lean_object* v_fvarId_5216_; uint8_t v___x_5217_; 
v_fvarId_5216_ = lean_ctor_get(v_e_5213_, 0);
v___x_5217_ = lean_name_eq(v_fvarId_5216_, v_fvarId_5212_);
if (v___x_5217_ == 0)
{
uint8_t v___x_5218_; 
v___x_5218_ = 1;
return v___x_5218_;
}
else
{
uint8_t v___x_5219_; 
v___x_5219_ = 0;
return v___x_5219_;
}
}
else
{
uint8_t v___x_5220_; 
v___x_5220_ = 1;
return v___x_5220_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_containsFVar___lam__0___boxed(lean_object* v_fvarId_5221_, lean_object* v_e_5222_){
_start:
{
uint8_t v_res_5223_; lean_object* v_r_5224_; 
v_res_5223_ = l_Lean_Expr_containsFVar___lam__0(v_fvarId_5221_, v_e_5222_);
lean_dec_ref(v_e_5222_);
lean_dec(v_fvarId_5221_);
v_r_5224_ = lean_box(v_res_5223_);
return v_r_5224_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsFVar_spec__0(lean_object* v_fvarId_5225_, lean_object* v_e_5226_){
_start:
{
uint8_t v___x_5227_; lean_object* v_d_5229_; lean_object* v_b_5230_; 
v___x_5227_ = l_Lean_Expr_hasFVar(v_e_5226_);
if (v___x_5227_ == 0)
{
return v___x_5227_;
}
else
{
switch(lean_ptr_tag(v_e_5226_))
{
case 7:
{
lean_object* v_binderType_5233_; lean_object* v_body_5234_; 
v_binderType_5233_ = lean_ctor_get(v_e_5226_, 1);
v_body_5234_ = lean_ctor_get(v_e_5226_, 2);
v_d_5229_ = v_binderType_5233_;
v_b_5230_ = v_body_5234_;
goto v___jp_5228_;
}
case 6:
{
lean_object* v_binderType_5235_; lean_object* v_body_5236_; 
v_binderType_5235_ = lean_ctor_get(v_e_5226_, 1);
v_body_5236_ = lean_ctor_get(v_e_5226_, 2);
v_d_5229_ = v_binderType_5235_;
v_b_5230_ = v_body_5236_;
goto v___jp_5228_;
}
case 10:
{
lean_object* v_expr_5237_; 
v_expr_5237_ = lean_ctor_get(v_e_5226_, 1);
v_e_5226_ = v_expr_5237_;
goto _start;
}
case 11:
{
lean_object* v_struct_5239_; 
v_struct_5239_ = lean_ctor_get(v_e_5226_, 2);
v_e_5226_ = v_struct_5239_;
goto _start;
}
case 8:
{
lean_object* v_type_5241_; lean_object* v_value_5242_; lean_object* v_body_5243_; uint8_t v___x_5244_; 
v_type_5241_ = lean_ctor_get(v_e_5226_, 1);
v_value_5242_ = lean_ctor_get(v_e_5226_, 2);
v_body_5243_ = lean_ctor_get(v_e_5226_, 3);
v___x_5244_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5225_, v_type_5241_);
if (v___x_5244_ == 0)
{
uint8_t v___x_5245_; 
v___x_5245_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5225_, v_value_5242_);
if (v___x_5245_ == 0)
{
v_e_5226_ = v_body_5243_;
goto _start;
}
else
{
return v___x_5227_;
}
}
else
{
return v___x_5227_;
}
}
case 5:
{
lean_object* v_fn_5247_; lean_object* v_arg_5248_; uint8_t v___x_5249_; 
v_fn_5247_ = lean_ctor_get(v_e_5226_, 0);
v_arg_5248_ = lean_ctor_get(v_e_5226_, 1);
v___x_5249_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5225_, v_fn_5247_);
if (v___x_5249_ == 0)
{
v_e_5226_ = v_arg_5248_;
goto _start;
}
else
{
return v___x_5227_;
}
}
default: 
{
if (lean_ptr_tag(v_e_5226_) == 1)
{
lean_object* v_fvarId_5251_; uint8_t v___x_5252_; 
v_fvarId_5251_ = lean_ctor_get(v_e_5226_, 0);
v___x_5252_ = lean_name_eq(v_fvarId_5251_, v_fvarId_5225_);
return v___x_5252_;
}
else
{
uint8_t v___x_5253_; 
v___x_5253_ = 0;
return v___x_5253_;
}
}
}
}
v___jp_5228_:
{
uint8_t v___x_5231_; 
v___x_5231_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5225_, v_d_5229_);
if (v___x_5231_ == 0)
{
v_e_5226_ = v_b_5230_;
goto _start;
}
else
{
return v___x_5227_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsFVar_spec__0___boxed(lean_object* v_fvarId_5254_, lean_object* v_e_5255_){
_start:
{
uint8_t v_res_5256_; lean_object* v_r_5257_; 
v_res_5256_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5254_, v_e_5255_);
lean_dec_ref(v_e_5255_);
lean_dec(v_fvarId_5254_);
v_r_5257_ = lean_box(v_res_5256_);
return v_r_5257_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_containsFVar(lean_object* v_e_5258_, lean_object* v_fvarId_5259_){
_start:
{
uint8_t v___x_5260_; 
v___x_5260_ = l_Lean_Expr_hasFVar(v_e_5258_);
if (v___x_5260_ == 0)
{
lean_dec(v_fvarId_5259_);
return v___x_5260_;
}
else
{
uint32_t v___x_5261_; uint32_t v___x_5262_; uint8_t v___x_5263_; 
v___x_5261_ = l_Lean_Expr_approxDepth(v_e_5258_);
v___x_5262_ = 6;
v___x_5263_ = lean_uint32_dec_lt(v___x_5261_, v___x_5262_);
if (v___x_5263_ == 0)
{
lean_object* v___f_5264_; lean_object* v___x_5265_; 
v___f_5264_ = lean_alloc_closure((void*)(l_Lean_Expr_containsFVar___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5264_, 0, v_fvarId_5259_);
v___x_5265_ = lean_find_ext_expr(v___f_5264_, v_e_5258_);
lean_dec_ref(v___f_5264_);
if (!lean_is_scalar(v___x_5265_))
{
lean_dec_ref_known(v___x_5265_, 1);
return v___x_5260_;
}
else
{
return v___x_5263_;
}
}
else
{
uint8_t v___x_5266_; 
v___x_5266_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5259_, v_e_5258_);
lean_dec(v_fvarId_5259_);
return v___x_5266_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_containsFVar___boxed(lean_object* v_e_5267_, lean_object* v_fvarId_5268_){
_start:
{
uint8_t v_res_5269_; lean_object* v_r_5270_; 
v_res_5269_ = l_Lean_Expr_containsFVar(v_e_5267_, v_fvarId_5268_);
lean_dec_ref(v_e_5267_);
v_r_5270_ = lean_box(v_res_5269_);
return v_r_5270_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyMVar___lam__0(lean_object* v_p_5271_, lean_object* v_x_5272_){
_start:
{
if (lean_ptr_tag(v_x_5272_) == 2)
{
lean_object* v_mvarId_5273_; lean_object* v___x_5274_; uint8_t v___x_5275_; 
v_mvarId_5273_ = lean_ctor_get(v_x_5272_, 0);
lean_inc(v_mvarId_5273_);
lean_dec_ref_known(v_x_5272_, 1);
v___x_5274_ = lean_apply_1(v_p_5271_, v_mvarId_5273_);
v___x_5275_ = lean_unbox(v___x_5274_);
return v___x_5275_;
}
else
{
uint8_t v___x_5276_; 
lean_dec_ref(v_x_5272_);
lean_dec_ref(v_p_5271_);
v___x_5276_ = 0;
return v___x_5276_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyMVar___lam__0___boxed(lean_object* v_p_5277_, lean_object* v_x_5278_){
_start:
{
uint8_t v_res_5279_; lean_object* v_r_5280_; 
v_res_5279_ = l_Lean_Expr_hasAnyMVar___lam__0(v_p_5277_, v_x_5278_);
v_r_5280_ = lean_box(v_res_5279_);
return v_r_5280_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyMVar___lam__1(lean_object* v___f_5281_, lean_object* v_e_5282_){
_start:
{
uint8_t v___x_5283_; 
v___x_5283_ = l_Lean_Expr_hasExprMVar(v_e_5282_);
if (v___x_5283_ == 0)
{
uint8_t v___x_5284_; 
lean_dec_ref(v_e_5282_);
lean_dec_ref(v___f_5281_);
v___x_5284_ = 2;
return v___x_5284_;
}
else
{
lean_object* v___x_5285_; uint8_t v___x_5286_; 
v___x_5285_ = lean_apply_1(v___f_5281_, v_e_5282_);
v___x_5286_ = lean_unbox(v___x_5285_);
if (v___x_5286_ == 0)
{
uint8_t v___x_5287_; 
v___x_5287_ = 1;
return v___x_5287_;
}
else
{
uint8_t v___x_5288_; 
v___x_5288_ = 0;
return v___x_5288_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyMVar___lam__1___boxed(lean_object* v___f_5289_, lean_object* v_e_5290_){
_start:
{
uint8_t v_res_5291_; lean_object* v_r_5292_; 
v_res_5291_ = l_Lean_Expr_hasAnyMVar___lam__1(v___f_5289_, v_e_5290_);
v_r_5292_ = lean_box(v_res_5291_);
return v_r_5292_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyMVar(lean_object* v_e_5294_, lean_object* v_p_5295_){
_start:
{
uint8_t v___x_5296_; 
v___x_5296_ = l_Lean_Expr_hasExprMVar(v_e_5294_);
if (v___x_5296_ == 0)
{
lean_dec_ref(v_p_5295_);
lean_dec_ref(v_e_5294_);
return v___x_5296_;
}
else
{
lean_object* v___f_5297_; uint32_t v___x_5298_; uint32_t v___x_5299_; uint8_t v___x_5300_; 
v___f_5297_ = lean_alloc_closure((void*)(l_Lean_Expr_hasAnyMVar___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5297_, 0, v_p_5295_);
v___x_5298_ = l_Lean_Expr_approxDepth(v_e_5294_);
v___x_5299_ = 6;
v___x_5300_ = lean_uint32_dec_lt(v___x_5298_, v___x_5299_);
if (v___x_5300_ == 0)
{
lean_object* v___f_5301_; lean_object* v___x_5302_; 
v___f_5301_ = lean_alloc_closure((void*)(l_Lean_Expr_hasAnyMVar___lam__1___boxed), 2, 1);
lean_closure_set(v___f_5301_, 0, v___f_5297_);
v___x_5302_ = lean_find_ext_expr(v___f_5301_, v_e_5294_);
lean_dec_ref(v_e_5294_);
lean_dec_ref(v___f_5301_);
if (!lean_is_scalar(v___x_5302_))
{
lean_dec_ref_known(v___x_5302_, 1);
return v___x_5296_;
}
else
{
return v___x_5300_;
}
}
else
{
lean_object* v___x_5303_; uint8_t v___x_5304_; 
v___x_5303_ = ((lean_object*)(l_Lean_Expr_hasAnyMVar___closed__0));
v___x_5304_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit(v___x_5303_, v___f_5297_, v_e_5294_);
return v___x_5304_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyMVar___boxed(lean_object* v_e_5305_, lean_object* v_p_5306_){
_start:
{
uint8_t v_res_5307_; lean_object* v_r_5308_; 
v_res_5307_ = l_Lean_Expr_hasAnyMVar(v_e_5305_, v_p_5306_);
v_r_5308_ = lean_box(v_res_5307_);
return v_r_5308_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_containsMVar___lam__0(lean_object* v_mvarId_5309_, lean_object* v_e_5310_){
_start:
{
uint8_t v___x_5311_; 
v___x_5311_ = l_Lean_Expr_hasExprMVar(v_e_5310_);
if (v___x_5311_ == 0)
{
uint8_t v___x_5312_; 
v___x_5312_ = 2;
return v___x_5312_;
}
else
{
if (lean_ptr_tag(v_e_5310_) == 2)
{
lean_object* v_mvarId_5313_; uint8_t v___x_5314_; 
v_mvarId_5313_ = lean_ctor_get(v_e_5310_, 0);
v___x_5314_ = lean_name_eq(v_mvarId_5313_, v_mvarId_5309_);
if (v___x_5314_ == 0)
{
uint8_t v___x_5315_; 
v___x_5315_ = 1;
return v___x_5315_;
}
else
{
uint8_t v___x_5316_; 
v___x_5316_ = 0;
return v___x_5316_;
}
}
else
{
uint8_t v___x_5317_; 
v___x_5317_ = 1;
return v___x_5317_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_containsMVar___lam__0___boxed(lean_object* v_mvarId_5318_, lean_object* v_e_5319_){
_start:
{
uint8_t v_res_5320_; lean_object* v_r_5321_; 
v_res_5320_ = l_Lean_Expr_containsMVar___lam__0(v_mvarId_5318_, v_e_5319_);
lean_dec_ref(v_e_5319_);
lean_dec(v_mvarId_5318_);
v_r_5321_ = lean_box(v_res_5320_);
return v_r_5321_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsMVar_spec__0(lean_object* v_mvarId_5322_, lean_object* v_e_5323_){
_start:
{
uint8_t v___x_5324_; lean_object* v_d_5326_; lean_object* v_b_5327_; 
v___x_5324_ = l_Lean_Expr_hasExprMVar(v_e_5323_);
if (v___x_5324_ == 0)
{
return v___x_5324_;
}
else
{
switch(lean_ptr_tag(v_e_5323_))
{
case 7:
{
lean_object* v_binderType_5330_; lean_object* v_body_5331_; 
v_binderType_5330_ = lean_ctor_get(v_e_5323_, 1);
v_body_5331_ = lean_ctor_get(v_e_5323_, 2);
v_d_5326_ = v_binderType_5330_;
v_b_5327_ = v_body_5331_;
goto v___jp_5325_;
}
case 6:
{
lean_object* v_binderType_5332_; lean_object* v_body_5333_; 
v_binderType_5332_ = lean_ctor_get(v_e_5323_, 1);
v_body_5333_ = lean_ctor_get(v_e_5323_, 2);
v_d_5326_ = v_binderType_5332_;
v_b_5327_ = v_body_5333_;
goto v___jp_5325_;
}
case 10:
{
lean_object* v_expr_5334_; 
v_expr_5334_ = lean_ctor_get(v_e_5323_, 1);
v_e_5323_ = v_expr_5334_;
goto _start;
}
case 11:
{
lean_object* v_struct_5336_; 
v_struct_5336_ = lean_ctor_get(v_e_5323_, 2);
v_e_5323_ = v_struct_5336_;
goto _start;
}
case 8:
{
lean_object* v_type_5338_; lean_object* v_value_5339_; lean_object* v_body_5340_; uint8_t v___x_5341_; 
v_type_5338_ = lean_ctor_get(v_e_5323_, 1);
v_value_5339_ = lean_ctor_get(v_e_5323_, 2);
v_body_5340_ = lean_ctor_get(v_e_5323_, 3);
v___x_5341_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5322_, v_type_5338_);
if (v___x_5341_ == 0)
{
uint8_t v___x_5342_; 
v___x_5342_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5322_, v_value_5339_);
if (v___x_5342_ == 0)
{
v_e_5323_ = v_body_5340_;
goto _start;
}
else
{
return v___x_5324_;
}
}
else
{
return v___x_5324_;
}
}
case 5:
{
lean_object* v_fn_5344_; lean_object* v_arg_5345_; uint8_t v___x_5346_; 
v_fn_5344_ = lean_ctor_get(v_e_5323_, 0);
v_arg_5345_ = lean_ctor_get(v_e_5323_, 1);
v___x_5346_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5322_, v_fn_5344_);
if (v___x_5346_ == 0)
{
v_e_5323_ = v_arg_5345_;
goto _start;
}
else
{
return v___x_5324_;
}
}
default: 
{
if (lean_ptr_tag(v_e_5323_) == 2)
{
lean_object* v_mvarId_5348_; uint8_t v___x_5349_; 
v_mvarId_5348_ = lean_ctor_get(v_e_5323_, 0);
v___x_5349_ = lean_name_eq(v_mvarId_5348_, v_mvarId_5322_);
return v___x_5349_;
}
else
{
uint8_t v___x_5350_; 
v___x_5350_ = 0;
return v___x_5350_;
}
}
}
}
v___jp_5325_:
{
uint8_t v___x_5328_; 
v___x_5328_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5322_, v_d_5326_);
if (v___x_5328_ == 0)
{
v_e_5323_ = v_b_5327_;
goto _start;
}
else
{
return v___x_5324_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsMVar_spec__0___boxed(lean_object* v_mvarId_5351_, lean_object* v_e_5352_){
_start:
{
uint8_t v_res_5353_; lean_object* v_r_5354_; 
v_res_5353_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5351_, v_e_5352_);
lean_dec_ref(v_e_5352_);
lean_dec(v_mvarId_5351_);
v_r_5354_ = lean_box(v_res_5353_);
return v_r_5354_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_containsMVar(lean_object* v_e_5355_, lean_object* v_mvarId_5356_){
_start:
{
uint8_t v___x_5357_; 
v___x_5357_ = l_Lean_Expr_hasExprMVar(v_e_5355_);
if (v___x_5357_ == 0)
{
lean_dec(v_mvarId_5356_);
return v___x_5357_;
}
else
{
uint32_t v___x_5358_; uint32_t v___x_5359_; uint8_t v___x_5360_; 
v___x_5358_ = l_Lean_Expr_approxDepth(v_e_5355_);
v___x_5359_ = 6;
v___x_5360_ = lean_uint32_dec_lt(v___x_5358_, v___x_5359_);
if (v___x_5360_ == 0)
{
lean_object* v___f_5361_; lean_object* v___x_5362_; 
v___f_5361_ = lean_alloc_closure((void*)(l_Lean_Expr_containsMVar___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5361_, 0, v_mvarId_5356_);
v___x_5362_ = lean_find_ext_expr(v___f_5361_, v_e_5355_);
lean_dec_ref(v___f_5361_);
if (!lean_is_scalar(v___x_5362_))
{
lean_dec_ref_known(v___x_5362_, 1);
return v___x_5357_;
}
else
{
return v___x_5360_;
}
}
else
{
uint8_t v___x_5363_; 
v___x_5363_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5356_, v_e_5355_);
lean_dec(v_mvarId_5356_);
return v___x_5363_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_containsMVar___boxed(lean_object* v_e_5364_, lean_object* v_mvarId_5365_){
_start:
{
uint8_t v_res_5366_; lean_object* v_r_5367_; 
v_res_5366_ = l_Lean_Expr_containsMVar(v_e_5364_, v_mvarId_5365_);
lean_dec_ref(v_e_5364_);
v_r_5367_ = lean_box(v_res_5366_);
return v_r_5367_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1(void){
_start:
{
lean_object* v___x_5369_; lean_object* v___x_5370_; lean_object* v___x_5371_; lean_object* v___x_5372_; lean_object* v___x_5373_; lean_object* v___x_5374_; 
v___x_5369_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_5370_ = lean_unsigned_to_nat(18u);
v___x_5371_ = lean_unsigned_to_nat(1968u);
v___x_5372_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__0));
v___x_5373_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5374_ = l_mkPanicMessageWithDecl(v___x_5373_, v___x_5372_, v___x_5371_, v___x_5370_, v___x_5369_);
return v___x_5374_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl(lean_object* v_e_5375_, lean_object* v_newFn_5376_, lean_object* v_newArg_5377_){
_start:
{
if (lean_ptr_tag(v_e_5375_) == 5)
{
lean_object* v_fn_5378_; lean_object* v_arg_5379_; size_t v___x_5380_; size_t v___x_5381_; uint8_t v___x_5382_; 
v_fn_5378_ = lean_ctor_get(v_e_5375_, 0);
v_arg_5379_ = lean_ctor_get(v_e_5375_, 1);
v___x_5380_ = lean_ptr_addr(v_fn_5378_);
v___x_5381_ = lean_ptr_addr(v_newFn_5376_);
v___x_5382_ = lean_usize_dec_eq(v___x_5380_, v___x_5381_);
if (v___x_5382_ == 0)
{
lean_object* v___x_5383_; 
v___x_5383_ = l_Lean_Expr_app___override(v_newFn_5376_, v_newArg_5377_);
return v___x_5383_;
}
else
{
size_t v___x_5384_; size_t v___x_5385_; uint8_t v___x_5386_; 
v___x_5384_ = lean_ptr_addr(v_arg_5379_);
v___x_5385_ = lean_ptr_addr(v_newArg_5377_);
v___x_5386_ = lean_usize_dec_eq(v___x_5384_, v___x_5385_);
if (v___x_5386_ == 0)
{
lean_object* v___x_5387_; 
v___x_5387_ = l_Lean_Expr_app___override(v_newFn_5376_, v_newArg_5377_);
return v___x_5387_;
}
else
{
lean_dec_ref(v_newArg_5377_);
lean_dec_ref(v_newFn_5376_);
lean_inc_ref(v_e_5375_);
return v_e_5375_;
}
}
}
else
{
lean_object* v___x_5388_; lean_object* v___x_5389_; lean_object* v___x_5390_; 
lean_dec_ref(v_newArg_5377_);
lean_dec_ref(v_newFn_5376_);
v___x_5388_ = l_Lean_instInhabitedExpr;
v___x_5389_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1, &l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1);
v___x_5390_ = l_panic___redArg(v___x_5388_, v___x_5389_);
return v___x_5390_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___boxed(lean_object* v_e_5391_, lean_object* v_newFn_5392_, lean_object* v_newArg_5393_){
_start:
{
lean_object* v_res_5394_; 
v_res_5394_ = l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl(v_e_5391_, v_newFn_5392_, v_newArg_5393_);
lean_dec_ref(v_e_5391_);
return v_res_5394_;
}
}
static lean_object* _init_l_Lean_Expr_updateFVar_x21___closed__1(void){
_start:
{
lean_object* v___x_5396_; lean_object* v___x_5397_; lean_object* v___x_5398_; lean_object* v___x_5399_; lean_object* v___x_5400_; lean_object* v___x_5401_; 
v___x_5396_ = ((lean_object*)(l_Lean_Expr_fvarId_x21___closed__1));
v___x_5397_ = lean_unsigned_to_nat(20u);
v___x_5398_ = lean_unsigned_to_nat(1979u);
v___x_5399_ = ((lean_object*)(l_Lean_Expr_updateFVar_x21___closed__0));
v___x_5400_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5401_ = l_mkPanicMessageWithDecl(v___x_5400_, v___x_5399_, v___x_5398_, v___x_5397_, v___x_5396_);
return v___x_5401_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateFVar_x21(lean_object* v_e_5402_, lean_object* v_fvarIdNew_5403_){
_start:
{
if (lean_ptr_tag(v_e_5402_) == 1)
{
lean_object* v_fvarId_5404_; uint8_t v___x_5405_; 
v_fvarId_5404_ = lean_ctor_get(v_e_5402_, 0);
v___x_5405_ = lean_name_eq(v_fvarId_5404_, v_fvarIdNew_5403_);
if (v___x_5405_ == 0)
{
lean_object* v___x_5406_; 
v___x_5406_ = l_Lean_Expr_fvar___override(v_fvarIdNew_5403_);
return v___x_5406_;
}
else
{
lean_dec(v_fvarIdNew_5403_);
lean_inc_ref(v_e_5402_);
return v_e_5402_;
}
}
else
{
lean_object* v___x_5407_; lean_object* v___x_5408_; lean_object* v___x_5409_; 
lean_dec(v_fvarIdNew_5403_);
v___x_5407_ = l_Lean_instInhabitedExpr;
v___x_5408_ = lean_obj_once(&l_Lean_Expr_updateFVar_x21___closed__1, &l_Lean_Expr_updateFVar_x21___closed__1_once, _init_l_Lean_Expr_updateFVar_x21___closed__1);
v___x_5409_ = l_panic___redArg(v___x_5407_, v___x_5408_);
return v___x_5409_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateFVar_x21___boxed(lean_object* v_e_5410_, lean_object* v_fvarIdNew_5411_){
_start:
{
lean_object* v_res_5412_; 
v_res_5412_ = l_Lean_Expr_updateFVar_x21(v_e_5410_, v_fvarIdNew_5411_);
lean_dec_ref(v_e_5410_);
return v_res_5412_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1(void){
_start:
{
lean_object* v___x_5414_; lean_object* v___x_5415_; lean_object* v___x_5416_; lean_object* v___x_5417_; lean_object* v___x_5418_; lean_object* v___x_5419_; 
v___x_5414_ = ((lean_object*)(l_Lean_Expr_constName_x21___closed__1));
v___x_5415_ = lean_unsigned_to_nat(18u);
v___x_5416_ = lean_unsigned_to_nat(1984u);
v___x_5417_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__0));
v___x_5418_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5419_ = l_mkPanicMessageWithDecl(v___x_5418_, v___x_5417_, v___x_5416_, v___x_5415_, v___x_5414_);
return v___x_5419_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl(lean_object* v_e_5420_, lean_object* v_newLevels_5421_){
_start:
{
if (lean_ptr_tag(v_e_5420_) == 4)
{
lean_object* v_declName_5422_; lean_object* v_us_5423_; uint8_t v___x_5424_; 
v_declName_5422_ = lean_ctor_get(v_e_5420_, 0);
v_us_5423_ = lean_ctor_get(v_e_5420_, 1);
v___x_5424_ = l_ptrEqList___redArg(v_us_5423_, v_newLevels_5421_);
if (v___x_5424_ == 0)
{
lean_object* v___x_5425_; 
lean_inc(v_declName_5422_);
lean_dec_ref_known(v_e_5420_, 2);
v___x_5425_ = l_Lean_Expr_const___override(v_declName_5422_, v_newLevels_5421_);
return v___x_5425_;
}
else
{
lean_dec(v_newLevels_5421_);
return v_e_5420_;
}
}
else
{
lean_object* v___x_5426_; lean_object* v___x_5427_; lean_object* v___x_5428_; 
lean_dec(v_newLevels_5421_);
lean_dec_ref(v_e_5420_);
v___x_5426_ = l_Lean_instInhabitedExpr;
v___x_5427_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1, &l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1);
v___x_5428_ = l_panic___redArg(v___x_5426_, v___x_5427_);
return v___x_5428_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5431_; lean_object* v___x_5432_; lean_object* v___x_5433_; lean_object* v___x_5434_; lean_object* v___x_5435_; lean_object* v___x_5436_; 
v___x_5431_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__1));
v___x_5432_ = lean_unsigned_to_nat(14u);
v___x_5433_ = lean_unsigned_to_nat(1995u);
v___x_5434_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__0));
v___x_5435_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5436_ = l_mkPanicMessageWithDecl(v___x_5435_, v___x_5434_, v___x_5433_, v___x_5432_, v___x_5431_);
return v___x_5436_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl(lean_object* v_e_5437_, lean_object* v_u_x27_5438_){
_start:
{
if (lean_ptr_tag(v_e_5437_) == 3)
{
lean_object* v_u_5439_; size_t v___x_5440_; size_t v___x_5441_; uint8_t v___x_5442_; 
v_u_5439_ = lean_ctor_get(v_e_5437_, 0);
v___x_5440_ = lean_ptr_addr(v_u_5439_);
v___x_5441_ = lean_ptr_addr(v_u_x27_5438_);
v___x_5442_ = lean_usize_dec_eq(v___x_5440_, v___x_5441_);
if (v___x_5442_ == 0)
{
lean_object* v___x_5443_; 
v___x_5443_ = l_Lean_Expr_sort___override(v_u_x27_5438_);
return v___x_5443_;
}
else
{
lean_dec(v_u_x27_5438_);
lean_inc_ref(v_e_5437_);
return v_e_5437_;
}
}
else
{
lean_object* v___x_5444_; lean_object* v___x_5445_; lean_object* v___x_5446_; 
lean_dec(v_u_x27_5438_);
v___x_5444_ = l_Lean_instInhabitedExpr;
v___x_5445_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2);
v___x_5446_ = l_panic___redArg(v___x_5444_, v___x_5445_);
return v___x_5446_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___boxed(lean_object* v_e_5447_, lean_object* v_u_x27_5448_){
_start:
{
lean_object* v_res_5449_; 
v_res_5449_ = l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl(v_e_5447_, v_u_x27_5448_);
lean_dec_ref(v_e_5447_);
return v_res_5449_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5452_; lean_object* v___x_5453_; lean_object* v___x_5454_; lean_object* v___x_5455_; lean_object* v___x_5456_; lean_object* v___x_5457_; 
v___x_5452_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__1));
v___x_5453_ = lean_unsigned_to_nat(17u);
v___x_5454_ = lean_unsigned_to_nat(2006u);
v___x_5455_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__0));
v___x_5456_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5457_ = l_mkPanicMessageWithDecl(v___x_5456_, v___x_5455_, v___x_5454_, v___x_5453_, v___x_5452_);
return v___x_5457_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl(lean_object* v_e_5458_, lean_object* v_newExpr_5459_){
_start:
{
if (lean_ptr_tag(v_e_5458_) == 10)
{
lean_object* v_data_5460_; lean_object* v_expr_5461_; size_t v___x_5462_; size_t v___x_5463_; uint8_t v___x_5464_; 
v_data_5460_ = lean_ctor_get(v_e_5458_, 0);
v_expr_5461_ = lean_ctor_get(v_e_5458_, 1);
v___x_5462_ = lean_ptr_addr(v_expr_5461_);
v___x_5463_ = lean_ptr_addr(v_newExpr_5459_);
v___x_5464_ = lean_usize_dec_eq(v___x_5462_, v___x_5463_);
if (v___x_5464_ == 0)
{
lean_object* v___x_5465_; 
lean_inc(v_data_5460_);
lean_dec_ref_known(v_e_5458_, 2);
v___x_5465_ = l_Lean_Expr_mdata___override(v_data_5460_, v_newExpr_5459_);
return v___x_5465_;
}
else
{
lean_dec_ref(v_newExpr_5459_);
return v_e_5458_;
}
}
else
{
lean_object* v___x_5466_; lean_object* v___x_5467_; lean_object* v___x_5468_; 
lean_dec_ref(v_newExpr_5459_);
lean_dec_ref(v_e_5458_);
v___x_5466_ = l_Lean_instInhabitedExpr;
v___x_5467_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2);
v___x_5468_ = l_panic___redArg(v___x_5466_, v___x_5467_);
return v___x_5468_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5471_; lean_object* v___x_5472_; lean_object* v___x_5473_; lean_object* v___x_5474_; lean_object* v___x_5475_; lean_object* v___x_5476_; 
v___x_5471_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__1));
v___x_5472_ = lean_unsigned_to_nat(18u);
v___x_5473_ = lean_unsigned_to_nat(2017u);
v___x_5474_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__0));
v___x_5475_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5476_ = l_mkPanicMessageWithDecl(v___x_5475_, v___x_5474_, v___x_5473_, v___x_5472_, v___x_5471_);
return v___x_5476_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl(lean_object* v_e_5477_, lean_object* v_newExpr_5478_){
_start:
{
if (lean_ptr_tag(v_e_5477_) == 11)
{
lean_object* v_typeName_5479_; lean_object* v_idx_5480_; lean_object* v_struct_5481_; size_t v___x_5482_; size_t v___x_5483_; uint8_t v___x_5484_; 
v_typeName_5479_ = lean_ctor_get(v_e_5477_, 0);
v_idx_5480_ = lean_ctor_get(v_e_5477_, 1);
v_struct_5481_ = lean_ctor_get(v_e_5477_, 2);
v___x_5482_ = lean_ptr_addr(v_struct_5481_);
v___x_5483_ = lean_ptr_addr(v_newExpr_5478_);
v___x_5484_ = lean_usize_dec_eq(v___x_5482_, v___x_5483_);
if (v___x_5484_ == 0)
{
lean_object* v___x_5485_; 
lean_inc(v_idx_5480_);
lean_inc(v_typeName_5479_);
lean_dec_ref_known(v_e_5477_, 3);
v___x_5485_ = l_Lean_Expr_proj___override(v_typeName_5479_, v_idx_5480_, v_newExpr_5478_);
return v___x_5485_;
}
else
{
lean_dec_ref(v_newExpr_5478_);
return v_e_5477_;
}
}
else
{
lean_object* v___x_5486_; lean_object* v___x_5487_; lean_object* v___x_5488_; 
lean_dec_ref(v_newExpr_5478_);
lean_dec_ref(v_e_5477_);
v___x_5486_ = l_Lean_instInhabitedExpr;
v___x_5487_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2);
v___x_5488_ = l_panic___redArg(v___x_5486_, v___x_5487_);
return v___x_5488_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5491_; lean_object* v___x_5492_; lean_object* v___x_5493_; lean_object* v___x_5494_; lean_object* v___x_5495_; lean_object* v___x_5496_; 
v___x_5491_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__1));
v___x_5492_ = lean_unsigned_to_nat(23u);
v___x_5493_ = lean_unsigned_to_nat(2032u);
v___x_5494_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__0));
v___x_5495_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5496_ = l_mkPanicMessageWithDecl(v___x_5495_, v___x_5494_, v___x_5493_, v___x_5492_, v___x_5491_);
return v___x_5496_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl(lean_object* v_e_5497_, uint8_t v_newBinfo_5498_, lean_object* v_newDomain_5499_, lean_object* v_newBody_5500_){
_start:
{
if (lean_ptr_tag(v_e_5497_) == 7)
{
lean_object* v_binderName_5501_; lean_object* v_binderType_5502_; lean_object* v_body_5503_; uint8_t v_binderInfo_5504_; size_t v___x_5505_; size_t v___x_5506_; uint8_t v___x_5507_; 
v_binderName_5501_ = lean_ctor_get(v_e_5497_, 0);
v_binderType_5502_ = lean_ctor_get(v_e_5497_, 1);
v_body_5503_ = lean_ctor_get(v_e_5497_, 2);
v_binderInfo_5504_ = lean_ctor_get_uint8(v_e_5497_, sizeof(void*)*3 + 8);
v___x_5505_ = lean_ptr_addr(v_binderType_5502_);
v___x_5506_ = lean_ptr_addr(v_newDomain_5499_);
v___x_5507_ = lean_usize_dec_eq(v___x_5505_, v___x_5506_);
if (v___x_5507_ == 0)
{
lean_object* v___x_5508_; 
lean_inc(v_binderName_5501_);
lean_dec_ref_known(v_e_5497_, 3);
v___x_5508_ = l_Lean_Expr_forallE___override(v_binderName_5501_, v_newDomain_5499_, v_newBody_5500_, v_newBinfo_5498_);
return v___x_5508_;
}
else
{
size_t v___x_5509_; size_t v___x_5510_; uint8_t v___x_5511_; 
v___x_5509_ = lean_ptr_addr(v_body_5503_);
v___x_5510_ = lean_ptr_addr(v_newBody_5500_);
v___x_5511_ = lean_usize_dec_eq(v___x_5509_, v___x_5510_);
if (v___x_5511_ == 0)
{
lean_object* v___x_5512_; 
lean_inc(v_binderName_5501_);
lean_dec_ref_known(v_e_5497_, 3);
v___x_5512_ = l_Lean_Expr_forallE___override(v_binderName_5501_, v_newDomain_5499_, v_newBody_5500_, v_newBinfo_5498_);
return v___x_5512_;
}
else
{
uint8_t v___x_5513_; 
v___x_5513_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5504_, v_newBinfo_5498_);
if (v___x_5513_ == 0)
{
lean_object* v___x_5514_; 
lean_inc(v_binderName_5501_);
lean_dec_ref_known(v_e_5497_, 3);
v___x_5514_ = l_Lean_Expr_forallE___override(v_binderName_5501_, v_newDomain_5499_, v_newBody_5500_, v_newBinfo_5498_);
return v___x_5514_;
}
else
{
lean_dec_ref(v_newBody_5500_);
lean_dec_ref(v_newDomain_5499_);
return v_e_5497_;
}
}
}
}
else
{
lean_object* v___x_5515_; lean_object* v___x_5516_; lean_object* v___x_5517_; 
lean_dec_ref(v_newBody_5500_);
lean_dec_ref(v_newDomain_5499_);
lean_dec_ref(v_e_5497_);
v___x_5515_ = l_Lean_instInhabitedExpr;
v___x_5516_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2);
v___x_5517_ = l_panic___redArg(v___x_5515_, v___x_5516_);
return v___x_5517_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___boxed(lean_object* v_e_5518_, lean_object* v_newBinfo_5519_, lean_object* v_newDomain_5520_, lean_object* v_newBody_5521_){
_start:
{
uint8_t v_newBinfo_boxed_5522_; lean_object* v_res_5523_; 
v_newBinfo_boxed_5522_ = lean_unbox(v_newBinfo_5519_);
v_res_5523_ = l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl(v_e_5518_, v_newBinfo_boxed_5522_, v_newDomain_5520_, v_newBody_5521_);
return v_res_5523_;
}
}
static lean_object* _init_l_Lean_Expr_updateForallE_x21___closed__1(void){
_start:
{
lean_object* v___x_5525_; lean_object* v___x_5526_; lean_object* v___x_5527_; lean_object* v___x_5528_; lean_object* v___x_5529_; lean_object* v___x_5530_; 
v___x_5525_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__1));
v___x_5526_ = lean_unsigned_to_nat(24u);
v___x_5527_ = lean_unsigned_to_nat(2043u);
v___x_5528_ = ((lean_object*)(l_Lean_Expr_updateForallE_x21___closed__0));
v___x_5529_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5530_ = l_mkPanicMessageWithDecl(v___x_5529_, v___x_5528_, v___x_5527_, v___x_5526_, v___x_5525_);
return v___x_5530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallE_x21(lean_object* v_e_5531_, lean_object* v_newDomain_5532_, lean_object* v_newBody_5533_){
_start:
{
if (lean_ptr_tag(v_e_5531_) == 7)
{
lean_object* v_binderName_5534_; lean_object* v_binderType_5535_; lean_object* v_body_5536_; uint8_t v_binderInfo_5537_; size_t v___x_5538_; size_t v___x_5539_; uint8_t v___x_5540_; 
v_binderName_5534_ = lean_ctor_get(v_e_5531_, 0);
v_binderType_5535_ = lean_ctor_get(v_e_5531_, 1);
v_body_5536_ = lean_ctor_get(v_e_5531_, 2);
v_binderInfo_5537_ = lean_ctor_get_uint8(v_e_5531_, sizeof(void*)*3 + 8);
v___x_5538_ = lean_ptr_addr(v_binderType_5535_);
v___x_5539_ = lean_ptr_addr(v_newDomain_5532_);
v___x_5540_ = lean_usize_dec_eq(v___x_5538_, v___x_5539_);
if (v___x_5540_ == 0)
{
lean_object* v___x_5541_; 
lean_inc(v_binderName_5534_);
lean_dec_ref_known(v_e_5531_, 3);
v___x_5541_ = l_Lean_Expr_forallE___override(v_binderName_5534_, v_newDomain_5532_, v_newBody_5533_, v_binderInfo_5537_);
return v___x_5541_;
}
else
{
size_t v___x_5542_; size_t v___x_5543_; uint8_t v___x_5544_; 
v___x_5542_ = lean_ptr_addr(v_body_5536_);
v___x_5543_ = lean_ptr_addr(v_newBody_5533_);
v___x_5544_ = lean_usize_dec_eq(v___x_5542_, v___x_5543_);
if (v___x_5544_ == 0)
{
lean_object* v___x_5545_; 
lean_inc(v_binderName_5534_);
lean_dec_ref_known(v_e_5531_, 3);
v___x_5545_ = l_Lean_Expr_forallE___override(v_binderName_5534_, v_newDomain_5532_, v_newBody_5533_, v_binderInfo_5537_);
return v___x_5545_;
}
else
{
uint8_t v___x_5546_; 
v___x_5546_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5537_, v_binderInfo_5537_);
if (v___x_5546_ == 0)
{
lean_object* v___x_5547_; 
lean_inc(v_binderName_5534_);
lean_dec_ref_known(v_e_5531_, 3);
v___x_5547_ = l_Lean_Expr_forallE___override(v_binderName_5534_, v_newDomain_5532_, v_newBody_5533_, v_binderInfo_5537_);
return v___x_5547_;
}
else
{
lean_dec_ref(v_newBody_5533_);
lean_dec_ref(v_newDomain_5532_);
return v_e_5531_;
}
}
}
}
else
{
lean_object* v___x_5548_; lean_object* v___x_5549_; lean_object* v___x_5550_; 
lean_dec_ref(v_newBody_5533_);
lean_dec_ref(v_newDomain_5532_);
lean_dec_ref(v_e_5531_);
v___x_5548_ = l_Lean_instInhabitedExpr;
v___x_5549_ = lean_obj_once(&l_Lean_Expr_updateForallE_x21___closed__1, &l_Lean_Expr_updateForallE_x21___closed__1_once, _init_l_Lean_Expr_updateForallE_x21___closed__1);
v___x_5550_ = l_panic___redArg(v___x_5548_, v___x_5549_);
return v___x_5550_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5553_; lean_object* v___x_5554_; lean_object* v___x_5555_; lean_object* v___x_5556_; lean_object* v___x_5557_; lean_object* v___x_5558_; 
v___x_5553_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__1));
v___x_5554_ = lean_unsigned_to_nat(19u);
v___x_5555_ = lean_unsigned_to_nat(2052u);
v___x_5556_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__0));
v___x_5557_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5558_ = l_mkPanicMessageWithDecl(v___x_5557_, v___x_5556_, v___x_5555_, v___x_5554_, v___x_5553_);
return v___x_5558_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl(lean_object* v_e_5559_, uint8_t v_newBinfo_5560_, lean_object* v_newDomain_5561_, lean_object* v_newBody_5562_){
_start:
{
if (lean_ptr_tag(v_e_5559_) == 6)
{
lean_object* v_binderName_5563_; lean_object* v_binderType_5564_; lean_object* v_body_5565_; uint8_t v_binderInfo_5566_; size_t v___x_5567_; size_t v___x_5568_; uint8_t v___x_5569_; 
v_binderName_5563_ = lean_ctor_get(v_e_5559_, 0);
v_binderType_5564_ = lean_ctor_get(v_e_5559_, 1);
v_body_5565_ = lean_ctor_get(v_e_5559_, 2);
v_binderInfo_5566_ = lean_ctor_get_uint8(v_e_5559_, sizeof(void*)*3 + 8);
v___x_5567_ = lean_ptr_addr(v_binderType_5564_);
v___x_5568_ = lean_ptr_addr(v_newDomain_5561_);
v___x_5569_ = lean_usize_dec_eq(v___x_5567_, v___x_5568_);
if (v___x_5569_ == 0)
{
lean_object* v___x_5570_; 
lean_inc(v_binderName_5563_);
lean_dec_ref_known(v_e_5559_, 3);
v___x_5570_ = l_Lean_Expr_lam___override(v_binderName_5563_, v_newDomain_5561_, v_newBody_5562_, v_newBinfo_5560_);
return v___x_5570_;
}
else
{
size_t v___x_5571_; size_t v___x_5572_; uint8_t v___x_5573_; 
v___x_5571_ = lean_ptr_addr(v_body_5565_);
v___x_5572_ = lean_ptr_addr(v_newBody_5562_);
v___x_5573_ = lean_usize_dec_eq(v___x_5571_, v___x_5572_);
if (v___x_5573_ == 0)
{
lean_object* v___x_5574_; 
lean_inc(v_binderName_5563_);
lean_dec_ref_known(v_e_5559_, 3);
v___x_5574_ = l_Lean_Expr_lam___override(v_binderName_5563_, v_newDomain_5561_, v_newBody_5562_, v_newBinfo_5560_);
return v___x_5574_;
}
else
{
uint8_t v___x_5575_; 
v___x_5575_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5566_, v_newBinfo_5560_);
if (v___x_5575_ == 0)
{
lean_object* v___x_5576_; 
lean_inc(v_binderName_5563_);
lean_dec_ref_known(v_e_5559_, 3);
v___x_5576_ = l_Lean_Expr_lam___override(v_binderName_5563_, v_newDomain_5561_, v_newBody_5562_, v_newBinfo_5560_);
return v___x_5576_;
}
else
{
lean_dec_ref(v_newBody_5562_);
lean_dec_ref(v_newDomain_5561_);
return v_e_5559_;
}
}
}
}
else
{
lean_object* v___x_5577_; lean_object* v___x_5578_; lean_object* v___x_5579_; 
lean_dec_ref(v_newBody_5562_);
lean_dec_ref(v_newDomain_5561_);
lean_dec_ref(v_e_5559_);
v___x_5577_ = l_Lean_instInhabitedExpr;
v___x_5578_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2);
v___x_5579_ = l_panic___redArg(v___x_5577_, v___x_5578_);
return v___x_5579_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___boxed(lean_object* v_e_5580_, lean_object* v_newBinfo_5581_, lean_object* v_newDomain_5582_, lean_object* v_newBody_5583_){
_start:
{
uint8_t v_newBinfo_boxed_5584_; lean_object* v_res_5585_; 
v_newBinfo_boxed_5584_ = lean_unbox(v_newBinfo_5581_);
v_res_5585_ = l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl(v_e_5580_, v_newBinfo_boxed_5584_, v_newDomain_5582_, v_newBody_5583_);
return v_res_5585_;
}
}
static lean_object* _init_l_Lean_Expr_updateLambdaE_x21___closed__1(void){
_start:
{
lean_object* v___x_5587_; lean_object* v___x_5588_; lean_object* v___x_5589_; lean_object* v___x_5590_; lean_object* v___x_5591_; lean_object* v___x_5592_; 
v___x_5587_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__1));
v___x_5588_ = lean_unsigned_to_nat(20u);
v___x_5589_ = lean_unsigned_to_nat(2063u);
v___x_5590_ = ((lean_object*)(l_Lean_Expr_updateLambdaE_x21___closed__0));
v___x_5591_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5592_ = l_mkPanicMessageWithDecl(v___x_5591_, v___x_5590_, v___x_5589_, v___x_5588_, v___x_5587_);
return v___x_5592_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateLambdaE_x21(lean_object* v_e_5593_, lean_object* v_newDomain_5594_, lean_object* v_newBody_5595_){
_start:
{
if (lean_ptr_tag(v_e_5593_) == 6)
{
lean_object* v_binderName_5596_; lean_object* v_binderType_5597_; lean_object* v_body_5598_; uint8_t v_binderInfo_5599_; size_t v___x_5600_; size_t v___x_5601_; uint8_t v___x_5602_; 
v_binderName_5596_ = lean_ctor_get(v_e_5593_, 0);
v_binderType_5597_ = lean_ctor_get(v_e_5593_, 1);
v_body_5598_ = lean_ctor_get(v_e_5593_, 2);
v_binderInfo_5599_ = lean_ctor_get_uint8(v_e_5593_, sizeof(void*)*3 + 8);
v___x_5600_ = lean_ptr_addr(v_binderType_5597_);
v___x_5601_ = lean_ptr_addr(v_newDomain_5594_);
v___x_5602_ = lean_usize_dec_eq(v___x_5600_, v___x_5601_);
if (v___x_5602_ == 0)
{
lean_object* v___x_5603_; 
lean_inc(v_binderName_5596_);
lean_dec_ref_known(v_e_5593_, 3);
v___x_5603_ = l_Lean_Expr_lam___override(v_binderName_5596_, v_newDomain_5594_, v_newBody_5595_, v_binderInfo_5599_);
return v___x_5603_;
}
else
{
size_t v___x_5604_; size_t v___x_5605_; uint8_t v___x_5606_; 
v___x_5604_ = lean_ptr_addr(v_body_5598_);
v___x_5605_ = lean_ptr_addr(v_newBody_5595_);
v___x_5606_ = lean_usize_dec_eq(v___x_5604_, v___x_5605_);
if (v___x_5606_ == 0)
{
lean_object* v___x_5607_; 
lean_inc(v_binderName_5596_);
lean_dec_ref_known(v_e_5593_, 3);
v___x_5607_ = l_Lean_Expr_lam___override(v_binderName_5596_, v_newDomain_5594_, v_newBody_5595_, v_binderInfo_5599_);
return v___x_5607_;
}
else
{
uint8_t v___x_5608_; 
v___x_5608_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5599_, v_binderInfo_5599_);
if (v___x_5608_ == 0)
{
lean_object* v___x_5609_; 
lean_inc(v_binderName_5596_);
lean_dec_ref_known(v_e_5593_, 3);
v___x_5609_ = l_Lean_Expr_lam___override(v_binderName_5596_, v_newDomain_5594_, v_newBody_5595_, v_binderInfo_5599_);
return v___x_5609_;
}
else
{
lean_dec_ref(v_newBody_5595_);
lean_dec_ref(v_newDomain_5594_);
return v_e_5593_;
}
}
}
}
else
{
lean_object* v___x_5610_; lean_object* v___x_5611_; lean_object* v___x_5612_; 
lean_dec_ref(v_newBody_5595_);
lean_dec_ref(v_newDomain_5594_);
lean_dec_ref(v_e_5593_);
v___x_5610_ = l_Lean_instInhabitedExpr;
v___x_5611_ = lean_obj_once(&l_Lean_Expr_updateLambdaE_x21___closed__1, &l_Lean_Expr_updateLambdaE_x21___closed__1_once, _init_l_Lean_Expr_updateLambdaE_x21___closed__1);
v___x_5612_ = l_panic___redArg(v___x_5610_, v___x_5611_);
return v___x_5612_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1(void){
_start:
{
lean_object* v___x_5614_; lean_object* v___x_5615_; lean_object* v___x_5616_; lean_object* v___x_5617_; lean_object* v___x_5618_; lean_object* v___x_5619_; 
v___x_5614_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_5615_ = lean_unsigned_to_nat(22u);
v___x_5616_ = lean_unsigned_to_nat(2072u);
v___x_5617_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__0));
v___x_5618_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5619_ = l_mkPanicMessageWithDecl(v___x_5618_, v___x_5617_, v___x_5616_, v___x_5615_, v___x_5614_);
return v___x_5619_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl(lean_object* v_e_5620_, lean_object* v_newType_5621_, lean_object* v_newVal_5622_, lean_object* v_newBody_5623_, uint8_t v_newNondep_5624_){
_start:
{
if (lean_ptr_tag(v_e_5620_) == 8)
{
lean_object* v_declName_5625_; lean_object* v_type_5626_; lean_object* v_value_5627_; lean_object* v_body_5628_; uint8_t v_nondep_5629_; size_t v___x_5630_; size_t v___x_5631_; uint8_t v___x_5632_; 
v_declName_5625_ = lean_ctor_get(v_e_5620_, 0);
v_type_5626_ = lean_ctor_get(v_e_5620_, 1);
v_value_5627_ = lean_ctor_get(v_e_5620_, 2);
v_body_5628_ = lean_ctor_get(v_e_5620_, 3);
v_nondep_5629_ = lean_ctor_get_uint8(v_e_5620_, sizeof(void*)*4 + 8);
v___x_5630_ = lean_ptr_addr(v_type_5626_);
v___x_5631_ = lean_ptr_addr(v_newType_5621_);
v___x_5632_ = lean_usize_dec_eq(v___x_5630_, v___x_5631_);
if (v___x_5632_ == 0)
{
lean_object* v___x_5633_; 
lean_inc(v_declName_5625_);
lean_dec_ref_known(v_e_5620_, 4);
v___x_5633_ = l_Lean_Expr_letE___override(v_declName_5625_, v_newType_5621_, v_newVal_5622_, v_newBody_5623_, v_newNondep_5624_);
return v___x_5633_;
}
else
{
size_t v___x_5634_; size_t v___x_5635_; uint8_t v___x_5636_; 
v___x_5634_ = lean_ptr_addr(v_value_5627_);
v___x_5635_ = lean_ptr_addr(v_newVal_5622_);
v___x_5636_ = lean_usize_dec_eq(v___x_5634_, v___x_5635_);
if (v___x_5636_ == 0)
{
lean_object* v___x_5637_; 
lean_inc(v_declName_5625_);
lean_dec_ref_known(v_e_5620_, 4);
v___x_5637_ = l_Lean_Expr_letE___override(v_declName_5625_, v_newType_5621_, v_newVal_5622_, v_newBody_5623_, v_newNondep_5624_);
return v___x_5637_;
}
else
{
size_t v___x_5638_; size_t v___x_5639_; uint8_t v___x_5640_; 
v___x_5638_ = lean_ptr_addr(v_body_5628_);
v___x_5639_ = lean_ptr_addr(v_newBody_5623_);
v___x_5640_ = lean_usize_dec_eq(v___x_5638_, v___x_5639_);
if (v___x_5640_ == 0)
{
lean_object* v___x_5641_; 
lean_inc(v_declName_5625_);
lean_dec_ref_known(v_e_5620_, 4);
v___x_5641_ = l_Lean_Expr_letE___override(v_declName_5625_, v_newType_5621_, v_newVal_5622_, v_newBody_5623_, v_newNondep_5624_);
return v___x_5641_;
}
else
{
if (v_newNondep_5624_ == 0)
{
if (v_nondep_5629_ == 0)
{
lean_dec_ref(v_newBody_5623_);
lean_dec_ref(v_newVal_5622_);
lean_dec_ref(v_newType_5621_);
return v_e_5620_;
}
else
{
lean_object* v___x_5642_; 
lean_inc(v_declName_5625_);
lean_dec_ref_known(v_e_5620_, 4);
v___x_5642_ = l_Lean_Expr_letE___override(v_declName_5625_, v_newType_5621_, v_newVal_5622_, v_newBody_5623_, v_newNondep_5624_);
return v___x_5642_;
}
}
else
{
if (v_nondep_5629_ == 0)
{
lean_object* v___x_5643_; 
lean_inc(v_declName_5625_);
lean_dec_ref_known(v_e_5620_, 4);
v___x_5643_ = l_Lean_Expr_letE___override(v_declName_5625_, v_newType_5621_, v_newVal_5622_, v_newBody_5623_, v_newNondep_5624_);
return v___x_5643_;
}
else
{
lean_dec_ref(v_newBody_5623_);
lean_dec_ref(v_newVal_5622_);
lean_dec_ref(v_newType_5621_);
return v_e_5620_;
}
}
}
}
}
}
else
{
lean_object* v___x_5644_; lean_object* v___x_5645_; lean_object* v___x_5646_; 
lean_dec_ref(v_newBody_5623_);
lean_dec_ref(v_newVal_5622_);
lean_dec_ref(v_newType_5621_);
lean_dec_ref(v_e_5620_);
v___x_5644_ = l_Lean_instInhabitedExpr;
v___x_5645_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1, &l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1);
v___x_5646_ = l_panic___redArg(v___x_5644_, v___x_5645_);
return v___x_5646_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___boxed(lean_object* v_e_5647_, lean_object* v_newType_5648_, lean_object* v_newVal_5649_, lean_object* v_newBody_5650_, lean_object* v_newNondep_5651_){
_start:
{
uint8_t v_newNondep_boxed_5652_; lean_object* v_res_5653_; 
v_newNondep_boxed_5652_ = lean_unbox(v_newNondep_5651_);
v_res_5653_ = l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl(v_e_5647_, v_newType_5648_, v_newVal_5649_, v_newBody_5650_, v_newNondep_boxed_5652_);
return v_res_5653_;
}
}
static lean_object* _init_l_Lean_Expr_updateLetE_x21___closed__1(void){
_start:
{
lean_object* v___x_5655_; lean_object* v___x_5656_; lean_object* v___x_5657_; lean_object* v___x_5658_; lean_object* v___x_5659_; lean_object* v___x_5660_; 
v___x_5655_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_5656_ = lean_unsigned_to_nat(27u);
v___x_5657_ = lean_unsigned_to_nat(2085u);
v___x_5658_ = ((lean_object*)(l_Lean_Expr_updateLetE_x21___closed__0));
v___x_5659_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5660_ = l_mkPanicMessageWithDecl(v___x_5659_, v___x_5658_, v___x_5657_, v___x_5656_, v___x_5655_);
return v___x_5660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateLetE_x21(lean_object* v_e_5661_, lean_object* v_newType_5662_, lean_object* v_newVal_5663_, lean_object* v_newBody_5664_){
_start:
{
if (lean_ptr_tag(v_e_5661_) == 8)
{
lean_object* v_declName_5665_; lean_object* v_type_5666_; lean_object* v_value_5667_; lean_object* v_body_5668_; uint8_t v_nondep_5669_; size_t v___x_5670_; size_t v___x_5671_; uint8_t v___x_5672_; 
v_declName_5665_ = lean_ctor_get(v_e_5661_, 0);
v_type_5666_ = lean_ctor_get(v_e_5661_, 1);
v_value_5667_ = lean_ctor_get(v_e_5661_, 2);
v_body_5668_ = lean_ctor_get(v_e_5661_, 3);
v_nondep_5669_ = lean_ctor_get_uint8(v_e_5661_, sizeof(void*)*4 + 8);
v___x_5670_ = lean_ptr_addr(v_type_5666_);
v___x_5671_ = lean_ptr_addr(v_newType_5662_);
v___x_5672_ = lean_usize_dec_eq(v___x_5670_, v___x_5671_);
if (v___x_5672_ == 0)
{
lean_object* v___x_5673_; 
lean_inc(v_declName_5665_);
lean_dec_ref_known(v_e_5661_, 4);
v___x_5673_ = l_Lean_Expr_letE___override(v_declName_5665_, v_newType_5662_, v_newVal_5663_, v_newBody_5664_, v_nondep_5669_);
return v___x_5673_;
}
else
{
size_t v___x_5674_; size_t v___x_5675_; uint8_t v___x_5676_; 
v___x_5674_ = lean_ptr_addr(v_value_5667_);
v___x_5675_ = lean_ptr_addr(v_newVal_5663_);
v___x_5676_ = lean_usize_dec_eq(v___x_5674_, v___x_5675_);
if (v___x_5676_ == 0)
{
lean_object* v___x_5677_; 
lean_inc(v_declName_5665_);
lean_dec_ref_known(v_e_5661_, 4);
v___x_5677_ = l_Lean_Expr_letE___override(v_declName_5665_, v_newType_5662_, v_newVal_5663_, v_newBody_5664_, v_nondep_5669_);
return v___x_5677_;
}
else
{
size_t v___x_5678_; size_t v___x_5679_; uint8_t v___x_5680_; 
v___x_5678_ = lean_ptr_addr(v_body_5668_);
v___x_5679_ = lean_ptr_addr(v_newBody_5664_);
v___x_5680_ = lean_usize_dec_eq(v___x_5678_, v___x_5679_);
if (v___x_5680_ == 0)
{
lean_object* v___x_5681_; 
lean_inc(v_declName_5665_);
lean_dec_ref_known(v_e_5661_, 4);
v___x_5681_ = l_Lean_Expr_letE___override(v_declName_5665_, v_newType_5662_, v_newVal_5663_, v_newBody_5664_, v_nondep_5669_);
return v___x_5681_;
}
else
{
lean_dec_ref(v_newBody_5664_);
lean_dec_ref(v_newVal_5663_);
lean_dec_ref(v_newType_5662_);
return v_e_5661_;
}
}
}
}
else
{
lean_object* v___x_5682_; lean_object* v___x_5683_; lean_object* v___x_5684_; 
lean_dec_ref(v_newBody_5664_);
lean_dec_ref(v_newVal_5663_);
lean_dec_ref(v_newType_5662_);
lean_dec_ref(v_e_5661_);
v___x_5682_ = l_Lean_instInhabitedExpr;
v___x_5683_ = lean_obj_once(&l_Lean_Expr_updateLetE_x21___closed__1, &l_Lean_Expr_updateLetE_x21___closed__1_once, _init_l_Lean_Expr_updateLetE_x21___closed__1);
v___x_5684_ = l_panic___redArg(v___x_5682_, v___x_5683_);
return v___x_5684_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateFn(lean_object* v_x_5685_, lean_object* v_x_5686_){
_start:
{
if (lean_ptr_tag(v_x_5685_) == 5)
{
lean_object* v_fn_5687_; lean_object* v_arg_5688_; lean_object* v___x_5689_; size_t v___x_5690_; size_t v___x_5691_; uint8_t v___x_5692_; 
v_fn_5687_ = lean_ctor_get(v_x_5685_, 0);
v_arg_5688_ = lean_ctor_get(v_x_5685_, 1);
lean_inc_ref(v_fn_5687_);
v___x_5689_ = l_Lean_Expr_updateFn(v_fn_5687_, v_x_5686_);
v___x_5690_ = lean_ptr_addr(v_fn_5687_);
v___x_5691_ = lean_ptr_addr(v___x_5689_);
v___x_5692_ = lean_usize_dec_eq(v___x_5690_, v___x_5691_);
if (v___x_5692_ == 0)
{
lean_object* v___x_5693_; 
lean_inc_ref(v_arg_5688_);
lean_dec_ref_known(v_x_5685_, 2);
v___x_5693_ = l_Lean_Expr_app___override(v___x_5689_, v_arg_5688_);
return v___x_5693_;
}
else
{
size_t v___x_5694_; size_t v___x_5695_; uint8_t v___x_5696_; 
v___x_5694_ = lean_ptr_addr(v_arg_5688_);
v___x_5695_ = lean_ptr_addr(v_arg_5688_);
v___x_5696_ = lean_usize_dec_eq(v___x_5694_, v___x_5695_);
if (v___x_5696_ == 0)
{
lean_object* v___x_5697_; 
lean_inc_ref(v_arg_5688_);
lean_dec_ref_known(v_x_5685_, 2);
v___x_5697_ = l_Lean_Expr_app___override(v___x_5689_, v_arg_5688_);
return v___x_5697_;
}
else
{
lean_dec_ref(v___x_5689_);
return v_x_5685_;
}
}
}
else
{
lean_dec_ref(v_x_5685_);
lean_inc_ref(v_x_5686_);
return v_x_5686_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateFn___boxed(lean_object* v_x_5698_, lean_object* v_x_5699_){
_start:
{
lean_object* v_res_5700_; 
v_res_5700_ = l_Lean_Expr_updateFn(v_x_5698_, v_x_5699_);
lean_dec_ref(v_x_5699_);
return v_res_5700_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateAppN_go(lean_object* v_newFn_5701_, lean_object* v_newArgs_5702_, lean_object* v_a_5703_, lean_object* v_a_5704_){
_start:
{
lean_object* v_i_5706_; 
if (lean_ptr_tag(v_a_5703_) == 5)
{
lean_object* v_fn_5709_; lean_object* v_arg_5710_; lean_object* v_zero_5711_; uint8_t v_isZero_5712_; 
v_fn_5709_ = lean_ctor_get(v_a_5703_, 0);
v_arg_5710_ = lean_ctor_get(v_a_5703_, 1);
v_zero_5711_ = lean_unsigned_to_nat(0u);
v_isZero_5712_ = lean_nat_dec_eq(v_a_5704_, v_zero_5711_);
if (v_isZero_5712_ == 0)
{
lean_object* v___x_5713_; lean_object* v_one_5714_; lean_object* v_n_5715_; lean_object* v___x_5716_; lean_object* v___x_5717_; size_t v___x_5718_; size_t v___x_5719_; uint8_t v___x_5720_; 
v___x_5713_ = l_Lean_instInhabitedExpr;
v_one_5714_ = lean_unsigned_to_nat(1u);
v_n_5715_ = lean_nat_sub(v_a_5704_, v_one_5714_);
v___x_5716_ = l___private_Lean_Expr_0__Lean_Expr_updateAppN_go(v_newFn_5701_, v_newArgs_5702_, v_fn_5709_, v_n_5715_);
v___x_5717_ = lean_array_get_borrowed(v___x_5713_, v_newArgs_5702_, v_n_5715_);
lean_dec(v_n_5715_);
v___x_5718_ = lean_ptr_addr(v_fn_5709_);
v___x_5719_ = lean_ptr_addr(v___x_5716_);
v___x_5720_ = lean_usize_dec_eq(v___x_5718_, v___x_5719_);
if (v___x_5720_ == 0)
{
lean_object* v___x_5721_; 
lean_inc(v___x_5717_);
v___x_5721_ = l_Lean_Expr_app___override(v___x_5716_, v___x_5717_);
return v___x_5721_;
}
else
{
size_t v___x_5722_; size_t v___x_5723_; uint8_t v___x_5724_; 
v___x_5722_ = lean_ptr_addr(v_arg_5710_);
v___x_5723_ = lean_ptr_addr(v___x_5717_);
v___x_5724_ = lean_usize_dec_eq(v___x_5722_, v___x_5723_);
if (v___x_5724_ == 0)
{
lean_object* v___x_5725_; 
lean_inc(v___x_5717_);
v___x_5725_ = l_Lean_Expr_app___override(v___x_5716_, v___x_5717_);
return v___x_5725_;
}
else
{
lean_dec_ref(v___x_5716_);
lean_inc_ref(v_a_5703_);
return v_a_5703_;
}
}
}
else
{
v_i_5706_ = v_a_5704_;
goto v___jp_5705_;
}
}
else
{
v_i_5706_ = v_a_5704_;
goto v___jp_5705_;
}
v___jp_5705_:
{
lean_object* v___x_5707_; lean_object* v___x_5708_; 
v___x_5707_ = lean_unsigned_to_nat(0u);
v___x_5708_ = l___private_Lean_Expr_0__Lean_mkAppRangeAux(v_i_5706_, v_newArgs_5702_, v___x_5707_, v_newFn_5701_);
return v___x_5708_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateAppN_go___boxed(lean_object* v_newFn_5726_, lean_object* v_newArgs_5727_, lean_object* v_a_5728_, lean_object* v_a_5729_){
_start:
{
lean_object* v_res_5730_; 
v_res_5730_ = l___private_Lean_Expr_0__Lean_Expr_updateAppN_go(v_newFn_5726_, v_newArgs_5727_, v_a_5728_, v_a_5729_);
lean_dec(v_a_5729_);
lean_dec_ref(v_a_5728_);
lean_dec_ref(v_newArgs_5727_);
return v_res_5730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateAppN(lean_object* v_e_5731_, lean_object* v_newFn_5732_, lean_object* v_newArgs_5733_){
_start:
{
lean_object* v___x_5734_; lean_object* v___x_5735_; 
v___x_5734_ = lean_array_get_size(v_newArgs_5733_);
v___x_5735_ = l___private_Lean_Expr_0__Lean_Expr_updateAppN_go(v_newFn_5732_, v_newArgs_5733_, v_e_5731_, v___x_5734_);
return v___x_5735_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateAppN___boxed(lean_object* v_e_5736_, lean_object* v_newFn_5737_, lean_object* v_newArgs_5738_){
_start:
{
lean_object* v_res_5739_; 
v_res_5739_ = l_Lean_Expr_updateAppN(v_e_5736_, v_newFn_5737_, v_newArgs_5738_);
lean_dec_ref(v_newArgs_5738_);
lean_dec_ref(v_e_5736_);
return v_res_5739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg___lam__0(lean_object* v_e_5740_, lean_object* v_toPure_5741_, lean_object* v_____x_5742_){
_start:
{
lean_object* v_fst_5743_; lean_object* v_snd_5744_; lean_object* v___x_5745_; lean_object* v___x_5746_; 
v_fst_5743_ = lean_ctor_get(v_____x_5742_, 0);
lean_inc(v_fst_5743_);
v_snd_5744_ = lean_ctor_get(v_____x_5742_, 1);
lean_inc(v_snd_5744_);
lean_dec_ref(v_____x_5742_);
v___x_5745_ = l_Lean_Expr_updateAppN(v_e_5740_, v_fst_5743_, v_snd_5744_);
lean_dec(v_snd_5744_);
v___x_5746_ = lean_apply_2(v_toPure_5741_, lean_box(0), v___x_5745_);
return v___x_5746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg___lam__0___boxed(lean_object* v_e_5747_, lean_object* v_toPure_5748_, lean_object* v_____x_5749_){
_start:
{
lean_object* v_res_5750_; 
v_res_5750_ = l_Lean_Expr_mapAppN___redArg___lam__0(v_e_5747_, v_toPure_5748_, v_____x_5749_);
lean_dec_ref(v_e_5747_);
return v_res_5750_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg(lean_object* v_inst_5751_, lean_object* v_e_5752_, lean_object* v_k_5753_){
_start:
{
lean_object* v_toApplicative_5754_; lean_object* v_toBind_5755_; lean_object* v_toPure_5756_; lean_object* v___f_5757_; lean_object* v_f_5759_; lean_object* v_args_5760_; lean_object* v___x_5763_; uint8_t v___x_5764_; 
v_toApplicative_5754_ = lean_ctor_get(v_inst_5751_, 0);
lean_inc_ref(v_toApplicative_5754_);
v_toBind_5755_ = lean_ctor_get(v_inst_5751_, 1);
lean_inc(v_toBind_5755_);
lean_dec_ref(v_inst_5751_);
v_toPure_5756_ = lean_ctor_get(v_toApplicative_5754_, 1);
lean_inc(v_toPure_5756_);
lean_dec_ref(v_toApplicative_5754_);
lean_inc_ref(v_e_5752_);
v___f_5757_ = lean_alloc_closure((void*)(l_Lean_Expr_mapAppN___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_5757_, 0, v_e_5752_);
lean_closure_set(v___f_5757_, 1, v_toPure_5756_);
v___x_5763_ = l_Lean_Expr_getAppFn(v_e_5752_);
v___x_5764_ = l_Lean_Expr_isApp(v_e_5752_);
if (v___x_5764_ == 0)
{
lean_object* v___x_5765_; 
lean_dec_ref(v_e_5752_);
v___x_5765_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v_f_5759_ = v___x_5763_;
v_args_5760_ = v___x_5765_;
goto v___jp_5758_;
}
else
{
lean_object* v___x_5766_; lean_object* v___x_5767_; 
v___x_5766_ = l_Lean_Expr_getAppNumArgs(v_e_5752_);
v___x_5767_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_5766_, v_e_5752_);
lean_dec_ref(v_e_5752_);
lean_dec(v___x_5766_);
v_f_5759_ = v___x_5763_;
v_args_5760_ = v___x_5767_;
goto v___jp_5758_;
}
v___jp_5758_:
{
lean_object* v___x_5761_; lean_object* v___x_5762_; 
v___x_5761_ = lean_apply_2(v_k_5753_, v_f_5759_, v_args_5760_);
v___x_5762_ = lean_apply_4(v_toBind_5755_, lean_box(0), lean_box(0), v___x_5761_, v___f_5757_);
return v___x_5762_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN(lean_object* v_m_5768_, lean_object* v_inst_5769_, lean_object* v_e_5770_, lean_object* v_k_5771_){
_start:
{
lean_object* v_toApplicative_5772_; lean_object* v_toBind_5773_; lean_object* v_toPure_5774_; lean_object* v___f_5775_; lean_object* v_f_5777_; lean_object* v_args_5778_; lean_object* v___x_5781_; uint8_t v___x_5782_; 
v_toApplicative_5772_ = lean_ctor_get(v_inst_5769_, 0);
lean_inc_ref(v_toApplicative_5772_);
v_toBind_5773_ = lean_ctor_get(v_inst_5769_, 1);
lean_inc(v_toBind_5773_);
lean_dec_ref(v_inst_5769_);
v_toPure_5774_ = lean_ctor_get(v_toApplicative_5772_, 1);
lean_inc(v_toPure_5774_);
lean_dec_ref(v_toApplicative_5772_);
lean_inc_ref(v_e_5770_);
v___f_5775_ = lean_alloc_closure((void*)(l_Lean_Expr_mapAppN___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_5775_, 0, v_e_5770_);
lean_closure_set(v___f_5775_, 1, v_toPure_5774_);
v___x_5781_ = l_Lean_Expr_getAppFn(v_e_5770_);
v___x_5782_ = l_Lean_Expr_isApp(v_e_5770_);
if (v___x_5782_ == 0)
{
lean_object* v___x_5783_; 
lean_dec_ref(v_e_5770_);
v___x_5783_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v_f_5777_ = v___x_5781_;
v_args_5778_ = v___x_5783_;
goto v___jp_5776_;
}
else
{
lean_object* v___x_5784_; lean_object* v___x_5785_; 
v___x_5784_ = l_Lean_Expr_getAppNumArgs(v_e_5770_);
v___x_5785_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_5784_, v_e_5770_);
lean_dec_ref(v_e_5770_);
lean_dec(v___x_5784_);
v_f_5777_ = v___x_5781_;
v_args_5778_ = v___x_5785_;
goto v___jp_5776_;
}
v___jp_5776_:
{
lean_object* v___x_5779_; lean_object* v___x_5780_; 
v___x_5779_ = lean_apply_2(v_k_5771_, v_f_5777_, v_args_5778_);
v___x_5780_ = lean_apply_4(v_toBind_5773_, lean_box(0), lean_box(0), v___x_5779_, v___f_5775_);
return v___x_5780_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_eta(lean_object* v_e_5786_){
_start:
{
if (lean_ptr_tag(v_e_5786_) == 6)
{
lean_object* v_binderName_5787_; lean_object* v_binderType_5788_; lean_object* v_body_5789_; uint8_t v_binderInfo_5790_; lean_object* v_b_x27_5791_; 
v_binderName_5787_ = lean_ctor_get(v_e_5786_, 0);
v_binderType_5788_ = lean_ctor_get(v_e_5786_, 1);
v_body_5789_ = lean_ctor_get(v_e_5786_, 2);
v_binderInfo_5790_ = lean_ctor_get_uint8(v_e_5786_, sizeof(void*)*3 + 8);
lean_inc_ref(v_body_5789_);
v_b_x27_5791_ = l_Lean_Expr_eta(v_body_5789_);
if (lean_ptr_tag(v_b_x27_5791_) == 5)
{
lean_object* v_arg_5803_; 
v_arg_5803_ = lean_ctor_get(v_b_x27_5791_, 1);
if (lean_ptr_tag(v_arg_5803_) == 0)
{
lean_object* v_fn_5804_; lean_object* v_deBruijnIndex_5805_; lean_object* v___x_5806_; uint8_t v___x_5807_; 
v_fn_5804_ = lean_ctor_get(v_b_x27_5791_, 0);
v_deBruijnIndex_5805_ = lean_ctor_get(v_arg_5803_, 0);
v___x_5806_ = lean_unsigned_to_nat(0u);
v___x_5807_ = lean_nat_dec_eq(v_deBruijnIndex_5805_, v___x_5806_);
if (v___x_5807_ == 0)
{
goto v___jp_5792_;
}
else
{
uint8_t v___x_5808_; 
v___x_5808_ = lean_expr_has_loose_bvar(v_fn_5804_, v___x_5806_);
if (v___x_5808_ == 0)
{
lean_object* v___x_5809_; lean_object* v___x_5810_; 
lean_inc_ref(v_fn_5804_);
lean_dec_ref_known(v_b_x27_5791_, 2);
lean_dec_ref_known(v_e_5786_, 3);
v___x_5809_ = lean_unsigned_to_nat(1u);
v___x_5810_ = lean_expr_lower_loose_bvars(v_fn_5804_, v___x_5809_, v___x_5809_);
lean_dec_ref(v_fn_5804_);
return v___x_5810_;
}
else
{
size_t v___x_5811_; size_t v___x_5812_; uint8_t v___x_5813_; 
v___x_5811_ = lean_ptr_addr(v_binderType_5788_);
v___x_5812_ = lean_ptr_addr(v_binderType_5788_);
v___x_5813_ = lean_usize_dec_eq(v___x_5811_, v___x_5812_);
if (v___x_5813_ == 0)
{
lean_object* v___x_5814_; 
lean_inc_ref(v_binderType_5788_);
lean_inc(v_binderName_5787_);
lean_dec_ref_known(v_e_5786_, 3);
v___x_5814_ = l_Lean_Expr_lam___override(v_binderName_5787_, v_binderType_5788_, v_b_x27_5791_, v_binderInfo_5790_);
return v___x_5814_;
}
else
{
size_t v___x_5815_; size_t v___x_5816_; uint8_t v___x_5817_; 
v___x_5815_ = lean_ptr_addr(v_body_5789_);
v___x_5816_ = lean_ptr_addr(v_b_x27_5791_);
v___x_5817_ = lean_usize_dec_eq(v___x_5815_, v___x_5816_);
if (v___x_5817_ == 0)
{
lean_object* v___x_5818_; 
lean_inc_ref(v_binderType_5788_);
lean_inc(v_binderName_5787_);
lean_dec_ref_known(v_e_5786_, 3);
v___x_5818_ = l_Lean_Expr_lam___override(v_binderName_5787_, v_binderType_5788_, v_b_x27_5791_, v_binderInfo_5790_);
return v___x_5818_;
}
else
{
uint8_t v___x_5819_; 
v___x_5819_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5790_, v_binderInfo_5790_);
if (v___x_5819_ == 0)
{
lean_object* v___x_5820_; 
lean_inc_ref(v_binderType_5788_);
lean_inc(v_binderName_5787_);
lean_dec_ref_known(v_e_5786_, 3);
v___x_5820_ = l_Lean_Expr_lam___override(v_binderName_5787_, v_binderType_5788_, v_b_x27_5791_, v_binderInfo_5790_);
return v___x_5820_;
}
else
{
lean_dec_ref_known(v_b_x27_5791_, 2);
return v_e_5786_;
}
}
}
}
}
}
else
{
goto v___jp_5792_;
}
}
else
{
goto v___jp_5792_;
}
v___jp_5792_:
{
size_t v___x_5793_; size_t v___x_5794_; uint8_t v___x_5795_; 
v___x_5793_ = lean_ptr_addr(v_binderType_5788_);
v___x_5794_ = lean_ptr_addr(v_binderType_5788_);
v___x_5795_ = lean_usize_dec_eq(v___x_5793_, v___x_5794_);
if (v___x_5795_ == 0)
{
lean_object* v___x_5796_; 
lean_inc_ref(v_binderType_5788_);
lean_inc(v_binderName_5787_);
lean_dec_ref_known(v_e_5786_, 3);
v___x_5796_ = l_Lean_Expr_lam___override(v_binderName_5787_, v_binderType_5788_, v_b_x27_5791_, v_binderInfo_5790_);
return v___x_5796_;
}
else
{
size_t v___x_5797_; size_t v___x_5798_; uint8_t v___x_5799_; 
v___x_5797_ = lean_ptr_addr(v_body_5789_);
v___x_5798_ = lean_ptr_addr(v_b_x27_5791_);
v___x_5799_ = lean_usize_dec_eq(v___x_5797_, v___x_5798_);
if (v___x_5799_ == 0)
{
lean_object* v___x_5800_; 
lean_inc_ref(v_binderType_5788_);
lean_inc(v_binderName_5787_);
lean_dec_ref_known(v_e_5786_, 3);
v___x_5800_ = l_Lean_Expr_lam___override(v_binderName_5787_, v_binderType_5788_, v_b_x27_5791_, v_binderInfo_5790_);
return v___x_5800_;
}
else
{
uint8_t v___x_5801_; 
v___x_5801_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5790_, v_binderInfo_5790_);
if (v___x_5801_ == 0)
{
lean_object* v___x_5802_; 
lean_inc_ref(v_binderType_5788_);
lean_inc(v_binderName_5787_);
lean_dec_ref_known(v_e_5786_, 3);
v___x_5802_ = l_Lean_Expr_lam___override(v_binderName_5787_, v_binderType_5788_, v_b_x27_5791_, v_binderInfo_5790_);
return v___x_5802_;
}
else
{
lean_dec_ref(v_b_x27_5791_);
return v_e_5786_;
}
}
}
}
}
else
{
return v_e_5786_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setOption___redArg(lean_object* v_e_5821_, lean_object* v_optionName_5822_, lean_object* v_inst_5823_, lean_object* v_val_5824_){
_start:
{
lean_object* v_toDataValue_5825_; lean_object* v___x_5826_; lean_object* v___x_5827_; lean_object* v___x_5828_; lean_object* v___x_5829_; 
v_toDataValue_5825_ = lean_ctor_get(v_inst_5823_, 0);
lean_inc_ref(v_toDataValue_5825_);
lean_dec_ref(v_inst_5823_);
v___x_5826_ = lean_box(0);
v___x_5827_ = lean_apply_1(v_toDataValue_5825_, v_val_5824_);
v___x_5828_ = l_Lean_KVMap_insert(v___x_5826_, v_optionName_5822_, v___x_5827_);
v___x_5829_ = l_Lean_Expr_mdata___override(v___x_5828_, v_e_5821_);
return v___x_5829_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setOption(lean_object* v_00_u03b1_5830_, lean_object* v_e_5831_, lean_object* v_optionName_5832_, lean_object* v_inst_5833_, lean_object* v_val_5834_){
_start:
{
lean_object* v___x_5835_; 
v___x_5835_ = l_Lean_Expr_setOption___redArg(v_e_5831_, v_optionName_5832_, v_inst_5833_, v_val_5834_);
return v___x_5835_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(lean_object* v_e_5836_, lean_object* v_optionName_5837_, uint8_t v_val_5838_){
_start:
{
lean_object* v___x_5839_; lean_object* v___x_5840_; lean_object* v___x_5841_; lean_object* v___x_5842_; 
v___x_5839_ = lean_box(0);
v___x_5840_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_5840_, 0, v_val_5838_);
v___x_5841_ = l_Lean_KVMap_insert(v___x_5839_, v_optionName_5837_, v___x_5840_);
v___x_5842_ = l_Lean_Expr_mdata___override(v___x_5841_, v_e_5836_);
return v___x_5842_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0___boxed(lean_object* v_e_5843_, lean_object* v_optionName_5844_, lean_object* v_val_5845_){
_start:
{
uint8_t v_val_boxed_5846_; lean_object* v_res_5847_; 
v_val_boxed_5846_ = lean_unbox(v_val_5845_);
v_res_5847_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5843_, v_optionName_5844_, v_val_boxed_5846_);
return v_res_5847_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPExplicit(lean_object* v_e_5853_, uint8_t v_flag_5854_){
_start:
{
lean_object* v___x_5855_; lean_object* v___x_5856_; 
v___x_5855_ = ((lean_object*)(l_Lean_Expr_setPPExplicit___closed__2));
v___x_5856_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5853_, v___x_5855_, v_flag_5854_);
return v___x_5856_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPExplicit___boxed(lean_object* v_e_5857_, lean_object* v_flag_5858_){
_start:
{
uint8_t v_flag_boxed_5859_; lean_object* v_res_5860_; 
v_flag_boxed_5859_ = lean_unbox(v_flag_5858_);
v_res_5860_ = l_Lean_Expr_setPPExplicit(v_e_5857_, v_flag_boxed_5859_);
return v_res_5860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPUniverses(lean_object* v_e_5865_, uint8_t v_flag_5866_){
_start:
{
lean_object* v___x_5867_; lean_object* v___x_5868_; 
v___x_5867_ = ((lean_object*)(l_Lean_Expr_setPPUniverses___closed__1));
v___x_5868_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5865_, v___x_5867_, v_flag_5866_);
return v___x_5868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPUniverses___boxed(lean_object* v_e_5869_, lean_object* v_flag_5870_){
_start:
{
uint8_t v_flag_boxed_5871_; lean_object* v_res_5872_; 
v_flag_boxed_5871_ = lean_unbox(v_flag_5870_);
v_res_5872_ = l_Lean_Expr_setPPUniverses(v_e_5869_, v_flag_boxed_5871_);
return v_res_5872_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPPiBinderTypes(lean_object* v_e_5877_, uint8_t v_flag_5878_){
_start:
{
lean_object* v___x_5879_; lean_object* v___x_5880_; 
v___x_5879_ = ((lean_object*)(l_Lean_Expr_setPPPiBinderTypes___closed__1));
v___x_5880_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5877_, v___x_5879_, v_flag_5878_);
return v___x_5880_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPPiBinderTypes___boxed(lean_object* v_e_5881_, lean_object* v_flag_5882_){
_start:
{
uint8_t v_flag_boxed_5883_; lean_object* v_res_5884_; 
v_flag_boxed_5883_ = lean_unbox(v_flag_5882_);
v_res_5884_ = l_Lean_Expr_setPPPiBinderTypes(v_e_5881_, v_flag_boxed_5883_);
return v_res_5884_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPFunBinderTypes(lean_object* v_e_5889_, uint8_t v_flag_5890_){
_start:
{
lean_object* v___x_5891_; lean_object* v___x_5892_; 
v___x_5891_ = ((lean_object*)(l_Lean_Expr_setPPFunBinderTypes___closed__1));
v___x_5892_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5889_, v___x_5891_, v_flag_5890_);
return v___x_5892_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPFunBinderTypes___boxed(lean_object* v_e_5893_, lean_object* v_flag_5894_){
_start:
{
uint8_t v_flag_boxed_5895_; lean_object* v_res_5896_; 
v_flag_boxed_5895_ = lean_unbox(v_flag_5894_);
v_res_5896_ = l_Lean_Expr_setPPFunBinderTypes(v_e_5893_, v_flag_boxed_5895_);
return v_res_5896_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPNumericTypes(lean_object* v_e_5901_, uint8_t v_flag_5902_){
_start:
{
lean_object* v___x_5903_; lean_object* v___x_5904_; 
v___x_5903_ = ((lean_object*)(l_Lean_Expr_setPPNumericTypes___closed__1));
v___x_5904_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5901_, v___x_5903_, v_flag_5902_);
return v___x_5904_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPNumericTypes___boxed(lean_object* v_e_5905_, lean_object* v_flag_5906_){
_start:
{
uint8_t v_flag_boxed_5907_; lean_object* v_res_5908_; 
v_flag_boxed_5907_ = lean_unbox(v_flag_5906_);
v_res_5908_ = l_Lean_Expr_setPPNumericTypes(v_e_5905_, v_flag_boxed_5907_);
return v_res_5908_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0(size_t v_sz_5909_, size_t v_i_5910_, lean_object* v_bs_5911_){
_start:
{
uint8_t v___x_5912_; 
v___x_5912_ = lean_usize_dec_lt(v_i_5910_, v_sz_5909_);
if (v___x_5912_ == 0)
{
return v_bs_5911_;
}
else
{
uint8_t v___x_5913_; lean_object* v_v_5914_; lean_object* v___x_5915_; lean_object* v_bs_x27_5916_; lean_object* v___x_5917_; size_t v___x_5918_; size_t v___x_5919_; lean_object* v___x_5920_; 
v___x_5913_ = 0;
v_v_5914_ = lean_array_uget(v_bs_5911_, v_i_5910_);
v___x_5915_ = lean_unsigned_to_nat(0u);
v_bs_x27_5916_ = lean_array_uset(v_bs_5911_, v_i_5910_, v___x_5915_);
v___x_5917_ = l_Lean_Expr_setPPExplicit(v_v_5914_, v___x_5913_);
v___x_5918_ = ((size_t)1ULL);
v___x_5919_ = lean_usize_add(v_i_5910_, v___x_5918_);
v___x_5920_ = lean_array_uset(v_bs_x27_5916_, v_i_5910_, v___x_5917_);
v_i_5910_ = v___x_5919_;
v_bs_5911_ = v___x_5920_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0___boxed(lean_object* v_sz_5922_, lean_object* v_i_5923_, lean_object* v_bs_5924_){
_start:
{
size_t v_sz_boxed_5925_; size_t v_i_boxed_5926_; lean_object* v_res_5927_; 
v_sz_boxed_5925_ = lean_unbox_usize(v_sz_5922_);
lean_dec(v_sz_5922_);
v_i_boxed_5926_ = lean_unbox_usize(v_i_5923_);
lean_dec(v_i_5923_);
v_res_5927_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0(v_sz_boxed_5925_, v_i_boxed_5926_, v_bs_5924_);
return v_res_5927_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicit(lean_object* v_e_5928_){
_start:
{
if (lean_ptr_tag(v_e_5928_) == 5)
{
lean_object* v___x_5929_; uint8_t v___x_5930_; lean_object* v_f_5931_; lean_object* v___y_5933_; uint8_t v___x_5940_; 
v___x_5929_ = l_Lean_Expr_getAppFn(v_e_5928_);
v___x_5930_ = 0;
v_f_5931_ = l_Lean_Expr_setPPExplicit(v___x_5929_, v___x_5930_);
v___x_5940_ = l_Lean_Expr_isApp(v_e_5928_);
if (v___x_5940_ == 0)
{
lean_object* v___x_5941_; 
v___x_5941_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v___y_5933_ = v___x_5941_;
goto v___jp_5932_;
}
else
{
lean_object* v___x_5942_; lean_object* v___x_5943_; 
v___x_5942_ = l_Lean_Expr_getAppNumArgs(v_e_5928_);
v___x_5943_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_5942_, v_e_5928_);
lean_dec(v___x_5942_);
v___y_5933_ = v___x_5943_;
goto v___jp_5932_;
}
v___jp_5932_:
{
size_t v_sz_5934_; size_t v___x_5935_; lean_object* v_args_5936_; lean_object* v___x_5937_; uint8_t v___x_5938_; lean_object* v___x_5939_; 
v_sz_5934_ = lean_array_size(v___y_5933_);
v___x_5935_ = ((size_t)0ULL);
v_args_5936_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0(v_sz_5934_, v___x_5935_, v___y_5933_);
v___x_5937_ = l_Lean_mkAppN(v_f_5931_, v_args_5936_);
lean_dec_ref(v_args_5936_);
v___x_5938_ = 1;
v___x_5939_ = l_Lean_Expr_setPPExplicit(v___x_5937_, v___x_5938_);
return v___x_5939_;
}
}
else
{
lean_inc_ref(v_e_5928_);
return v_e_5928_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicit___boxed(lean_object* v_e_5944_){
_start:
{
lean_object* v_res_5945_; 
v_res_5945_ = l_Lean_Expr_setAppPPExplicit(v_e_5944_);
lean_dec_ref(v_e_5944_);
return v_res_5945_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0(size_t v_sz_5946_, size_t v_i_5947_, lean_object* v_bs_5948_){
_start:
{
uint8_t v___x_5949_; 
v___x_5949_ = lean_usize_dec_lt(v_i_5947_, v_sz_5946_);
if (v___x_5949_ == 0)
{
return v_bs_5948_;
}
else
{
lean_object* v_v_5950_; lean_object* v___x_5951_; lean_object* v_bs_x27_5952_; lean_object* v___y_5954_; uint8_t v___x_5959_; 
v_v_5950_ = lean_array_uget(v_bs_5948_, v_i_5947_);
v___x_5951_ = lean_unsigned_to_nat(0u);
v_bs_x27_5952_ = lean_array_uset(v_bs_5948_, v_i_5947_, v___x_5951_);
v___x_5959_ = l_Lean_Expr_hasMVar(v_v_5950_);
if (v___x_5959_ == 0)
{
lean_object* v___x_5960_; 
v___x_5960_ = l_Lean_Expr_setPPExplicit(v_v_5950_, v___x_5959_);
v___y_5954_ = v___x_5960_;
goto v___jp_5953_;
}
else
{
v___y_5954_ = v_v_5950_;
goto v___jp_5953_;
}
v___jp_5953_:
{
size_t v___x_5955_; size_t v___x_5956_; lean_object* v___x_5957_; 
v___x_5955_ = ((size_t)1ULL);
v___x_5956_ = lean_usize_add(v_i_5947_, v___x_5955_);
v___x_5957_ = lean_array_uset(v_bs_x27_5952_, v_i_5947_, v___y_5954_);
v_i_5947_ = v___x_5956_;
v_bs_5948_ = v___x_5957_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0___boxed(lean_object* v_sz_5961_, lean_object* v_i_5962_, lean_object* v_bs_5963_){
_start:
{
size_t v_sz_boxed_5964_; size_t v_i_boxed_5965_; lean_object* v_res_5966_; 
v_sz_boxed_5964_ = lean_unbox_usize(v_sz_5961_);
lean_dec(v_sz_5961_);
v_i_boxed_5965_ = lean_unbox_usize(v_i_5962_);
lean_dec(v_i_5962_);
v_res_5966_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0(v_sz_boxed_5964_, v_i_boxed_5965_, v_bs_5963_);
return v_res_5966_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicitForExposingMVars(lean_object* v_e_5967_){
_start:
{
if (lean_ptr_tag(v_e_5967_) == 5)
{
lean_object* v___x_5968_; uint8_t v___x_5969_; lean_object* v_f_5970_; lean_object* v___y_5972_; uint8_t v___x_5979_; 
v___x_5968_ = l_Lean_Expr_getAppFn(v_e_5967_);
v___x_5969_ = 0;
v_f_5970_ = l_Lean_Expr_setPPExplicit(v___x_5968_, v___x_5969_);
v___x_5979_ = l_Lean_Expr_isApp(v_e_5967_);
if (v___x_5979_ == 0)
{
lean_object* v___x_5980_; 
v___x_5980_ = ((lean_object*)(l_Lean_Expr_getAppArgs___closed__0));
v___y_5972_ = v___x_5980_;
goto v___jp_5971_;
}
else
{
lean_object* v___x_5981_; lean_object* v___x_5982_; 
v___x_5981_ = l_Lean_Expr_getAppNumArgs(v_e_5967_);
v___x_5982_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_5981_, v_e_5967_);
lean_dec(v___x_5981_);
v___y_5972_ = v___x_5982_;
goto v___jp_5971_;
}
v___jp_5971_:
{
size_t v_sz_5973_; size_t v___x_5974_; lean_object* v_args_5975_; lean_object* v___x_5976_; uint8_t v___x_5977_; lean_object* v___x_5978_; 
v_sz_5973_ = lean_array_size(v___y_5972_);
v___x_5974_ = ((size_t)0ULL);
v_args_5975_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0(v_sz_5973_, v___x_5974_, v___y_5972_);
v___x_5976_ = l_Lean_mkAppN(v_f_5970_, v_args_5975_);
lean_dec_ref(v_args_5975_);
v___x_5977_ = 1;
v___x_5978_ = l_Lean_Expr_setPPExplicit(v___x_5976_, v___x_5977_);
return v___x_5978_;
}
}
else
{
lean_inc_ref(v_e_5967_);
return v_e_5967_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicitForExposingMVars___boxed(lean_object* v_e_5983_){
_start:
{
lean_object* v_res_5984_; 
v_res_5984_ = l_Lean_Expr_setAppPPExplicitForExposingMVars(v_e_5983_);
lean_dec_ref(v_e_5983_);
return v_res_5984_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__0(lean_object* v_f_5985_, lean_object* v_body_5986_, lean_object* v_x_5987_){
_start:
{
lean_object* v___x_5988_; 
v___x_5988_ = lean_apply_1(v_f_5985_, v_body_5986_);
return v___x_5988_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__1(lean_object* v_f_5989_, lean_object* v_binderType_5990_, lean_object* v_x_5991_){
_start:
{
lean_object* v___x_5992_; 
v___x_5992_ = lean_apply_1(v_f_5989_, v_binderType_5990_);
return v___x_5992_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__5(lean_object* v_f_5993_, lean_object* v_value_5994_, lean_object* v_x_5995_){
_start:
{
lean_object* v___x_5996_; 
v___x_5996_ = lean_apply_1(v_f_5993_, v_value_5994_);
return v___x_5996_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__2(lean_object* v_f_5997_, lean_object* v_type_5998_, lean_object* v_x_5999_){
_start:
{
lean_object* v___x_6000_; 
v___x_6000_ = lean_apply_1(v_f_5997_, v_type_5998_);
return v___x_6000_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__3(lean_object* v_f_6001_, lean_object* v_arg_6002_, lean_object* v_x_6003_){
_start:
{
lean_object* v___x_6004_; 
v___x_6004_ = lean_apply_1(v_f_6001_, v_arg_6002_);
return v___x_6004_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__4(lean_object* v_f_6005_, lean_object* v_fn_6006_, lean_object* v_x_6007_){
_start:
{
lean_object* v___x_6008_; 
v___x_6008_ = lean_apply_1(v_f_6005_, v_fn_6006_);
return v___x_6008_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg(lean_object* v_inst_6009_, lean_object* v_f_6010_, lean_object* v_x_6011_){
_start:
{
switch(lean_ptr_tag(v_x_6011_))
{
case 7:
{
lean_object* v_toPure_6012_; lean_object* v_toSeq_6013_; lean_object* v_binderType_6014_; lean_object* v_body_6015_; lean_object* v___f_6016_; lean_object* v___f_6017_; lean_object* v___x_6018_; lean_object* v___x_6019_; lean_object* v___x_6020_; lean_object* v___x_6021_; 
v_toPure_6012_ = lean_ctor_get(v_inst_6009_, 1);
lean_inc(v_toPure_6012_);
v_toSeq_6013_ = lean_ctor_get(v_inst_6009_, 2);
lean_inc_n(v_toSeq_6013_, 2);
lean_dec_ref(v_inst_6009_);
v_binderType_6014_ = lean_ctor_get(v_x_6011_, 1);
v_body_6015_ = lean_ctor_get(v_x_6011_, 2);
lean_inc_ref(v_body_6015_);
lean_inc(v_f_6010_);
v___f_6016_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__0), 3, 2);
lean_closure_set(v___f_6016_, 0, v_f_6010_);
lean_closure_set(v___f_6016_, 1, v_body_6015_);
lean_inc_ref(v_binderType_6014_);
v___f_6017_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__1), 3, 2);
lean_closure_set(v___f_6017_, 0, v_f_6010_);
lean_closure_set(v___f_6017_, 1, v_binderType_6014_);
v___x_6018_ = lean_alloc_closure((void*)(l_Lean_Expr_updateForallE_x21), 3, 1);
lean_closure_set(v___x_6018_, 0, v_x_6011_);
v___x_6019_ = lean_apply_2(v_toPure_6012_, lean_box(0), v___x_6018_);
v___x_6020_ = lean_apply_4(v_toSeq_6013_, lean_box(0), lean_box(0), v___x_6019_, v___f_6017_);
v___x_6021_ = lean_apply_4(v_toSeq_6013_, lean_box(0), lean_box(0), v___x_6020_, v___f_6016_);
return v___x_6021_;
}
case 6:
{
lean_object* v_toPure_6022_; lean_object* v_toSeq_6023_; lean_object* v_binderType_6024_; lean_object* v_body_6025_; lean_object* v___f_6026_; lean_object* v___f_6027_; lean_object* v___x_6028_; lean_object* v___x_6029_; lean_object* v___x_6030_; lean_object* v___x_6031_; 
v_toPure_6022_ = lean_ctor_get(v_inst_6009_, 1);
lean_inc(v_toPure_6022_);
v_toSeq_6023_ = lean_ctor_get(v_inst_6009_, 2);
lean_inc_n(v_toSeq_6023_, 2);
lean_dec_ref(v_inst_6009_);
v_binderType_6024_ = lean_ctor_get(v_x_6011_, 1);
v_body_6025_ = lean_ctor_get(v_x_6011_, 2);
lean_inc_ref(v_body_6025_);
lean_inc(v_f_6010_);
v___f_6026_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__0), 3, 2);
lean_closure_set(v___f_6026_, 0, v_f_6010_);
lean_closure_set(v___f_6026_, 1, v_body_6025_);
lean_inc_ref(v_binderType_6024_);
v___f_6027_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__1), 3, 2);
lean_closure_set(v___f_6027_, 0, v_f_6010_);
lean_closure_set(v___f_6027_, 1, v_binderType_6024_);
v___x_6028_ = lean_alloc_closure((void*)(l_Lean_Expr_updateLambdaE_x21), 3, 1);
lean_closure_set(v___x_6028_, 0, v_x_6011_);
v___x_6029_ = lean_apply_2(v_toPure_6022_, lean_box(0), v___x_6028_);
v___x_6030_ = lean_apply_4(v_toSeq_6023_, lean_box(0), lean_box(0), v___x_6029_, v___f_6027_);
v___x_6031_ = lean_apply_4(v_toSeq_6023_, lean_box(0), lean_box(0), v___x_6030_, v___f_6026_);
return v___x_6031_;
}
case 10:
{
lean_object* v_toFunctor_6032_; lean_object* v_expr_6033_; lean_object* v_map_6034_; lean_object* v___x_6035_; lean_object* v___x_6036_; lean_object* v___x_6037_; 
v_toFunctor_6032_ = lean_ctor_get(v_inst_6009_, 0);
lean_inc_ref(v_toFunctor_6032_);
lean_dec_ref(v_inst_6009_);
v_expr_6033_ = lean_ctor_get(v_x_6011_, 1);
lean_inc_ref(v_expr_6033_);
v_map_6034_ = lean_ctor_get(v_toFunctor_6032_, 0);
lean_inc(v_map_6034_);
lean_dec_ref(v_toFunctor_6032_);
v___x_6035_ = lean_alloc_closure((void*)(l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl), 2, 1);
lean_closure_set(v___x_6035_, 0, v_x_6011_);
v___x_6036_ = lean_apply_1(v_f_6010_, v_expr_6033_);
v___x_6037_ = lean_apply_4(v_map_6034_, lean_box(0), lean_box(0), v___x_6035_, v___x_6036_);
return v___x_6037_;
}
case 8:
{
lean_object* v_toPure_6038_; lean_object* v_toSeq_6039_; lean_object* v_type_6040_; lean_object* v_value_6041_; lean_object* v_body_6042_; lean_object* v___f_6043_; lean_object* v___f_6044_; lean_object* v___f_6045_; lean_object* v___x_6046_; lean_object* v___x_6047_; lean_object* v___x_6048_; lean_object* v___x_6049_; lean_object* v___x_6050_; 
v_toPure_6038_ = lean_ctor_get(v_inst_6009_, 1);
lean_inc(v_toPure_6038_);
v_toSeq_6039_ = lean_ctor_get(v_inst_6009_, 2);
lean_inc_n(v_toSeq_6039_, 3);
lean_dec_ref(v_inst_6009_);
v_type_6040_ = lean_ctor_get(v_x_6011_, 1);
v_value_6041_ = lean_ctor_get(v_x_6011_, 2);
v_body_6042_ = lean_ctor_get(v_x_6011_, 3);
lean_inc_ref(v_body_6042_);
lean_inc_n(v_f_6010_, 2);
v___f_6043_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__0), 3, 2);
lean_closure_set(v___f_6043_, 0, v_f_6010_);
lean_closure_set(v___f_6043_, 1, v_body_6042_);
lean_inc_ref(v_value_6041_);
v___f_6044_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__5), 3, 2);
lean_closure_set(v___f_6044_, 0, v_f_6010_);
lean_closure_set(v___f_6044_, 1, v_value_6041_);
lean_inc_ref(v_type_6040_);
v___f_6045_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__2), 3, 2);
lean_closure_set(v___f_6045_, 0, v_f_6010_);
lean_closure_set(v___f_6045_, 1, v_type_6040_);
v___x_6046_ = lean_alloc_closure((void*)(l_Lean_Expr_updateLetE_x21), 4, 1);
lean_closure_set(v___x_6046_, 0, v_x_6011_);
v___x_6047_ = lean_apply_2(v_toPure_6038_, lean_box(0), v___x_6046_);
v___x_6048_ = lean_apply_4(v_toSeq_6039_, lean_box(0), lean_box(0), v___x_6047_, v___f_6045_);
v___x_6049_ = lean_apply_4(v_toSeq_6039_, lean_box(0), lean_box(0), v___x_6048_, v___f_6044_);
v___x_6050_ = lean_apply_4(v_toSeq_6039_, lean_box(0), lean_box(0), v___x_6049_, v___f_6043_);
return v___x_6050_;
}
case 5:
{
lean_object* v_toPure_6051_; lean_object* v_toSeq_6052_; lean_object* v_fn_6053_; lean_object* v_arg_6054_; lean_object* v___f_6055_; lean_object* v___f_6056_; lean_object* v___x_6057_; lean_object* v___x_6058_; lean_object* v___x_6059_; lean_object* v___x_6060_; 
v_toPure_6051_ = lean_ctor_get(v_inst_6009_, 1);
lean_inc(v_toPure_6051_);
v_toSeq_6052_ = lean_ctor_get(v_inst_6009_, 2);
lean_inc_n(v_toSeq_6052_, 2);
lean_dec_ref(v_inst_6009_);
v_fn_6053_ = lean_ctor_get(v_x_6011_, 0);
v_arg_6054_ = lean_ctor_get(v_x_6011_, 1);
lean_inc_ref(v_arg_6054_);
lean_inc(v_f_6010_);
v___f_6055_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__3), 3, 2);
lean_closure_set(v___f_6055_, 0, v_f_6010_);
lean_closure_set(v___f_6055_, 1, v_arg_6054_);
lean_inc_ref(v_fn_6053_);
v___f_6056_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__4), 3, 2);
lean_closure_set(v___f_6056_, 0, v_f_6010_);
lean_closure_set(v___f_6056_, 1, v_fn_6053_);
v___x_6057_ = lean_alloc_closure((void*)(l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___boxed), 3, 1);
lean_closure_set(v___x_6057_, 0, v_x_6011_);
v___x_6058_ = lean_apply_2(v_toPure_6051_, lean_box(0), v___x_6057_);
v___x_6059_ = lean_apply_4(v_toSeq_6052_, lean_box(0), lean_box(0), v___x_6058_, v___f_6056_);
v___x_6060_ = lean_apply_4(v_toSeq_6052_, lean_box(0), lean_box(0), v___x_6059_, v___f_6055_);
return v___x_6060_;
}
case 11:
{
lean_object* v_toFunctor_6061_; lean_object* v_struct_6062_; lean_object* v_map_6063_; lean_object* v___x_6064_; lean_object* v___x_6065_; lean_object* v___x_6066_; 
v_toFunctor_6061_ = lean_ctor_get(v_inst_6009_, 0);
lean_inc_ref(v_toFunctor_6061_);
lean_dec_ref(v_inst_6009_);
v_struct_6062_ = lean_ctor_get(v_x_6011_, 2);
lean_inc_ref(v_struct_6062_);
v_map_6063_ = lean_ctor_get(v_toFunctor_6061_, 0);
lean_inc(v_map_6063_);
lean_dec_ref(v_toFunctor_6061_);
v___x_6064_ = lean_alloc_closure((void*)(l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl), 2, 1);
lean_closure_set(v___x_6064_, 0, v_x_6011_);
v___x_6065_ = lean_apply_1(v_f_6010_, v_struct_6062_);
v___x_6066_ = lean_apply_4(v_map_6063_, lean_box(0), lean_box(0), v___x_6064_, v___x_6065_);
return v___x_6066_;
}
default: 
{
lean_object* v_toPure_6067_; lean_object* v___x_6068_; 
lean_dec(v_f_6010_);
v_toPure_6067_ = lean_ctor_get(v_inst_6009_, 1);
lean_inc(v_toPure_6067_);
lean_dec_ref(v_inst_6009_);
v___x_6068_ = lean_apply_2(v_toPure_6067_, lean_box(0), v_x_6011_);
return v___x_6068_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren(lean_object* v_M_6069_, lean_object* v_inst_6070_, lean_object* v_f_6071_, lean_object* v_x_6072_){
_start:
{
lean_object* v___x_6073_; 
v___x_6073_ = l_Lean_Expr_traverseChildren___redArg(v_inst_6070_, v_f_6071_, v_x_6072_);
return v___x_6073_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__0(lean_object* v_self_6074_){
_start:
{
lean_object* v_snd_6075_; 
v_snd_6075_ = lean_ctor_get(v_self_6074_, 1);
lean_inc(v_snd_6075_);
return v_snd_6075_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__0___boxed(lean_object* v_self_6076_){
_start:
{
lean_object* v_res_6077_; 
v_res_6077_ = l_Lean_Expr_foldlM___redArg___lam__0(v_self_6076_);
lean_dec_ref(v_self_6076_);
return v_res_6077_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__1(lean_object* v_e_x27_6078_, lean_object* v_snd_6079_){
_start:
{
lean_object* v___x_6080_; 
v___x_6080_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6080_, 0, v_e_x27_6078_);
lean_ctor_set(v___x_6080_, 1, v_snd_6079_);
return v___x_6080_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__2(lean_object* v_f_6081_, lean_object* v_map_6082_, lean_object* v_e_x27_6083_, lean_object* v_a_6084_){
_start:
{
lean_object* v___f_6085_; lean_object* v___x_6086_; lean_object* v___x_6087_; 
lean_inc_ref(v_e_x27_6083_);
v___f_6085_ = lean_alloc_closure((void*)(l_Lean_Expr_foldlM___redArg___lam__1), 2, 1);
lean_closure_set(v___f_6085_, 0, v_e_x27_6083_);
v___x_6086_ = lean_apply_2(v_f_6081_, v_a_6084_, v_e_x27_6083_);
v___x_6087_ = lean_apply_4(v_map_6082_, lean_box(0), lean_box(0), v___f_6085_, v___x_6086_);
return v___x_6087_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg(lean_object* v_inst_6089_, lean_object* v_f_6090_, lean_object* v_init_6091_, lean_object* v_e_6092_){
_start:
{
lean_object* v_toApplicative_6093_; lean_object* v_toFunctor_6094_; lean_object* v___x_6096_; uint8_t v_isShared_6097_; uint8_t v_isSharedCheck_6121_; 
v_toApplicative_6093_ = lean_ctor_get(v_inst_6089_, 0);
lean_inc_ref(v_toApplicative_6093_);
v_toFunctor_6094_ = lean_ctor_get(v_toApplicative_6093_, 0);
v_isSharedCheck_6121_ = !lean_is_exclusive(v_toApplicative_6093_);
if (v_isSharedCheck_6121_ == 0)
{
lean_object* v_unused_6122_; lean_object* v_unused_6123_; lean_object* v_unused_6124_; lean_object* v_unused_6125_; 
v_unused_6122_ = lean_ctor_get(v_toApplicative_6093_, 4);
lean_dec(v_unused_6122_);
v_unused_6123_ = lean_ctor_get(v_toApplicative_6093_, 3);
lean_dec(v_unused_6123_);
v_unused_6124_ = lean_ctor_get(v_toApplicative_6093_, 2);
lean_dec(v_unused_6124_);
v_unused_6125_ = lean_ctor_get(v_toApplicative_6093_, 1);
lean_dec(v_unused_6125_);
v___x_6096_ = v_toApplicative_6093_;
v_isShared_6097_ = v_isSharedCheck_6121_;
goto v_resetjp_6095_;
}
else
{
lean_inc(v_toFunctor_6094_);
lean_dec(v_toApplicative_6093_);
v___x_6096_ = lean_box(0);
v_isShared_6097_ = v_isSharedCheck_6121_;
goto v_resetjp_6095_;
}
v_resetjp_6095_:
{
lean_object* v_map_6098_; lean_object* v___x_6100_; uint8_t v_isShared_6101_; uint8_t v_isSharedCheck_6119_; 
v_map_6098_ = lean_ctor_get(v_toFunctor_6094_, 0);
v_isSharedCheck_6119_ = !lean_is_exclusive(v_toFunctor_6094_);
if (v_isSharedCheck_6119_ == 0)
{
lean_object* v_unused_6120_; 
v_unused_6120_ = lean_ctor_get(v_toFunctor_6094_, 1);
lean_dec(v_unused_6120_);
v___x_6100_ = v_toFunctor_6094_;
v_isShared_6101_ = v_isSharedCheck_6119_;
goto v_resetjp_6099_;
}
else
{
lean_inc(v_map_6098_);
lean_dec(v_toFunctor_6094_);
v___x_6100_ = lean_box(0);
v_isShared_6101_ = v_isSharedCheck_6119_;
goto v_resetjp_6099_;
}
v_resetjp_6099_:
{
lean_object* v___f_6102_; lean_object* v___f_6103_; lean_object* v___f_6104_; lean_object* v___f_6105_; lean_object* v___f_6106_; lean_object* v___f_6107_; lean_object* v___x_6108_; lean_object* v___x_6110_; 
v___f_6102_ = ((lean_object*)(l_Lean_Expr_foldlM___redArg___closed__0));
lean_inc(v_map_6098_);
v___f_6103_ = lean_alloc_closure((void*)(l_Lean_Expr_foldlM___redArg___lam__2), 4, 2);
lean_closure_set(v___f_6103_, 0, v_f_6090_);
lean_closure_set(v___f_6103_, 1, v_map_6098_);
lean_inc_ref_n(v_inst_6089_, 5);
v___f_6104_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_6104_, 0, v_inst_6089_);
v___f_6105_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_6105_, 0, v_inst_6089_);
v___f_6106_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_6106_, 0, v_inst_6089_);
v___f_6107_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_6107_, 0, v_inst_6089_);
v___x_6108_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_6108_, 0, lean_box(0));
lean_closure_set(v___x_6108_, 1, lean_box(0));
lean_closure_set(v___x_6108_, 2, v_inst_6089_);
if (v_isShared_6101_ == 0)
{
lean_ctor_set(v___x_6100_, 1, v___f_6104_);
lean_ctor_set(v___x_6100_, 0, v___x_6108_);
v___x_6110_ = v___x_6100_;
goto v_reusejp_6109_;
}
else
{
lean_object* v_reuseFailAlloc_6118_; 
v_reuseFailAlloc_6118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6118_, 0, v___x_6108_);
lean_ctor_set(v_reuseFailAlloc_6118_, 1, v___f_6104_);
v___x_6110_ = v_reuseFailAlloc_6118_;
goto v_reusejp_6109_;
}
v_reusejp_6109_:
{
lean_object* v___x_6111_; lean_object* v___x_6113_; 
v___x_6111_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_6111_, 0, lean_box(0));
lean_closure_set(v___x_6111_, 1, lean_box(0));
lean_closure_set(v___x_6111_, 2, v_inst_6089_);
if (v_isShared_6097_ == 0)
{
lean_ctor_set(v___x_6096_, 4, v___f_6107_);
lean_ctor_set(v___x_6096_, 3, v___f_6106_);
lean_ctor_set(v___x_6096_, 2, v___f_6105_);
lean_ctor_set(v___x_6096_, 1, v___x_6111_);
lean_ctor_set(v___x_6096_, 0, v___x_6110_);
v___x_6113_ = v___x_6096_;
goto v_reusejp_6112_;
}
else
{
lean_object* v_reuseFailAlloc_6117_; 
v_reuseFailAlloc_6117_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6117_, 0, v___x_6110_);
lean_ctor_set(v_reuseFailAlloc_6117_, 1, v___x_6111_);
lean_ctor_set(v_reuseFailAlloc_6117_, 2, v___f_6105_);
lean_ctor_set(v_reuseFailAlloc_6117_, 3, v___f_6106_);
lean_ctor_set(v_reuseFailAlloc_6117_, 4, v___f_6107_);
v___x_6113_ = v_reuseFailAlloc_6117_;
goto v_reusejp_6112_;
}
v_reusejp_6112_:
{
lean_object* v___x_30__overap_6114_; lean_object* v___x_6115_; lean_object* v___x_6116_; 
v___x_30__overap_6114_ = l_Lean_Expr_traverseChildren___redArg(v___x_6113_, v___f_6103_, v_e_6092_);
v___x_6115_ = lean_apply_1(v___x_30__overap_6114_, v_init_6091_);
v___x_6116_ = lean_apply_4(v_map_6098_, lean_box(0), lean_box(0), v___f_6102_, v___x_6115_);
return v___x_6116_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM(lean_object* v_00_u03b1_6126_, lean_object* v_m_6127_, lean_object* v_inst_6128_, lean_object* v_f_6129_, lean_object* v_init_6130_, lean_object* v_e_6131_){
_start:
{
lean_object* v___x_6132_; 
v___x_6132_ = l_Lean_Expr_foldlM___redArg(v_inst_6128_, v_f_6129_, v_init_6130_, v_e_6131_);
return v___x_6132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sizeWithoutSharing(lean_object* v_x_6133_){
_start:
{
lean_object* v_d_6135_; lean_object* v_b_6136_; 
switch(lean_ptr_tag(v_x_6133_))
{
case 5:
{
lean_object* v_fn_6142_; lean_object* v_arg_6143_; lean_object* v___x_6144_; lean_object* v___x_6145_; lean_object* v___x_6146_; lean_object* v___x_6147_; lean_object* v___x_6148_; 
v_fn_6142_ = lean_ctor_get(v_x_6133_, 0);
v_arg_6143_ = lean_ctor_get(v_x_6133_, 1);
v___x_6144_ = lean_unsigned_to_nat(1u);
v___x_6145_ = l_Lean_Expr_sizeWithoutSharing(v_fn_6142_);
v___x_6146_ = lean_nat_add(v___x_6144_, v___x_6145_);
lean_dec(v___x_6145_);
v___x_6147_ = l_Lean_Expr_sizeWithoutSharing(v_arg_6143_);
v___x_6148_ = lean_nat_add(v___x_6146_, v___x_6147_);
lean_dec(v___x_6147_);
lean_dec(v___x_6146_);
return v___x_6148_;
}
case 6:
{
lean_object* v_binderType_6149_; lean_object* v_body_6150_; 
v_binderType_6149_ = lean_ctor_get(v_x_6133_, 1);
v_body_6150_ = lean_ctor_get(v_x_6133_, 2);
v_d_6135_ = v_binderType_6149_;
v_b_6136_ = v_body_6150_;
goto v___jp_6134_;
}
case 7:
{
lean_object* v_binderType_6151_; lean_object* v_body_6152_; 
v_binderType_6151_ = lean_ctor_get(v_x_6133_, 1);
v_body_6152_ = lean_ctor_get(v_x_6133_, 2);
v_d_6135_ = v_binderType_6151_;
v_b_6136_ = v_body_6152_;
goto v___jp_6134_;
}
case 8:
{
lean_object* v_type_6153_; lean_object* v_value_6154_; lean_object* v_body_6155_; lean_object* v___x_6156_; lean_object* v___x_6157_; lean_object* v___x_6158_; lean_object* v___x_6159_; lean_object* v___x_6160_; lean_object* v___x_6161_; lean_object* v___x_6162_; 
v_type_6153_ = lean_ctor_get(v_x_6133_, 1);
v_value_6154_ = lean_ctor_get(v_x_6133_, 2);
v_body_6155_ = lean_ctor_get(v_x_6133_, 3);
v___x_6156_ = lean_unsigned_to_nat(1u);
v___x_6157_ = l_Lean_Expr_sizeWithoutSharing(v_type_6153_);
v___x_6158_ = lean_nat_add(v___x_6156_, v___x_6157_);
lean_dec(v___x_6157_);
v___x_6159_ = l_Lean_Expr_sizeWithoutSharing(v_value_6154_);
v___x_6160_ = lean_nat_add(v___x_6158_, v___x_6159_);
lean_dec(v___x_6159_);
lean_dec(v___x_6158_);
v___x_6161_ = l_Lean_Expr_sizeWithoutSharing(v_body_6155_);
v___x_6162_ = lean_nat_add(v___x_6160_, v___x_6161_);
lean_dec(v___x_6161_);
lean_dec(v___x_6160_);
return v___x_6162_;
}
case 10:
{
lean_object* v_expr_6163_; lean_object* v___x_6164_; lean_object* v___x_6165_; lean_object* v___x_6166_; 
v_expr_6163_ = lean_ctor_get(v_x_6133_, 1);
v___x_6164_ = lean_unsigned_to_nat(1u);
v___x_6165_ = l_Lean_Expr_sizeWithoutSharing(v_expr_6163_);
v___x_6166_ = lean_nat_add(v___x_6164_, v___x_6165_);
lean_dec(v___x_6165_);
return v___x_6166_;
}
case 11:
{
lean_object* v_struct_6167_; lean_object* v___x_6168_; lean_object* v___x_6169_; lean_object* v___x_6170_; 
v_struct_6167_ = lean_ctor_get(v_x_6133_, 2);
v___x_6168_ = lean_unsigned_to_nat(1u);
v___x_6169_ = l_Lean_Expr_sizeWithoutSharing(v_struct_6167_);
v___x_6170_ = lean_nat_add(v___x_6168_, v___x_6169_);
lean_dec(v___x_6169_);
return v___x_6170_;
}
default: 
{
lean_object* v___x_6171_; 
v___x_6171_ = lean_unsigned_to_nat(1u);
return v___x_6171_;
}
}
v___jp_6134_:
{
lean_object* v___x_6137_; lean_object* v___x_6138_; lean_object* v___x_6139_; lean_object* v___x_6140_; lean_object* v___x_6141_; 
v___x_6137_ = lean_unsigned_to_nat(1u);
v___x_6138_ = l_Lean_Expr_sizeWithoutSharing(v_d_6135_);
v___x_6139_ = lean_nat_add(v___x_6137_, v___x_6138_);
lean_dec(v___x_6138_);
v___x_6140_ = l_Lean_Expr_sizeWithoutSharing(v_b_6136_);
v___x_6141_ = lean_nat_add(v___x_6139_, v___x_6140_);
lean_dec(v___x_6140_);
lean_dec(v___x_6139_);
return v___x_6141_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sizeWithoutSharing___boxed(lean_object* v_x_6172_){
_start:
{
lean_object* v_res_6173_; 
v_res_6173_ = l_Lean_Expr_sizeWithoutSharing(v_x_6172_);
lean_dec_ref(v_x_6172_);
return v_res_6173_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAnnotation(lean_object* v_kind_6176_, lean_object* v_e_6177_){
_start:
{
lean_object* v___x_6178_; lean_object* v___x_6179_; lean_object* v___x_6180_; lean_object* v___x_6181_; 
v___x_6178_ = l_Lean_KVMap_empty;
v___x_6179_ = ((lean_object*)(l_Lean_mkAnnotation___closed__0));
v___x_6180_ = l_Lean_KVMap_insert(v___x_6178_, v_kind_6176_, v___x_6179_);
v___x_6181_ = l_Lean_Expr_mdata___override(v___x_6180_, v_e_6177_);
return v___x_6181_;
}
}
LEAN_EXPORT lean_object* l_Lean_annotation_x3f(lean_object* v_kind_6182_, lean_object* v_e_6183_){
_start:
{
if (lean_ptr_tag(v_e_6183_) == 10)
{
lean_object* v_data_6184_; lean_object* v_expr_6185_; lean_object* v___x_6186_; lean_object* v___x_6187_; uint8_t v___x_6188_; 
v_data_6184_ = lean_ctor_get(v_e_6183_, 0);
v_expr_6185_ = lean_ctor_get(v_e_6183_, 1);
v___x_6186_ = l_Lean_KVMap_size(v_data_6184_);
v___x_6187_ = lean_unsigned_to_nat(1u);
v___x_6188_ = lean_nat_dec_eq(v___x_6186_, v___x_6187_);
lean_dec(v___x_6186_);
if (v___x_6188_ == 0)
{
lean_object* v___x_6189_; 
v___x_6189_ = lean_box(0);
return v___x_6189_;
}
else
{
uint8_t v___x_6190_; uint8_t v___x_6191_; 
v___x_6190_ = 0;
v___x_6191_ = l_Lean_KVMap_getBool(v_data_6184_, v_kind_6182_, v___x_6190_);
if (v___x_6191_ == 0)
{
lean_object* v___x_6192_; 
v___x_6192_ = lean_box(0);
return v___x_6192_;
}
else
{
lean_object* v___x_6193_; 
lean_inc_ref(v_expr_6185_);
v___x_6193_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6193_, 0, v_expr_6185_);
return v___x_6193_;
}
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
LEAN_EXPORT lean_object* l_Lean_annotation_x3f___boxed(lean_object* v_kind_6195_, lean_object* v_e_6196_){
_start:
{
lean_object* v_res_6197_; 
v_res_6197_ = l_Lean_annotation_x3f(v_kind_6195_, v_e_6196_);
lean_dec_ref(v_e_6196_);
lean_dec(v_kind_6195_);
return v_res_6197_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkInaccessible(lean_object* v_e_6201_){
_start:
{
lean_object* v___x_6202_; lean_object* v___x_6203_; 
v___x_6202_ = ((lean_object*)(l_Lean_mkInaccessible___closed__1));
v___x_6203_ = l_Lean_mkAnnotation(v___x_6202_, v_e_6201_);
return v___x_6203_;
}
}
LEAN_EXPORT lean_object* l_Lean_inaccessible_x3f(lean_object* v_e_6204_){
_start:
{
lean_object* v___x_6205_; lean_object* v___x_6206_; 
v___x_6205_ = ((lean_object*)(l_Lean_mkInaccessible___closed__1));
v___x_6206_ = l_Lean_annotation_x3f(v___x_6205_, v_e_6204_);
return v___x_6206_;
}
}
LEAN_EXPORT lean_object* l_Lean_inaccessible_x3f___boxed(lean_object* v_e_6207_){
_start:
{
lean_object* v_res_6208_; 
v_res_6208_ = l_Lean_inaccessible_x3f(v_e_6207_);
lean_dec_ref(v_e_6207_);
return v_res_6208_;
}
}
LEAN_EXPORT lean_object* l_Lean_patternWithRef_x3f(lean_object* v_p_6213_){
_start:
{
if (lean_ptr_tag(v_p_6213_) == 10)
{
lean_object* v_data_6214_; lean_object* v___x_6215_; lean_object* v___x_6216_; 
v_data_6214_ = lean_ctor_get(v_p_6213_, 0);
v___x_6215_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_patternRefAnnotationKey));
v___x_6216_ = l_Lean_KVMap_find(v_data_6214_, v___x_6215_);
if (lean_obj_tag(v___x_6216_) == 1)
{
lean_object* v_val_6217_; lean_object* v___x_6219_; uint8_t v_isShared_6220_; uint8_t v_isSharedCheck_6228_; 
v_val_6217_ = lean_ctor_get(v___x_6216_, 0);
v_isSharedCheck_6228_ = !lean_is_exclusive(v___x_6216_);
if (v_isSharedCheck_6228_ == 0)
{
v___x_6219_ = v___x_6216_;
v_isShared_6220_ = v_isSharedCheck_6228_;
goto v_resetjp_6218_;
}
else
{
lean_inc(v_val_6217_);
lean_dec(v___x_6216_);
v___x_6219_ = lean_box(0);
v_isShared_6220_ = v_isSharedCheck_6228_;
goto v_resetjp_6218_;
}
v_resetjp_6218_:
{
if (lean_obj_tag(v_val_6217_) == 5)
{
lean_object* v_v_6221_; lean_object* v___x_6222_; lean_object* v___x_6223_; lean_object* v___x_6225_; 
v_v_6221_ = lean_ctor_get(v_val_6217_, 0);
lean_inc(v_v_6221_);
lean_dec_ref_known(v_val_6217_, 1);
v___x_6222_ = l_Lean_Expr_mdataExpr_x21(v_p_6213_);
v___x_6223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6223_, 0, v_v_6221_);
lean_ctor_set(v___x_6223_, 1, v___x_6222_);
if (v_isShared_6220_ == 0)
{
lean_ctor_set(v___x_6219_, 0, v___x_6223_);
v___x_6225_ = v___x_6219_;
goto v_reusejp_6224_;
}
else
{
lean_object* v_reuseFailAlloc_6226_; 
v_reuseFailAlloc_6226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6226_, 0, v___x_6223_);
v___x_6225_ = v_reuseFailAlloc_6226_;
goto v_reusejp_6224_;
}
v_reusejp_6224_:
{
return v___x_6225_;
}
}
else
{
lean_object* v___x_6227_; 
lean_del_object(v___x_6219_);
lean_dec(v_val_6217_);
v___x_6227_ = lean_box(0);
return v___x_6227_;
}
}
}
else
{
lean_object* v___x_6229_; 
lean_dec(v___x_6216_);
v___x_6229_ = lean_box(0);
return v___x_6229_;
}
}
else
{
lean_object* v___x_6230_; 
v___x_6230_ = lean_box(0);
return v___x_6230_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_patternWithRef_x3f___boxed(lean_object* v_p_6231_){
_start:
{
lean_object* v_res_6232_; 
v_res_6232_ = l_Lean_patternWithRef_x3f(v_p_6231_);
lean_dec_ref(v_p_6231_);
return v_res_6232_;
}
}
LEAN_EXPORT uint8_t l_Lean_isPatternWithRef(lean_object* v_p_6233_){
_start:
{
lean_object* v___x_6234_; 
v___x_6234_ = l_Lean_patternWithRef_x3f(v_p_6233_);
if (!lean_is_scalar(v___x_6234_))
{
uint8_t v___x_6236_; 
lean_dec_ref_known(v___x_6234_, 1);
v___x_6236_ = 1;
return v___x_6236_;
}
else
{
uint8_t v___x_6235_; 
v___x_6235_ = 0;
return v___x_6235_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isPatternWithRef___boxed(lean_object* v_p_6237_){
_start:
{
uint8_t v_res_6238_; lean_object* v_r_6239_; 
v_res_6238_ = l_Lean_isPatternWithRef(v_p_6237_);
lean_dec_ref(v_p_6237_);
v_r_6239_ = lean_box(v_res_6238_);
return v_r_6239_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPatternWithRef(lean_object* v_p_6240_, lean_object* v_stx_6241_){
_start:
{
lean_object* v___x_6242_; 
v___x_6242_ = l_Lean_patternWithRef_x3f(v_p_6240_);
if (!lean_is_scalar(v___x_6242_))
{
lean_dec_ref_known(v___x_6242_, 1);
lean_dec(v_stx_6241_);
return v_p_6240_;
}
else
{
lean_object* v___x_6243_; lean_object* v___x_6244_; lean_object* v___x_6245_; lean_object* v___x_6246_; lean_object* v___x_6247_; 
v___x_6243_ = l_Lean_KVMap_empty;
v___x_6244_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_patternRefAnnotationKey));
v___x_6245_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_6245_, 0, v_stx_6241_);
v___x_6246_ = l_Lean_KVMap_insert(v___x_6243_, v___x_6244_, v___x_6245_);
v___x_6247_ = l_Lean_Expr_mdata___override(v___x_6246_, v_p_6240_);
return v___x_6247_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_patternAnnotation_x3f(lean_object* v_e_6248_){
_start:
{
lean_object* v___x_6249_; 
v___x_6249_ = l_Lean_inaccessible_x3f(v_e_6248_);
if (lean_obj_tag(v___x_6249_) == 1)
{
return v___x_6249_;
}
else
{
lean_object* v___x_6250_; 
lean_dec(v___x_6249_);
v___x_6250_ = l_Lean_patternWithRef_x3f(v_e_6248_);
if (lean_obj_tag(v___x_6250_) == 1)
{
lean_object* v_val_6251_; lean_object* v___x_6253_; uint8_t v_isShared_6254_; uint8_t v_isSharedCheck_6259_; 
v_val_6251_ = lean_ctor_get(v___x_6250_, 0);
v_isSharedCheck_6259_ = !lean_is_exclusive(v___x_6250_);
if (v_isSharedCheck_6259_ == 0)
{
v___x_6253_ = v___x_6250_;
v_isShared_6254_ = v_isSharedCheck_6259_;
goto v_resetjp_6252_;
}
else
{
lean_inc(v_val_6251_);
lean_dec(v___x_6250_);
v___x_6253_ = lean_box(0);
v_isShared_6254_ = v_isSharedCheck_6259_;
goto v_resetjp_6252_;
}
v_resetjp_6252_:
{
lean_object* v_snd_6255_; lean_object* v___x_6257_; 
v_snd_6255_ = lean_ctor_get(v_val_6251_, 1);
lean_inc(v_snd_6255_);
lean_dec(v_val_6251_);
if (v_isShared_6254_ == 0)
{
lean_ctor_set(v___x_6253_, 0, v_snd_6255_);
v___x_6257_ = v___x_6253_;
goto v_reusejp_6256_;
}
else
{
lean_object* v_reuseFailAlloc_6258_; 
v_reuseFailAlloc_6258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6258_, 0, v_snd_6255_);
v___x_6257_ = v_reuseFailAlloc_6258_;
goto v_reusejp_6256_;
}
v_reusejp_6256_:
{
return v___x_6257_;
}
}
}
else
{
lean_object* v___x_6260_; 
lean_dec(v___x_6250_);
v___x_6260_ = lean_box(0);
return v___x_6260_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_patternAnnotation_x3f___boxed(lean_object* v_e_6261_){
_start:
{
lean_object* v_res_6262_; 
v_res_6262_ = l_Lean_patternAnnotation_x3f(v_e_6261_);
lean_dec_ref(v_e_6261_);
return v_res_6262_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLHSGoalRaw(lean_object* v_e_6266_){
_start:
{
lean_object* v___x_6267_; lean_object* v___x_6268_; 
v___x_6267_ = ((lean_object*)(l_Lean_mkLHSGoalRaw___closed__1));
v___x_6268_ = l_Lean_mkAnnotation(v___x_6267_, v_e_6266_);
return v___x_6268_;
}
}
LEAN_EXPORT lean_object* l_Lean_isLHSGoal_x3f(lean_object* v_e_6272_){
_start:
{
lean_object* v___x_6273_; lean_object* v___x_6274_; 
v___x_6273_ = ((lean_object*)(l_Lean_mkLHSGoalRaw___closed__1));
v___x_6274_ = l_Lean_annotation_x3f(v___x_6273_, v_e_6272_);
if (!lean_is_scalar(v___x_6274_))
{
lean_object* v_val_6275_; lean_object* v___x_6277_; uint8_t v_isShared_6278_; uint8_t v_isSharedCheck_6288_; 
v_val_6275_ = lean_ctor_get(v___x_6274_, 0);
v_isSharedCheck_6288_ = !lean_is_exclusive(v___x_6274_);
if (v_isSharedCheck_6288_ == 0)
{
v___x_6277_ = v___x_6274_;
v_isShared_6278_ = v_isSharedCheck_6288_;
goto v_resetjp_6276_;
}
else
{
lean_inc(v_val_6275_);
lean_dec(v___x_6274_);
v___x_6277_ = lean_box(0);
v_isShared_6278_ = v_isSharedCheck_6288_;
goto v_resetjp_6276_;
}
v_resetjp_6276_:
{
lean_object* v___x_6279_; lean_object* v___x_6280_; uint8_t v___x_6281_; 
v___x_6279_ = ((lean_object*)(l_Lean_isLHSGoal_x3f___closed__1));
v___x_6280_ = lean_unsigned_to_nat(3u);
v___x_6281_ = l_Lean_Expr_isAppOfArity(v_val_6275_, v___x_6279_, v___x_6280_);
if (v___x_6281_ == 0)
{
lean_object* v___x_6282_; 
lean_del_object(v___x_6277_);
lean_dec(v_val_6275_);
v___x_6282_ = lean_box(0);
return v___x_6282_;
}
else
{
lean_object* v___x_6283_; lean_object* v___x_6284_; lean_object* v___x_6286_; 
v___x_6283_ = l_Lean_Expr_appFn_x21(v_val_6275_);
lean_dec(v_val_6275_);
v___x_6284_ = l_Lean_Expr_appArg_x21(v___x_6283_);
lean_dec_ref(v___x_6283_);
if (v_isShared_6278_ == 0)
{
lean_ctor_set(v___x_6277_, 0, v___x_6284_);
v___x_6286_ = v___x_6277_;
goto v_reusejp_6285_;
}
else
{
lean_object* v_reuseFailAlloc_6287_; 
v_reuseFailAlloc_6287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6287_, 0, v___x_6284_);
v___x_6286_ = v_reuseFailAlloc_6287_;
goto v_reusejp_6285_;
}
v_reusejp_6285_:
{
return v___x_6286_;
}
}
}
}
else
{
return v___x_6274_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLHSGoal_x3f___boxed(lean_object* v_e_6289_){
_start:
{
lean_object* v_res_6290_; 
v_res_6290_ = l_Lean_isLHSGoal_x3f(v_e_6289_);
lean_dec_ref(v_e_6289_);
return v_res_6290_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___redArg___lam__0(lean_object* v_toPure_6291_, lean_object* v_____do__lift_6292_){
_start:
{
lean_object* v___x_6293_; 
v___x_6293_ = lean_apply_2(v_toPure_6291_, lean_box(0), v_____do__lift_6292_);
return v___x_6293_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___redArg(lean_object* v_inst_6294_, lean_object* v_inst_6295_){
_start:
{
lean_object* v_toApplicative_6296_; lean_object* v_toBind_6297_; lean_object* v_toPure_6298_; lean_object* v___x_6299_; lean_object* v___f_6300_; lean_object* v___x_6301_; 
v_toApplicative_6296_ = lean_ctor_get(v_inst_6294_, 0);
v_toBind_6297_ = lean_ctor_get(v_inst_6294_, 1);
lean_inc(v_toBind_6297_);
v_toPure_6298_ = lean_ctor_get(v_toApplicative_6296_, 1);
lean_inc(v_toPure_6298_);
v___x_6299_ = l_Lean_mkFreshId___redArg(v_inst_6294_, v_inst_6295_);
v___f_6300_ = lean_alloc_closure((void*)(l_Lean_mkFreshFVarId___redArg___lam__0), 2, 1);
lean_closure_set(v___f_6300_, 0, v_toPure_6298_);
v___x_6301_ = lean_apply_4(v_toBind_6297_, lean_box(0), lean_box(0), v___x_6299_, v___f_6300_);
return v___x_6301_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId(lean_object* v_m_6302_, lean_object* v_inst_6303_, lean_object* v_inst_6304_){
_start:
{
lean_object* v___x_6305_; 
v___x_6305_ = l_Lean_mkFreshFVarId___redArg(v_inst_6303_, v_inst_6304_);
return v___x_6305_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshMVarId___redArg(lean_object* v_inst_6306_, lean_object* v_inst_6307_){
_start:
{
lean_object* v_toApplicative_6308_; lean_object* v_toBind_6309_; lean_object* v_toPure_6310_; lean_object* v___x_6311_; lean_object* v___f_6312_; lean_object* v___x_6313_; 
v_toApplicative_6308_ = lean_ctor_get(v_inst_6306_, 0);
v_toBind_6309_ = lean_ctor_get(v_inst_6306_, 1);
lean_inc(v_toBind_6309_);
v_toPure_6310_ = lean_ctor_get(v_toApplicative_6308_, 1);
lean_inc(v_toPure_6310_);
v___x_6311_ = l_Lean_mkFreshId___redArg(v_inst_6306_, v_inst_6307_);
v___f_6312_ = lean_alloc_closure((void*)(l_Lean_mkFreshFVarId___redArg___lam__0), 2, 1);
lean_closure_set(v___f_6312_, 0, v_toPure_6310_);
v___x_6313_ = lean_apply_4(v_toBind_6309_, lean_box(0), lean_box(0), v___x_6311_, v___f_6312_);
return v___x_6313_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshMVarId(lean_object* v_m_6314_, lean_object* v_inst_6315_, lean_object* v_inst_6316_){
_start:
{
lean_object* v___x_6317_; 
v___x_6317_ = l_Lean_mkFreshMVarId___redArg(v_inst_6315_, v_inst_6316_);
return v___x_6317_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshLMVarId___redArg(lean_object* v_inst_6318_, lean_object* v_inst_6319_){
_start:
{
lean_object* v_toApplicative_6320_; lean_object* v_toBind_6321_; lean_object* v_toPure_6322_; lean_object* v___x_6323_; lean_object* v___f_6324_; lean_object* v___x_6325_; 
v_toApplicative_6320_ = lean_ctor_get(v_inst_6318_, 0);
v_toBind_6321_ = lean_ctor_get(v_inst_6318_, 1);
lean_inc(v_toBind_6321_);
v_toPure_6322_ = lean_ctor_get(v_toApplicative_6320_, 1);
lean_inc(v_toPure_6322_);
v___x_6323_ = l_Lean_mkFreshId___redArg(v_inst_6318_, v_inst_6319_);
v___f_6324_ = lean_alloc_closure((void*)(l_Lean_mkFreshFVarId___redArg___lam__0), 2, 1);
lean_closure_set(v___f_6324_, 0, v_toPure_6322_);
v___x_6325_ = lean_apply_4(v_toBind_6321_, lean_box(0), lean_box(0), v___x_6323_, v___f_6324_);
return v___x_6325_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshLMVarId(lean_object* v_m_6326_, lean_object* v_inst_6327_, lean_object* v_inst_6328_){
_start:
{
lean_object* v___x_6329_; 
v___x_6329_ = l_Lean_mkFreshLMVarId___redArg(v_inst_6327_, v_inst_6328_);
return v___x_6329_;
}
}
static lean_object* _init_l_Lean_mkNot___closed__2(void){
_start:
{
lean_object* v___x_6333_; lean_object* v___x_6334_; lean_object* v___x_6335_; 
v___x_6333_ = lean_box(0);
v___x_6334_ = ((lean_object*)(l_Lean_mkNot___closed__1));
v___x_6335_ = l_Lean_Expr_const___override(v___x_6334_, v___x_6333_);
return v___x_6335_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNot(lean_object* v_p_6336_){
_start:
{
lean_object* v___x_6337_; lean_object* v___x_6338_; 
v___x_6337_ = lean_obj_once(&l_Lean_mkNot___closed__2, &l_Lean_mkNot___closed__2_once, _init_l_Lean_mkNot___closed__2);
v___x_6338_ = l_Lean_Expr_app___override(v___x_6337_, v_p_6336_);
return v___x_6338_;
}
}
static lean_object* _init_l_Lean_mkOr___closed__2(void){
_start:
{
lean_object* v___x_6342_; lean_object* v___x_6343_; lean_object* v___x_6344_; 
v___x_6342_ = lean_box(0);
v___x_6343_ = ((lean_object*)(l_Lean_mkOr___closed__1));
v___x_6344_ = l_Lean_Expr_const___override(v___x_6343_, v___x_6342_);
return v___x_6344_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkOr(lean_object* v_p_6345_, lean_object* v_q_6346_){
_start:
{
lean_object* v___x_6347_; lean_object* v___x_6348_; 
v___x_6347_ = lean_obj_once(&l_Lean_mkOr___closed__2, &l_Lean_mkOr___closed__2_once, _init_l_Lean_mkOr___closed__2);
v___x_6348_ = l_Lean_mkAppB(v___x_6347_, v_p_6345_, v_q_6346_);
return v___x_6348_;
}
}
static lean_object* _init_l_Lean_mkAnd___closed__2(void){
_start:
{
lean_object* v___x_6352_; lean_object* v___x_6353_; lean_object* v___x_6354_; 
v___x_6352_ = lean_box(0);
v___x_6353_ = ((lean_object*)(l_Lean_mkAnd___closed__1));
v___x_6354_ = l_Lean_Expr_const___override(v___x_6353_, v___x_6352_);
return v___x_6354_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAnd(lean_object* v_p_6355_, lean_object* v_q_6356_){
_start:
{
lean_object* v___x_6357_; lean_object* v___x_6358_; 
v___x_6357_ = lean_obj_once(&l_Lean_mkAnd___closed__2, &l_Lean_mkAnd___closed__2_once, _init_l_Lean_mkAnd___closed__2);
v___x_6358_ = l_Lean_mkAppB(v___x_6357_, v_p_6355_, v_q_6356_);
return v___x_6358_;
}
}
static lean_object* _init_l_Lean_mkAndN___closed__0(void){
_start:
{
lean_object* v___x_6359_; lean_object* v___x_6360_; lean_object* v___x_6361_; 
v___x_6359_ = lean_box(0);
v___x_6360_ = ((lean_object*)(l_Lean_Expr_isTrue___closed__1));
v___x_6361_ = l_Lean_Expr_const___override(v___x_6360_, v___x_6359_);
return v___x_6361_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAndN(lean_object* v_x_6362_){
_start:
{
if (!lean_is_scalar(v_x_6362_))
{
lean_object* v_tail_6364_; 
v_tail_6364_ = lean_ctor_get(v_x_6362_, 1);
if (lean_obj_tag(v_tail_6364_) == 0)
{
lean_object* v_head_6365_; 
v_head_6365_ = lean_ctor_get(v_x_6362_, 0);
lean_inc(v_head_6365_);
lean_dec_ref_known(v_x_6362_, 2);
return v_head_6365_;
}
else
{
lean_object* v_head_6366_; lean_object* v___x_6367_; lean_object* v___x_6368_; 
lean_inc(v_tail_6364_);
v_head_6366_ = lean_ctor_get(v_x_6362_, 0);
lean_inc(v_head_6366_);
lean_dec_ref_known(v_x_6362_, 2);
v___x_6367_ = l_Lean_mkAndN(v_tail_6364_);
v___x_6368_ = l_Lean_mkAnd(v_head_6366_, v___x_6367_);
return v___x_6368_;
}
}
else
{
lean_object* v___x_6363_; 
v___x_6363_ = lean_obj_once(&l_Lean_mkAndN___closed__0, &l_Lean_mkAndN___closed__0_once, _init_l_Lean_mkAndN___closed__0);
return v___x_6363_;
}
}
}
static lean_object* _init_l_Lean_mkEM___closed__3(void){
_start:
{
lean_object* v___x_6374_; lean_object* v___x_6375_; lean_object* v___x_6376_; 
v___x_6374_ = lean_box(0);
v___x_6375_ = ((lean_object*)(l_Lean_mkEM___closed__2));
v___x_6376_ = l_Lean_Expr_const___override(v___x_6375_, v___x_6374_);
return v___x_6376_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkEM(lean_object* v_p_6377_){
_start:
{
lean_object* v___x_6378_; lean_object* v___x_6379_; 
v___x_6378_ = lean_obj_once(&l_Lean_mkEM___closed__3, &l_Lean_mkEM___closed__3_once, _init_l_Lean_mkEM___closed__3);
v___x_6379_ = l_Lean_Expr_app___override(v___x_6378_, v_p_6377_);
return v___x_6379_;
}
}
static lean_object* _init_l_Lean_mkIff___closed__2(void){
_start:
{
lean_object* v___x_6383_; lean_object* v___x_6384_; lean_object* v___x_6385_; 
v___x_6383_ = lean_box(0);
v___x_6384_ = ((lean_object*)(l_Lean_mkIff___closed__1));
v___x_6385_ = l_Lean_Expr_const___override(v___x_6384_, v___x_6383_);
return v___x_6385_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIff(lean_object* v_p_6386_, lean_object* v_q_6387_){
_start:
{
lean_object* v___x_6388_; lean_object* v___x_6389_; 
v___x_6388_ = lean_obj_once(&l_Lean_mkIff___closed__2, &l_Lean_mkIff___closed__2_once, _init_l_Lean_mkIff___closed__2);
v___x_6389_ = l_Lean_mkAppB(v___x_6388_, v_p_6386_, v_q_6387_);
return v___x_6389_;
}
}
static lean_object* _init_l_Lean_Nat_mkType(void){
_start:
{
lean_object* v___x_6390_; 
v___x_6390_ = lean_obj_once(&l_Lean_Literal_type___closed__2, &l_Lean_Literal_type___closed__2_once, _init_l_Lean_Literal_type___closed__2);
return v___x_6390_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstAdd___closed__2(void){
_start:
{
lean_object* v___x_6394_; lean_object* v___x_6395_; lean_object* v___x_6396_; 
v___x_6394_ = lean_box(0);
v___x_6395_ = ((lean_object*)(l_Lean_Nat_mkInstAdd___closed__1));
v___x_6396_ = l_Lean_Expr_const___override(v___x_6395_, v___x_6394_);
return v___x_6396_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstAdd(void){
_start:
{
lean_object* v___x_6397_; 
v___x_6397_ = lean_obj_once(&l_Lean_Nat_mkInstAdd___closed__2, &l_Lean_Nat_mkInstAdd___closed__2_once, _init_l_Lean_Nat_mkInstAdd___closed__2);
return v___x_6397_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHAdd___closed__2(void){
_start:
{
lean_object* v___x_6401_; lean_object* v___x_6402_; lean_object* v___x_6403_; 
v___x_6401_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6402_ = ((lean_object*)(l_Lean_Nat_mkInstHAdd___closed__1));
v___x_6403_ = l_Lean_Expr_const___override(v___x_6402_, v___x_6401_);
return v___x_6403_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHAdd___closed__3(void){
_start:
{
lean_object* v___x_6404_; lean_object* v___x_6405_; lean_object* v___x_6406_; lean_object* v___x_6407_; 
v___x_6404_ = l_Lean_Nat_mkInstAdd;
v___x_6405_ = l_Lean_Nat_mkType;
v___x_6406_ = lean_obj_once(&l_Lean_Nat_mkInstHAdd___closed__2, &l_Lean_Nat_mkInstHAdd___closed__2_once, _init_l_Lean_Nat_mkInstHAdd___closed__2);
v___x_6407_ = l_Lean_mkAppB(v___x_6406_, v___x_6405_, v___x_6404_);
return v___x_6407_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHAdd(void){
_start:
{
lean_object* v___x_6408_; 
v___x_6408_ = lean_obj_once(&l_Lean_Nat_mkInstHAdd___closed__3, &l_Lean_Nat_mkInstHAdd___closed__3_once, _init_l_Lean_Nat_mkInstHAdd___closed__3);
return v___x_6408_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstSub___closed__2(void){
_start:
{
lean_object* v___x_6412_; lean_object* v___x_6413_; lean_object* v___x_6414_; 
v___x_6412_ = lean_box(0);
v___x_6413_ = ((lean_object*)(l_Lean_Nat_mkInstSub___closed__1));
v___x_6414_ = l_Lean_Expr_const___override(v___x_6413_, v___x_6412_);
return v___x_6414_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstSub(void){
_start:
{
lean_object* v___x_6415_; 
v___x_6415_ = lean_obj_once(&l_Lean_Nat_mkInstSub___closed__2, &l_Lean_Nat_mkInstSub___closed__2_once, _init_l_Lean_Nat_mkInstSub___closed__2);
return v___x_6415_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHSub___closed__2(void){
_start:
{
lean_object* v___x_6419_; lean_object* v___x_6420_; lean_object* v___x_6421_; 
v___x_6419_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6420_ = ((lean_object*)(l_Lean_Nat_mkInstHSub___closed__1));
v___x_6421_ = l_Lean_Expr_const___override(v___x_6420_, v___x_6419_);
return v___x_6421_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHSub___closed__3(void){
_start:
{
lean_object* v___x_6422_; lean_object* v___x_6423_; lean_object* v___x_6424_; lean_object* v___x_6425_; 
v___x_6422_ = l_Lean_Nat_mkInstSub;
v___x_6423_ = l_Lean_Nat_mkType;
v___x_6424_ = lean_obj_once(&l_Lean_Nat_mkInstHSub___closed__2, &l_Lean_Nat_mkInstHSub___closed__2_once, _init_l_Lean_Nat_mkInstHSub___closed__2);
v___x_6425_ = l_Lean_mkAppB(v___x_6424_, v___x_6423_, v___x_6422_);
return v___x_6425_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHSub(void){
_start:
{
lean_object* v___x_6426_; 
v___x_6426_ = lean_obj_once(&l_Lean_Nat_mkInstHSub___closed__3, &l_Lean_Nat_mkInstHSub___closed__3_once, _init_l_Lean_Nat_mkInstHSub___closed__3);
return v___x_6426_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstMul___closed__2(void){
_start:
{
lean_object* v___x_6430_; lean_object* v___x_6431_; lean_object* v___x_6432_; 
v___x_6430_ = lean_box(0);
v___x_6431_ = ((lean_object*)(l_Lean_Nat_mkInstMul___closed__1));
v___x_6432_ = l_Lean_Expr_const___override(v___x_6431_, v___x_6430_);
return v___x_6432_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstMul(void){
_start:
{
lean_object* v___x_6433_; 
v___x_6433_ = lean_obj_once(&l_Lean_Nat_mkInstMul___closed__2, &l_Lean_Nat_mkInstMul___closed__2_once, _init_l_Lean_Nat_mkInstMul___closed__2);
return v___x_6433_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMul___closed__2(void){
_start:
{
lean_object* v___x_6437_; lean_object* v___x_6438_; lean_object* v___x_6439_; 
v___x_6437_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6438_ = ((lean_object*)(l_Lean_Nat_mkInstHMul___closed__1));
v___x_6439_ = l_Lean_Expr_const___override(v___x_6438_, v___x_6437_);
return v___x_6439_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMul___closed__3(void){
_start:
{
lean_object* v___x_6440_; lean_object* v___x_6441_; lean_object* v___x_6442_; lean_object* v___x_6443_; 
v___x_6440_ = l_Lean_Nat_mkInstMul;
v___x_6441_ = l_Lean_Nat_mkType;
v___x_6442_ = lean_obj_once(&l_Lean_Nat_mkInstHMul___closed__2, &l_Lean_Nat_mkInstHMul___closed__2_once, _init_l_Lean_Nat_mkInstHMul___closed__2);
v___x_6443_ = l_Lean_mkAppB(v___x_6442_, v___x_6441_, v___x_6440_);
return v___x_6443_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMul(void){
_start:
{
lean_object* v___x_6444_; 
v___x_6444_ = lean_obj_once(&l_Lean_Nat_mkInstHMul___closed__3, &l_Lean_Nat_mkInstHMul___closed__3_once, _init_l_Lean_Nat_mkInstHMul___closed__3);
return v___x_6444_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstDiv___closed__2(void){
_start:
{
lean_object* v___x_6449_; lean_object* v___x_6450_; lean_object* v___x_6451_; 
v___x_6449_ = lean_box(0);
v___x_6450_ = ((lean_object*)(l_Lean_Nat_mkInstDiv___closed__1));
v___x_6451_ = l_Lean_Expr_const___override(v___x_6450_, v___x_6449_);
return v___x_6451_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstDiv(void){
_start:
{
lean_object* v___x_6452_; 
v___x_6452_ = lean_obj_once(&l_Lean_Nat_mkInstDiv___closed__2, &l_Lean_Nat_mkInstDiv___closed__2_once, _init_l_Lean_Nat_mkInstDiv___closed__2);
return v___x_6452_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHDiv___closed__2(void){
_start:
{
lean_object* v___x_6456_; lean_object* v___x_6457_; lean_object* v___x_6458_; 
v___x_6456_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6457_ = ((lean_object*)(l_Lean_Nat_mkInstHDiv___closed__1));
v___x_6458_ = l_Lean_Expr_const___override(v___x_6457_, v___x_6456_);
return v___x_6458_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHDiv___closed__3(void){
_start:
{
lean_object* v___x_6459_; lean_object* v___x_6460_; lean_object* v___x_6461_; lean_object* v___x_6462_; 
v___x_6459_ = l_Lean_Nat_mkInstDiv;
v___x_6460_ = l_Lean_Nat_mkType;
v___x_6461_ = lean_obj_once(&l_Lean_Nat_mkInstHDiv___closed__2, &l_Lean_Nat_mkInstHDiv___closed__2_once, _init_l_Lean_Nat_mkInstHDiv___closed__2);
v___x_6462_ = l_Lean_mkAppB(v___x_6461_, v___x_6460_, v___x_6459_);
return v___x_6462_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHDiv(void){
_start:
{
lean_object* v___x_6463_; 
v___x_6463_ = lean_obj_once(&l_Lean_Nat_mkInstHDiv___closed__3, &l_Lean_Nat_mkInstHDiv___closed__3_once, _init_l_Lean_Nat_mkInstHDiv___closed__3);
return v___x_6463_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstMod___closed__2(void){
_start:
{
lean_object* v___x_6468_; lean_object* v___x_6469_; lean_object* v___x_6470_; 
v___x_6468_ = lean_box(0);
v___x_6469_ = ((lean_object*)(l_Lean_Nat_mkInstMod___closed__1));
v___x_6470_ = l_Lean_Expr_const___override(v___x_6469_, v___x_6468_);
return v___x_6470_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstMod(void){
_start:
{
lean_object* v___x_6471_; 
v___x_6471_ = lean_obj_once(&l_Lean_Nat_mkInstMod___closed__2, &l_Lean_Nat_mkInstMod___closed__2_once, _init_l_Lean_Nat_mkInstMod___closed__2);
return v___x_6471_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMod___closed__2(void){
_start:
{
lean_object* v___x_6475_; lean_object* v___x_6476_; lean_object* v___x_6477_; 
v___x_6475_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6476_ = ((lean_object*)(l_Lean_Nat_mkInstHMod___closed__1));
v___x_6477_ = l_Lean_Expr_const___override(v___x_6476_, v___x_6475_);
return v___x_6477_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMod___closed__3(void){
_start:
{
lean_object* v___x_6478_; lean_object* v___x_6479_; lean_object* v___x_6480_; lean_object* v___x_6481_; 
v___x_6478_ = l_Lean_Nat_mkInstMod;
v___x_6479_ = l_Lean_Nat_mkType;
v___x_6480_ = lean_obj_once(&l_Lean_Nat_mkInstHMod___closed__2, &l_Lean_Nat_mkInstHMod___closed__2_once, _init_l_Lean_Nat_mkInstHMod___closed__2);
v___x_6481_ = l_Lean_mkAppB(v___x_6480_, v___x_6479_, v___x_6478_);
return v___x_6481_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMod(void){
_start:
{
lean_object* v___x_6482_; 
v___x_6482_ = lean_obj_once(&l_Lean_Nat_mkInstHMod___closed__3, &l_Lean_Nat_mkInstHMod___closed__3_once, _init_l_Lean_Nat_mkInstHMod___closed__3);
return v___x_6482_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstNatPow___closed__2(void){
_start:
{
lean_object* v___x_6486_; lean_object* v___x_6487_; lean_object* v___x_6488_; 
v___x_6486_ = lean_box(0);
v___x_6487_ = ((lean_object*)(l_Lean_Nat_mkInstNatPow___closed__1));
v___x_6488_ = l_Lean_Expr_const___override(v___x_6487_, v___x_6486_);
return v___x_6488_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstNatPow(void){
_start:
{
lean_object* v___x_6489_; 
v___x_6489_ = lean_obj_once(&l_Lean_Nat_mkInstNatPow___closed__2, &l_Lean_Nat_mkInstNatPow___closed__2_once, _init_l_Lean_Nat_mkInstNatPow___closed__2);
return v___x_6489_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstPow___closed__2(void){
_start:
{
lean_object* v___x_6493_; lean_object* v___x_6494_; lean_object* v___x_6495_; 
v___x_6493_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6494_ = ((lean_object*)(l_Lean_Nat_mkInstPow___closed__1));
v___x_6495_ = l_Lean_Expr_const___override(v___x_6494_, v___x_6493_);
return v___x_6495_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstPow___closed__3(void){
_start:
{
lean_object* v___x_6496_; lean_object* v___x_6497_; lean_object* v___x_6498_; lean_object* v___x_6499_; 
v___x_6496_ = l_Lean_Nat_mkInstNatPow;
v___x_6497_ = l_Lean_Nat_mkType;
v___x_6498_ = lean_obj_once(&l_Lean_Nat_mkInstPow___closed__2, &l_Lean_Nat_mkInstPow___closed__2_once, _init_l_Lean_Nat_mkInstPow___closed__2);
v___x_6499_ = l_Lean_mkAppB(v___x_6498_, v___x_6497_, v___x_6496_);
return v___x_6499_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstPow(void){
_start:
{
lean_object* v___x_6500_; 
v___x_6500_ = lean_obj_once(&l_Lean_Nat_mkInstPow___closed__3, &l_Lean_Nat_mkInstPow___closed__3_once, _init_l_Lean_Nat_mkInstPow___closed__3);
return v___x_6500_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHPow___closed__3(void){
_start:
{
lean_object* v___x_6507_; lean_object* v___x_6508_; lean_object* v___x_6509_; 
v___x_6507_ = ((lean_object*)(l_Lean_Nat_mkInstHPow___closed__2));
v___x_6508_ = ((lean_object*)(l_Lean_Nat_mkInstHPow___closed__1));
v___x_6509_ = l_Lean_Expr_const___override(v___x_6508_, v___x_6507_);
return v___x_6509_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHPow___closed__4(void){
_start:
{
lean_object* v___x_6510_; lean_object* v___x_6511_; lean_object* v___x_6512_; lean_object* v___x_6513_; 
v___x_6510_ = l_Lean_Nat_mkInstPow;
v___x_6511_ = l_Lean_Nat_mkType;
v___x_6512_ = lean_obj_once(&l_Lean_Nat_mkInstHPow___closed__3, &l_Lean_Nat_mkInstHPow___closed__3_once, _init_l_Lean_Nat_mkInstHPow___closed__3);
v___x_6513_ = l_Lean_mkApp3(v___x_6512_, v___x_6511_, v___x_6511_, v___x_6510_);
return v___x_6513_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHPow(void){
_start:
{
lean_object* v___x_6514_; 
v___x_6514_ = lean_obj_once(&l_Lean_Nat_mkInstHPow___closed__4, &l_Lean_Nat_mkInstHPow___closed__4_once, _init_l_Lean_Nat_mkInstHPow___closed__4);
return v___x_6514_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstLT___closed__2(void){
_start:
{
lean_object* v___x_6518_; lean_object* v___x_6519_; lean_object* v___x_6520_; 
v___x_6518_ = lean_box(0);
v___x_6519_ = ((lean_object*)(l_Lean_Nat_mkInstLT___closed__1));
v___x_6520_ = l_Lean_Expr_const___override(v___x_6519_, v___x_6518_);
return v___x_6520_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstLT(void){
_start:
{
lean_object* v___x_6521_; 
v___x_6521_ = lean_obj_once(&l_Lean_Nat_mkInstLT___closed__2, &l_Lean_Nat_mkInstLT___closed__2_once, _init_l_Lean_Nat_mkInstLT___closed__2);
return v___x_6521_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstLE___closed__2(void){
_start:
{
lean_object* v___x_6525_; lean_object* v___x_6526_; lean_object* v___x_6527_; 
v___x_6525_ = lean_box(0);
v___x_6526_ = ((lean_object*)(l_Lean_Nat_mkInstLE___closed__1));
v___x_6527_ = l_Lean_Expr_const___override(v___x_6526_, v___x_6525_);
return v___x_6527_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstLE(void){
_start:
{
lean_object* v___x_6528_; 
v___x_6528_ = lean_obj_once(&l_Lean_Nat_mkInstLE___closed__2, &l_Lean_Nat_mkInstLE___closed__2_once, _init_l_Lean_Nat_mkInstLE___closed__2);
return v___x_6528_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3(void){
_start:
{
lean_object* v___x_6534_; lean_object* v___x_6535_; 
v___x_6534_ = lean_unsigned_to_nat(0u);
v___x_6535_ = l_Lean_Level_ofNat(v___x_6534_);
return v___x_6535_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4(void){
_start:
{
lean_object* v___x_6536_; lean_object* v___x_6537_; lean_object* v___x_6538_; 
v___x_6536_ = lean_box(0);
v___x_6537_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__3, &l___private_Lean_Expr_0__Lean_natAddFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3);
v___x_6538_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6538_, 0, v___x_6537_);
lean_ctor_set(v___x_6538_, 1, v___x_6536_);
return v___x_6538_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__5(void){
_start:
{
lean_object* v___x_6539_; lean_object* v___x_6540_; lean_object* v___x_6541_; 
v___x_6539_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6540_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__3, &l___private_Lean_Expr_0__Lean_natAddFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3);
v___x_6541_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6541_, 0, v___x_6540_);
lean_ctor_set(v___x_6541_, 1, v___x_6539_);
return v___x_6541_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6(void){
_start:
{
lean_object* v___x_6542_; lean_object* v___x_6543_; lean_object* v___x_6544_; 
v___x_6542_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__5, &l___private_Lean_Expr_0__Lean_natAddFn___closed__5_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__5);
v___x_6543_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__3, &l___private_Lean_Expr_0__Lean_natAddFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3);
v___x_6544_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6544_, 0, v___x_6543_);
lean_ctor_set(v___x_6544_, 1, v___x_6542_);
return v___x_6544_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__7(void){
_start:
{
lean_object* v___x_6545_; lean_object* v___x_6546_; lean_object* v___x_6547_; 
v___x_6545_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6546_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natAddFn___closed__2));
v___x_6547_ = l_Lean_Expr_const___override(v___x_6546_, v___x_6545_);
return v___x_6547_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__8(void){
_start:
{
lean_object* v___x_6548_; lean_object* v___x_6549_; lean_object* v___x_6550_; lean_object* v___x_6551_; 
v___x_6548_ = l_Lean_Nat_mkInstHAdd;
v___x_6549_ = l_Lean_Nat_mkType;
v___x_6550_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__7, &l___private_Lean_Expr_0__Lean_natAddFn___closed__7_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__7);
v___x_6551_ = l_Lean_mkApp4(v___x_6550_, v___x_6549_, v___x_6549_, v___x_6549_, v___x_6548_);
return v___x_6551_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn(void){
_start:
{
lean_object* v___x_6552_; 
v___x_6552_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__8, &l___private_Lean_Expr_0__Lean_natAddFn___closed__8_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__8);
return v___x_6552_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__3(void){
_start:
{
lean_object* v___x_6558_; lean_object* v___x_6559_; lean_object* v___x_6560_; 
v___x_6558_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6559_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natSubFn___closed__2));
v___x_6560_ = l_Lean_Expr_const___override(v___x_6559_, v___x_6558_);
return v___x_6560_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__4(void){
_start:
{
lean_object* v___x_6561_; lean_object* v___x_6562_; lean_object* v___x_6563_; lean_object* v___x_6564_; 
v___x_6561_ = l_Lean_Nat_mkInstHSub;
v___x_6562_ = l_Lean_Nat_mkType;
v___x_6563_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natSubFn___closed__3, &l___private_Lean_Expr_0__Lean_natSubFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__3);
v___x_6564_ = l_Lean_mkApp4(v___x_6563_, v___x_6562_, v___x_6562_, v___x_6562_, v___x_6561_);
return v___x_6564_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natSubFn(void){
_start:
{
lean_object* v___x_6565_; 
v___x_6565_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natSubFn___closed__4, &l___private_Lean_Expr_0__Lean_natSubFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__4);
return v___x_6565_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__3(void){
_start:
{
lean_object* v___x_6571_; lean_object* v___x_6572_; lean_object* v___x_6573_; 
v___x_6571_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6572_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natMulFn___closed__2));
v___x_6573_ = l_Lean_Expr_const___override(v___x_6572_, v___x_6571_);
return v___x_6573_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__4(void){
_start:
{
lean_object* v___x_6574_; lean_object* v___x_6575_; lean_object* v___x_6576_; lean_object* v___x_6577_; 
v___x_6574_ = l_Lean_Nat_mkInstHMul;
v___x_6575_ = l_Lean_Nat_mkType;
v___x_6576_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natMulFn___closed__3, &l___private_Lean_Expr_0__Lean_natMulFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__3);
v___x_6577_ = l_Lean_mkApp4(v___x_6576_, v___x_6575_, v___x_6575_, v___x_6575_, v___x_6574_);
return v___x_6577_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natMulFn(void){
_start:
{
lean_object* v___x_6578_; 
v___x_6578_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natMulFn___closed__4, &l___private_Lean_Expr_0__Lean_natMulFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__4);
return v___x_6578_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__3(void){
_start:
{
lean_object* v___x_6584_; lean_object* v___x_6585_; lean_object* v___x_6586_; 
v___x_6584_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6585_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natPowFn___closed__2));
v___x_6586_ = l_Lean_Expr_const___override(v___x_6585_, v___x_6584_);
return v___x_6586_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__4(void){
_start:
{
lean_object* v___x_6587_; lean_object* v___x_6588_; lean_object* v___x_6589_; lean_object* v___x_6590_; 
v___x_6587_ = l_Lean_Nat_mkInstHPow;
v___x_6588_ = l_Lean_Nat_mkType;
v___x_6589_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natPowFn___closed__3, &l___private_Lean_Expr_0__Lean_natPowFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__3);
v___x_6590_ = l_Lean_mkApp4(v___x_6589_, v___x_6588_, v___x_6588_, v___x_6588_, v___x_6587_);
return v___x_6590_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natPowFn(void){
_start:
{
lean_object* v___x_6591_; 
v___x_6591_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natPowFn___closed__4, &l___private_Lean_Expr_0__Lean_natPowFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__4);
return v___x_6591_;
}
}
static lean_object* _init_l_Lean_mkNatSucc___closed__2(void){
_start:
{
lean_object* v___x_6596_; lean_object* v___x_6597_; lean_object* v___x_6598_; 
v___x_6596_ = lean_box(0);
v___x_6597_ = ((lean_object*)(l_Lean_mkNatSucc___closed__1));
v___x_6598_ = l_Lean_Expr_const___override(v___x_6597_, v___x_6596_);
return v___x_6598_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatSucc(lean_object* v_a_6599_){
_start:
{
lean_object* v___x_6600_; lean_object* v___x_6601_; 
v___x_6600_ = lean_obj_once(&l_Lean_mkNatSucc___closed__2, &l_Lean_mkNatSucc___closed__2_once, _init_l_Lean_mkNatSucc___closed__2);
v___x_6601_ = l_Lean_Expr_app___override(v___x_6600_, v_a_6599_);
return v___x_6601_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatAdd(lean_object* v_a_6602_, lean_object* v_b_6603_){
_start:
{
lean_object* v___x_6604_; lean_object* v___x_6605_; 
v___x_6604_ = l___private_Lean_Expr_0__Lean_natAddFn;
v___x_6605_ = l_Lean_mkAppB(v___x_6604_, v_a_6602_, v_b_6603_);
return v___x_6605_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatSub(lean_object* v_a_6606_, lean_object* v_b_6607_){
_start:
{
lean_object* v___x_6608_; lean_object* v___x_6609_; 
v___x_6608_ = l___private_Lean_Expr_0__Lean_natSubFn;
v___x_6609_ = l_Lean_mkAppB(v___x_6608_, v_a_6606_, v_b_6607_);
return v___x_6609_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatMul(lean_object* v_a_6610_, lean_object* v_b_6611_){
_start:
{
lean_object* v___x_6612_; lean_object* v___x_6613_; 
v___x_6612_ = l___private_Lean_Expr_0__Lean_natMulFn;
v___x_6613_ = l_Lean_mkAppB(v___x_6612_, v_a_6610_, v_b_6611_);
return v___x_6613_;
}
}
static lean_object* _init_l_Lean_mkNatDiv___closed__3(void){
_start:
{
lean_object* v___x_6619_; lean_object* v___x_6620_; lean_object* v___x_6621_; 
v___x_6619_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6620_ = ((lean_object*)(l_Lean_mkNatDiv___closed__2));
v___x_6621_ = l_Lean_Expr_const___override(v___x_6620_, v___x_6619_);
return v___x_6621_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatDiv(lean_object* v_a_6622_, lean_object* v_b_6623_){
_start:
{
lean_object* v___x_6624_; lean_object* v___x_6625_; lean_object* v___x_6626_; lean_object* v___x_6627_; 
v___x_6624_ = lean_obj_once(&l_Lean_mkNatDiv___closed__3, &l_Lean_mkNatDiv___closed__3_once, _init_l_Lean_mkNatDiv___closed__3);
v___x_6625_ = l_Lean_Nat_mkType;
v___x_6626_ = l_Lean_Nat_mkInstHDiv;
v___x_6627_ = l_Lean_mkApp6(v___x_6624_, v___x_6625_, v___x_6625_, v___x_6625_, v___x_6626_, v_a_6622_, v_b_6623_);
return v___x_6627_;
}
}
static lean_object* _init_l_Lean_mkNatMod___closed__3(void){
_start:
{
lean_object* v___x_6633_; lean_object* v___x_6634_; lean_object* v___x_6635_; 
v___x_6633_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6634_ = ((lean_object*)(l_Lean_mkNatMod___closed__2));
v___x_6635_ = l_Lean_Expr_const___override(v___x_6634_, v___x_6633_);
return v___x_6635_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatMod(lean_object* v_a_6636_, lean_object* v_b_6637_){
_start:
{
lean_object* v___x_6638_; lean_object* v___x_6639_; lean_object* v___x_6640_; lean_object* v___x_6641_; 
v___x_6638_ = lean_obj_once(&l_Lean_mkNatMod___closed__3, &l_Lean_mkNatMod___closed__3_once, _init_l_Lean_mkNatMod___closed__3);
v___x_6639_ = l_Lean_Nat_mkType;
v___x_6640_ = l_Lean_Nat_mkInstHMod;
v___x_6641_ = l_Lean_mkApp6(v___x_6638_, v___x_6639_, v___x_6639_, v___x_6639_, v___x_6640_, v_a_6636_, v_b_6637_);
return v___x_6641_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatPow(lean_object* v_a_6642_, lean_object* v_b_6643_){
_start:
{
lean_object* v___x_6644_; lean_object* v___x_6645_; 
v___x_6644_ = l___private_Lean_Expr_0__Lean_natPowFn;
v___x_6645_ = l_Lean_mkAppB(v___x_6644_, v_a_6642_, v_b_6643_);
return v___x_6645_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__3(void){
_start:
{
lean_object* v___x_6651_; lean_object* v___x_6652_; lean_object* v___x_6653_; 
v___x_6651_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6652_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natLEPred___closed__2));
v___x_6653_ = l_Lean_Expr_const___override(v___x_6652_, v___x_6651_);
return v___x_6653_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__4(void){
_start:
{
lean_object* v___x_6654_; lean_object* v___x_6655_; lean_object* v___x_6656_; lean_object* v___x_6657_; 
v___x_6654_ = l_Lean_Nat_mkInstLE;
v___x_6655_ = l_Lean_Nat_mkType;
v___x_6656_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natLEPred___closed__3, &l___private_Lean_Expr_0__Lean_natLEPred___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__3);
v___x_6657_ = l_Lean_mkAppB(v___x_6656_, v___x_6655_, v___x_6654_);
return v___x_6657_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natLEPred(void){
_start:
{
lean_object* v___x_6658_; 
v___x_6658_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natLEPred___closed__4, &l___private_Lean_Expr_0__Lean_natLEPred___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__4);
return v___x_6658_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatLE(lean_object* v_a_6659_, lean_object* v_b_6660_){
_start:
{
lean_object* v___x_6661_; lean_object* v___x_6662_; 
v___x_6661_ = l___private_Lean_Expr_0__Lean_natLEPred;
v___x_6662_ = l_Lean_mkAppB(v___x_6661_, v_a_6659_, v_b_6660_);
return v___x_6662_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__0(void){
_start:
{
lean_object* v___x_6663_; lean_object* v___x_6664_; 
v___x_6663_ = lean_unsigned_to_nat(1u);
v___x_6664_ = l_Lean_Level_ofNat(v___x_6663_);
return v___x_6664_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__1(void){
_start:
{
lean_object* v___x_6665_; lean_object* v___x_6666_; lean_object* v___x_6667_; 
v___x_6665_ = lean_box(0);
v___x_6666_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__0, &l___private_Lean_Expr_0__Lean_natEqPred___closed__0_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__0);
v___x_6667_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6667_, 0, v___x_6666_);
lean_ctor_set(v___x_6667_, 1, v___x_6665_);
return v___x_6667_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2(void){
_start:
{
lean_object* v___x_6668_; lean_object* v___x_6669_; lean_object* v___x_6670_; 
v___x_6668_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__1, &l___private_Lean_Expr_0__Lean_natEqPred___closed__1_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__1);
v___x_6669_ = ((lean_object*)(l_Lean_isLHSGoal_x3f___closed__1));
v___x_6670_ = l_Lean_Expr_const___override(v___x_6669_, v___x_6668_);
return v___x_6670_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__3(void){
_start:
{
lean_object* v___x_6671_; lean_object* v___x_6672_; lean_object* v___x_6673_; 
v___x_6671_ = l_Lean_Nat_mkType;
v___x_6672_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_6673_ = l_Lean_Expr_app___override(v___x_6672_, v___x_6671_);
return v___x_6673_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred(void){
_start:
{
lean_object* v___x_6674_; 
v___x_6674_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__3, &l___private_Lean_Expr_0__Lean_natEqPred___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__3);
return v___x_6674_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatEq(lean_object* v_a_6675_, lean_object* v_b_6676_){
_start:
{
lean_object* v___x_6677_; lean_object* v___x_6678_; 
v___x_6677_ = l___private_Lean_Expr_0__Lean_natEqPred;
v___x_6678_ = l_Lean_mkAppB(v___x_6677_, v_a_6675_, v_b_6676_);
return v___x_6678_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_propEq___closed__0(void){
_start:
{
lean_object* v___x_6679_; lean_object* v___x_6680_; 
v___x_6679_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__3, &l___private_Lean_Expr_0__Lean_natAddFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3);
v___x_6680_ = l_Lean_Expr_sort___override(v___x_6679_);
return v___x_6680_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_propEq___closed__1(void){
_start:
{
lean_object* v___x_6681_; lean_object* v___x_6682_; lean_object* v___x_6683_; 
v___x_6681_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_propEq___closed__0, &l___private_Lean_Expr_0__Lean_propEq___closed__0_once, _init_l___private_Lean_Expr_0__Lean_propEq___closed__0);
v___x_6682_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_6683_ = l_Lean_Expr_app___override(v___x_6682_, v___x_6681_);
return v___x_6683_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_propEq(void){
_start:
{
lean_object* v___x_6684_; 
v___x_6684_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_propEq___closed__1, &l___private_Lean_Expr_0__Lean_propEq___closed__1_once, _init_l___private_Lean_Expr_0__Lean_propEq___closed__1);
return v___x_6684_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPropEq(lean_object* v_a_6685_, lean_object* v_b_6686_){
_start:
{
lean_object* v___x_6687_; lean_object* v___x_6688_; 
v___x_6687_ = l___private_Lean_Expr_0__Lean_propEq;
v___x_6688_ = l_Lean_mkAppB(v___x_6687_, v_a_6685_, v_b_6686_);
return v___x_6688_;
}
}
static lean_object* _init_l_Lean_Int_mkType___closed__2(void){
_start:
{
lean_object* v___x_6692_; lean_object* v___x_6693_; lean_object* v___x_6694_; 
v___x_6692_ = lean_box(0);
v___x_6693_ = ((lean_object*)(l_Lean_Int_mkType___closed__1));
v___x_6694_ = l_Lean_Expr_const___override(v___x_6693_, v___x_6692_);
return v___x_6694_;
}
}
static lean_object* _init_l_Lean_Int_mkType(void){
_start:
{
lean_object* v___x_6695_; 
v___x_6695_ = lean_obj_once(&l_Lean_Int_mkType___closed__2, &l_Lean_Int_mkType___closed__2_once, _init_l_Lean_Int_mkType___closed__2);
return v___x_6695_;
}
}
static lean_object* _init_l_Lean_Int_mkInstNeg___closed__2(void){
_start:
{
lean_object* v___x_6700_; lean_object* v___x_6701_; lean_object* v___x_6702_; 
v___x_6700_ = lean_box(0);
v___x_6701_ = ((lean_object*)(l_Lean_Int_mkInstNeg___closed__1));
v___x_6702_ = l_Lean_Expr_const___override(v___x_6701_, v___x_6700_);
return v___x_6702_;
}
}
static lean_object* _init_l_Lean_Int_mkInstNeg(void){
_start:
{
lean_object* v___x_6703_; 
v___x_6703_ = lean_obj_once(&l_Lean_Int_mkInstNeg___closed__2, &l_Lean_Int_mkInstNeg___closed__2_once, _init_l_Lean_Int_mkInstNeg___closed__2);
return v___x_6703_;
}
}
static lean_object* _init_l_Lean_Int_mkInstAdd___closed__2(void){
_start:
{
lean_object* v___x_6708_; lean_object* v___x_6709_; lean_object* v___x_6710_; 
v___x_6708_ = lean_box(0);
v___x_6709_ = ((lean_object*)(l_Lean_Int_mkInstAdd___closed__1));
v___x_6710_ = l_Lean_Expr_const___override(v___x_6709_, v___x_6708_);
return v___x_6710_;
}
}
static lean_object* _init_l_Lean_Int_mkInstAdd(void){
_start:
{
lean_object* v___x_6711_; 
v___x_6711_ = lean_obj_once(&l_Lean_Int_mkInstAdd___closed__2, &l_Lean_Int_mkInstAdd___closed__2_once, _init_l_Lean_Int_mkInstAdd___closed__2);
return v___x_6711_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHAdd___closed__0(void){
_start:
{
lean_object* v___x_6712_; lean_object* v___x_6713_; lean_object* v___x_6714_; lean_object* v___x_6715_; 
v___x_6712_ = l_Lean_Int_mkInstAdd;
v___x_6713_ = l_Lean_Int_mkType;
v___x_6714_ = lean_obj_once(&l_Lean_Nat_mkInstHAdd___closed__2, &l_Lean_Nat_mkInstHAdd___closed__2_once, _init_l_Lean_Nat_mkInstHAdd___closed__2);
v___x_6715_ = l_Lean_mkAppB(v___x_6714_, v___x_6713_, v___x_6712_);
return v___x_6715_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHAdd(void){
_start:
{
lean_object* v___x_6716_; 
v___x_6716_ = lean_obj_once(&l_Lean_Int_mkInstHAdd___closed__0, &l_Lean_Int_mkInstHAdd___closed__0_once, _init_l_Lean_Int_mkInstHAdd___closed__0);
return v___x_6716_;
}
}
static lean_object* _init_l_Lean_Int_mkInstSub___closed__2(void){
_start:
{
lean_object* v___x_6721_; lean_object* v___x_6722_; lean_object* v___x_6723_; 
v___x_6721_ = lean_box(0);
v___x_6722_ = ((lean_object*)(l_Lean_Int_mkInstSub___closed__1));
v___x_6723_ = l_Lean_Expr_const___override(v___x_6722_, v___x_6721_);
return v___x_6723_;
}
}
static lean_object* _init_l_Lean_Int_mkInstSub(void){
_start:
{
lean_object* v___x_6724_; 
v___x_6724_ = lean_obj_once(&l_Lean_Int_mkInstSub___closed__2, &l_Lean_Int_mkInstSub___closed__2_once, _init_l_Lean_Int_mkInstSub___closed__2);
return v___x_6724_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHSub___closed__0(void){
_start:
{
lean_object* v___x_6725_; lean_object* v___x_6726_; lean_object* v___x_6727_; lean_object* v___x_6728_; 
v___x_6725_ = l_Lean_Int_mkInstSub;
v___x_6726_ = l_Lean_Int_mkType;
v___x_6727_ = lean_obj_once(&l_Lean_Nat_mkInstHSub___closed__2, &l_Lean_Nat_mkInstHSub___closed__2_once, _init_l_Lean_Nat_mkInstHSub___closed__2);
v___x_6728_ = l_Lean_mkAppB(v___x_6727_, v___x_6726_, v___x_6725_);
return v___x_6728_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHSub(void){
_start:
{
lean_object* v___x_6729_; 
v___x_6729_ = lean_obj_once(&l_Lean_Int_mkInstHSub___closed__0, &l_Lean_Int_mkInstHSub___closed__0_once, _init_l_Lean_Int_mkInstHSub___closed__0);
return v___x_6729_;
}
}
static lean_object* _init_l_Lean_Int_mkInstMul___closed__2(void){
_start:
{
lean_object* v___x_6734_; lean_object* v___x_6735_; lean_object* v___x_6736_; 
v___x_6734_ = lean_box(0);
v___x_6735_ = ((lean_object*)(l_Lean_Int_mkInstMul___closed__1));
v___x_6736_ = l_Lean_Expr_const___override(v___x_6735_, v___x_6734_);
return v___x_6736_;
}
}
static lean_object* _init_l_Lean_Int_mkInstMul(void){
_start:
{
lean_object* v___x_6737_; 
v___x_6737_ = lean_obj_once(&l_Lean_Int_mkInstMul___closed__2, &l_Lean_Int_mkInstMul___closed__2_once, _init_l_Lean_Int_mkInstMul___closed__2);
return v___x_6737_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHMul___closed__0(void){
_start:
{
lean_object* v___x_6738_; lean_object* v___x_6739_; lean_object* v___x_6740_; lean_object* v___x_6741_; 
v___x_6738_ = l_Lean_Int_mkInstMul;
v___x_6739_ = l_Lean_Int_mkType;
v___x_6740_ = lean_obj_once(&l_Lean_Nat_mkInstHMul___closed__2, &l_Lean_Nat_mkInstHMul___closed__2_once, _init_l_Lean_Nat_mkInstHMul___closed__2);
v___x_6741_ = l_Lean_mkAppB(v___x_6740_, v___x_6739_, v___x_6738_);
return v___x_6741_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHMul(void){
_start:
{
lean_object* v___x_6742_; 
v___x_6742_ = lean_obj_once(&l_Lean_Int_mkInstHMul___closed__0, &l_Lean_Int_mkInstHMul___closed__0_once, _init_l_Lean_Int_mkInstHMul___closed__0);
return v___x_6742_;
}
}
static lean_object* _init_l_Lean_Int_mkInstDiv___closed__1(void){
_start:
{
lean_object* v___x_6746_; lean_object* v___x_6747_; lean_object* v___x_6748_; 
v___x_6746_ = lean_box(0);
v___x_6747_ = ((lean_object*)(l_Lean_Int_mkInstDiv___closed__0));
v___x_6748_ = l_Lean_Expr_const___override(v___x_6747_, v___x_6746_);
return v___x_6748_;
}
}
static lean_object* _init_l_Lean_Int_mkInstDiv(void){
_start:
{
lean_object* v___x_6749_; 
v___x_6749_ = lean_obj_once(&l_Lean_Int_mkInstDiv___closed__1, &l_Lean_Int_mkInstDiv___closed__1_once, _init_l_Lean_Int_mkInstDiv___closed__1);
return v___x_6749_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHDiv___closed__0(void){
_start:
{
lean_object* v___x_6750_; lean_object* v___x_6751_; lean_object* v___x_6752_; lean_object* v___x_6753_; 
v___x_6750_ = l_Lean_Int_mkInstDiv;
v___x_6751_ = l_Lean_Int_mkType;
v___x_6752_ = lean_obj_once(&l_Lean_Nat_mkInstHDiv___closed__2, &l_Lean_Nat_mkInstHDiv___closed__2_once, _init_l_Lean_Nat_mkInstHDiv___closed__2);
v___x_6753_ = l_Lean_mkAppB(v___x_6752_, v___x_6751_, v___x_6750_);
return v___x_6753_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHDiv(void){
_start:
{
lean_object* v___x_6754_; 
v___x_6754_ = lean_obj_once(&l_Lean_Int_mkInstHDiv___closed__0, &l_Lean_Int_mkInstHDiv___closed__0_once, _init_l_Lean_Int_mkInstHDiv___closed__0);
return v___x_6754_;
}
}
static lean_object* _init_l_Lean_Int_mkInstMod___closed__1(void){
_start:
{
lean_object* v___x_6758_; lean_object* v___x_6759_; lean_object* v___x_6760_; 
v___x_6758_ = lean_box(0);
v___x_6759_ = ((lean_object*)(l_Lean_Int_mkInstMod___closed__0));
v___x_6760_ = l_Lean_Expr_const___override(v___x_6759_, v___x_6758_);
return v___x_6760_;
}
}
static lean_object* _init_l_Lean_Int_mkInstMod(void){
_start:
{
lean_object* v___x_6761_; 
v___x_6761_ = lean_obj_once(&l_Lean_Int_mkInstMod___closed__1, &l_Lean_Int_mkInstMod___closed__1_once, _init_l_Lean_Int_mkInstMod___closed__1);
return v___x_6761_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHMod___closed__0(void){
_start:
{
lean_object* v___x_6762_; lean_object* v___x_6763_; lean_object* v___x_6764_; lean_object* v___x_6765_; 
v___x_6762_ = l_Lean_Int_mkInstMod;
v___x_6763_ = l_Lean_Int_mkType;
v___x_6764_ = lean_obj_once(&l_Lean_Nat_mkInstHMod___closed__2, &l_Lean_Nat_mkInstHMod___closed__2_once, _init_l_Lean_Nat_mkInstHMod___closed__2);
v___x_6765_ = l_Lean_mkAppB(v___x_6764_, v___x_6763_, v___x_6762_);
return v___x_6765_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHMod(void){
_start:
{
lean_object* v___x_6766_; 
v___x_6766_ = lean_obj_once(&l_Lean_Int_mkInstHMod___closed__0, &l_Lean_Int_mkInstHMod___closed__0_once, _init_l_Lean_Int_mkInstHMod___closed__0);
return v___x_6766_;
}
}
static lean_object* _init_l_Lean_Int_mkInstPow___closed__2(void){
_start:
{
lean_object* v___x_6771_; lean_object* v___x_6772_; lean_object* v___x_6773_; 
v___x_6771_ = lean_box(0);
v___x_6772_ = ((lean_object*)(l_Lean_Int_mkInstPow___closed__1));
v___x_6773_ = l_Lean_Expr_const___override(v___x_6772_, v___x_6771_);
return v___x_6773_;
}
}
static lean_object* _init_l_Lean_Int_mkInstPow(void){
_start:
{
lean_object* v___x_6774_; 
v___x_6774_ = lean_obj_once(&l_Lean_Int_mkInstPow___closed__2, &l_Lean_Int_mkInstPow___closed__2_once, _init_l_Lean_Int_mkInstPow___closed__2);
return v___x_6774_;
}
}
static lean_object* _init_l_Lean_Int_mkInstPowNat___closed__0(void){
_start:
{
lean_object* v___x_6775_; lean_object* v___x_6776_; lean_object* v___x_6777_; lean_object* v___x_6778_; 
v___x_6775_ = l_Lean_Int_mkInstPow;
v___x_6776_ = l_Lean_Int_mkType;
v___x_6777_ = lean_obj_once(&l_Lean_Nat_mkInstPow___closed__2, &l_Lean_Nat_mkInstPow___closed__2_once, _init_l_Lean_Nat_mkInstPow___closed__2);
v___x_6778_ = l_Lean_mkAppB(v___x_6777_, v___x_6776_, v___x_6775_);
return v___x_6778_;
}
}
static lean_object* _init_l_Lean_Int_mkInstPowNat(void){
_start:
{
lean_object* v___x_6779_; 
v___x_6779_ = lean_obj_once(&l_Lean_Int_mkInstPowNat___closed__0, &l_Lean_Int_mkInstPowNat___closed__0_once, _init_l_Lean_Int_mkInstPowNat___closed__0);
return v___x_6779_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHPow___closed__0(void){
_start:
{
lean_object* v___x_6780_; lean_object* v___x_6781_; lean_object* v___x_6782_; lean_object* v___x_6783_; lean_object* v___x_6784_; 
v___x_6780_ = l_Lean_Int_mkInstPowNat;
v___x_6781_ = l_Lean_Nat_mkType;
v___x_6782_ = l_Lean_Int_mkType;
v___x_6783_ = lean_obj_once(&l_Lean_Nat_mkInstHPow___closed__3, &l_Lean_Nat_mkInstHPow___closed__3_once, _init_l_Lean_Nat_mkInstHPow___closed__3);
v___x_6784_ = l_Lean_mkApp3(v___x_6783_, v___x_6782_, v___x_6781_, v___x_6780_);
return v___x_6784_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHPow(void){
_start:
{
lean_object* v___x_6785_; 
v___x_6785_ = lean_obj_once(&l_Lean_Int_mkInstHPow___closed__0, &l_Lean_Int_mkInstHPow___closed__0_once, _init_l_Lean_Int_mkInstHPow___closed__0);
return v___x_6785_;
}
}
static lean_object* _init_l_Lean_Int_mkInstLT___closed__2(void){
_start:
{
lean_object* v___x_6790_; lean_object* v___x_6791_; lean_object* v___x_6792_; 
v___x_6790_ = lean_box(0);
v___x_6791_ = ((lean_object*)(l_Lean_Int_mkInstLT___closed__1));
v___x_6792_ = l_Lean_Expr_const___override(v___x_6791_, v___x_6790_);
return v___x_6792_;
}
}
static lean_object* _init_l_Lean_Int_mkInstLT(void){
_start:
{
lean_object* v___x_6793_; 
v___x_6793_ = lean_obj_once(&l_Lean_Int_mkInstLT___closed__2, &l_Lean_Int_mkInstLT___closed__2_once, _init_l_Lean_Int_mkInstLT___closed__2);
return v___x_6793_;
}
}
static lean_object* _init_l_Lean_Int_mkInstLE___closed__2(void){
_start:
{
lean_object* v___x_6798_; lean_object* v___x_6799_; lean_object* v___x_6800_; 
v___x_6798_ = lean_box(0);
v___x_6799_ = ((lean_object*)(l_Lean_Int_mkInstLE___closed__1));
v___x_6800_ = l_Lean_Expr_const___override(v___x_6799_, v___x_6798_);
return v___x_6800_;
}
}
static lean_object* _init_l_Lean_Int_mkInstLE(void){
_start:
{
lean_object* v___x_6801_; 
v___x_6801_ = lean_obj_once(&l_Lean_Int_mkInstLE___closed__2, &l_Lean_Int_mkInstLE___closed__2_once, _init_l_Lean_Int_mkInstLE___closed__2);
return v___x_6801_;
}
}
static lean_object* _init_l_Lean_Int_mkInstNatCast___closed__2(void){
_start:
{
lean_object* v___x_6805_; lean_object* v___x_6806_; lean_object* v___x_6807_; 
v___x_6805_ = lean_box(0);
v___x_6806_ = ((lean_object*)(l_Lean_Int_mkInstNatCast___closed__1));
v___x_6807_ = l_Lean_Expr_const___override(v___x_6806_, v___x_6805_);
return v___x_6807_;
}
}
static lean_object* _init_l_Lean_Int_mkInstNatCast(void){
_start:
{
lean_object* v___x_6808_; 
v___x_6808_ = lean_obj_once(&l_Lean_Int_mkInstNatCast___closed__2, &l_Lean_Int_mkInstNatCast___closed__2_once, _init_l_Lean_Int_mkInstNatCast___closed__2);
return v___x_6808_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNegFn___closed__0(void){
_start:
{
lean_object* v___x_6809_; lean_object* v___x_6810_; lean_object* v___x_6811_; 
v___x_6809_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6810_ = ((lean_object*)(l_Lean_Expr_int_x3f___closed__2));
v___x_6811_ = l_Lean_Expr_const___override(v___x_6810_, v___x_6809_);
return v___x_6811_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNegFn___closed__1(void){
_start:
{
lean_object* v___x_6812_; lean_object* v___x_6813_; lean_object* v___x_6814_; lean_object* v___x_6815_; 
v___x_6812_ = l_Lean_Int_mkInstNeg;
v___x_6813_ = l_Lean_Int_mkType;
v___x_6814_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intNegFn___closed__0, &l___private_Lean_Expr_0__Lean_intNegFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intNegFn___closed__0);
v___x_6815_ = l_Lean_mkAppB(v___x_6814_, v___x_6813_, v___x_6812_);
return v___x_6815_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNegFn(void){
_start:
{
lean_object* v___x_6816_; 
v___x_6816_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intNegFn___closed__1, &l___private_Lean_Expr_0__Lean_intNegFn___closed__1_once, _init_l___private_Lean_Expr_0__Lean_intNegFn___closed__1);
return v___x_6816_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intAddFn___closed__0(void){
_start:
{
lean_object* v___x_6817_; lean_object* v___x_6818_; lean_object* v___x_6819_; lean_object* v___x_6820_; 
v___x_6817_ = l_Lean_Int_mkInstHAdd;
v___x_6818_ = l_Lean_Int_mkType;
v___x_6819_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__7, &l___private_Lean_Expr_0__Lean_natAddFn___closed__7_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__7);
v___x_6820_ = l_Lean_mkApp4(v___x_6819_, v___x_6818_, v___x_6818_, v___x_6818_, v___x_6817_);
return v___x_6820_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intAddFn(void){
_start:
{
lean_object* v___x_6821_; 
v___x_6821_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intAddFn___closed__0, &l___private_Lean_Expr_0__Lean_intAddFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intAddFn___closed__0);
return v___x_6821_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intSubFn___closed__0(void){
_start:
{
lean_object* v___x_6822_; lean_object* v___x_6823_; lean_object* v___x_6824_; lean_object* v___x_6825_; 
v___x_6822_ = l_Lean_Int_mkInstHSub;
v___x_6823_ = l_Lean_Int_mkType;
v___x_6824_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natSubFn___closed__3, &l___private_Lean_Expr_0__Lean_natSubFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__3);
v___x_6825_ = l_Lean_mkApp4(v___x_6824_, v___x_6823_, v___x_6823_, v___x_6823_, v___x_6822_);
return v___x_6825_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intSubFn(void){
_start:
{
lean_object* v___x_6826_; 
v___x_6826_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intSubFn___closed__0, &l___private_Lean_Expr_0__Lean_intSubFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intSubFn___closed__0);
return v___x_6826_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intMulFn___closed__0(void){
_start:
{
lean_object* v___x_6827_; lean_object* v___x_6828_; lean_object* v___x_6829_; lean_object* v___x_6830_; 
v___x_6827_ = l_Lean_Int_mkInstHMul;
v___x_6828_ = l_Lean_Int_mkType;
v___x_6829_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natMulFn___closed__3, &l___private_Lean_Expr_0__Lean_natMulFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__3);
v___x_6830_ = l_Lean_mkApp4(v___x_6829_, v___x_6828_, v___x_6828_, v___x_6828_, v___x_6827_);
return v___x_6830_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intMulFn(void){
_start:
{
lean_object* v___x_6831_; 
v___x_6831_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intMulFn___closed__0, &l___private_Lean_Expr_0__Lean_intMulFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intMulFn___closed__0);
return v___x_6831_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intDivFn___closed__0(void){
_start:
{
lean_object* v___x_6832_; lean_object* v___x_6833_; lean_object* v___x_6834_; lean_object* v___x_6835_; 
v___x_6832_ = l_Lean_Int_mkInstHDiv;
v___x_6833_ = l_Lean_Int_mkType;
v___x_6834_ = lean_obj_once(&l_Lean_mkNatDiv___closed__3, &l_Lean_mkNatDiv___closed__3_once, _init_l_Lean_mkNatDiv___closed__3);
v___x_6835_ = l_Lean_mkApp4(v___x_6834_, v___x_6833_, v___x_6833_, v___x_6833_, v___x_6832_);
return v___x_6835_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intDivFn(void){
_start:
{
lean_object* v___x_6836_; 
v___x_6836_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intDivFn___closed__0, &l___private_Lean_Expr_0__Lean_intDivFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intDivFn___closed__0);
return v___x_6836_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intModFn___closed__0(void){
_start:
{
lean_object* v___x_6837_; lean_object* v___x_6838_; lean_object* v___x_6839_; lean_object* v___x_6840_; 
v___x_6837_ = l_Lean_Int_mkInstHMod;
v___x_6838_ = l_Lean_Int_mkType;
v___x_6839_ = lean_obj_once(&l_Lean_mkNatMod___closed__3, &l_Lean_mkNatMod___closed__3_once, _init_l_Lean_mkNatMod___closed__3);
v___x_6840_ = l_Lean_mkApp4(v___x_6839_, v___x_6838_, v___x_6838_, v___x_6838_, v___x_6837_);
return v___x_6840_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intModFn(void){
_start:
{
lean_object* v___x_6841_; 
v___x_6841_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intModFn___closed__0, &l___private_Lean_Expr_0__Lean_intModFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intModFn___closed__0);
return v___x_6841_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0(void){
_start:
{
lean_object* v___x_6842_; lean_object* v___x_6843_; lean_object* v___x_6844_; lean_object* v___x_6845_; lean_object* v___x_6846_; 
v___x_6842_ = l_Lean_Int_mkInstHPow;
v___x_6843_ = l_Lean_Nat_mkType;
v___x_6844_ = l_Lean_Int_mkType;
v___x_6845_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natPowFn___closed__3, &l___private_Lean_Expr_0__Lean_natPowFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__3);
v___x_6846_ = l_Lean_mkApp4(v___x_6845_, v___x_6844_, v___x_6843_, v___x_6844_, v___x_6842_);
return v___x_6846_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intPowNatFn(void){
_start:
{
lean_object* v___x_6847_; 
v___x_6847_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0, &l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0);
return v___x_6847_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3(void){
_start:
{
lean_object* v___x_6853_; lean_object* v___x_6854_; lean_object* v___x_6855_; 
v___x_6853_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6854_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_intNatCastFn___closed__2));
v___x_6855_ = l_Lean_Expr_const___override(v___x_6854_, v___x_6853_);
return v___x_6855_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4(void){
_start:
{
lean_object* v___x_6856_; lean_object* v___x_6857_; lean_object* v___x_6858_; lean_object* v___x_6859_; 
v___x_6856_ = l_Lean_Int_mkInstNatCast;
v___x_6857_ = l_Lean_Int_mkType;
v___x_6858_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3, &l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3);
v___x_6859_ = l_Lean_mkAppB(v___x_6858_, v___x_6857_, v___x_6856_);
return v___x_6859_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNatCastFn(void){
_start:
{
lean_object* v___x_6860_; 
v___x_6860_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4, &l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4);
return v___x_6860_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntNeg(lean_object* v_a_6861_){
_start:
{
lean_object* v___x_6862_; lean_object* v___x_6863_; 
v___x_6862_ = l___private_Lean_Expr_0__Lean_intNegFn;
v___x_6863_ = l_Lean_Expr_app___override(v___x_6862_, v_a_6861_);
return v___x_6863_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntAdd(lean_object* v_a_6864_, lean_object* v_b_6865_){
_start:
{
lean_object* v___x_6866_; lean_object* v___x_6867_; 
v___x_6866_ = l___private_Lean_Expr_0__Lean_intAddFn;
v___x_6867_ = l_Lean_mkAppB(v___x_6866_, v_a_6864_, v_b_6865_);
return v___x_6867_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntSub(lean_object* v_a_6868_, lean_object* v_b_6869_){
_start:
{
lean_object* v___x_6870_; lean_object* v___x_6871_; 
v___x_6870_ = l___private_Lean_Expr_0__Lean_intSubFn;
v___x_6871_ = l_Lean_mkAppB(v___x_6870_, v_a_6868_, v_b_6869_);
return v___x_6871_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntMul(lean_object* v_a_6872_, lean_object* v_b_6873_){
_start:
{
lean_object* v___x_6874_; lean_object* v___x_6875_; 
v___x_6874_ = l___private_Lean_Expr_0__Lean_intMulFn;
v___x_6875_ = l_Lean_mkAppB(v___x_6874_, v_a_6872_, v_b_6873_);
return v___x_6875_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntDiv(lean_object* v_a_6876_, lean_object* v_b_6877_){
_start:
{
lean_object* v___x_6878_; lean_object* v___x_6879_; 
v___x_6878_ = l___private_Lean_Expr_0__Lean_intDivFn;
v___x_6879_ = l_Lean_mkAppB(v___x_6878_, v_a_6876_, v_b_6877_);
return v___x_6879_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntMod(lean_object* v_a_6880_, lean_object* v_b_6881_){
_start:
{
lean_object* v___x_6882_; lean_object* v___x_6883_; 
v___x_6882_ = l___private_Lean_Expr_0__Lean_intModFn;
v___x_6883_ = l_Lean_mkAppB(v___x_6882_, v_a_6880_, v_b_6881_);
return v___x_6883_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntNatCast(lean_object* v_a_6884_){
_start:
{
lean_object* v___x_6885_; lean_object* v___x_6886_; 
v___x_6885_ = l___private_Lean_Expr_0__Lean_intNatCastFn;
v___x_6886_ = l_Lean_Expr_app___override(v___x_6885_, v_a_6884_);
return v___x_6886_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntPowNat(lean_object* v_a_6887_, lean_object* v_b_6888_){
_start:
{
lean_object* v___x_6889_; lean_object* v___x_6890_; 
v___x_6889_ = l___private_Lean_Expr_0__Lean_intPowNatFn;
v___x_6890_ = l_Lean_mkAppB(v___x_6889_, v_a_6887_, v_b_6888_);
return v___x_6890_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLEPred___closed__0(void){
_start:
{
lean_object* v___x_6891_; lean_object* v___x_6892_; lean_object* v___x_6893_; lean_object* v___x_6894_; 
v___x_6891_ = l_Lean_Int_mkInstLE;
v___x_6892_ = l_Lean_Int_mkType;
v___x_6893_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natLEPred___closed__3, &l___private_Lean_Expr_0__Lean_natLEPred___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__3);
v___x_6894_ = l_Lean_mkAppB(v___x_6893_, v___x_6892_, v___x_6891_);
return v___x_6894_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLEPred(void){
_start:
{
lean_object* v___x_6895_; 
v___x_6895_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intLEPred___closed__0, &l___private_Lean_Expr_0__Lean_intLEPred___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intLEPred___closed__0);
return v___x_6895_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntLE(lean_object* v_a_6896_, lean_object* v_b_6897_){
_start:
{
lean_object* v___x_6898_; lean_object* v___x_6899_; 
v___x_6898_ = l___private_Lean_Expr_0__Lean_intLEPred;
v___x_6899_ = l_Lean_mkAppB(v___x_6898_, v_a_6896_, v_b_6897_);
return v___x_6899_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLTPred___closed__3(void){
_start:
{
lean_object* v___x_6905_; lean_object* v___x_6906_; lean_object* v___x_6907_; 
v___x_6905_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6906_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_intLTPred___closed__2));
v___x_6907_ = l_Lean_Expr_const___override(v___x_6906_, v___x_6905_);
return v___x_6907_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLTPred___closed__4(void){
_start:
{
lean_object* v___x_6908_; lean_object* v___x_6909_; lean_object* v___x_6910_; lean_object* v___x_6911_; 
v___x_6908_ = l_Lean_Int_mkInstLT;
v___x_6909_ = l_Lean_Int_mkType;
v___x_6910_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intLTPred___closed__3, &l___private_Lean_Expr_0__Lean_intLTPred___closed__3_once, _init_l___private_Lean_Expr_0__Lean_intLTPred___closed__3);
v___x_6911_ = l_Lean_mkAppB(v___x_6910_, v___x_6909_, v___x_6908_);
return v___x_6911_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLTPred(void){
_start:
{
lean_object* v___x_6912_; 
v___x_6912_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intLTPred___closed__4, &l___private_Lean_Expr_0__Lean_intLTPred___closed__4_once, _init_l___private_Lean_Expr_0__Lean_intLTPred___closed__4);
return v___x_6912_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntLT(lean_object* v_a_6913_, lean_object* v_b_6914_){
_start:
{
lean_object* v___x_6915_; lean_object* v___x_6916_; 
v___x_6915_ = l___private_Lean_Expr_0__Lean_intLTPred;
v___x_6916_ = l_Lean_mkAppB(v___x_6915_, v_a_6913_, v_b_6914_);
return v___x_6916_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intEqPred___closed__0(void){
_start:
{
lean_object* v___x_6917_; lean_object* v___x_6918_; lean_object* v___x_6919_; 
v___x_6917_ = l_Lean_Int_mkType;
v___x_6918_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_6919_ = l_Lean_Expr_app___override(v___x_6918_, v___x_6917_);
return v___x_6919_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intEqPred(void){
_start:
{
lean_object* v___x_6920_; 
v___x_6920_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intEqPred___closed__0, &l___private_Lean_Expr_0__Lean_intEqPred___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intEqPred___closed__0);
return v___x_6920_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntEq(lean_object* v_a_6921_, lean_object* v_b_6922_){
_start:
{
lean_object* v___x_6923_; lean_object* v___x_6924_; 
v___x_6923_ = l___private_Lean_Expr_0__Lean_intEqPred;
v___x_6924_ = l_Lean_mkAppB(v___x_6923_, v_a_6921_, v_b_6922_);
return v___x_6924_;
}
}
static lean_object* _init_l_Lean_mkIntDvd___closed__3(void){
_start:
{
lean_object* v___x_6930_; lean_object* v___x_6931_; lean_object* v___x_6932_; 
v___x_6930_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6931_ = ((lean_object*)(l_Lean_mkIntDvd___closed__2));
v___x_6932_ = l_Lean_Expr_const___override(v___x_6931_, v___x_6930_);
return v___x_6932_;
}
}
static lean_object* _init_l_Lean_mkIntDvd___closed__6(void){
_start:
{
lean_object* v___x_6937_; lean_object* v___x_6938_; lean_object* v___x_6939_; 
v___x_6937_ = lean_box(0);
v___x_6938_ = ((lean_object*)(l_Lean_mkIntDvd___closed__5));
v___x_6939_ = l_Lean_Expr_const___override(v___x_6938_, v___x_6937_);
return v___x_6939_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntDvd(lean_object* v_a_6940_, lean_object* v_b_6941_){
_start:
{
lean_object* v___x_6942_; lean_object* v___x_6943_; lean_object* v___x_6944_; lean_object* v___x_6945_; 
v___x_6942_ = lean_obj_once(&l_Lean_mkIntDvd___closed__3, &l_Lean_mkIntDvd___closed__3_once, _init_l_Lean_mkIntDvd___closed__3);
v___x_6943_ = l_Lean_Int_mkType;
v___x_6944_ = lean_obj_once(&l_Lean_mkIntDvd___closed__6, &l_Lean_mkIntDvd___closed__6_once, _init_l_Lean_mkIntDvd___closed__6);
v___x_6945_ = l_Lean_mkApp4(v___x_6942_, v___x_6943_, v___x_6944_, v_a_6940_, v_b_6941_);
return v___x_6945_;
}
}
static lean_object* _init_l_Lean_mkIntLit___closed__2(void){
_start:
{
lean_object* v___x_6949_; lean_object* v___x_6950_; lean_object* v___x_6951_; 
v___x_6949_ = lean_box(0);
v___x_6950_ = ((lean_object*)(l_Lean_mkIntLit___closed__1));
v___x_6951_ = l_Lean_Expr_const___override(v___x_6950_, v___x_6949_);
return v___x_6951_;
}
}
static lean_object* _init_l_Lean_mkIntLit___closed__3(void){
_start:
{
lean_object* v___x_6952_; lean_object* v___x_6953_; 
v___x_6952_ = lean_unsigned_to_nat(0u);
v___x_6953_ = lean_nat_to_int(v___x_6952_);
return v___x_6953_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntLit(lean_object* v_n_6954_){
_start:
{
lean_object* v___x_6955_; lean_object* v_r_6956_; lean_object* v___x_6957_; lean_object* v___x_6958_; lean_object* v___x_6959_; lean_object* v___x_6960_; lean_object* v_r_6961_; lean_object* v___x_6962_; uint8_t v___x_6963_; 
v___x_6955_ = lean_nat_abs(v_n_6954_);
v_r_6956_ = l_Lean_mkRawNatLit(v___x_6955_);
v___x_6957_ = lean_obj_once(&l_Lean_mkNatLitCore___closed__4, &l_Lean_mkNatLitCore___closed__4_once, _init_l_Lean_mkNatLitCore___closed__4);
v___x_6958_ = l_Lean_Int_mkType;
v___x_6959_ = lean_obj_once(&l_Lean_mkIntLit___closed__2, &l_Lean_mkIntLit___closed__2_once, _init_l_Lean_mkIntLit___closed__2);
lean_inc_ref(v_r_6956_);
v___x_6960_ = l_Lean_Expr_app___override(v___x_6959_, v_r_6956_);
v_r_6961_ = l_Lean_mkApp3(v___x_6957_, v___x_6958_, v_r_6956_, v___x_6960_);
v___x_6962_ = lean_obj_once(&l_Lean_mkIntLit___closed__3, &l_Lean_mkIntLit___closed__3_once, _init_l_Lean_mkIntLit___closed__3);
v___x_6963_ = lean_int_dec_lt(v_n_6954_, v___x_6962_);
if (v___x_6963_ == 0)
{
return v_r_6961_;
}
else
{
lean_object* v___x_6964_; 
v___x_6964_ = l_Lean_mkIntNeg(v_r_6961_);
return v___x_6964_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntLit___boxed(lean_object* v_n_6965_){
_start:
{
lean_object* v_res_6966_; 
v_res_6966_ = l_Lean_mkIntLit(v_n_6965_);
lean_dec(v_n_6965_);
return v_res_6966_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__2(void){
_start:
{
lean_object* v___x_6971_; lean_object* v___x_6972_; 
v___x_6971_ = lean_box(0);
v___x_6972_ = l_Lean_Level_succ___override(v___x_6971_);
return v___x_6972_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__3(void){
_start:
{
lean_object* v___x_6973_; lean_object* v___x_6974_; lean_object* v___x_6975_; 
v___x_6973_ = lean_box(0);
v___x_6974_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__2, &l_Lean_reflBoolTrue___closed__2_once, _init_l_Lean_reflBoolTrue___closed__2);
v___x_6975_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6975_, 0, v___x_6974_);
lean_ctor_set(v___x_6975_, 1, v___x_6973_);
return v___x_6975_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__4(void){
_start:
{
lean_object* v___x_6976_; lean_object* v___x_6977_; lean_object* v___x_6978_; 
v___x_6976_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__3, &l_Lean_reflBoolTrue___closed__3_once, _init_l_Lean_reflBoolTrue___closed__3);
v___x_6977_ = ((lean_object*)(l_Lean_reflBoolTrue___closed__1));
v___x_6978_ = l_Lean_Expr_const___override(v___x_6977_, v___x_6976_);
return v___x_6978_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__6(void){
_start:
{
lean_object* v___x_6981_; lean_object* v___x_6982_; lean_object* v___x_6983_; 
v___x_6981_ = lean_box(0);
v___x_6982_ = ((lean_object*)(l_Lean_reflBoolTrue___closed__5));
v___x_6983_ = l_Lean_Expr_const___override(v___x_6982_, v___x_6981_);
return v___x_6983_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__7(void){
_start:
{
lean_object* v___x_6984_; lean_object* v___x_6985_; lean_object* v___x_6986_; 
v___x_6984_ = lean_box(0);
v___x_6985_ = ((lean_object*)(l_Lean_Expr_isBoolTrue___closed__0));
v___x_6986_ = l_Lean_Expr_const___override(v___x_6985_, v___x_6984_);
return v___x_6986_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__8(void){
_start:
{
lean_object* v___x_6987_; lean_object* v___x_6988_; lean_object* v___x_6989_; lean_object* v___x_6990_; 
v___x_6987_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__7, &l_Lean_reflBoolTrue___closed__7_once, _init_l_Lean_reflBoolTrue___closed__7);
v___x_6988_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__6, &l_Lean_reflBoolTrue___closed__6_once, _init_l_Lean_reflBoolTrue___closed__6);
v___x_6989_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__4, &l_Lean_reflBoolTrue___closed__4_once, _init_l_Lean_reflBoolTrue___closed__4);
v___x_6990_ = l_Lean_mkAppB(v___x_6989_, v___x_6988_, v___x_6987_);
return v___x_6990_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue(void){
_start:
{
lean_object* v___x_6991_; 
v___x_6991_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__8, &l_Lean_reflBoolTrue___closed__8_once, _init_l_Lean_reflBoolTrue___closed__8);
return v___x_6991_;
}
}
static lean_object* _init_l_Lean_reflBoolFalse___closed__0(void){
_start:
{
lean_object* v___x_6992_; lean_object* v___x_6993_; lean_object* v___x_6994_; 
v___x_6992_ = lean_box(0);
v___x_6993_ = ((lean_object*)(l_Lean_Expr_isBoolFalse___closed__2));
v___x_6994_ = l_Lean_Expr_const___override(v___x_6993_, v___x_6992_);
return v___x_6994_;
}
}
static lean_object* _init_l_Lean_reflBoolFalse___closed__1(void){
_start:
{
lean_object* v___x_6995_; lean_object* v___x_6996_; lean_object* v___x_6997_; lean_object* v___x_6998_; 
v___x_6995_ = lean_obj_once(&l_Lean_reflBoolFalse___closed__0, &l_Lean_reflBoolFalse___closed__0_once, _init_l_Lean_reflBoolFalse___closed__0);
v___x_6996_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__6, &l_Lean_reflBoolTrue___closed__6_once, _init_l_Lean_reflBoolTrue___closed__6);
v___x_6997_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__4, &l_Lean_reflBoolTrue___closed__4_once, _init_l_Lean_reflBoolTrue___closed__4);
v___x_6998_ = l_Lean_mkAppB(v___x_6997_, v___x_6996_, v___x_6995_);
return v___x_6998_;
}
}
static lean_object* _init_l_Lean_reflBoolFalse(void){
_start:
{
lean_object* v___x_6999_; 
v___x_6999_ = lean_obj_once(&l_Lean_reflBoolFalse___closed__1, &l_Lean_reflBoolFalse___closed__1_once, _init_l_Lean_reflBoolFalse___closed__1);
return v___x_6999_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolTrue___closed__2(void){
_start:
{
lean_object* v___x_7003_; lean_object* v___x_7004_; lean_object* v___x_7005_; 
v___x_7003_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_7004_ = ((lean_object*)(l_Lean_eagerReflBoolTrue___closed__1));
v___x_7005_ = l_Lean_Expr_const___override(v___x_7004_, v___x_7003_);
return v___x_7005_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolTrue___closed__3(void){
_start:
{
lean_object* v___x_7006_; lean_object* v___x_7007_; lean_object* v___x_7008_; lean_object* v___x_7009_; 
v___x_7006_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__7, &l_Lean_reflBoolTrue___closed__7_once, _init_l_Lean_reflBoolTrue___closed__7);
v___x_7007_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__6, &l_Lean_reflBoolTrue___closed__6_once, _init_l_Lean_reflBoolTrue___closed__6);
v___x_7008_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_7009_ = l_Lean_mkApp3(v___x_7008_, v___x_7007_, v___x_7006_, v___x_7006_);
return v___x_7009_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolTrue___closed__4(void){
_start:
{
lean_object* v___x_7010_; lean_object* v___x_7011_; lean_object* v___x_7012_; lean_object* v___x_7013_; 
v___x_7010_ = l_Lean_reflBoolTrue;
v___x_7011_ = lean_obj_once(&l_Lean_eagerReflBoolTrue___closed__3, &l_Lean_eagerReflBoolTrue___closed__3_once, _init_l_Lean_eagerReflBoolTrue___closed__3);
v___x_7012_ = lean_obj_once(&l_Lean_eagerReflBoolTrue___closed__2, &l_Lean_eagerReflBoolTrue___closed__2_once, _init_l_Lean_eagerReflBoolTrue___closed__2);
v___x_7013_ = l_Lean_mkAppB(v___x_7012_, v___x_7011_, v___x_7010_);
return v___x_7013_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolTrue(void){
_start:
{
lean_object* v___x_7014_; 
v___x_7014_ = lean_obj_once(&l_Lean_eagerReflBoolTrue___closed__4, &l_Lean_eagerReflBoolTrue___closed__4_once, _init_l_Lean_eagerReflBoolTrue___closed__4);
return v___x_7014_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolFalse___closed__0(void){
_start:
{
lean_object* v___x_7015_; lean_object* v___x_7016_; lean_object* v___x_7017_; lean_object* v___x_7018_; 
v___x_7015_ = lean_obj_once(&l_Lean_reflBoolFalse___closed__0, &l_Lean_reflBoolFalse___closed__0_once, _init_l_Lean_reflBoolFalse___closed__0);
v___x_7016_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__6, &l_Lean_reflBoolTrue___closed__6_once, _init_l_Lean_reflBoolTrue___closed__6);
v___x_7017_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_7018_ = l_Lean_mkApp3(v___x_7017_, v___x_7016_, v___x_7015_, v___x_7015_);
return v___x_7018_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolFalse___closed__1(void){
_start:
{
lean_object* v___x_7019_; lean_object* v___x_7020_; lean_object* v___x_7021_; lean_object* v___x_7022_; 
v___x_7019_ = l_Lean_reflBoolFalse;
v___x_7020_ = lean_obj_once(&l_Lean_eagerReflBoolFalse___closed__0, &l_Lean_eagerReflBoolFalse___closed__0_once, _init_l_Lean_eagerReflBoolFalse___closed__0);
v___x_7021_ = lean_obj_once(&l_Lean_eagerReflBoolTrue___closed__2, &l_Lean_eagerReflBoolTrue___closed__2_once, _init_l_Lean_eagerReflBoolTrue___closed__2);
v___x_7022_ = l_Lean_mkAppB(v___x_7021_, v___x_7020_, v___x_7019_);
return v___x_7022_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolFalse(void){
_start:
{
lean_object* v___x_7023_; 
v___x_7023_ = lean_obj_once(&l_Lean_eagerReflBoolFalse___closed__1, &l_Lean_eagerReflBoolFalse___closed__1_once, _init_l_Lean_eagerReflBoolFalse___closed__1);
return v___x_7023_;
}
}
static lean_object* _init_l_Lean_Expr_replaceFn___closed__2(void){
_start:
{
lean_object* v___x_7026_; lean_object* v___x_7027_; lean_object* v___x_7028_; lean_object* v___x_7029_; lean_object* v___x_7030_; lean_object* v___x_7031_; 
v___x_7026_ = ((lean_object*)(l_Lean_Expr_replaceFn___closed__1));
v___x_7027_ = lean_unsigned_to_nat(9u);
v___x_7028_ = lean_unsigned_to_nat(2592u);
v___x_7029_ = ((lean_object*)(l_Lean_Expr_replaceFn___closed__0));
v___x_7030_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_7031_ = l_mkPanicMessageWithDecl(v___x_7030_, v___x_7029_, v___x_7028_, v___x_7027_, v___x_7026_);
return v___x_7031_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFn(lean_object* v_e_7032_, lean_object* v_declName_7033_){
_start:
{
switch(lean_ptr_tag(v_e_7032_))
{
case 5:
{
lean_object* v_fn_7034_; lean_object* v_arg_7035_; lean_object* v___x_7036_; lean_object* v___x_7037_; 
v_fn_7034_ = lean_ctor_get(v_e_7032_, 0);
lean_inc_ref(v_fn_7034_);
v_arg_7035_ = lean_ctor_get(v_e_7032_, 1);
lean_inc_ref(v_arg_7035_);
lean_dec_ref_known(v_e_7032_, 2);
v___x_7036_ = l_Lean_Expr_replaceFn(v_fn_7034_, v_declName_7033_);
v___x_7037_ = l_Lean_Expr_app___override(v___x_7036_, v_arg_7035_);
return v___x_7037_;
}
case 4:
{
lean_object* v_us_7038_; lean_object* v___x_7039_; 
v_us_7038_ = lean_ctor_get(v_e_7032_, 1);
lean_inc(v_us_7038_);
lean_dec_ref_known(v_e_7032_, 2);
v___x_7039_ = l_Lean_Expr_const___override(v_declName_7033_, v_us_7038_);
return v___x_7039_;
}
default: 
{
lean_object* v___x_7040_; lean_object* v___x_7041_; 
lean_dec(v_declName_7033_);
lean_dec_ref(v_e_7032_);
v___x_7040_ = lean_obj_once(&l_Lean_Expr_replaceFn___closed__2, &l_Lean_Expr_replaceFn___closed__2_once, _init_l_Lean_Expr_replaceFn___closed__2);
v___x_7041_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_7040_);
return v___x_7041_;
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
