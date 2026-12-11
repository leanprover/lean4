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
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint64_t lean_string_hash(lean_object*);
uint64_t lean_byte_array_hash(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_KVMap_insert(lean_object*, lean_object*, lean_object*);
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
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_reprPrec(lean_object*, lean_object*);
lean_object* l_Lean_instReprLevel_repr(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_Bool_repr___redArg(uint8_t);
lean_object* l_String_quote(lean_object*);
lean_object* l_ByteArray_quote(lean_object*);
lean_object* l_Lean_instReprKVMap_repr___redArg(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_KVMap_size(lean_object*);
uint8_t l_Lean_KVMap_getBool(lean_object*, lean_object*, uint8_t);
uint64_t lean_uint32_to_uint64(uint32_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFreshId___redArg(lean_object*, lean_object*);
lean_object* l_Lean_KVMap_find(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object*, lean_object*);
lean_object* l_Std_TreeSet_ofList___redArg(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t lean_sarray_dec_eq(lean_object*, lean_object*);
lean_object* l_Std_TreeSet_ofArray___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_KVMap_empty;
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Array_instInhabited___redArg();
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
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs_x27(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs_x27___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppFn___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Expr_getAppArgs___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_getAppArgs___closed__0;
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgs(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getBoundedAppArgsAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppArgs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppRevArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withApp___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withApp(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_getAppFnArgs_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFnArgs(lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "_private.Lean.Expr.0.Lean.Expr.getAppArgsN.loop"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__0 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__0_value;
static const lean_string_object l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "too few arguments at"};
static const lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__1 = (const lean_object*)&l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__1_value;
static lean_once_cell_t l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgsN(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_stripArgsN(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_stripArgsN___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppPrefix(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getAppPrefix___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Expr_traverseApp___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkAppN___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Expr_traverseApp___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Expr_traverseApp___redArg___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyFVar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyFVar___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_containsFVar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_containsFVar___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyMVar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyMVar___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0___boxed(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicitForExposingMVars(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__7(lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v_t_5_) == 0)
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
switch(lean_obj_tag(v_x_51_))
{
case 0:
{
if (lean_obj_tag(v_x_52_) == 0)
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
if (lean_obj_tag(v_x_52_) == 1)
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
default: 
{
if (lean_obj_tag(v_x_52_) == 2)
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
switch(lean_obj_tag(v_x_93_))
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
default: 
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
switch(lean_obj_tag(v_x_167_))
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
default: 
{
lean_object* v_val_172_; uint64_t v___x_173_; 
v_val_172_ = lean_ctor_get(v_x_167_, 0);
v___x_173_ = lean_byte_array_hash(v_val_172_);
return v___x_173_;
}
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
switch(lean_obj_tag(v_x_179_))
{
case 0:
{
if (lean_obj_tag(v_x_180_) == 0)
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
switch(lean_obj_tag(v_x_180_))
{
case 0:
{
uint8_t v___x_185_; 
v___x_185_ = 0;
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
v___x_189_ = 1;
return v___x_189_;
}
}
}
default: 
{
if (lean_obj_tag(v_x_180_) == 2)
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
default: 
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
default: 
{
uint64_t v___x_364_; 
v___x_364_ = 1153ULL;
return v___x_364_;
}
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
if (v_x_369_ == 0)
{
uint8_t v___x_370_; 
v___x_370_ = 1;
return v___x_370_;
}
else
{
uint8_t v___x_371_; 
v___x_371_ = 0;
return v___x_371_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isExplicit___boxed(lean_object* v_x_372_){
_start:
{
uint8_t v_x_28__boxed_373_; uint8_t v_res_374_; lean_object* v_r_375_; 
v_x_28__boxed_373_ = lean_unbox(v_x_372_);
v_res_374_ = l_Lean_BinderInfo_isExplicit(v_x_28__boxed_373_);
v_r_375_ = lean_box(v_res_374_);
return v_r_375_;
}
}
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isInstImplicit(uint8_t v_x_378_){
_start:
{
if (v_x_378_ == 3)
{
uint8_t v___x_379_; 
v___x_379_ = 1;
return v___x_379_;
}
else
{
uint8_t v___x_380_; 
v___x_380_ = 0;
return v___x_380_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isInstImplicit___boxed(lean_object* v_x_381_){
_start:
{
uint8_t v_x_24__boxed_382_; uint8_t v_res_383_; lean_object* v_r_384_; 
v_x_24__boxed_382_ = lean_unbox(v_x_381_);
v_res_383_ = l_Lean_BinderInfo_isInstImplicit(v_x_24__boxed_382_);
v_r_384_ = lean_box(v_res_383_);
return v_r_384_;
}
}
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isImplicit(uint8_t v_x_385_){
_start:
{
if (v_x_385_ == 1)
{
uint8_t v___x_386_; 
v___x_386_ = 1;
return v___x_386_;
}
else
{
uint8_t v___x_387_; 
v___x_387_ = 0;
return v___x_387_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isImplicit___boxed(lean_object* v_x_388_){
_start:
{
uint8_t v_x_24__boxed_389_; uint8_t v_res_390_; lean_object* v_r_391_; 
v_x_24__boxed_389_ = lean_unbox(v_x_388_);
v_res_390_ = l_Lean_BinderInfo_isImplicit(v_x_24__boxed_389_);
v_r_391_ = lean_box(v_res_390_);
return v_r_391_;
}
}
LEAN_EXPORT uint8_t l_Lean_BinderInfo_isStrictImplicit(uint8_t v_x_392_){
_start:
{
if (v_x_392_ == 2)
{
uint8_t v___x_393_; 
v___x_393_ = 1;
return v___x_393_;
}
else
{
uint8_t v___x_394_; 
v___x_394_ = 0;
return v___x_394_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_isStrictImplicit___boxed(lean_object* v_x_395_){
_start:
{
uint8_t v_x_24__boxed_396_; uint8_t v_res_397_; lean_object* v_r_398_; 
v_x_24__boxed_396_ = lean_unbox(v_x_395_);
v_res_397_ = l_Lean_BinderInfo_isStrictImplicit(v_x_24__boxed_396_);
v_r_398_ = lean_box(v_res_397_);
return v_r_398_;
}
}
static lean_object* _init_l_Lean_MData_empty(void){
_start:
{
lean_object* v___x_399_; 
v___x_399_ = lean_box(0);
return v___x_399_;
}
}
static uint64_t _init_l_Lean_instInhabitedData__1___aux__1(void){
_start:
{
uint64_t v___x_400_; 
v___x_400_ = 0ULL;
return v___x_400_;
}
}
static uint64_t _init_l_Lean_instInhabitedData__1(void){
_start:
{
uint64_t v___x_401_; 
v___x_401_ = 0ULL;
return v___x_401_;
}
}
LEAN_EXPORT uint32_t l_Lean_Expr_Data_hash(uint64_t v_c_402_){
_start:
{
uint32_t v___x_403_; 
v___x_403_ = lean_uint64_to_uint32(v_c_402_);
return v___x_403_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hash___boxed(lean_object* v_c_404_){
_start:
{
uint64_t v_c_boxed_405_; uint32_t v_res_406_; lean_object* v_r_407_; 
v_c_boxed_405_ = lean_unbox_uint64(v_c_404_);
lean_dec_ref(v_c_404_);
v_res_406_ = l_Lean_Expr_Data_hash(v_c_boxed_405_);
v_r_407_ = lean_box_uint32(v_res_406_);
return v_r_407_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_Data_approxDepth(uint64_t v_c_410_){
_start:
{
uint64_t v___x_411_; uint64_t v___x_412_; uint64_t v___x_413_; uint64_t v___x_414_; uint8_t v___x_415_; 
v___x_411_ = 32ULL;
v___x_412_ = lean_uint64_shift_right(v_c_410_, v___x_411_);
v___x_413_ = 255ULL;
v___x_414_ = lean_uint64_land(v___x_412_, v___x_413_);
v___x_415_ = lean_uint64_to_uint8(v___x_414_);
return v___x_415_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_approxDepth___boxed(lean_object* v_c_416_){
_start:
{
uint64_t v_c_boxed_417_; uint8_t v_res_418_; lean_object* v_r_419_; 
v_c_boxed_417_ = lean_unbox_uint64(v_c_416_);
lean_dec_ref(v_c_416_);
v_res_418_ = l_Lean_Expr_Data_approxDepth(v_c_boxed_417_);
v_r_419_ = lean_box(v_res_418_);
return v_r_419_;
}
}
LEAN_EXPORT uint32_t l_Lean_Expr_Data_looseBVarRange(uint64_t v_c_420_){
_start:
{
uint64_t v___x_421_; uint64_t v___x_422_; uint32_t v___x_423_; 
v___x_421_ = 44ULL;
v___x_422_ = lean_uint64_shift_right(v_c_420_, v___x_421_);
v___x_423_ = lean_uint64_to_uint32(v___x_422_);
return v___x_423_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_looseBVarRange___boxed(lean_object* v_c_424_){
_start:
{
uint64_t v_c_boxed_425_; uint32_t v_res_426_; lean_object* v_r_427_; 
v_c_boxed_425_ = lean_unbox_uint64(v_c_424_);
lean_dec_ref(v_c_424_);
v_res_426_ = l_Lean_Expr_Data_looseBVarRange(v_c_boxed_425_);
v_r_427_ = lean_box_uint32(v_res_426_);
return v_r_427_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasFVar(uint64_t v_c_428_){
_start:
{
uint64_t v___x_429_; uint64_t v___x_430_; uint64_t v___x_431_; uint64_t v___x_432_; uint8_t v___x_433_; 
v___x_429_ = 40ULL;
v___x_430_ = lean_uint64_shift_right(v_c_428_, v___x_429_);
v___x_431_ = 1ULL;
v___x_432_ = lean_uint64_land(v___x_430_, v___x_431_);
v___x_433_ = lean_uint64_dec_eq(v___x_432_, v___x_431_);
return v___x_433_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasFVar___boxed(lean_object* v_c_434_){
_start:
{
uint64_t v_c_boxed_435_; uint8_t v_res_436_; lean_object* v_r_437_; 
v_c_boxed_435_ = lean_unbox_uint64(v_c_434_);
lean_dec_ref(v_c_434_);
v_res_436_ = l_Lean_Expr_Data_hasFVar(v_c_boxed_435_);
v_r_437_ = lean_box(v_res_436_);
return v_r_437_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasExprMVar(uint64_t v_c_438_){
_start:
{
uint64_t v___x_439_; uint64_t v___x_440_; uint64_t v___x_441_; uint64_t v___x_442_; uint8_t v___x_443_; 
v___x_439_ = 41ULL;
v___x_440_ = lean_uint64_shift_right(v_c_438_, v___x_439_);
v___x_441_ = 1ULL;
v___x_442_ = lean_uint64_land(v___x_440_, v___x_441_);
v___x_443_ = lean_uint64_dec_eq(v___x_442_, v___x_441_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasExprMVar___boxed(lean_object* v_c_444_){
_start:
{
uint64_t v_c_boxed_445_; uint8_t v_res_446_; lean_object* v_r_447_; 
v_c_boxed_445_ = lean_unbox_uint64(v_c_444_);
lean_dec_ref(v_c_444_);
v_res_446_ = l_Lean_Expr_Data_hasExprMVar(v_c_boxed_445_);
v_r_447_ = lean_box(v_res_446_);
return v_r_447_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasLevelMVar(uint64_t v_c_448_){
_start:
{
uint64_t v___x_449_; uint64_t v___x_450_; uint64_t v___x_451_; uint64_t v___x_452_; uint8_t v___x_453_; 
v___x_449_ = 42ULL;
v___x_450_ = lean_uint64_shift_right(v_c_448_, v___x_449_);
v___x_451_ = 1ULL;
v___x_452_ = lean_uint64_land(v___x_450_, v___x_451_);
v___x_453_ = lean_uint64_dec_eq(v___x_452_, v___x_451_);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasLevelMVar___boxed(lean_object* v_c_454_){
_start:
{
uint64_t v_c_boxed_455_; uint8_t v_res_456_; lean_object* v_r_457_; 
v_c_boxed_455_ = lean_unbox_uint64(v_c_454_);
lean_dec_ref(v_c_454_);
v_res_456_ = l_Lean_Expr_Data_hasLevelMVar(v_c_boxed_455_);
v_r_457_ = lean_box(v_res_456_);
return v_r_457_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_Data_hasLevelParam(uint64_t v_c_458_){
_start:
{
uint64_t v___x_459_; uint64_t v___x_460_; uint64_t v___x_461_; uint64_t v___x_462_; uint8_t v___x_463_; 
v___x_459_ = 43ULL;
v___x_460_ = lean_uint64_shift_right(v_c_458_, v___x_459_);
v___x_461_ = 1ULL;
v___x_462_ = lean_uint64_land(v___x_460_, v___x_461_);
v___x_463_ = lean_uint64_dec_eq(v___x_462_, v___x_461_);
return v___x_463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_Data_hasLevelParam___boxed(lean_object* v_c_464_){
_start:
{
uint64_t v_c_boxed_465_; uint8_t v_res_466_; lean_object* v_r_467_; 
v_c_boxed_465_ = lean_unbox_uint64(v_c_464_);
lean_dec_ref(v_c_464_);
v_res_466_ = l_Lean_Expr_Data_hasLevelParam(v_c_boxed_465_);
v_r_467_ = lean_box(v_res_466_);
return v_r_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_BinderInfo_toUInt64___boxed(lean_object* v_a_00___x40___internal___hyg_469_){
_start:
{
uint8_t v_a_00___x40___internal___hyg_1__boxed_470_; uint64_t v_res_471_; lean_object* v_r_472_; 
v_a_00___x40___internal___hyg_1__boxed_470_ = lean_unbox(v_a_00___x40___internal___hyg_469_);
v_res_471_ = lean_uint8_to_uint64(v_a_00___x40___internal___hyg_1__boxed_470_);
v_r_472_ = lean_box_uint64(v_res_471_);
return v_r_472_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkData___boxed(lean_object* v_h_480_, lean_object* v_looseBVarRange_481_, lean_object* v_approxDepth_482_, lean_object* v_hasFVar_483_, lean_object* v_hasExprMVar_484_, lean_object* v_hasLevelMVar_485_, lean_object* v_hasLevelParam_486_){
_start:
{
uint32_t v_h_boxed_487_; uint32_t v_approxDepth_boxed_488_; uint8_t v_hasFVar_boxed_489_; uint8_t v_hasExprMVar_boxed_490_; uint8_t v_hasLevelMVar_boxed_491_; uint8_t v_hasLevelParam_boxed_492_; uint64_t v_res_493_; lean_object* v_r_494_; 
v_h_boxed_487_ = lean_unbox_uint32(v_h_480_);
lean_dec(v_h_480_);
v_approxDepth_boxed_488_ = lean_unbox_uint32(v_approxDepth_482_);
lean_dec(v_approxDepth_482_);
v_hasFVar_boxed_489_ = lean_unbox(v_hasFVar_483_);
v_hasExprMVar_boxed_490_ = lean_unbox(v_hasExprMVar_484_);
v_hasLevelMVar_boxed_491_ = lean_unbox(v_hasLevelMVar_485_);
v_hasLevelParam_boxed_492_ = lean_unbox(v_hasLevelParam_486_);
v_res_493_ = lean_expr_mk_data(v_h_boxed_487_, v_looseBVarRange_481_, v_approxDepth_boxed_488_, v_hasFVar_boxed_489_, v_hasExprMVar_boxed_490_, v_hasLevelMVar_boxed_491_, v_hasLevelParam_boxed_492_);
v_r_494_ = lean_box_uint64(v_res_493_);
return v_r_494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkAppData___boxed(lean_object* v_fData_497_, lean_object* v_aData_498_){
_start:
{
uint64_t v_fData_boxed_499_; uint64_t v_aData_boxed_500_; uint64_t v_res_501_; lean_object* v_r_502_; 
v_fData_boxed_499_ = lean_unbox_uint64(v_fData_497_);
lean_dec_ref(v_fData_497_);
v_aData_boxed_500_ = lean_unbox_uint64(v_aData_498_);
lean_dec_ref(v_aData_498_);
v_res_501_ = lean_expr_mk_app_data(v_fData_boxed_499_, v_aData_boxed_500_);
v_r_502_ = lean_box_uint64(v_res_501_);
return v_r_502_;
}
}
LEAN_EXPORT uint64_t l_Lean_Expr_mkDataForBinder(uint32_t v_h_503_, lean_object* v_looseBVarRange_504_, uint32_t v_approxDepth_505_, uint8_t v_hasFVar_506_, uint8_t v_hasExprMVar_507_, uint8_t v_hasLevelMVar_508_, uint8_t v_hasLevelParam_509_){
_start:
{
uint64_t v___x_510_; 
v___x_510_ = lean_expr_mk_data(v_h_503_, v_looseBVarRange_504_, v_approxDepth_505_, v_hasFVar_506_, v_hasExprMVar_507_, v_hasLevelMVar_508_, v_hasLevelParam_509_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkDataForBinder___boxed(lean_object* v_h_511_, lean_object* v_looseBVarRange_512_, lean_object* v_approxDepth_513_, lean_object* v_hasFVar_514_, lean_object* v_hasExprMVar_515_, lean_object* v_hasLevelMVar_516_, lean_object* v_hasLevelParam_517_){
_start:
{
uint32_t v_h_boxed_518_; uint32_t v_approxDepth_boxed_519_; uint8_t v_hasFVar_boxed_520_; uint8_t v_hasExprMVar_boxed_521_; uint8_t v_hasLevelMVar_boxed_522_; uint8_t v_hasLevelParam_boxed_523_; uint64_t v_res_524_; lean_object* v_r_525_; 
v_h_boxed_518_ = lean_unbox_uint32(v_h_511_);
lean_dec(v_h_511_);
v_approxDepth_boxed_519_ = lean_unbox_uint32(v_approxDepth_513_);
lean_dec(v_approxDepth_513_);
v_hasFVar_boxed_520_ = lean_unbox(v_hasFVar_514_);
v_hasExprMVar_boxed_521_ = lean_unbox(v_hasExprMVar_515_);
v_hasLevelMVar_boxed_522_ = lean_unbox(v_hasLevelMVar_516_);
v_hasLevelParam_boxed_523_ = lean_unbox(v_hasLevelParam_517_);
v_res_524_ = l_Lean_Expr_mkDataForBinder(v_h_boxed_518_, v_looseBVarRange_512_, v_approxDepth_boxed_519_, v_hasFVar_boxed_520_, v_hasExprMVar_boxed_521_, v_hasLevelMVar_boxed_522_, v_hasLevelParam_boxed_523_);
v_r_525_ = lean_box_uint64(v_res_524_);
return v_r_525_;
}
}
LEAN_EXPORT uint64_t l_Lean_Expr_mkDataForLet(uint32_t v_h_526_, lean_object* v_looseBVarRange_527_, uint32_t v_approxDepth_528_, uint8_t v_hasFVar_529_, uint8_t v_hasExprMVar_530_, uint8_t v_hasLevelMVar_531_, uint8_t v_hasLevelParam_532_){
_start:
{
uint64_t v___x_533_; 
v___x_533_ = lean_expr_mk_data(v_h_526_, v_looseBVarRange_527_, v_approxDepth_528_, v_hasFVar_529_, v_hasExprMVar_530_, v_hasLevelMVar_531_, v_hasLevelParam_532_);
return v___x_533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkDataForLet___boxed(lean_object* v_h_534_, lean_object* v_looseBVarRange_535_, lean_object* v_approxDepth_536_, lean_object* v_hasFVar_537_, lean_object* v_hasExprMVar_538_, lean_object* v_hasLevelMVar_539_, lean_object* v_hasLevelParam_540_){
_start:
{
uint32_t v_h_boxed_541_; uint32_t v_approxDepth_boxed_542_; uint8_t v_hasFVar_boxed_543_; uint8_t v_hasExprMVar_boxed_544_; uint8_t v_hasLevelMVar_boxed_545_; uint8_t v_hasLevelParam_boxed_546_; uint64_t v_res_547_; lean_object* v_r_548_; 
v_h_boxed_541_ = lean_unbox_uint32(v_h_534_);
lean_dec(v_h_534_);
v_approxDepth_boxed_542_ = lean_unbox_uint32(v_approxDepth_536_);
lean_dec(v_approxDepth_536_);
v_hasFVar_boxed_543_ = lean_unbox(v_hasFVar_537_);
v_hasExprMVar_boxed_544_ = lean_unbox(v_hasExprMVar_538_);
v_hasLevelMVar_boxed_545_ = lean_unbox(v_hasLevelMVar_539_);
v_hasLevelParam_boxed_546_ = lean_unbox(v_hasLevelParam_540_);
v_res_547_ = l_Lean_Expr_mkDataForLet(v_h_boxed_541_, v_looseBVarRange_535_, v_approxDepth_boxed_542_, v_hasFVar_boxed_543_, v_hasExprMVar_boxed_544_, v_hasLevelMVar_boxed_545_, v_hasLevelParam_boxed_546_);
v_r_548_ = lean_box_uint64(v_res_547_);
return v_r_548_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprData__1___lam__0(uint64_t v_v_557_, lean_object* v_prec_558_){
_start:
{
lean_object* v_r_560_; lean_object* v_r_564_; lean_object* v_r_573_; lean_object* v_r_582_; lean_object* v_r_591_; lean_object* v___x_602_; uint32_t v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v_r_606_; uint32_t v___x_607_; uint32_t v___x_608_; uint8_t v___x_609_; 
v___x_602_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__6));
v___x_603_ = lean_uint64_to_uint32(v_v_557_);
v___x_604_ = lean_uint32_to_nat(v___x_603_);
v___x_605_ = l_Nat_reprFast(v___x_604_);
lean_dec(v___x_604_);
v_r_606_ = lean_string_append(v___x_602_, v___x_605_);
lean_dec_ref(v___x_605_);
v___x_607_ = l_Lean_Expr_Data_looseBVarRange(v_v_557_);
v___x_608_ = 0;
v___x_609_ = lean_uint32_dec_eq(v___x_607_, v___x_608_);
if (v___x_609_ == 0)
{
lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v_r_616_; 
v___x_610_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__7));
v___x_611_ = lean_string_append(v_r_606_, v___x_610_);
v___x_612_ = lean_uint32_to_nat(v___x_607_);
v___x_613_ = l_Nat_reprFast(v___x_612_);
lean_dec(v___x_612_);
v___x_614_ = lean_string_append(v___x_611_, v___x_613_);
lean_dec_ref(v___x_613_);
v___x_615_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__2));
v_r_616_ = lean_string_append(v___x_614_, v___x_615_);
v_r_591_ = v_r_616_;
goto v___jp_590_;
}
else
{
v_r_591_ = v_r_606_;
goto v___jp_590_;
}
v___jp_559_:
{
lean_object* v___x_561_; lean_object* v___x_562_; 
v___x_561_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_561_, 0, v_r_560_);
v___x_562_ = l_Repr_addAppParen(v___x_561_, v_prec_558_);
return v___x_562_;
}
v___jp_563_:
{
uint8_t v___x_565_; 
v___x_565_ = l_Lean_Expr_Data_hasLevelMVar(v_v_557_);
if (v___x_565_ == 0)
{
v_r_560_ = v_r_564_;
goto v___jp_559_;
}
else
{
lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v_r_571_; 
v___x_566_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__0));
v___x_567_ = lean_string_append(v_r_564_, v___x_566_);
v___x_568_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__1));
v___x_569_ = lean_string_append(v___x_567_, v___x_568_);
v___x_570_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__2));
v_r_571_ = lean_string_append(v___x_569_, v___x_570_);
v_r_560_ = v_r_571_;
goto v___jp_559_;
}
}
v___jp_572_:
{
uint8_t v___x_574_; 
v___x_574_ = l_Lean_Expr_Data_hasExprMVar(v_v_557_);
if (v___x_574_ == 0)
{
v_r_564_ = v_r_573_;
goto v___jp_563_;
}
else
{
lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v_r_580_; 
v___x_575_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__3));
v___x_576_ = lean_string_append(v_r_573_, v___x_575_);
v___x_577_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__1));
v___x_578_ = lean_string_append(v___x_576_, v___x_577_);
v___x_579_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__2));
v_r_580_ = lean_string_append(v___x_578_, v___x_579_);
v_r_564_ = v_r_580_;
goto v___jp_563_;
}
}
v___jp_581_:
{
uint8_t v___x_583_; 
v___x_583_ = l_Lean_Expr_Data_hasFVar(v_v_557_);
if (v___x_583_ == 0)
{
v_r_573_ = v_r_582_;
goto v___jp_572_;
}
else
{
lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v_r_589_; 
v___x_584_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__4));
v___x_585_ = lean_string_append(v_r_582_, v___x_584_);
v___x_586_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__1));
v___x_587_ = lean_string_append(v___x_585_, v___x_586_);
v___x_588_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__2));
v_r_589_ = lean_string_append(v___x_587_, v___x_588_);
v_r_573_ = v_r_589_;
goto v___jp_572_;
}
}
v___jp_590_:
{
uint8_t v___x_592_; uint8_t v___x_593_; uint8_t v___x_594_; 
v___x_592_ = l_Lean_Expr_Data_approxDepth(v_v_557_);
v___x_593_ = 0;
v___x_594_ = lean_uint8_dec_eq(v___x_592_, v___x_593_);
if (v___x_594_ == 0)
{
lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v_r_601_; 
v___x_595_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__5));
v___x_596_ = lean_string_append(v_r_591_, v___x_595_);
v___x_597_ = lean_uint8_to_nat(v___x_592_);
v___x_598_ = l_Nat_reprFast(v___x_597_);
v___x_599_ = lean_string_append(v___x_596_, v___x_598_);
lean_dec_ref(v___x_598_);
v___x_600_ = ((lean_object*)(l_Lean_instReprData__1___lam__0___closed__2));
v_r_601_ = lean_string_append(v___x_599_, v___x_600_);
v_r_582_ = v_r_601_;
goto v___jp_581_;
}
else
{
v_r_582_ = v_r_591_;
goto v___jp_581_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprData__1___lam__0___boxed(lean_object* v_v_617_, lean_object* v_prec_618_){
_start:
{
uint64_t v_v_boxed_619_; lean_object* v_res_620_; 
v_v_boxed_619_ = lean_unbox_uint64(v_v_617_);
lean_dec_ref(v_v_617_);
v_res_620_ = l_Lean_instReprData__1___lam__0(v_v_boxed_619_, v_prec_618_);
lean_dec(v_prec_618_);
return v_res_620_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarId_default(void){
_start:
{
lean_object* v___x_623_; 
v___x_623_ = lean_box(0);
return v___x_623_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarId(void){
_start:
{
lean_object* v___x_624_; 
v___x_624_ = lean_box(0);
return v___x_624_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqFVarId_beq(lean_object* v_x_625_, lean_object* v_x_626_){
_start:
{
uint8_t v___x_627_; 
v___x_627_ = lean_name_eq(v_x_625_, v_x_626_);
return v___x_627_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqFVarId_beq___boxed(lean_object* v_x_628_, lean_object* v_x_629_){
_start:
{
uint8_t v_res_630_; lean_object* v_r_631_; 
v_res_630_ = l_Lean_instBEqFVarId_beq(v_x_628_, v_x_629_);
lean_dec(v_x_629_);
lean_dec(v_x_628_);
v_r_631_ = lean_box(v_res_630_);
return v_r_631_;
}
}
LEAN_EXPORT uint64_t l_Lean_instHashableFVarId_hash(lean_object* v_t_634_){
_start:
{
if (lean_obj_tag(v_t_634_) == 0)
{
uint64_t v___x_635_; 
v___x_635_ = 1723ULL;
return v___x_635_;
}
else
{
uint64_t v_hash_636_; 
v_hash_636_ = lean_ctor_get_uint64(v_t_634_, sizeof(void*)*2);
return v_hash_636_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instHashableFVarId_hash___boxed(lean_object* v_t_637_){
_start:
{
uint64_t v_res_638_; lean_object* v_r_639_; 
v_res_638_ = l_Lean_instHashableFVarId_hash(v_t_637_);
lean_dec(v_t_637_);
v_r_639_ = lean_box_uint64(v_res_638_);
return v_r_639_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdSet___aux__1(void){
_start:
{
lean_object* v___x_644_; 
v___x_644_ = lean_box(1);
return v___x_644_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdSet(void){
_start:
{
lean_object* v___x_645_; 
v___x_645_ = lean_box(1);
return v___x_645_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionFVarIdSet___aux__1(void){
_start:
{
lean_object* v___x_646_; 
v___x_646_ = lean_box(1);
return v___x_646_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionFVarIdSet(void){
_start:
{
lean_object* v___x_647_; 
v___x_647_ = lean_box(1);
return v___x_647_;
}
}
LEAN_EXPORT lean_object* l_Lean_instSingletonFVarIdFVarIdSet___aux__1(lean_object* v_e_649_){
_start:
{
lean_object* v___f_650_; lean_object* v___x_651_; uint8_t v___x_652_; 
v___f_650_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_651_ = lean_box(1);
lean_inc(v_e_649_);
v___x_652_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v___f_650_, v_e_649_, v___x_651_);
if (v___x_652_ == 0)
{
lean_object* v___x_653_; lean_object* v___x_654_; 
v___x_653_ = lean_box(0);
v___x_654_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___f_650_, v_e_649_, v___x_653_, v___x_651_);
return v___x_654_;
}
else
{
lean_dec(v_e_649_);
return v___x_651_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(lean_object* v_k_655_, lean_object* v_v_656_, lean_object* v_t_657_){
_start:
{
if (lean_obj_tag(v_t_657_) == 0)
{
lean_object* v_size_658_; lean_object* v_k_659_; lean_object* v_v_660_; lean_object* v_l_661_; lean_object* v_r_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_942_; 
v_size_658_ = lean_ctor_get(v_t_657_, 0);
v_k_659_ = lean_ctor_get(v_t_657_, 1);
v_v_660_ = lean_ctor_get(v_t_657_, 2);
v_l_661_ = lean_ctor_get(v_t_657_, 3);
v_r_662_ = lean_ctor_get(v_t_657_, 4);
v_isSharedCheck_942_ = !lean_is_exclusive(v_t_657_);
if (v_isSharedCheck_942_ == 0)
{
v___x_664_ = v_t_657_;
v_isShared_665_ = v_isSharedCheck_942_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_r_662_);
lean_inc(v_l_661_);
lean_inc(v_v_660_);
lean_inc(v_k_659_);
lean_inc(v_size_658_);
lean_dec(v_t_657_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_942_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
uint8_t v___x_666_; 
v___x_666_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_655_, v_k_659_);
switch(v___x_666_)
{
case 0:
{
lean_object* v_impl_667_; lean_object* v___x_668_; 
lean_dec(v_size_658_);
v_impl_667_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_k_655_, v_v_656_, v_l_661_);
v___x_668_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_662_) == 0)
{
lean_object* v_size_669_; lean_object* v_size_670_; lean_object* v_k_671_; lean_object* v_v_672_; lean_object* v_l_673_; lean_object* v_r_674_; lean_object* v___x_675_; lean_object* v___x_676_; uint8_t v___x_677_; 
v_size_669_ = lean_ctor_get(v_r_662_, 0);
v_size_670_ = lean_ctor_get(v_impl_667_, 0);
v_k_671_ = lean_ctor_get(v_impl_667_, 1);
v_v_672_ = lean_ctor_get(v_impl_667_, 2);
v_l_673_ = lean_ctor_get(v_impl_667_, 3);
v_r_674_ = lean_ctor_get(v_impl_667_, 4);
lean_inc(v_r_674_);
v___x_675_ = lean_unsigned_to_nat(3u);
v___x_676_ = lean_nat_mul(v___x_675_, v_size_669_);
v___x_677_ = lean_nat_dec_lt(v___x_676_, v_size_670_);
lean_dec(v___x_676_);
if (v___x_677_ == 0)
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_681_; 
lean_dec(v_r_674_);
v___x_678_ = lean_nat_add(v___x_668_, v_size_670_);
v___x_679_ = lean_nat_add(v___x_678_, v_size_669_);
lean_dec(v___x_678_);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 3, v_impl_667_);
lean_ctor_set(v___x_664_, 0, v___x_679_);
v___x_681_ = v___x_664_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_682_; 
v_reuseFailAlloc_682_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_682_, 0, v___x_679_);
lean_ctor_set(v_reuseFailAlloc_682_, 1, v_k_659_);
lean_ctor_set(v_reuseFailAlloc_682_, 2, v_v_660_);
lean_ctor_set(v_reuseFailAlloc_682_, 3, v_impl_667_);
lean_ctor_set(v_reuseFailAlloc_682_, 4, v_r_662_);
v___x_681_ = v_reuseFailAlloc_682_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
return v___x_681_;
}
}
else
{
lean_object* v___x_684_; uint8_t v_isShared_685_; uint8_t v_isSharedCheck_748_; 
lean_inc(v_l_673_);
lean_inc(v_v_672_);
lean_inc(v_k_671_);
lean_inc(v_size_670_);
v_isSharedCheck_748_ = !lean_is_exclusive(v_impl_667_);
if (v_isSharedCheck_748_ == 0)
{
lean_object* v_unused_749_; lean_object* v_unused_750_; lean_object* v_unused_751_; lean_object* v_unused_752_; lean_object* v_unused_753_; 
v_unused_749_ = lean_ctor_get(v_impl_667_, 4);
lean_dec(v_unused_749_);
v_unused_750_ = lean_ctor_get(v_impl_667_, 3);
lean_dec(v_unused_750_);
v_unused_751_ = lean_ctor_get(v_impl_667_, 2);
lean_dec(v_unused_751_);
v_unused_752_ = lean_ctor_get(v_impl_667_, 1);
lean_dec(v_unused_752_);
v_unused_753_ = lean_ctor_get(v_impl_667_, 0);
lean_dec(v_unused_753_);
v___x_684_ = v_impl_667_;
v_isShared_685_ = v_isSharedCheck_748_;
goto v_resetjp_683_;
}
else
{
lean_dec(v_impl_667_);
v___x_684_ = lean_box(0);
v_isShared_685_ = v_isSharedCheck_748_;
goto v_resetjp_683_;
}
v_resetjp_683_:
{
lean_object* v_size_686_; lean_object* v_size_687_; lean_object* v_k_688_; lean_object* v_v_689_; lean_object* v_l_690_; lean_object* v_r_691_; lean_object* v___x_692_; lean_object* v___x_693_; uint8_t v___x_694_; 
v_size_686_ = lean_ctor_get(v_l_673_, 0);
v_size_687_ = lean_ctor_get(v_r_674_, 0);
v_k_688_ = lean_ctor_get(v_r_674_, 1);
v_v_689_ = lean_ctor_get(v_r_674_, 2);
v_l_690_ = lean_ctor_get(v_r_674_, 3);
v_r_691_ = lean_ctor_get(v_r_674_, 4);
v___x_692_ = lean_unsigned_to_nat(2u);
v___x_693_ = lean_nat_mul(v___x_692_, v_size_686_);
v___x_694_ = lean_nat_dec_lt(v_size_687_, v___x_693_);
lean_dec(v___x_693_);
if (v___x_694_ == 0)
{
lean_object* v___x_696_; uint8_t v_isShared_697_; uint8_t v_isSharedCheck_723_; 
lean_inc(v_r_691_);
lean_inc(v_l_690_);
lean_inc(v_v_689_);
lean_inc(v_k_688_);
v_isSharedCheck_723_ = !lean_is_exclusive(v_r_674_);
if (v_isSharedCheck_723_ == 0)
{
lean_object* v_unused_724_; lean_object* v_unused_725_; lean_object* v_unused_726_; lean_object* v_unused_727_; lean_object* v_unused_728_; 
v_unused_724_ = lean_ctor_get(v_r_674_, 4);
lean_dec(v_unused_724_);
v_unused_725_ = lean_ctor_get(v_r_674_, 3);
lean_dec(v_unused_725_);
v_unused_726_ = lean_ctor_get(v_r_674_, 2);
lean_dec(v_unused_726_);
v_unused_727_ = lean_ctor_get(v_r_674_, 1);
lean_dec(v_unused_727_);
v_unused_728_ = lean_ctor_get(v_r_674_, 0);
lean_dec(v_unused_728_);
v___x_696_ = v_r_674_;
v_isShared_697_ = v_isSharedCheck_723_;
goto v_resetjp_695_;
}
else
{
lean_dec(v_r_674_);
v___x_696_ = lean_box(0);
v_isShared_697_ = v_isSharedCheck_723_;
goto v_resetjp_695_;
}
v_resetjp_695_:
{
lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___y_701_; lean_object* v___y_702_; lean_object* v___y_703_; lean_object* v___x_711_; lean_object* v___y_713_; 
v___x_698_ = lean_nat_add(v___x_668_, v_size_670_);
lean_dec(v_size_670_);
v___x_699_ = lean_nat_add(v___x_698_, v_size_669_);
lean_dec(v___x_698_);
v___x_711_ = lean_nat_add(v___x_668_, v_size_686_);
if (lean_obj_tag(v_l_690_) == 0)
{
lean_object* v_size_721_; 
v_size_721_ = lean_ctor_get(v_l_690_, 0);
lean_inc(v_size_721_);
v___y_713_ = v_size_721_;
goto v___jp_712_;
}
else
{
lean_object* v___x_722_; 
v___x_722_ = lean_unsigned_to_nat(0u);
v___y_713_ = v___x_722_;
goto v___jp_712_;
}
v___jp_700_:
{
lean_object* v___x_704_; lean_object* v___x_706_; 
v___x_704_ = lean_nat_add(v___y_702_, v___y_703_);
lean_dec(v___y_703_);
lean_dec(v___y_702_);
if (v_isShared_697_ == 0)
{
lean_ctor_set(v___x_696_, 4, v_r_662_);
lean_ctor_set(v___x_696_, 3, v_r_691_);
lean_ctor_set(v___x_696_, 2, v_v_660_);
lean_ctor_set(v___x_696_, 1, v_k_659_);
lean_ctor_set(v___x_696_, 0, v___x_704_);
v___x_706_ = v___x_696_;
goto v_reusejp_705_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v___x_704_);
lean_ctor_set(v_reuseFailAlloc_710_, 1, v_k_659_);
lean_ctor_set(v_reuseFailAlloc_710_, 2, v_v_660_);
lean_ctor_set(v_reuseFailAlloc_710_, 3, v_r_691_);
lean_ctor_set(v_reuseFailAlloc_710_, 4, v_r_662_);
v___x_706_ = v_reuseFailAlloc_710_;
goto v_reusejp_705_;
}
v_reusejp_705_:
{
lean_object* v___x_708_; 
if (v_isShared_685_ == 0)
{
lean_ctor_set(v___x_684_, 4, v___x_706_);
lean_ctor_set(v___x_684_, 3, v___y_701_);
lean_ctor_set(v___x_684_, 2, v_v_689_);
lean_ctor_set(v___x_684_, 1, v_k_688_);
lean_ctor_set(v___x_684_, 0, v___x_699_);
v___x_708_ = v___x_684_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v___x_699_);
lean_ctor_set(v_reuseFailAlloc_709_, 1, v_k_688_);
lean_ctor_set(v_reuseFailAlloc_709_, 2, v_v_689_);
lean_ctor_set(v_reuseFailAlloc_709_, 3, v___y_701_);
lean_ctor_set(v_reuseFailAlloc_709_, 4, v___x_706_);
v___x_708_ = v_reuseFailAlloc_709_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
return v___x_708_;
}
}
}
v___jp_712_:
{
lean_object* v___x_714_; lean_object* v___x_716_; 
v___x_714_ = lean_nat_add(v___x_711_, v___y_713_);
lean_dec(v___y_713_);
lean_dec(v___x_711_);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 4, v_l_690_);
lean_ctor_set(v___x_664_, 3, v_l_673_);
lean_ctor_set(v___x_664_, 2, v_v_672_);
lean_ctor_set(v___x_664_, 1, v_k_671_);
lean_ctor_set(v___x_664_, 0, v___x_714_);
v___x_716_ = v___x_664_;
goto v_reusejp_715_;
}
else
{
lean_object* v_reuseFailAlloc_720_; 
v_reuseFailAlloc_720_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_720_, 0, v___x_714_);
lean_ctor_set(v_reuseFailAlloc_720_, 1, v_k_671_);
lean_ctor_set(v_reuseFailAlloc_720_, 2, v_v_672_);
lean_ctor_set(v_reuseFailAlloc_720_, 3, v_l_673_);
lean_ctor_set(v_reuseFailAlloc_720_, 4, v_l_690_);
v___x_716_ = v_reuseFailAlloc_720_;
goto v_reusejp_715_;
}
v_reusejp_715_:
{
lean_object* v___x_717_; 
v___x_717_ = lean_nat_add(v___x_668_, v_size_669_);
if (lean_obj_tag(v_r_691_) == 0)
{
lean_object* v_size_718_; 
v_size_718_ = lean_ctor_get(v_r_691_, 0);
lean_inc(v_size_718_);
v___y_701_ = v___x_716_;
v___y_702_ = v___x_717_;
v___y_703_ = v_size_718_;
goto v___jp_700_;
}
else
{
lean_object* v___x_719_; 
v___x_719_ = lean_unsigned_to_nat(0u);
v___y_701_ = v___x_716_;
v___y_702_ = v___x_717_;
v___y_703_ = v___x_719_;
goto v___jp_700_;
}
}
}
}
}
else
{
lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_734_; 
lean_del_object(v___x_664_);
v___x_729_ = lean_nat_add(v___x_668_, v_size_670_);
lean_dec(v_size_670_);
v___x_730_ = lean_nat_add(v___x_729_, v_size_669_);
lean_dec(v___x_729_);
v___x_731_ = lean_nat_add(v___x_668_, v_size_669_);
v___x_732_ = lean_nat_add(v___x_731_, v_size_687_);
lean_dec(v___x_731_);
lean_inc_ref(v_r_662_);
if (v_isShared_685_ == 0)
{
lean_ctor_set(v___x_684_, 4, v_r_662_);
lean_ctor_set(v___x_684_, 3, v_r_674_);
lean_ctor_set(v___x_684_, 2, v_v_660_);
lean_ctor_set(v___x_684_, 1, v_k_659_);
lean_ctor_set(v___x_684_, 0, v___x_732_);
v___x_734_ = v___x_684_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v___x_732_);
lean_ctor_set(v_reuseFailAlloc_747_, 1, v_k_659_);
lean_ctor_set(v_reuseFailAlloc_747_, 2, v_v_660_);
lean_ctor_set(v_reuseFailAlloc_747_, 3, v_r_674_);
lean_ctor_set(v_reuseFailAlloc_747_, 4, v_r_662_);
v___x_734_ = v_reuseFailAlloc_747_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
lean_object* v___x_736_; uint8_t v_isShared_737_; uint8_t v_isSharedCheck_741_; 
v_isSharedCheck_741_ = !lean_is_exclusive(v_r_662_);
if (v_isSharedCheck_741_ == 0)
{
lean_object* v_unused_742_; lean_object* v_unused_743_; lean_object* v_unused_744_; lean_object* v_unused_745_; lean_object* v_unused_746_; 
v_unused_742_ = lean_ctor_get(v_r_662_, 4);
lean_dec(v_unused_742_);
v_unused_743_ = lean_ctor_get(v_r_662_, 3);
lean_dec(v_unused_743_);
v_unused_744_ = lean_ctor_get(v_r_662_, 2);
lean_dec(v_unused_744_);
v_unused_745_ = lean_ctor_get(v_r_662_, 1);
lean_dec(v_unused_745_);
v_unused_746_ = lean_ctor_get(v_r_662_, 0);
lean_dec(v_unused_746_);
v___x_736_ = v_r_662_;
v_isShared_737_ = v_isSharedCheck_741_;
goto v_resetjp_735_;
}
else
{
lean_dec(v_r_662_);
v___x_736_ = lean_box(0);
v_isShared_737_ = v_isSharedCheck_741_;
goto v_resetjp_735_;
}
v_resetjp_735_:
{
lean_object* v___x_739_; 
if (v_isShared_737_ == 0)
{
lean_ctor_set(v___x_736_, 4, v___x_734_);
lean_ctor_set(v___x_736_, 3, v_l_673_);
lean_ctor_set(v___x_736_, 2, v_v_672_);
lean_ctor_set(v___x_736_, 1, v_k_671_);
lean_ctor_set(v___x_736_, 0, v___x_730_);
v___x_739_ = v___x_736_;
goto v_reusejp_738_;
}
else
{
lean_object* v_reuseFailAlloc_740_; 
v_reuseFailAlloc_740_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_740_, 0, v___x_730_);
lean_ctor_set(v_reuseFailAlloc_740_, 1, v_k_671_);
lean_ctor_set(v_reuseFailAlloc_740_, 2, v_v_672_);
lean_ctor_set(v_reuseFailAlloc_740_, 3, v_l_673_);
lean_ctor_set(v_reuseFailAlloc_740_, 4, v___x_734_);
v___x_739_ = v_reuseFailAlloc_740_;
goto v_reusejp_738_;
}
v_reusejp_738_:
{
return v___x_739_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_754_; 
v_l_754_ = lean_ctor_get(v_impl_667_, 3);
if (lean_obj_tag(v_l_754_) == 0)
{
lean_object* v_r_755_; lean_object* v_k_756_; lean_object* v_v_757_; lean_object* v___x_759_; uint8_t v_isShared_760_; uint8_t v_isSharedCheck_768_; 
lean_inc_ref(v_l_754_);
v_r_755_ = lean_ctor_get(v_impl_667_, 4);
v_k_756_ = lean_ctor_get(v_impl_667_, 1);
v_v_757_ = lean_ctor_get(v_impl_667_, 2);
v_isSharedCheck_768_ = !lean_is_exclusive(v_impl_667_);
if (v_isSharedCheck_768_ == 0)
{
lean_object* v_unused_769_; lean_object* v_unused_770_; 
v_unused_769_ = lean_ctor_get(v_impl_667_, 3);
lean_dec(v_unused_769_);
v_unused_770_ = lean_ctor_get(v_impl_667_, 0);
lean_dec(v_unused_770_);
v___x_759_ = v_impl_667_;
v_isShared_760_ = v_isSharedCheck_768_;
goto v_resetjp_758_;
}
else
{
lean_inc(v_r_755_);
lean_inc(v_v_757_);
lean_inc(v_k_756_);
lean_dec(v_impl_667_);
v___x_759_ = lean_box(0);
v_isShared_760_ = v_isSharedCheck_768_;
goto v_resetjp_758_;
}
v_resetjp_758_:
{
lean_object* v___x_761_; lean_object* v___x_763_; 
v___x_761_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_755_);
if (v_isShared_760_ == 0)
{
lean_ctor_set(v___x_759_, 3, v_r_755_);
lean_ctor_set(v___x_759_, 2, v_v_660_);
lean_ctor_set(v___x_759_, 1, v_k_659_);
lean_ctor_set(v___x_759_, 0, v___x_668_);
v___x_763_ = v___x_759_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v___x_668_);
lean_ctor_set(v_reuseFailAlloc_767_, 1, v_k_659_);
lean_ctor_set(v_reuseFailAlloc_767_, 2, v_v_660_);
lean_ctor_set(v_reuseFailAlloc_767_, 3, v_r_755_);
lean_ctor_set(v_reuseFailAlloc_767_, 4, v_r_755_);
v___x_763_ = v_reuseFailAlloc_767_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
lean_object* v___x_765_; 
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 4, v___x_763_);
lean_ctor_set(v___x_664_, 3, v_l_754_);
lean_ctor_set(v___x_664_, 2, v_v_757_);
lean_ctor_set(v___x_664_, 1, v_k_756_);
lean_ctor_set(v___x_664_, 0, v___x_761_);
v___x_765_ = v___x_664_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_766_; 
v_reuseFailAlloc_766_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_766_, 0, v___x_761_);
lean_ctor_set(v_reuseFailAlloc_766_, 1, v_k_756_);
lean_ctor_set(v_reuseFailAlloc_766_, 2, v_v_757_);
lean_ctor_set(v_reuseFailAlloc_766_, 3, v_l_754_);
lean_ctor_set(v_reuseFailAlloc_766_, 4, v___x_763_);
v___x_765_ = v_reuseFailAlloc_766_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
return v___x_765_;
}
}
}
}
else
{
lean_object* v_r_771_; 
v_r_771_ = lean_ctor_get(v_impl_667_, 4);
lean_inc(v_r_771_);
if (lean_obj_tag(v_r_771_) == 0)
{
lean_object* v_k_772_; lean_object* v_v_773_; lean_object* v___x_775_; uint8_t v_isShared_776_; uint8_t v_isSharedCheck_796_; 
lean_inc(v_l_754_);
v_k_772_ = lean_ctor_get(v_impl_667_, 1);
v_v_773_ = lean_ctor_get(v_impl_667_, 2);
v_isSharedCheck_796_ = !lean_is_exclusive(v_impl_667_);
if (v_isSharedCheck_796_ == 0)
{
lean_object* v_unused_797_; lean_object* v_unused_798_; lean_object* v_unused_799_; 
v_unused_797_ = lean_ctor_get(v_impl_667_, 4);
lean_dec(v_unused_797_);
v_unused_798_ = lean_ctor_get(v_impl_667_, 3);
lean_dec(v_unused_798_);
v_unused_799_ = lean_ctor_get(v_impl_667_, 0);
lean_dec(v_unused_799_);
v___x_775_ = v_impl_667_;
v_isShared_776_ = v_isSharedCheck_796_;
goto v_resetjp_774_;
}
else
{
lean_inc(v_v_773_);
lean_inc(v_k_772_);
lean_dec(v_impl_667_);
v___x_775_ = lean_box(0);
v_isShared_776_ = v_isSharedCheck_796_;
goto v_resetjp_774_;
}
v_resetjp_774_:
{
lean_object* v_k_777_; lean_object* v_v_778_; lean_object* v___x_780_; uint8_t v_isShared_781_; uint8_t v_isSharedCheck_792_; 
v_k_777_ = lean_ctor_get(v_r_771_, 1);
v_v_778_ = lean_ctor_get(v_r_771_, 2);
v_isSharedCheck_792_ = !lean_is_exclusive(v_r_771_);
if (v_isSharedCheck_792_ == 0)
{
lean_object* v_unused_793_; lean_object* v_unused_794_; lean_object* v_unused_795_; 
v_unused_793_ = lean_ctor_get(v_r_771_, 4);
lean_dec(v_unused_793_);
v_unused_794_ = lean_ctor_get(v_r_771_, 3);
lean_dec(v_unused_794_);
v_unused_795_ = lean_ctor_get(v_r_771_, 0);
lean_dec(v_unused_795_);
v___x_780_ = v_r_771_;
v_isShared_781_ = v_isSharedCheck_792_;
goto v_resetjp_779_;
}
else
{
lean_inc(v_v_778_);
lean_inc(v_k_777_);
lean_dec(v_r_771_);
v___x_780_ = lean_box(0);
v_isShared_781_ = v_isSharedCheck_792_;
goto v_resetjp_779_;
}
v_resetjp_779_:
{
lean_object* v___x_782_; lean_object* v___x_784_; 
v___x_782_ = lean_unsigned_to_nat(3u);
if (v_isShared_781_ == 0)
{
lean_ctor_set(v___x_780_, 4, v_l_754_);
lean_ctor_set(v___x_780_, 3, v_l_754_);
lean_ctor_set(v___x_780_, 2, v_v_773_);
lean_ctor_set(v___x_780_, 1, v_k_772_);
lean_ctor_set(v___x_780_, 0, v___x_668_);
v___x_784_ = v___x_780_;
goto v_reusejp_783_;
}
else
{
lean_object* v_reuseFailAlloc_791_; 
v_reuseFailAlloc_791_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_791_, 0, v___x_668_);
lean_ctor_set(v_reuseFailAlloc_791_, 1, v_k_772_);
lean_ctor_set(v_reuseFailAlloc_791_, 2, v_v_773_);
lean_ctor_set(v_reuseFailAlloc_791_, 3, v_l_754_);
lean_ctor_set(v_reuseFailAlloc_791_, 4, v_l_754_);
v___x_784_ = v_reuseFailAlloc_791_;
goto v_reusejp_783_;
}
v_reusejp_783_:
{
lean_object* v___x_786_; 
if (v_isShared_776_ == 0)
{
lean_ctor_set(v___x_775_, 4, v_l_754_);
lean_ctor_set(v___x_775_, 2, v_v_660_);
lean_ctor_set(v___x_775_, 1, v_k_659_);
lean_ctor_set(v___x_775_, 0, v___x_668_);
v___x_786_ = v___x_775_;
goto v_reusejp_785_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v___x_668_);
lean_ctor_set(v_reuseFailAlloc_790_, 1, v_k_659_);
lean_ctor_set(v_reuseFailAlloc_790_, 2, v_v_660_);
lean_ctor_set(v_reuseFailAlloc_790_, 3, v_l_754_);
lean_ctor_set(v_reuseFailAlloc_790_, 4, v_l_754_);
v___x_786_ = v_reuseFailAlloc_790_;
goto v_reusejp_785_;
}
v_reusejp_785_:
{
lean_object* v___x_788_; 
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 4, v___x_786_);
lean_ctor_set(v___x_664_, 3, v___x_784_);
lean_ctor_set(v___x_664_, 2, v_v_778_);
lean_ctor_set(v___x_664_, 1, v_k_777_);
lean_ctor_set(v___x_664_, 0, v___x_782_);
v___x_788_ = v___x_664_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v___x_782_);
lean_ctor_set(v_reuseFailAlloc_789_, 1, v_k_777_);
lean_ctor_set(v_reuseFailAlloc_789_, 2, v_v_778_);
lean_ctor_set(v_reuseFailAlloc_789_, 3, v___x_784_);
lean_ctor_set(v_reuseFailAlloc_789_, 4, v___x_786_);
v___x_788_ = v_reuseFailAlloc_789_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
return v___x_788_;
}
}
}
}
}
}
else
{
lean_object* v___x_800_; lean_object* v___x_802_; 
v___x_800_ = lean_unsigned_to_nat(2u);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 4, v_r_771_);
lean_ctor_set(v___x_664_, 3, v_impl_667_);
lean_ctor_set(v___x_664_, 0, v___x_800_);
v___x_802_ = v___x_664_;
goto v_reusejp_801_;
}
else
{
lean_object* v_reuseFailAlloc_803_; 
v_reuseFailAlloc_803_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_803_, 0, v___x_800_);
lean_ctor_set(v_reuseFailAlloc_803_, 1, v_k_659_);
lean_ctor_set(v_reuseFailAlloc_803_, 2, v_v_660_);
lean_ctor_set(v_reuseFailAlloc_803_, 3, v_impl_667_);
lean_ctor_set(v_reuseFailAlloc_803_, 4, v_r_771_);
v___x_802_ = v_reuseFailAlloc_803_;
goto v_reusejp_801_;
}
v_reusejp_801_:
{
return v___x_802_;
}
}
}
}
}
case 1:
{
lean_object* v___x_805_; 
lean_dec(v_v_660_);
lean_dec(v_k_659_);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 2, v_v_656_);
lean_ctor_set(v___x_664_, 1, v_k_655_);
v___x_805_ = v___x_664_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v_size_658_);
lean_ctor_set(v_reuseFailAlloc_806_, 1, v_k_655_);
lean_ctor_set(v_reuseFailAlloc_806_, 2, v_v_656_);
lean_ctor_set(v_reuseFailAlloc_806_, 3, v_l_661_);
lean_ctor_set(v_reuseFailAlloc_806_, 4, v_r_662_);
v___x_805_ = v_reuseFailAlloc_806_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
return v___x_805_;
}
}
default: 
{
lean_object* v_impl_807_; lean_object* v___x_808_; 
lean_dec(v_size_658_);
v_impl_807_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_k_655_, v_v_656_, v_r_662_);
v___x_808_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_661_) == 0)
{
lean_object* v_size_809_; lean_object* v_size_810_; lean_object* v_k_811_; lean_object* v_v_812_; lean_object* v_l_813_; lean_object* v_r_814_; lean_object* v___x_815_; lean_object* v___x_816_; uint8_t v___x_817_; 
v_size_809_ = lean_ctor_get(v_l_661_, 0);
v_size_810_ = lean_ctor_get(v_impl_807_, 0);
v_k_811_ = lean_ctor_get(v_impl_807_, 1);
v_v_812_ = lean_ctor_get(v_impl_807_, 2);
v_l_813_ = lean_ctor_get(v_impl_807_, 3);
lean_inc(v_l_813_);
v_r_814_ = lean_ctor_get(v_impl_807_, 4);
v___x_815_ = lean_unsigned_to_nat(3u);
v___x_816_ = lean_nat_mul(v___x_815_, v_size_809_);
v___x_817_ = lean_nat_dec_lt(v___x_816_, v_size_810_);
lean_dec(v___x_816_);
if (v___x_817_ == 0)
{
lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_821_; 
lean_dec(v_l_813_);
v___x_818_ = lean_nat_add(v___x_808_, v_size_809_);
v___x_819_ = lean_nat_add(v___x_818_, v_size_810_);
lean_dec(v___x_818_);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 4, v_impl_807_);
lean_ctor_set(v___x_664_, 0, v___x_819_);
v___x_821_ = v___x_664_;
goto v_reusejp_820_;
}
else
{
lean_object* v_reuseFailAlloc_822_; 
v_reuseFailAlloc_822_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_822_, 0, v___x_819_);
lean_ctor_set(v_reuseFailAlloc_822_, 1, v_k_659_);
lean_ctor_set(v_reuseFailAlloc_822_, 2, v_v_660_);
lean_ctor_set(v_reuseFailAlloc_822_, 3, v_l_661_);
lean_ctor_set(v_reuseFailAlloc_822_, 4, v_impl_807_);
v___x_821_ = v_reuseFailAlloc_822_;
goto v_reusejp_820_;
}
v_reusejp_820_:
{
return v___x_821_;
}
}
else
{
lean_object* v___x_824_; uint8_t v_isShared_825_; uint8_t v_isSharedCheck_886_; 
lean_inc(v_r_814_);
lean_inc(v_v_812_);
lean_inc(v_k_811_);
lean_inc(v_size_810_);
v_isSharedCheck_886_ = !lean_is_exclusive(v_impl_807_);
if (v_isSharedCheck_886_ == 0)
{
lean_object* v_unused_887_; lean_object* v_unused_888_; lean_object* v_unused_889_; lean_object* v_unused_890_; lean_object* v_unused_891_; 
v_unused_887_ = lean_ctor_get(v_impl_807_, 4);
lean_dec(v_unused_887_);
v_unused_888_ = lean_ctor_get(v_impl_807_, 3);
lean_dec(v_unused_888_);
v_unused_889_ = lean_ctor_get(v_impl_807_, 2);
lean_dec(v_unused_889_);
v_unused_890_ = lean_ctor_get(v_impl_807_, 1);
lean_dec(v_unused_890_);
v_unused_891_ = lean_ctor_get(v_impl_807_, 0);
lean_dec(v_unused_891_);
v___x_824_ = v_impl_807_;
v_isShared_825_ = v_isSharedCheck_886_;
goto v_resetjp_823_;
}
else
{
lean_dec(v_impl_807_);
v___x_824_ = lean_box(0);
v_isShared_825_ = v_isSharedCheck_886_;
goto v_resetjp_823_;
}
v_resetjp_823_:
{
lean_object* v_size_826_; lean_object* v_k_827_; lean_object* v_v_828_; lean_object* v_l_829_; lean_object* v_r_830_; lean_object* v_size_831_; lean_object* v___x_832_; lean_object* v___x_833_; uint8_t v___x_834_; 
v_size_826_ = lean_ctor_get(v_l_813_, 0);
v_k_827_ = lean_ctor_get(v_l_813_, 1);
v_v_828_ = lean_ctor_get(v_l_813_, 2);
v_l_829_ = lean_ctor_get(v_l_813_, 3);
v_r_830_ = lean_ctor_get(v_l_813_, 4);
v_size_831_ = lean_ctor_get(v_r_814_, 0);
v___x_832_ = lean_unsigned_to_nat(2u);
v___x_833_ = lean_nat_mul(v___x_832_, v_size_831_);
v___x_834_ = lean_nat_dec_lt(v_size_826_, v___x_833_);
lean_dec(v___x_833_);
if (v___x_834_ == 0)
{
lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_862_; 
lean_inc(v_r_830_);
lean_inc(v_l_829_);
lean_inc(v_v_828_);
lean_inc(v_k_827_);
v_isSharedCheck_862_ = !lean_is_exclusive(v_l_813_);
if (v_isSharedCheck_862_ == 0)
{
lean_object* v_unused_863_; lean_object* v_unused_864_; lean_object* v_unused_865_; lean_object* v_unused_866_; lean_object* v_unused_867_; 
v_unused_863_ = lean_ctor_get(v_l_813_, 4);
lean_dec(v_unused_863_);
v_unused_864_ = lean_ctor_get(v_l_813_, 3);
lean_dec(v_unused_864_);
v_unused_865_ = lean_ctor_get(v_l_813_, 2);
lean_dec(v_unused_865_);
v_unused_866_ = lean_ctor_get(v_l_813_, 1);
lean_dec(v_unused_866_);
v_unused_867_ = lean_ctor_get(v_l_813_, 0);
lean_dec(v_unused_867_);
v___x_836_ = v_l_813_;
v_isShared_837_ = v_isSharedCheck_862_;
goto v_resetjp_835_;
}
else
{
lean_dec(v_l_813_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_862_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___y_841_; lean_object* v___y_842_; lean_object* v___y_843_; lean_object* v___y_852_; 
v___x_838_ = lean_nat_add(v___x_808_, v_size_809_);
v___x_839_ = lean_nat_add(v___x_838_, v_size_810_);
lean_dec(v_size_810_);
if (lean_obj_tag(v_l_829_) == 0)
{
lean_object* v_size_860_; 
v_size_860_ = lean_ctor_get(v_l_829_, 0);
lean_inc(v_size_860_);
v___y_852_ = v_size_860_;
goto v___jp_851_;
}
else
{
lean_object* v___x_861_; 
v___x_861_ = lean_unsigned_to_nat(0u);
v___y_852_ = v___x_861_;
goto v___jp_851_;
}
v___jp_840_:
{
lean_object* v___x_844_; lean_object* v___x_846_; 
v___x_844_ = lean_nat_add(v___y_842_, v___y_843_);
lean_dec(v___y_843_);
lean_dec(v___y_842_);
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 4, v_r_814_);
lean_ctor_set(v___x_836_, 3, v_r_830_);
lean_ctor_set(v___x_836_, 2, v_v_812_);
lean_ctor_set(v___x_836_, 1, v_k_811_);
lean_ctor_set(v___x_836_, 0, v___x_844_);
v___x_846_ = v___x_836_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_850_; 
v_reuseFailAlloc_850_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_850_, 0, v___x_844_);
lean_ctor_set(v_reuseFailAlloc_850_, 1, v_k_811_);
lean_ctor_set(v_reuseFailAlloc_850_, 2, v_v_812_);
lean_ctor_set(v_reuseFailAlloc_850_, 3, v_r_830_);
lean_ctor_set(v_reuseFailAlloc_850_, 4, v_r_814_);
v___x_846_ = v_reuseFailAlloc_850_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
lean_object* v___x_848_; 
if (v_isShared_825_ == 0)
{
lean_ctor_set(v___x_824_, 4, v___x_846_);
lean_ctor_set(v___x_824_, 3, v___y_841_);
lean_ctor_set(v___x_824_, 2, v_v_828_);
lean_ctor_set(v___x_824_, 1, v_k_827_);
lean_ctor_set(v___x_824_, 0, v___x_839_);
v___x_848_ = v___x_824_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_849_; 
v_reuseFailAlloc_849_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_849_, 0, v___x_839_);
lean_ctor_set(v_reuseFailAlloc_849_, 1, v_k_827_);
lean_ctor_set(v_reuseFailAlloc_849_, 2, v_v_828_);
lean_ctor_set(v_reuseFailAlloc_849_, 3, v___y_841_);
lean_ctor_set(v_reuseFailAlloc_849_, 4, v___x_846_);
v___x_848_ = v_reuseFailAlloc_849_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
return v___x_848_;
}
}
}
v___jp_851_:
{
lean_object* v___x_853_; lean_object* v___x_855_; 
v___x_853_ = lean_nat_add(v___x_838_, v___y_852_);
lean_dec(v___y_852_);
lean_dec(v___x_838_);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 4, v_l_829_);
lean_ctor_set(v___x_664_, 0, v___x_853_);
v___x_855_ = v___x_664_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_859_; 
v_reuseFailAlloc_859_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_859_, 0, v___x_853_);
lean_ctor_set(v_reuseFailAlloc_859_, 1, v_k_659_);
lean_ctor_set(v_reuseFailAlloc_859_, 2, v_v_660_);
lean_ctor_set(v_reuseFailAlloc_859_, 3, v_l_661_);
lean_ctor_set(v_reuseFailAlloc_859_, 4, v_l_829_);
v___x_855_ = v_reuseFailAlloc_859_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
lean_object* v___x_856_; 
v___x_856_ = lean_nat_add(v___x_808_, v_size_831_);
if (lean_obj_tag(v_r_830_) == 0)
{
lean_object* v_size_857_; 
v_size_857_ = lean_ctor_get(v_r_830_, 0);
lean_inc(v_size_857_);
v___y_841_ = v___x_855_;
v___y_842_ = v___x_856_;
v___y_843_ = v_size_857_;
goto v___jp_840_;
}
else
{
lean_object* v___x_858_; 
v___x_858_ = lean_unsigned_to_nat(0u);
v___y_841_ = v___x_855_;
v___y_842_ = v___x_856_;
v___y_843_ = v___x_858_;
goto v___jp_840_;
}
}
}
}
}
else
{
lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_872_; 
lean_del_object(v___x_664_);
v___x_868_ = lean_nat_add(v___x_808_, v_size_809_);
v___x_869_ = lean_nat_add(v___x_868_, v_size_810_);
lean_dec(v_size_810_);
v___x_870_ = lean_nat_add(v___x_868_, v_size_826_);
lean_dec(v___x_868_);
lean_inc_ref(v_l_661_);
if (v_isShared_825_ == 0)
{
lean_ctor_set(v___x_824_, 4, v_l_813_);
lean_ctor_set(v___x_824_, 3, v_l_661_);
lean_ctor_set(v___x_824_, 2, v_v_660_);
lean_ctor_set(v___x_824_, 1, v_k_659_);
lean_ctor_set(v___x_824_, 0, v___x_870_);
v___x_872_ = v___x_824_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_885_; 
v_reuseFailAlloc_885_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_885_, 0, v___x_870_);
lean_ctor_set(v_reuseFailAlloc_885_, 1, v_k_659_);
lean_ctor_set(v_reuseFailAlloc_885_, 2, v_v_660_);
lean_ctor_set(v_reuseFailAlloc_885_, 3, v_l_661_);
lean_ctor_set(v_reuseFailAlloc_885_, 4, v_l_813_);
v___x_872_ = v_reuseFailAlloc_885_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
lean_object* v___x_874_; uint8_t v_isShared_875_; uint8_t v_isSharedCheck_879_; 
v_isSharedCheck_879_ = !lean_is_exclusive(v_l_661_);
if (v_isSharedCheck_879_ == 0)
{
lean_object* v_unused_880_; lean_object* v_unused_881_; lean_object* v_unused_882_; lean_object* v_unused_883_; lean_object* v_unused_884_; 
v_unused_880_ = lean_ctor_get(v_l_661_, 4);
lean_dec(v_unused_880_);
v_unused_881_ = lean_ctor_get(v_l_661_, 3);
lean_dec(v_unused_881_);
v_unused_882_ = lean_ctor_get(v_l_661_, 2);
lean_dec(v_unused_882_);
v_unused_883_ = lean_ctor_get(v_l_661_, 1);
lean_dec(v_unused_883_);
v_unused_884_ = lean_ctor_get(v_l_661_, 0);
lean_dec(v_unused_884_);
v___x_874_ = v_l_661_;
v_isShared_875_ = v_isSharedCheck_879_;
goto v_resetjp_873_;
}
else
{
lean_dec(v_l_661_);
v___x_874_ = lean_box(0);
v_isShared_875_ = v_isSharedCheck_879_;
goto v_resetjp_873_;
}
v_resetjp_873_:
{
lean_object* v___x_877_; 
if (v_isShared_875_ == 0)
{
lean_ctor_set(v___x_874_, 4, v_r_814_);
lean_ctor_set(v___x_874_, 3, v___x_872_);
lean_ctor_set(v___x_874_, 2, v_v_812_);
lean_ctor_set(v___x_874_, 1, v_k_811_);
lean_ctor_set(v___x_874_, 0, v___x_869_);
v___x_877_ = v___x_874_;
goto v_reusejp_876_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v___x_869_);
lean_ctor_set(v_reuseFailAlloc_878_, 1, v_k_811_);
lean_ctor_set(v_reuseFailAlloc_878_, 2, v_v_812_);
lean_ctor_set(v_reuseFailAlloc_878_, 3, v___x_872_);
lean_ctor_set(v_reuseFailAlloc_878_, 4, v_r_814_);
v___x_877_ = v_reuseFailAlloc_878_;
goto v_reusejp_876_;
}
v_reusejp_876_:
{
return v___x_877_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_892_; 
v_l_892_ = lean_ctor_get(v_impl_807_, 3);
lean_inc(v_l_892_);
if (lean_obj_tag(v_l_892_) == 0)
{
lean_object* v_r_893_; lean_object* v_k_894_; lean_object* v_v_895_; lean_object* v___x_897_; uint8_t v_isShared_898_; uint8_t v_isSharedCheck_918_; 
v_r_893_ = lean_ctor_get(v_impl_807_, 4);
v_k_894_ = lean_ctor_get(v_impl_807_, 1);
v_v_895_ = lean_ctor_get(v_impl_807_, 2);
v_isSharedCheck_918_ = !lean_is_exclusive(v_impl_807_);
if (v_isSharedCheck_918_ == 0)
{
lean_object* v_unused_919_; lean_object* v_unused_920_; 
v_unused_919_ = lean_ctor_get(v_impl_807_, 3);
lean_dec(v_unused_919_);
v_unused_920_ = lean_ctor_get(v_impl_807_, 0);
lean_dec(v_unused_920_);
v___x_897_ = v_impl_807_;
v_isShared_898_ = v_isSharedCheck_918_;
goto v_resetjp_896_;
}
else
{
lean_inc(v_r_893_);
lean_inc(v_v_895_);
lean_inc(v_k_894_);
lean_dec(v_impl_807_);
v___x_897_ = lean_box(0);
v_isShared_898_ = v_isSharedCheck_918_;
goto v_resetjp_896_;
}
v_resetjp_896_:
{
lean_object* v_k_899_; lean_object* v_v_900_; lean_object* v___x_902_; uint8_t v_isShared_903_; uint8_t v_isSharedCheck_914_; 
v_k_899_ = lean_ctor_get(v_l_892_, 1);
v_v_900_ = lean_ctor_get(v_l_892_, 2);
v_isSharedCheck_914_ = !lean_is_exclusive(v_l_892_);
if (v_isSharedCheck_914_ == 0)
{
lean_object* v_unused_915_; lean_object* v_unused_916_; lean_object* v_unused_917_; 
v_unused_915_ = lean_ctor_get(v_l_892_, 4);
lean_dec(v_unused_915_);
v_unused_916_ = lean_ctor_get(v_l_892_, 3);
lean_dec(v_unused_916_);
v_unused_917_ = lean_ctor_get(v_l_892_, 0);
lean_dec(v_unused_917_);
v___x_902_ = v_l_892_;
v_isShared_903_ = v_isSharedCheck_914_;
goto v_resetjp_901_;
}
else
{
lean_inc(v_v_900_);
lean_inc(v_k_899_);
lean_dec(v_l_892_);
v___x_902_ = lean_box(0);
v_isShared_903_ = v_isSharedCheck_914_;
goto v_resetjp_901_;
}
v_resetjp_901_:
{
lean_object* v___x_904_; lean_object* v___x_906_; 
v___x_904_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_893_, 2);
if (v_isShared_903_ == 0)
{
lean_ctor_set(v___x_902_, 4, v_r_893_);
lean_ctor_set(v___x_902_, 3, v_r_893_);
lean_ctor_set(v___x_902_, 2, v_v_660_);
lean_ctor_set(v___x_902_, 1, v_k_659_);
lean_ctor_set(v___x_902_, 0, v___x_808_);
v___x_906_ = v___x_902_;
goto v_reusejp_905_;
}
else
{
lean_object* v_reuseFailAlloc_913_; 
v_reuseFailAlloc_913_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_913_, 0, v___x_808_);
lean_ctor_set(v_reuseFailAlloc_913_, 1, v_k_659_);
lean_ctor_set(v_reuseFailAlloc_913_, 2, v_v_660_);
lean_ctor_set(v_reuseFailAlloc_913_, 3, v_r_893_);
lean_ctor_set(v_reuseFailAlloc_913_, 4, v_r_893_);
v___x_906_ = v_reuseFailAlloc_913_;
goto v_reusejp_905_;
}
v_reusejp_905_:
{
lean_object* v___x_908_; 
lean_inc(v_r_893_);
if (v_isShared_898_ == 0)
{
lean_ctor_set(v___x_897_, 3, v_r_893_);
lean_ctor_set(v___x_897_, 0, v___x_808_);
v___x_908_ = v___x_897_;
goto v_reusejp_907_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v___x_808_);
lean_ctor_set(v_reuseFailAlloc_912_, 1, v_k_894_);
lean_ctor_set(v_reuseFailAlloc_912_, 2, v_v_895_);
lean_ctor_set(v_reuseFailAlloc_912_, 3, v_r_893_);
lean_ctor_set(v_reuseFailAlloc_912_, 4, v_r_893_);
v___x_908_ = v_reuseFailAlloc_912_;
goto v_reusejp_907_;
}
v_reusejp_907_:
{
lean_object* v___x_910_; 
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 4, v___x_908_);
lean_ctor_set(v___x_664_, 3, v___x_906_);
lean_ctor_set(v___x_664_, 2, v_v_900_);
lean_ctor_set(v___x_664_, 1, v_k_899_);
lean_ctor_set(v___x_664_, 0, v___x_904_);
v___x_910_ = v___x_664_;
goto v_reusejp_909_;
}
else
{
lean_object* v_reuseFailAlloc_911_; 
v_reuseFailAlloc_911_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_911_, 0, v___x_904_);
lean_ctor_set(v_reuseFailAlloc_911_, 1, v_k_899_);
lean_ctor_set(v_reuseFailAlloc_911_, 2, v_v_900_);
lean_ctor_set(v_reuseFailAlloc_911_, 3, v___x_906_);
lean_ctor_set(v_reuseFailAlloc_911_, 4, v___x_908_);
v___x_910_ = v_reuseFailAlloc_911_;
goto v_reusejp_909_;
}
v_reusejp_909_:
{
return v___x_910_;
}
}
}
}
}
}
else
{
lean_object* v_r_921_; 
v_r_921_ = lean_ctor_get(v_impl_807_, 4);
lean_inc(v_r_921_);
if (lean_obj_tag(v_r_921_) == 0)
{
lean_object* v_k_922_; lean_object* v_v_923_; lean_object* v___x_925_; uint8_t v_isShared_926_; uint8_t v_isSharedCheck_934_; 
v_k_922_ = lean_ctor_get(v_impl_807_, 1);
v_v_923_ = lean_ctor_get(v_impl_807_, 2);
v_isSharedCheck_934_ = !lean_is_exclusive(v_impl_807_);
if (v_isSharedCheck_934_ == 0)
{
lean_object* v_unused_935_; lean_object* v_unused_936_; lean_object* v_unused_937_; 
v_unused_935_ = lean_ctor_get(v_impl_807_, 4);
lean_dec(v_unused_935_);
v_unused_936_ = lean_ctor_get(v_impl_807_, 3);
lean_dec(v_unused_936_);
v_unused_937_ = lean_ctor_get(v_impl_807_, 0);
lean_dec(v_unused_937_);
v___x_925_ = v_impl_807_;
v_isShared_926_ = v_isSharedCheck_934_;
goto v_resetjp_924_;
}
else
{
lean_inc(v_v_923_);
lean_inc(v_k_922_);
lean_dec(v_impl_807_);
v___x_925_ = lean_box(0);
v_isShared_926_ = v_isSharedCheck_934_;
goto v_resetjp_924_;
}
v_resetjp_924_:
{
lean_object* v___x_927_; lean_object* v___x_929_; 
v___x_927_ = lean_unsigned_to_nat(3u);
if (v_isShared_926_ == 0)
{
lean_ctor_set(v___x_925_, 4, v_l_892_);
lean_ctor_set(v___x_925_, 2, v_v_660_);
lean_ctor_set(v___x_925_, 1, v_k_659_);
lean_ctor_set(v___x_925_, 0, v___x_808_);
v___x_929_ = v___x_925_;
goto v_reusejp_928_;
}
else
{
lean_object* v_reuseFailAlloc_933_; 
v_reuseFailAlloc_933_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_933_, 0, v___x_808_);
lean_ctor_set(v_reuseFailAlloc_933_, 1, v_k_659_);
lean_ctor_set(v_reuseFailAlloc_933_, 2, v_v_660_);
lean_ctor_set(v_reuseFailAlloc_933_, 3, v_l_892_);
lean_ctor_set(v_reuseFailAlloc_933_, 4, v_l_892_);
v___x_929_ = v_reuseFailAlloc_933_;
goto v_reusejp_928_;
}
v_reusejp_928_:
{
lean_object* v___x_931_; 
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 4, v_r_921_);
lean_ctor_set(v___x_664_, 3, v___x_929_);
lean_ctor_set(v___x_664_, 2, v_v_923_);
lean_ctor_set(v___x_664_, 1, v_k_922_);
lean_ctor_set(v___x_664_, 0, v___x_927_);
v___x_931_ = v___x_664_;
goto v_reusejp_930_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v___x_927_);
lean_ctor_set(v_reuseFailAlloc_932_, 1, v_k_922_);
lean_ctor_set(v_reuseFailAlloc_932_, 2, v_v_923_);
lean_ctor_set(v_reuseFailAlloc_932_, 3, v___x_929_);
lean_ctor_set(v_reuseFailAlloc_932_, 4, v_r_921_);
v___x_931_ = v_reuseFailAlloc_932_;
goto v_reusejp_930_;
}
v_reusejp_930_:
{
return v___x_931_;
}
}
}
}
else
{
lean_object* v___x_938_; lean_object* v___x_940_; 
v___x_938_ = lean_unsigned_to_nat(2u);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 4, v_impl_807_);
lean_ctor_set(v___x_664_, 3, v_r_921_);
lean_ctor_set(v___x_664_, 0, v___x_938_);
v___x_940_ = v___x_664_;
goto v_reusejp_939_;
}
else
{
lean_object* v_reuseFailAlloc_941_; 
v_reuseFailAlloc_941_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_941_, 0, v___x_938_);
lean_ctor_set(v_reuseFailAlloc_941_, 1, v_k_659_);
lean_ctor_set(v_reuseFailAlloc_941_, 2, v_v_660_);
lean_ctor_set(v_reuseFailAlloc_941_, 3, v_r_921_);
lean_ctor_set(v_reuseFailAlloc_941_, 4, v_impl_807_);
v___x_940_ = v_reuseFailAlloc_941_;
goto v_reusejp_939_;
}
v_reusejp_939_:
{
return v___x_940_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_943_; lean_object* v___x_944_; 
v___x_943_ = lean_unsigned_to_nat(1u);
v___x_944_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_944_, 0, v___x_943_);
lean_ctor_set(v___x_944_, 1, v_k_655_);
lean_ctor_set(v___x_944_, 2, v_v_656_);
lean_ctor_set(v___x_944_, 3, v_t_657_);
lean_ctor_set(v___x_944_, 4, v_t_657_);
return v___x_944_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(lean_object* v_k_945_, lean_object* v_t_946_){
_start:
{
if (lean_obj_tag(v_t_946_) == 0)
{
lean_object* v_k_947_; lean_object* v_l_948_; lean_object* v_r_949_; uint8_t v___x_950_; 
v_k_947_ = lean_ctor_get(v_t_946_, 1);
v_l_948_ = lean_ctor_get(v_t_946_, 3);
v_r_949_ = lean_ctor_get(v_t_946_, 4);
v___x_950_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_945_, v_k_947_);
switch(v___x_950_)
{
case 0:
{
v_t_946_ = v_l_948_;
goto _start;
}
case 1:
{
uint8_t v___x_952_; 
v___x_952_ = 1;
return v___x_952_;
}
default: 
{
v_t_946_ = v_r_949_;
goto _start;
}
}
}
else
{
uint8_t v___x_954_; 
v___x_954_ = 0;
return v___x_954_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg___boxed(lean_object* v_k_955_, lean_object* v_t_956_){
_start:
{
uint8_t v_res_957_; lean_object* v_r_958_; 
v_res_957_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(v_k_955_, v_t_956_);
lean_dec(v_t_956_);
lean_dec(v_k_955_);
v_r_958_ = lean_box(v_res_957_);
return v_r_958_;
}
}
LEAN_EXPORT lean_object* l_Lean_instSingletonFVarIdFVarIdSet___lam__0(lean_object* v___y_959_){
_start:
{
lean_object* v___x_960_; uint8_t v___x_961_; 
v___x_960_ = lean_box(1);
v___x_961_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(v___y_959_, v___x_960_);
if (v___x_961_ == 0)
{
lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_962_ = lean_box(0);
v___x_963_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v___y_959_, v___x_962_, v___x_960_);
return v___x_963_;
}
else
{
lean_dec(v___y_959_);
return v___x_960_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0(lean_object* v_00_u03b2_966_, lean_object* v_k_967_, lean_object* v_t_968_){
_start:
{
uint8_t v___x_969_; 
v___x_969_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(v_k_967_, v_t_968_);
return v___x_969_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___boxed(lean_object* v_00_u03b2_970_, lean_object* v_k_971_, lean_object* v_t_972_){
_start:
{
uint8_t v_res_973_; lean_object* v_r_974_; 
v_res_973_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0(v_00_u03b2_970_, v_k_971_, v_t_972_);
lean_dec(v_t_972_);
lean_dec(v_k_971_);
v_r_974_ = lean_box(v_res_973_);
return v_r_974_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1(lean_object* v_00_u03b2_975_, lean_object* v_k_976_, lean_object* v_v_977_, lean_object* v_t_978_, lean_object* v_hl_979_){
_start:
{
lean_object* v___x_980_; 
v___x_980_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_k_976_, v_v_977_, v_t_978_);
return v___x_980_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0(lean_object* v_f_981_, lean_object* v_a_982_, lean_object* v_b_983_, lean_object* v_c_984_){
_start:
{
lean_object* v___x_985_; 
v___x_985_ = lean_apply_2(v_f_981_, v_a_982_, v_c_984_);
return v___x_985_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1(lean_object* v_toPure_986_, lean_object* v_____do__lift_987_){
_start:
{
lean_object* v_a_988_; lean_object* v___x_989_; 
v_a_988_ = lean_ctor_get(v_____do__lift_987_, 0);
lean_inc(v_a_988_);
lean_dec_ref(v_____do__lift_987_);
v___x_989_ = lean_apply_2(v_toPure_986_, lean_box(0), v_a_988_);
return v___x_989_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg(lean_object* v_inst_990_, lean_object* v_m_991_, lean_object* v_init_992_, lean_object* v_f_993_){
_start:
{
lean_object* v_toApplicative_994_; lean_object* v_toBind_995_; lean_object* v_toPure_996_; lean_object* v___f_997_; lean_object* v___x_998_; lean_object* v___f_999_; lean_object* v___x_1000_; 
v_toApplicative_994_ = lean_ctor_get(v_inst_990_, 0);
v_toBind_995_ = lean_ctor_get(v_inst_990_, 1);
lean_inc(v_toBind_995_);
v_toPure_996_ = lean_ctor_get(v_toApplicative_994_, 1);
lean_inc(v_toPure_996_);
v___f_997_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_997_, 0, v_f_993_);
v___x_998_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_990_, v___f_997_, v_init_992_, v_m_991_);
v___f_999_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_999_, 0, v_toPure_996_);
v___x_1000_ = lean_apply_4(v_toBind_995_, lean_box(0), lean_box(0), v___x_998_, v___f_999_);
return v___x_1000_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1(lean_object* v_m_1001_, lean_object* v_inst_1002_, lean_object* v_00_u03b2_1003_, lean_object* v_m_1004_, lean_object* v_init_1005_, lean_object* v_f_1006_){
_start:
{
lean_object* v_toApplicative_1007_; lean_object* v_toBind_1008_; lean_object* v_toPure_1009_; lean_object* v___f_1010_; lean_object* v___x_1011_; lean_object* v___f_1012_; lean_object* v___x_1013_; 
v_toApplicative_1007_ = lean_ctor_get(v_inst_1002_, 0);
v_toBind_1008_ = lean_ctor_get(v_inst_1002_, 1);
lean_inc(v_toBind_1008_);
v_toPure_1009_ = lean_ctor_get(v_toApplicative_1007_, 1);
lean_inc(v_toPure_1009_);
v___f_1010_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1010_, 0, v_f_1006_);
v___x_1011_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1002_, v___f_1010_, v_init_1005_, v_m_1004_);
v___f_1012_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1012_, 0, v_toPure_1009_);
v___x_1013_ = lean_apply_4(v_toBind_1008_, lean_box(0), lean_box(0), v___x_1011_, v___f_1012_);
return v___x_1013_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad___redArg(lean_object* v_inst_1014_){
_start:
{
lean_object* v___x_1015_; 
v___x_1015_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_1015_, 0, lean_box(0));
lean_closure_set(v___x_1015_, 1, v_inst_1014_);
return v___x_1015_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInFVarIdSetFVarIdOfMonad(lean_object* v_m_1016_, lean_object* v_inst_1017_){
_start:
{
lean_object* v___x_1018_; 
v___x_1018_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_1018_, 0, lean_box(0));
lean_closure_set(v___x_1018_, 1, v_inst_1017_);
return v___x_1018_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_insert(lean_object* v_s_1019_, lean_object* v_fvarId_1020_){
_start:
{
uint8_t v___x_1021_; 
v___x_1021_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_instSingletonFVarIdFVarIdSet_spec__0___redArg(v_fvarId_1020_, v_s_1019_);
if (v___x_1021_ == 0)
{
lean_object* v___x_1022_; lean_object* v___x_1023_; 
v___x_1022_ = lean_box(0);
v___x_1023_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1020_, v___x_1022_, v_s_1019_);
return v___x_1023_;
}
else
{
lean_dec(v_fvarId_1020_);
return v_s_1019_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0_spec__0(lean_object* v_init_1024_, lean_object* v_x_1025_){
_start:
{
if (lean_obj_tag(v_x_1025_) == 0)
{
lean_object* v_k_1026_; lean_object* v_l_1027_; lean_object* v_r_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; 
v_k_1026_ = lean_ctor_get(v_x_1025_, 1);
lean_inc(v_k_1026_);
v_l_1027_ = lean_ctor_get(v_x_1025_, 3);
lean_inc(v_l_1027_);
v_r_1028_ = lean_ctor_get(v_x_1025_, 4);
lean_inc(v_r_1028_);
lean_dec_ref_known(v_x_1025_, 5);
v___x_1029_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0_spec__0(v_init_1024_, v_l_1027_);
v___x_1030_ = l_Lean_FVarIdSet_insert(v___x_1029_, v_k_1026_);
v_init_1024_ = v___x_1030_;
v_x_1025_ = v_r_1028_;
goto _start;
}
else
{
return v_init_1024_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_union(lean_object* v_vs_u2081_1032_, lean_object* v_vs_u2082_1033_){
_start:
{
lean_object* v___x_1034_; 
v___x_1034_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0_spec__0(v_vs_u2082_1033_, v_vs_u2081_1032_);
return v___x_1034_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0(lean_object* v_init_1035_, lean_object* v_t_1036_){
_start:
{
lean_object* v___x_1037_; 
v___x_1037_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_FVarIdSet_union_spec__0_spec__0(v_init_1035_, v_t_1036_);
return v___x_1037_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofList(lean_object* v_l_1038_){
_start:
{
lean_object* v___f_1039_; lean_object* v___x_1040_; 
v___f_1039_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_1040_ = l_Std_TreeSet_ofList___redArg(v_l_1038_, v___f_1039_);
return v___x_1040_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofList___boxed(lean_object* v_l_1041_){
_start:
{
lean_object* v_res_1042_; 
v_res_1042_ = l_Lean_FVarIdSet_ofList(v_l_1041_);
lean_dec(v_l_1041_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofArray(lean_object* v_l_1043_){
_start:
{
lean_object* v___f_1044_; lean_object* v___x_1045_; 
v___f_1044_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_1045_ = l_Std_TreeSet_ofArray___redArg(v_l_1043_, v___f_1044_);
return v___x_1045_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdSet_ofArray___boxed(lean_object* v_l_1046_){
_start:
{
lean_object* v_res_1047_; 
v_res_1047_ = l_Lean_FVarIdSet_ofArray(v_l_1046_);
lean_dec_ref(v_l_1046_);
return v_res_1047_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0(void){
_start:
{
lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; 
v___x_1048_ = lean_box(0);
v___x_1049_ = lean_unsigned_to_nat(16u);
v___x_1050_ = lean_mk_array(v___x_1049_, v___x_1048_);
return v___x_1050_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1(void){
_start:
{
lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; 
v___x_1051_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__0);
v___x_1052_ = lean_unsigned_to_nat(0u);
v___x_1053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1053_, 0, v___x_1052_);
lean_ctor_set(v___x_1053_, 1, v___x_1051_);
return v___x_1053_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdHashSet___aux__1(void){
_start:
{
lean_object* v___x_1054_; 
v___x_1054_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1);
return v___x_1054_;
}
}
static lean_object* _init_l_Lean_instInhabitedFVarIdHashSet(void){
_start:
{
lean_object* v___x_1055_; 
v___x_1055_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1);
return v___x_1055_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionFVarIdHashSet___aux__1(void){
_start:
{
lean_object* v___x_1056_; 
v___x_1056_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1);
return v___x_1056_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionFVarIdHashSet(void){
_start:
{
lean_object* v___x_1057_; 
v___x_1057_ = lean_obj_once(&l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1, &l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1_once, _init_l_Lean_instInhabitedFVarIdHashSet___aux__1___closed__1);
return v___x_1057_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdMap_insert___redArg(lean_object* v_s_1058_, lean_object* v_fvarId_1059_, lean_object* v_a_1060_){
_start:
{
lean_object* v___x_1061_; 
v___x_1061_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1059_, v_a_1060_, v_s_1058_);
return v___x_1061_;
}
}
LEAN_EXPORT lean_object* l_Lean_FVarIdMap_insert(lean_object* v_00_u03b1_1062_, lean_object* v_s_1063_, lean_object* v_fvarId_1064_, lean_object* v_a_1065_){
_start:
{
lean_object* v___x_1066_; 
v___x_1066_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1064_, v_a_1065_, v_s_1063_);
return v___x_1066_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___aux__1___redArg(){
_start:
{
lean_object* v___x_1068_; 
v___x_1068_ = lean_box(1);
return v___x_1068_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___aux__1___redArg___boxed(lean_object* v___dummy_1069_){
_start:
{
lean_object* v_res_1070_; 
v_res_1070_ = l_Lean_instEmptyCollectionFVarIdMap___aux__1___redArg();
return v_res_1070_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___aux__1(lean_object* v_00_u03b1_1071_){
_start:
{
lean_object* v___x_1072_; 
v___x_1072_ = lean_box(1);
return v___x_1072_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___redArg(){
_start:
{
lean_object* v___x_1074_; 
v___x_1074_ = lean_box(1);
return v___x_1074_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap___redArg___boxed(lean_object* v___dummy_1075_){
_start:
{
lean_object* v_res_1076_; 
v_res_1076_ = l_Lean_instEmptyCollectionFVarIdMap___redArg();
return v_res_1076_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionFVarIdMap(lean_object* v_00_u03b1_1077_){
_start:
{
lean_object* v___x_1078_; 
v___x_1078_ = lean_box(1);
return v___x_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdMap___redArg(){
_start:
{
lean_object* v___x_1080_; 
v___x_1080_ = lean_box(1);
return v___x_1080_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdMap___redArg___boxed(lean_object* v___dummy_1081_){
_start:
{
lean_object* v_res_1082_; 
v_res_1082_ = l_Lean_instInhabitedFVarIdMap___redArg();
return v_res_1082_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedFVarIdMap(lean_object* v_00_u03b1_1083_){
_start:
{
lean_object* v___x_1084_; 
v___x_1084_ = lean_box(1);
return v___x_1084_;
}
}
static lean_object* _init_l_Lean_instInhabitedMVarId_default(void){
_start:
{
lean_object* v___x_1085_; 
v___x_1085_ = lean_box(0);
return v___x_1085_;
}
}
static lean_object* _init_l_Lean_instInhabitedMVarId(void){
_start:
{
lean_object* v___x_1086_; 
v___x_1086_ = lean_box(0);
return v___x_1086_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqMVarId_beq(lean_object* v_x_1087_, lean_object* v_x_1088_){
_start:
{
uint8_t v___x_1089_; 
v___x_1089_ = lean_name_eq(v_x_1087_, v_x_1088_);
return v___x_1089_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqMVarId_beq___boxed(lean_object* v_x_1090_, lean_object* v_x_1091_){
_start:
{
uint8_t v_res_1092_; lean_object* v_r_1093_; 
v_res_1092_ = l_Lean_instBEqMVarId_beq(v_x_1090_, v_x_1091_);
lean_dec(v_x_1091_);
lean_dec(v_x_1090_);
v_r_1093_ = lean_box(v_res_1092_);
return v_r_1093_;
}
}
LEAN_EXPORT uint64_t l_Lean_instHashableMVarId_hash(lean_object* v_t_1096_){
_start:
{
if (lean_obj_tag(v_t_1096_) == 0)
{
uint64_t v___x_1097_; 
v___x_1097_ = 1723ULL;
return v___x_1097_;
}
else
{
uint64_t v_hash_1098_; 
v_hash_1098_ = lean_ctor_get_uint64(v_t_1096_, sizeof(void*)*2);
return v_hash_1098_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instHashableMVarId_hash___boxed(lean_object* v_t_1099_){
_start:
{
uint64_t v_res_1100_; lean_object* v_r_1101_; 
v_res_1100_ = l_Lean_instHashableMVarId_hash(v_t_1099_);
lean_dec(v_t_1099_);
v_r_1101_ = lean_box_uint64(v_res_1100_);
return v_r_1101_;
}
}
static lean_object* _init_l_Lean_instInhabitedMVarIdSet___aux__1(void){
_start:
{
lean_object* v___x_1105_; 
v___x_1105_ = lean_box(1);
return v___x_1105_;
}
}
static lean_object* _init_l_Lean_instInhabitedMVarIdSet(void){
_start:
{
lean_object* v___x_1106_; 
v___x_1106_ = lean_box(1);
return v___x_1106_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionMVarIdSet___aux__1(void){
_start:
{
lean_object* v___x_1107_; 
v___x_1107_ = lean_box(1);
return v___x_1107_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionMVarIdSet(void){
_start:
{
lean_object* v___x_1108_; 
v___x_1108_ = lean_box(1);
return v___x_1108_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg(lean_object* v_k_1109_, lean_object* v_t_1110_){
_start:
{
if (lean_obj_tag(v_t_1110_) == 0)
{
lean_object* v_k_1111_; lean_object* v_l_1112_; lean_object* v_r_1113_; uint8_t v___x_1114_; 
v_k_1111_ = lean_ctor_get(v_t_1110_, 1);
v_l_1112_ = lean_ctor_get(v_t_1110_, 3);
v_r_1113_ = lean_ctor_get(v_t_1110_, 4);
v___x_1114_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1109_, v_k_1111_);
switch(v___x_1114_)
{
case 0:
{
v_t_1110_ = v_l_1112_;
goto _start;
}
case 1:
{
uint8_t v___x_1116_; 
v___x_1116_ = 1;
return v___x_1116_;
}
default: 
{
v_t_1110_ = v_r_1113_;
goto _start;
}
}
}
else
{
uint8_t v___x_1118_; 
v___x_1118_ = 0;
return v___x_1118_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg___boxed(lean_object* v_k_1119_, lean_object* v_t_1120_){
_start:
{
uint8_t v_res_1121_; lean_object* v_r_1122_; 
v_res_1121_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg(v_k_1119_, v_t_1120_);
lean_dec(v_t_1120_);
lean_dec(v_k_1119_);
v_r_1122_ = lean_box(v_res_1121_);
return v_r_1122_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(lean_object* v_k_1123_, lean_object* v_v_1124_, lean_object* v_t_1125_){
_start:
{
if (lean_obj_tag(v_t_1125_) == 0)
{
lean_object* v_size_1126_; lean_object* v_k_1127_; lean_object* v_v_1128_; lean_object* v_l_1129_; lean_object* v_r_1130_; lean_object* v___x_1132_; uint8_t v_isShared_1133_; uint8_t v_isSharedCheck_1410_; 
v_size_1126_ = lean_ctor_get(v_t_1125_, 0);
v_k_1127_ = lean_ctor_get(v_t_1125_, 1);
v_v_1128_ = lean_ctor_get(v_t_1125_, 2);
v_l_1129_ = lean_ctor_get(v_t_1125_, 3);
v_r_1130_ = lean_ctor_get(v_t_1125_, 4);
v_isSharedCheck_1410_ = !lean_is_exclusive(v_t_1125_);
if (v_isSharedCheck_1410_ == 0)
{
v___x_1132_ = v_t_1125_;
v_isShared_1133_ = v_isSharedCheck_1410_;
goto v_resetjp_1131_;
}
else
{
lean_inc(v_r_1130_);
lean_inc(v_l_1129_);
lean_inc(v_v_1128_);
lean_inc(v_k_1127_);
lean_inc(v_size_1126_);
lean_dec(v_t_1125_);
v___x_1132_ = lean_box(0);
v_isShared_1133_ = v_isSharedCheck_1410_;
goto v_resetjp_1131_;
}
v_resetjp_1131_:
{
uint8_t v___x_1134_; 
v___x_1134_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1123_, v_k_1127_);
switch(v___x_1134_)
{
case 0:
{
lean_object* v_impl_1135_; lean_object* v___x_1136_; 
lean_dec(v_size_1126_);
v_impl_1135_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_k_1123_, v_v_1124_, v_l_1129_);
v___x_1136_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_1130_) == 0)
{
lean_object* v_size_1137_; lean_object* v_size_1138_; lean_object* v_k_1139_; lean_object* v_v_1140_; lean_object* v_l_1141_; lean_object* v_r_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; uint8_t v___x_1145_; 
v_size_1137_ = lean_ctor_get(v_r_1130_, 0);
v_size_1138_ = lean_ctor_get(v_impl_1135_, 0);
v_k_1139_ = lean_ctor_get(v_impl_1135_, 1);
v_v_1140_ = lean_ctor_get(v_impl_1135_, 2);
v_l_1141_ = lean_ctor_get(v_impl_1135_, 3);
v_r_1142_ = lean_ctor_get(v_impl_1135_, 4);
lean_inc(v_r_1142_);
v___x_1143_ = lean_unsigned_to_nat(3u);
v___x_1144_ = lean_nat_mul(v___x_1143_, v_size_1137_);
v___x_1145_ = lean_nat_dec_lt(v___x_1144_, v_size_1138_);
lean_dec(v___x_1144_);
if (v___x_1145_ == 0)
{
lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1149_; 
lean_dec(v_r_1142_);
v___x_1146_ = lean_nat_add(v___x_1136_, v_size_1138_);
v___x_1147_ = lean_nat_add(v___x_1146_, v_size_1137_);
lean_dec(v___x_1146_);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 3, v_impl_1135_);
lean_ctor_set(v___x_1132_, 0, v___x_1147_);
v___x_1149_ = v___x_1132_;
goto v_reusejp_1148_;
}
else
{
lean_object* v_reuseFailAlloc_1150_; 
v_reuseFailAlloc_1150_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1150_, 0, v___x_1147_);
lean_ctor_set(v_reuseFailAlloc_1150_, 1, v_k_1127_);
lean_ctor_set(v_reuseFailAlloc_1150_, 2, v_v_1128_);
lean_ctor_set(v_reuseFailAlloc_1150_, 3, v_impl_1135_);
lean_ctor_set(v_reuseFailAlloc_1150_, 4, v_r_1130_);
v___x_1149_ = v_reuseFailAlloc_1150_;
goto v_reusejp_1148_;
}
v_reusejp_1148_:
{
return v___x_1149_;
}
}
else
{
lean_object* v___x_1152_; uint8_t v_isShared_1153_; uint8_t v_isSharedCheck_1216_; 
lean_inc(v_l_1141_);
lean_inc(v_v_1140_);
lean_inc(v_k_1139_);
lean_inc(v_size_1138_);
v_isSharedCheck_1216_ = !lean_is_exclusive(v_impl_1135_);
if (v_isSharedCheck_1216_ == 0)
{
lean_object* v_unused_1217_; lean_object* v_unused_1218_; lean_object* v_unused_1219_; lean_object* v_unused_1220_; lean_object* v_unused_1221_; 
v_unused_1217_ = lean_ctor_get(v_impl_1135_, 4);
lean_dec(v_unused_1217_);
v_unused_1218_ = lean_ctor_get(v_impl_1135_, 3);
lean_dec(v_unused_1218_);
v_unused_1219_ = lean_ctor_get(v_impl_1135_, 2);
lean_dec(v_unused_1219_);
v_unused_1220_ = lean_ctor_get(v_impl_1135_, 1);
lean_dec(v_unused_1220_);
v_unused_1221_ = lean_ctor_get(v_impl_1135_, 0);
lean_dec(v_unused_1221_);
v___x_1152_ = v_impl_1135_;
v_isShared_1153_ = v_isSharedCheck_1216_;
goto v_resetjp_1151_;
}
else
{
lean_dec(v_impl_1135_);
v___x_1152_ = lean_box(0);
v_isShared_1153_ = v_isSharedCheck_1216_;
goto v_resetjp_1151_;
}
v_resetjp_1151_:
{
lean_object* v_size_1154_; lean_object* v_size_1155_; lean_object* v_k_1156_; lean_object* v_v_1157_; lean_object* v_l_1158_; lean_object* v_r_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; uint8_t v___x_1162_; 
v_size_1154_ = lean_ctor_get(v_l_1141_, 0);
v_size_1155_ = lean_ctor_get(v_r_1142_, 0);
v_k_1156_ = lean_ctor_get(v_r_1142_, 1);
v_v_1157_ = lean_ctor_get(v_r_1142_, 2);
v_l_1158_ = lean_ctor_get(v_r_1142_, 3);
v_r_1159_ = lean_ctor_get(v_r_1142_, 4);
v___x_1160_ = lean_unsigned_to_nat(2u);
v___x_1161_ = lean_nat_mul(v___x_1160_, v_size_1154_);
v___x_1162_ = lean_nat_dec_lt(v_size_1155_, v___x_1161_);
lean_dec(v___x_1161_);
if (v___x_1162_ == 0)
{
lean_object* v___x_1164_; uint8_t v_isShared_1165_; uint8_t v_isSharedCheck_1191_; 
lean_inc(v_r_1159_);
lean_inc(v_l_1158_);
lean_inc(v_v_1157_);
lean_inc(v_k_1156_);
v_isSharedCheck_1191_ = !lean_is_exclusive(v_r_1142_);
if (v_isSharedCheck_1191_ == 0)
{
lean_object* v_unused_1192_; lean_object* v_unused_1193_; lean_object* v_unused_1194_; lean_object* v_unused_1195_; lean_object* v_unused_1196_; 
v_unused_1192_ = lean_ctor_get(v_r_1142_, 4);
lean_dec(v_unused_1192_);
v_unused_1193_ = lean_ctor_get(v_r_1142_, 3);
lean_dec(v_unused_1193_);
v_unused_1194_ = lean_ctor_get(v_r_1142_, 2);
lean_dec(v_unused_1194_);
v_unused_1195_ = lean_ctor_get(v_r_1142_, 1);
lean_dec(v_unused_1195_);
v_unused_1196_ = lean_ctor_get(v_r_1142_, 0);
lean_dec(v_unused_1196_);
v___x_1164_ = v_r_1142_;
v_isShared_1165_ = v_isSharedCheck_1191_;
goto v_resetjp_1163_;
}
else
{
lean_dec(v_r_1142_);
v___x_1164_ = lean_box(0);
v_isShared_1165_ = v_isSharedCheck_1191_;
goto v_resetjp_1163_;
}
v_resetjp_1163_:
{
lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___y_1169_; lean_object* v___y_1170_; lean_object* v___y_1171_; lean_object* v___x_1179_; lean_object* v___y_1181_; 
v___x_1166_ = lean_nat_add(v___x_1136_, v_size_1138_);
lean_dec(v_size_1138_);
v___x_1167_ = lean_nat_add(v___x_1166_, v_size_1137_);
lean_dec(v___x_1166_);
v___x_1179_ = lean_nat_add(v___x_1136_, v_size_1154_);
if (lean_obj_tag(v_l_1158_) == 0)
{
lean_object* v_size_1189_; 
v_size_1189_ = lean_ctor_get(v_l_1158_, 0);
lean_inc(v_size_1189_);
v___y_1181_ = v_size_1189_;
goto v___jp_1180_;
}
else
{
lean_object* v___x_1190_; 
v___x_1190_ = lean_unsigned_to_nat(0u);
v___y_1181_ = v___x_1190_;
goto v___jp_1180_;
}
v___jp_1168_:
{
lean_object* v___x_1172_; lean_object* v___x_1174_; 
v___x_1172_ = lean_nat_add(v___y_1170_, v___y_1171_);
lean_dec(v___y_1171_);
lean_dec(v___y_1170_);
if (v_isShared_1165_ == 0)
{
lean_ctor_set(v___x_1164_, 4, v_r_1130_);
lean_ctor_set(v___x_1164_, 3, v_r_1159_);
lean_ctor_set(v___x_1164_, 2, v_v_1128_);
lean_ctor_set(v___x_1164_, 1, v_k_1127_);
lean_ctor_set(v___x_1164_, 0, v___x_1172_);
v___x_1174_ = v___x_1164_;
goto v_reusejp_1173_;
}
else
{
lean_object* v_reuseFailAlloc_1178_; 
v_reuseFailAlloc_1178_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1178_, 0, v___x_1172_);
lean_ctor_set(v_reuseFailAlloc_1178_, 1, v_k_1127_);
lean_ctor_set(v_reuseFailAlloc_1178_, 2, v_v_1128_);
lean_ctor_set(v_reuseFailAlloc_1178_, 3, v_r_1159_);
lean_ctor_set(v_reuseFailAlloc_1178_, 4, v_r_1130_);
v___x_1174_ = v_reuseFailAlloc_1178_;
goto v_reusejp_1173_;
}
v_reusejp_1173_:
{
lean_object* v___x_1176_; 
if (v_isShared_1153_ == 0)
{
lean_ctor_set(v___x_1152_, 4, v___x_1174_);
lean_ctor_set(v___x_1152_, 3, v___y_1169_);
lean_ctor_set(v___x_1152_, 2, v_v_1157_);
lean_ctor_set(v___x_1152_, 1, v_k_1156_);
lean_ctor_set(v___x_1152_, 0, v___x_1167_);
v___x_1176_ = v___x_1152_;
goto v_reusejp_1175_;
}
else
{
lean_object* v_reuseFailAlloc_1177_; 
v_reuseFailAlloc_1177_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1177_, 0, v___x_1167_);
lean_ctor_set(v_reuseFailAlloc_1177_, 1, v_k_1156_);
lean_ctor_set(v_reuseFailAlloc_1177_, 2, v_v_1157_);
lean_ctor_set(v_reuseFailAlloc_1177_, 3, v___y_1169_);
lean_ctor_set(v_reuseFailAlloc_1177_, 4, v___x_1174_);
v___x_1176_ = v_reuseFailAlloc_1177_;
goto v_reusejp_1175_;
}
v_reusejp_1175_:
{
return v___x_1176_;
}
}
}
v___jp_1180_:
{
lean_object* v___x_1182_; lean_object* v___x_1184_; 
v___x_1182_ = lean_nat_add(v___x_1179_, v___y_1181_);
lean_dec(v___y_1181_);
lean_dec(v___x_1179_);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 4, v_l_1158_);
lean_ctor_set(v___x_1132_, 3, v_l_1141_);
lean_ctor_set(v___x_1132_, 2, v_v_1140_);
lean_ctor_set(v___x_1132_, 1, v_k_1139_);
lean_ctor_set(v___x_1132_, 0, v___x_1182_);
v___x_1184_ = v___x_1132_;
goto v_reusejp_1183_;
}
else
{
lean_object* v_reuseFailAlloc_1188_; 
v_reuseFailAlloc_1188_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1188_, 0, v___x_1182_);
lean_ctor_set(v_reuseFailAlloc_1188_, 1, v_k_1139_);
lean_ctor_set(v_reuseFailAlloc_1188_, 2, v_v_1140_);
lean_ctor_set(v_reuseFailAlloc_1188_, 3, v_l_1141_);
lean_ctor_set(v_reuseFailAlloc_1188_, 4, v_l_1158_);
v___x_1184_ = v_reuseFailAlloc_1188_;
goto v_reusejp_1183_;
}
v_reusejp_1183_:
{
lean_object* v___x_1185_; 
v___x_1185_ = lean_nat_add(v___x_1136_, v_size_1137_);
if (lean_obj_tag(v_r_1159_) == 0)
{
lean_object* v_size_1186_; 
v_size_1186_ = lean_ctor_get(v_r_1159_, 0);
lean_inc(v_size_1186_);
v___y_1169_ = v___x_1184_;
v___y_1170_ = v___x_1185_;
v___y_1171_ = v_size_1186_;
goto v___jp_1168_;
}
else
{
lean_object* v___x_1187_; 
v___x_1187_ = lean_unsigned_to_nat(0u);
v___y_1169_ = v___x_1184_;
v___y_1170_ = v___x_1185_;
v___y_1171_ = v___x_1187_;
goto v___jp_1168_;
}
}
}
}
}
else
{
lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1202_; 
lean_del_object(v___x_1132_);
v___x_1197_ = lean_nat_add(v___x_1136_, v_size_1138_);
lean_dec(v_size_1138_);
v___x_1198_ = lean_nat_add(v___x_1197_, v_size_1137_);
lean_dec(v___x_1197_);
v___x_1199_ = lean_nat_add(v___x_1136_, v_size_1137_);
v___x_1200_ = lean_nat_add(v___x_1199_, v_size_1155_);
lean_dec(v___x_1199_);
lean_inc_ref(v_r_1130_);
if (v_isShared_1153_ == 0)
{
lean_ctor_set(v___x_1152_, 4, v_r_1130_);
lean_ctor_set(v___x_1152_, 3, v_r_1142_);
lean_ctor_set(v___x_1152_, 2, v_v_1128_);
lean_ctor_set(v___x_1152_, 1, v_k_1127_);
lean_ctor_set(v___x_1152_, 0, v___x_1200_);
v___x_1202_ = v___x_1152_;
goto v_reusejp_1201_;
}
else
{
lean_object* v_reuseFailAlloc_1215_; 
v_reuseFailAlloc_1215_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1215_, 0, v___x_1200_);
lean_ctor_set(v_reuseFailAlloc_1215_, 1, v_k_1127_);
lean_ctor_set(v_reuseFailAlloc_1215_, 2, v_v_1128_);
lean_ctor_set(v_reuseFailAlloc_1215_, 3, v_r_1142_);
lean_ctor_set(v_reuseFailAlloc_1215_, 4, v_r_1130_);
v___x_1202_ = v_reuseFailAlloc_1215_;
goto v_reusejp_1201_;
}
v_reusejp_1201_:
{
lean_object* v___x_1204_; uint8_t v_isShared_1205_; uint8_t v_isSharedCheck_1209_; 
v_isSharedCheck_1209_ = !lean_is_exclusive(v_r_1130_);
if (v_isSharedCheck_1209_ == 0)
{
lean_object* v_unused_1210_; lean_object* v_unused_1211_; lean_object* v_unused_1212_; lean_object* v_unused_1213_; lean_object* v_unused_1214_; 
v_unused_1210_ = lean_ctor_get(v_r_1130_, 4);
lean_dec(v_unused_1210_);
v_unused_1211_ = lean_ctor_get(v_r_1130_, 3);
lean_dec(v_unused_1211_);
v_unused_1212_ = lean_ctor_get(v_r_1130_, 2);
lean_dec(v_unused_1212_);
v_unused_1213_ = lean_ctor_get(v_r_1130_, 1);
lean_dec(v_unused_1213_);
v_unused_1214_ = lean_ctor_get(v_r_1130_, 0);
lean_dec(v_unused_1214_);
v___x_1204_ = v_r_1130_;
v_isShared_1205_ = v_isSharedCheck_1209_;
goto v_resetjp_1203_;
}
else
{
lean_dec(v_r_1130_);
v___x_1204_ = lean_box(0);
v_isShared_1205_ = v_isSharedCheck_1209_;
goto v_resetjp_1203_;
}
v_resetjp_1203_:
{
lean_object* v___x_1207_; 
if (v_isShared_1205_ == 0)
{
lean_ctor_set(v___x_1204_, 4, v___x_1202_);
lean_ctor_set(v___x_1204_, 3, v_l_1141_);
lean_ctor_set(v___x_1204_, 2, v_v_1140_);
lean_ctor_set(v___x_1204_, 1, v_k_1139_);
lean_ctor_set(v___x_1204_, 0, v___x_1198_);
v___x_1207_ = v___x_1204_;
goto v_reusejp_1206_;
}
else
{
lean_object* v_reuseFailAlloc_1208_; 
v_reuseFailAlloc_1208_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1208_, 0, v___x_1198_);
lean_ctor_set(v_reuseFailAlloc_1208_, 1, v_k_1139_);
lean_ctor_set(v_reuseFailAlloc_1208_, 2, v_v_1140_);
lean_ctor_set(v_reuseFailAlloc_1208_, 3, v_l_1141_);
lean_ctor_set(v_reuseFailAlloc_1208_, 4, v___x_1202_);
v___x_1207_ = v_reuseFailAlloc_1208_;
goto v_reusejp_1206_;
}
v_reusejp_1206_:
{
return v___x_1207_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_1222_; 
v_l_1222_ = lean_ctor_get(v_impl_1135_, 3);
if (lean_obj_tag(v_l_1222_) == 0)
{
lean_object* v_r_1223_; lean_object* v_k_1224_; lean_object* v_v_1225_; lean_object* v___x_1227_; uint8_t v_isShared_1228_; uint8_t v_isSharedCheck_1236_; 
lean_inc_ref(v_l_1222_);
v_r_1223_ = lean_ctor_get(v_impl_1135_, 4);
v_k_1224_ = lean_ctor_get(v_impl_1135_, 1);
v_v_1225_ = lean_ctor_get(v_impl_1135_, 2);
v_isSharedCheck_1236_ = !lean_is_exclusive(v_impl_1135_);
if (v_isSharedCheck_1236_ == 0)
{
lean_object* v_unused_1237_; lean_object* v_unused_1238_; 
v_unused_1237_ = lean_ctor_get(v_impl_1135_, 3);
lean_dec(v_unused_1237_);
v_unused_1238_ = lean_ctor_get(v_impl_1135_, 0);
lean_dec(v_unused_1238_);
v___x_1227_ = v_impl_1135_;
v_isShared_1228_ = v_isSharedCheck_1236_;
goto v_resetjp_1226_;
}
else
{
lean_inc(v_r_1223_);
lean_inc(v_v_1225_);
lean_inc(v_k_1224_);
lean_dec(v_impl_1135_);
v___x_1227_ = lean_box(0);
v_isShared_1228_ = v_isSharedCheck_1236_;
goto v_resetjp_1226_;
}
v_resetjp_1226_:
{
lean_object* v___x_1229_; lean_object* v___x_1231_; 
v___x_1229_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_1223_);
if (v_isShared_1228_ == 0)
{
lean_ctor_set(v___x_1227_, 3, v_r_1223_);
lean_ctor_set(v___x_1227_, 2, v_v_1128_);
lean_ctor_set(v___x_1227_, 1, v_k_1127_);
lean_ctor_set(v___x_1227_, 0, v___x_1136_);
v___x_1231_ = v___x_1227_;
goto v_reusejp_1230_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v___x_1136_);
lean_ctor_set(v_reuseFailAlloc_1235_, 1, v_k_1127_);
lean_ctor_set(v_reuseFailAlloc_1235_, 2, v_v_1128_);
lean_ctor_set(v_reuseFailAlloc_1235_, 3, v_r_1223_);
lean_ctor_set(v_reuseFailAlloc_1235_, 4, v_r_1223_);
v___x_1231_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1230_;
}
v_reusejp_1230_:
{
lean_object* v___x_1233_; 
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 4, v___x_1231_);
lean_ctor_set(v___x_1132_, 3, v_l_1222_);
lean_ctor_set(v___x_1132_, 2, v_v_1225_);
lean_ctor_set(v___x_1132_, 1, v_k_1224_);
lean_ctor_set(v___x_1132_, 0, v___x_1229_);
v___x_1233_ = v___x_1132_;
goto v_reusejp_1232_;
}
else
{
lean_object* v_reuseFailAlloc_1234_; 
v_reuseFailAlloc_1234_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1234_, 0, v___x_1229_);
lean_ctor_set(v_reuseFailAlloc_1234_, 1, v_k_1224_);
lean_ctor_set(v_reuseFailAlloc_1234_, 2, v_v_1225_);
lean_ctor_set(v_reuseFailAlloc_1234_, 3, v_l_1222_);
lean_ctor_set(v_reuseFailAlloc_1234_, 4, v___x_1231_);
v___x_1233_ = v_reuseFailAlloc_1234_;
goto v_reusejp_1232_;
}
v_reusejp_1232_:
{
return v___x_1233_;
}
}
}
}
else
{
lean_object* v_r_1239_; 
v_r_1239_ = lean_ctor_get(v_impl_1135_, 4);
lean_inc(v_r_1239_);
if (lean_obj_tag(v_r_1239_) == 0)
{
lean_object* v_k_1240_; lean_object* v_v_1241_; lean_object* v___x_1243_; uint8_t v_isShared_1244_; uint8_t v_isSharedCheck_1264_; 
lean_inc(v_l_1222_);
v_k_1240_ = lean_ctor_get(v_impl_1135_, 1);
v_v_1241_ = lean_ctor_get(v_impl_1135_, 2);
v_isSharedCheck_1264_ = !lean_is_exclusive(v_impl_1135_);
if (v_isSharedCheck_1264_ == 0)
{
lean_object* v_unused_1265_; lean_object* v_unused_1266_; lean_object* v_unused_1267_; 
v_unused_1265_ = lean_ctor_get(v_impl_1135_, 4);
lean_dec(v_unused_1265_);
v_unused_1266_ = lean_ctor_get(v_impl_1135_, 3);
lean_dec(v_unused_1266_);
v_unused_1267_ = lean_ctor_get(v_impl_1135_, 0);
lean_dec(v_unused_1267_);
v___x_1243_ = v_impl_1135_;
v_isShared_1244_ = v_isSharedCheck_1264_;
goto v_resetjp_1242_;
}
else
{
lean_inc(v_v_1241_);
lean_inc(v_k_1240_);
lean_dec(v_impl_1135_);
v___x_1243_ = lean_box(0);
v_isShared_1244_ = v_isSharedCheck_1264_;
goto v_resetjp_1242_;
}
v_resetjp_1242_:
{
lean_object* v_k_1245_; lean_object* v_v_1246_; lean_object* v___x_1248_; uint8_t v_isShared_1249_; uint8_t v_isSharedCheck_1260_; 
v_k_1245_ = lean_ctor_get(v_r_1239_, 1);
v_v_1246_ = lean_ctor_get(v_r_1239_, 2);
v_isSharedCheck_1260_ = !lean_is_exclusive(v_r_1239_);
if (v_isSharedCheck_1260_ == 0)
{
lean_object* v_unused_1261_; lean_object* v_unused_1262_; lean_object* v_unused_1263_; 
v_unused_1261_ = lean_ctor_get(v_r_1239_, 4);
lean_dec(v_unused_1261_);
v_unused_1262_ = lean_ctor_get(v_r_1239_, 3);
lean_dec(v_unused_1262_);
v_unused_1263_ = lean_ctor_get(v_r_1239_, 0);
lean_dec(v_unused_1263_);
v___x_1248_ = v_r_1239_;
v_isShared_1249_ = v_isSharedCheck_1260_;
goto v_resetjp_1247_;
}
else
{
lean_inc(v_v_1246_);
lean_inc(v_k_1245_);
lean_dec(v_r_1239_);
v___x_1248_ = lean_box(0);
v_isShared_1249_ = v_isSharedCheck_1260_;
goto v_resetjp_1247_;
}
v_resetjp_1247_:
{
lean_object* v___x_1250_; lean_object* v___x_1252_; 
v___x_1250_ = lean_unsigned_to_nat(3u);
if (v_isShared_1249_ == 0)
{
lean_ctor_set(v___x_1248_, 4, v_l_1222_);
lean_ctor_set(v___x_1248_, 3, v_l_1222_);
lean_ctor_set(v___x_1248_, 2, v_v_1241_);
lean_ctor_set(v___x_1248_, 1, v_k_1240_);
lean_ctor_set(v___x_1248_, 0, v___x_1136_);
v___x_1252_ = v___x_1248_;
goto v_reusejp_1251_;
}
else
{
lean_object* v_reuseFailAlloc_1259_; 
v_reuseFailAlloc_1259_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1259_, 0, v___x_1136_);
lean_ctor_set(v_reuseFailAlloc_1259_, 1, v_k_1240_);
lean_ctor_set(v_reuseFailAlloc_1259_, 2, v_v_1241_);
lean_ctor_set(v_reuseFailAlloc_1259_, 3, v_l_1222_);
lean_ctor_set(v_reuseFailAlloc_1259_, 4, v_l_1222_);
v___x_1252_ = v_reuseFailAlloc_1259_;
goto v_reusejp_1251_;
}
v_reusejp_1251_:
{
lean_object* v___x_1254_; 
if (v_isShared_1244_ == 0)
{
lean_ctor_set(v___x_1243_, 4, v_l_1222_);
lean_ctor_set(v___x_1243_, 2, v_v_1128_);
lean_ctor_set(v___x_1243_, 1, v_k_1127_);
lean_ctor_set(v___x_1243_, 0, v___x_1136_);
v___x_1254_ = v___x_1243_;
goto v_reusejp_1253_;
}
else
{
lean_object* v_reuseFailAlloc_1258_; 
v_reuseFailAlloc_1258_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1258_, 0, v___x_1136_);
lean_ctor_set(v_reuseFailAlloc_1258_, 1, v_k_1127_);
lean_ctor_set(v_reuseFailAlloc_1258_, 2, v_v_1128_);
lean_ctor_set(v_reuseFailAlloc_1258_, 3, v_l_1222_);
lean_ctor_set(v_reuseFailAlloc_1258_, 4, v_l_1222_);
v___x_1254_ = v_reuseFailAlloc_1258_;
goto v_reusejp_1253_;
}
v_reusejp_1253_:
{
lean_object* v___x_1256_; 
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 4, v___x_1254_);
lean_ctor_set(v___x_1132_, 3, v___x_1252_);
lean_ctor_set(v___x_1132_, 2, v_v_1246_);
lean_ctor_set(v___x_1132_, 1, v_k_1245_);
lean_ctor_set(v___x_1132_, 0, v___x_1250_);
v___x_1256_ = v___x_1132_;
goto v_reusejp_1255_;
}
else
{
lean_object* v_reuseFailAlloc_1257_; 
v_reuseFailAlloc_1257_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1257_, 0, v___x_1250_);
lean_ctor_set(v_reuseFailAlloc_1257_, 1, v_k_1245_);
lean_ctor_set(v_reuseFailAlloc_1257_, 2, v_v_1246_);
lean_ctor_set(v_reuseFailAlloc_1257_, 3, v___x_1252_);
lean_ctor_set(v_reuseFailAlloc_1257_, 4, v___x_1254_);
v___x_1256_ = v_reuseFailAlloc_1257_;
goto v_reusejp_1255_;
}
v_reusejp_1255_:
{
return v___x_1256_;
}
}
}
}
}
}
else
{
lean_object* v___x_1268_; lean_object* v___x_1270_; 
v___x_1268_ = lean_unsigned_to_nat(2u);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 4, v_r_1239_);
lean_ctor_set(v___x_1132_, 3, v_impl_1135_);
lean_ctor_set(v___x_1132_, 0, v___x_1268_);
v___x_1270_ = v___x_1132_;
goto v_reusejp_1269_;
}
else
{
lean_object* v_reuseFailAlloc_1271_; 
v_reuseFailAlloc_1271_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1271_, 0, v___x_1268_);
lean_ctor_set(v_reuseFailAlloc_1271_, 1, v_k_1127_);
lean_ctor_set(v_reuseFailAlloc_1271_, 2, v_v_1128_);
lean_ctor_set(v_reuseFailAlloc_1271_, 3, v_impl_1135_);
lean_ctor_set(v_reuseFailAlloc_1271_, 4, v_r_1239_);
v___x_1270_ = v_reuseFailAlloc_1271_;
goto v_reusejp_1269_;
}
v_reusejp_1269_:
{
return v___x_1270_;
}
}
}
}
}
case 1:
{
lean_object* v___x_1273_; 
lean_dec(v_v_1128_);
lean_dec(v_k_1127_);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 2, v_v_1124_);
lean_ctor_set(v___x_1132_, 1, v_k_1123_);
v___x_1273_ = v___x_1132_;
goto v_reusejp_1272_;
}
else
{
lean_object* v_reuseFailAlloc_1274_; 
v_reuseFailAlloc_1274_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1274_, 0, v_size_1126_);
lean_ctor_set(v_reuseFailAlloc_1274_, 1, v_k_1123_);
lean_ctor_set(v_reuseFailAlloc_1274_, 2, v_v_1124_);
lean_ctor_set(v_reuseFailAlloc_1274_, 3, v_l_1129_);
lean_ctor_set(v_reuseFailAlloc_1274_, 4, v_r_1130_);
v___x_1273_ = v_reuseFailAlloc_1274_;
goto v_reusejp_1272_;
}
v_reusejp_1272_:
{
return v___x_1273_;
}
}
default: 
{
lean_object* v_impl_1275_; lean_object* v___x_1276_; 
lean_dec(v_size_1126_);
v_impl_1275_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_k_1123_, v_v_1124_, v_r_1130_);
v___x_1276_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_1129_) == 0)
{
lean_object* v_size_1277_; lean_object* v_size_1278_; lean_object* v_k_1279_; lean_object* v_v_1280_; lean_object* v_l_1281_; lean_object* v_r_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; uint8_t v___x_1285_; 
v_size_1277_ = lean_ctor_get(v_l_1129_, 0);
v_size_1278_ = lean_ctor_get(v_impl_1275_, 0);
v_k_1279_ = lean_ctor_get(v_impl_1275_, 1);
v_v_1280_ = lean_ctor_get(v_impl_1275_, 2);
v_l_1281_ = lean_ctor_get(v_impl_1275_, 3);
lean_inc(v_l_1281_);
v_r_1282_ = lean_ctor_get(v_impl_1275_, 4);
v___x_1283_ = lean_unsigned_to_nat(3u);
v___x_1284_ = lean_nat_mul(v___x_1283_, v_size_1277_);
v___x_1285_ = lean_nat_dec_lt(v___x_1284_, v_size_1278_);
lean_dec(v___x_1284_);
if (v___x_1285_ == 0)
{
lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1289_; 
lean_dec(v_l_1281_);
v___x_1286_ = lean_nat_add(v___x_1276_, v_size_1277_);
v___x_1287_ = lean_nat_add(v___x_1286_, v_size_1278_);
lean_dec(v___x_1286_);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 4, v_impl_1275_);
lean_ctor_set(v___x_1132_, 0, v___x_1287_);
v___x_1289_ = v___x_1132_;
goto v_reusejp_1288_;
}
else
{
lean_object* v_reuseFailAlloc_1290_; 
v_reuseFailAlloc_1290_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1290_, 0, v___x_1287_);
lean_ctor_set(v_reuseFailAlloc_1290_, 1, v_k_1127_);
lean_ctor_set(v_reuseFailAlloc_1290_, 2, v_v_1128_);
lean_ctor_set(v_reuseFailAlloc_1290_, 3, v_l_1129_);
lean_ctor_set(v_reuseFailAlloc_1290_, 4, v_impl_1275_);
v___x_1289_ = v_reuseFailAlloc_1290_;
goto v_reusejp_1288_;
}
v_reusejp_1288_:
{
return v___x_1289_;
}
}
else
{
lean_object* v___x_1292_; uint8_t v_isShared_1293_; uint8_t v_isSharedCheck_1354_; 
lean_inc(v_r_1282_);
lean_inc(v_v_1280_);
lean_inc(v_k_1279_);
lean_inc(v_size_1278_);
v_isSharedCheck_1354_ = !lean_is_exclusive(v_impl_1275_);
if (v_isSharedCheck_1354_ == 0)
{
lean_object* v_unused_1355_; lean_object* v_unused_1356_; lean_object* v_unused_1357_; lean_object* v_unused_1358_; lean_object* v_unused_1359_; 
v_unused_1355_ = lean_ctor_get(v_impl_1275_, 4);
lean_dec(v_unused_1355_);
v_unused_1356_ = lean_ctor_get(v_impl_1275_, 3);
lean_dec(v_unused_1356_);
v_unused_1357_ = lean_ctor_get(v_impl_1275_, 2);
lean_dec(v_unused_1357_);
v_unused_1358_ = lean_ctor_get(v_impl_1275_, 1);
lean_dec(v_unused_1358_);
v_unused_1359_ = lean_ctor_get(v_impl_1275_, 0);
lean_dec(v_unused_1359_);
v___x_1292_ = v_impl_1275_;
v_isShared_1293_ = v_isSharedCheck_1354_;
goto v_resetjp_1291_;
}
else
{
lean_dec(v_impl_1275_);
v___x_1292_ = lean_box(0);
v_isShared_1293_ = v_isSharedCheck_1354_;
goto v_resetjp_1291_;
}
v_resetjp_1291_:
{
lean_object* v_size_1294_; lean_object* v_k_1295_; lean_object* v_v_1296_; lean_object* v_l_1297_; lean_object* v_r_1298_; lean_object* v_size_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; uint8_t v___x_1302_; 
v_size_1294_ = lean_ctor_get(v_l_1281_, 0);
v_k_1295_ = lean_ctor_get(v_l_1281_, 1);
v_v_1296_ = lean_ctor_get(v_l_1281_, 2);
v_l_1297_ = lean_ctor_get(v_l_1281_, 3);
v_r_1298_ = lean_ctor_get(v_l_1281_, 4);
v_size_1299_ = lean_ctor_get(v_r_1282_, 0);
v___x_1300_ = lean_unsigned_to_nat(2u);
v___x_1301_ = lean_nat_mul(v___x_1300_, v_size_1299_);
v___x_1302_ = lean_nat_dec_lt(v_size_1294_, v___x_1301_);
lean_dec(v___x_1301_);
if (v___x_1302_ == 0)
{
lean_object* v___x_1304_; uint8_t v_isShared_1305_; uint8_t v_isSharedCheck_1330_; 
lean_inc(v_r_1298_);
lean_inc(v_l_1297_);
lean_inc(v_v_1296_);
lean_inc(v_k_1295_);
v_isSharedCheck_1330_ = !lean_is_exclusive(v_l_1281_);
if (v_isSharedCheck_1330_ == 0)
{
lean_object* v_unused_1331_; lean_object* v_unused_1332_; lean_object* v_unused_1333_; lean_object* v_unused_1334_; lean_object* v_unused_1335_; 
v_unused_1331_ = lean_ctor_get(v_l_1281_, 4);
lean_dec(v_unused_1331_);
v_unused_1332_ = lean_ctor_get(v_l_1281_, 3);
lean_dec(v_unused_1332_);
v_unused_1333_ = lean_ctor_get(v_l_1281_, 2);
lean_dec(v_unused_1333_);
v_unused_1334_ = lean_ctor_get(v_l_1281_, 1);
lean_dec(v_unused_1334_);
v_unused_1335_ = lean_ctor_get(v_l_1281_, 0);
lean_dec(v_unused_1335_);
v___x_1304_ = v_l_1281_;
v_isShared_1305_ = v_isSharedCheck_1330_;
goto v_resetjp_1303_;
}
else
{
lean_dec(v_l_1281_);
v___x_1304_ = lean_box(0);
v_isShared_1305_ = v_isSharedCheck_1330_;
goto v_resetjp_1303_;
}
v_resetjp_1303_:
{
lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___y_1309_; lean_object* v___y_1310_; lean_object* v___y_1311_; lean_object* v___y_1320_; 
v___x_1306_ = lean_nat_add(v___x_1276_, v_size_1277_);
v___x_1307_ = lean_nat_add(v___x_1306_, v_size_1278_);
lean_dec(v_size_1278_);
if (lean_obj_tag(v_l_1297_) == 0)
{
lean_object* v_size_1328_; 
v_size_1328_ = lean_ctor_get(v_l_1297_, 0);
lean_inc(v_size_1328_);
v___y_1320_ = v_size_1328_;
goto v___jp_1319_;
}
else
{
lean_object* v___x_1329_; 
v___x_1329_ = lean_unsigned_to_nat(0u);
v___y_1320_ = v___x_1329_;
goto v___jp_1319_;
}
v___jp_1308_:
{
lean_object* v___x_1312_; lean_object* v___x_1314_; 
v___x_1312_ = lean_nat_add(v___y_1309_, v___y_1311_);
lean_dec(v___y_1311_);
lean_dec(v___y_1309_);
if (v_isShared_1305_ == 0)
{
lean_ctor_set(v___x_1304_, 4, v_r_1282_);
lean_ctor_set(v___x_1304_, 3, v_r_1298_);
lean_ctor_set(v___x_1304_, 2, v_v_1280_);
lean_ctor_set(v___x_1304_, 1, v_k_1279_);
lean_ctor_set(v___x_1304_, 0, v___x_1312_);
v___x_1314_ = v___x_1304_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1318_; 
v_reuseFailAlloc_1318_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1318_, 0, v___x_1312_);
lean_ctor_set(v_reuseFailAlloc_1318_, 1, v_k_1279_);
lean_ctor_set(v_reuseFailAlloc_1318_, 2, v_v_1280_);
lean_ctor_set(v_reuseFailAlloc_1318_, 3, v_r_1298_);
lean_ctor_set(v_reuseFailAlloc_1318_, 4, v_r_1282_);
v___x_1314_ = v_reuseFailAlloc_1318_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
lean_object* v___x_1316_; 
if (v_isShared_1293_ == 0)
{
lean_ctor_set(v___x_1292_, 4, v___x_1314_);
lean_ctor_set(v___x_1292_, 3, v___y_1310_);
lean_ctor_set(v___x_1292_, 2, v_v_1296_);
lean_ctor_set(v___x_1292_, 1, v_k_1295_);
lean_ctor_set(v___x_1292_, 0, v___x_1307_);
v___x_1316_ = v___x_1292_;
goto v_reusejp_1315_;
}
else
{
lean_object* v_reuseFailAlloc_1317_; 
v_reuseFailAlloc_1317_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1317_, 0, v___x_1307_);
lean_ctor_set(v_reuseFailAlloc_1317_, 1, v_k_1295_);
lean_ctor_set(v_reuseFailAlloc_1317_, 2, v_v_1296_);
lean_ctor_set(v_reuseFailAlloc_1317_, 3, v___y_1310_);
lean_ctor_set(v_reuseFailAlloc_1317_, 4, v___x_1314_);
v___x_1316_ = v_reuseFailAlloc_1317_;
goto v_reusejp_1315_;
}
v_reusejp_1315_:
{
return v___x_1316_;
}
}
}
v___jp_1319_:
{
lean_object* v___x_1321_; lean_object* v___x_1323_; 
v___x_1321_ = lean_nat_add(v___x_1306_, v___y_1320_);
lean_dec(v___y_1320_);
lean_dec(v___x_1306_);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 4, v_l_1297_);
lean_ctor_set(v___x_1132_, 0, v___x_1321_);
v___x_1323_ = v___x_1132_;
goto v_reusejp_1322_;
}
else
{
lean_object* v_reuseFailAlloc_1327_; 
v_reuseFailAlloc_1327_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1327_, 0, v___x_1321_);
lean_ctor_set(v_reuseFailAlloc_1327_, 1, v_k_1127_);
lean_ctor_set(v_reuseFailAlloc_1327_, 2, v_v_1128_);
lean_ctor_set(v_reuseFailAlloc_1327_, 3, v_l_1129_);
lean_ctor_set(v_reuseFailAlloc_1327_, 4, v_l_1297_);
v___x_1323_ = v_reuseFailAlloc_1327_;
goto v_reusejp_1322_;
}
v_reusejp_1322_:
{
lean_object* v___x_1324_; 
v___x_1324_ = lean_nat_add(v___x_1276_, v_size_1299_);
if (lean_obj_tag(v_r_1298_) == 0)
{
lean_object* v_size_1325_; 
v_size_1325_ = lean_ctor_get(v_r_1298_, 0);
lean_inc(v_size_1325_);
v___y_1309_ = v___x_1324_;
v___y_1310_ = v___x_1323_;
v___y_1311_ = v_size_1325_;
goto v___jp_1308_;
}
else
{
lean_object* v___x_1326_; 
v___x_1326_ = lean_unsigned_to_nat(0u);
v___y_1309_ = v___x_1324_;
v___y_1310_ = v___x_1323_;
v___y_1311_ = v___x_1326_;
goto v___jp_1308_;
}
}
}
}
}
else
{
lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1340_; 
lean_del_object(v___x_1132_);
v___x_1336_ = lean_nat_add(v___x_1276_, v_size_1277_);
v___x_1337_ = lean_nat_add(v___x_1336_, v_size_1278_);
lean_dec(v_size_1278_);
v___x_1338_ = lean_nat_add(v___x_1336_, v_size_1294_);
lean_dec(v___x_1336_);
lean_inc_ref(v_l_1129_);
if (v_isShared_1293_ == 0)
{
lean_ctor_set(v___x_1292_, 4, v_l_1281_);
lean_ctor_set(v___x_1292_, 3, v_l_1129_);
lean_ctor_set(v___x_1292_, 2, v_v_1128_);
lean_ctor_set(v___x_1292_, 1, v_k_1127_);
lean_ctor_set(v___x_1292_, 0, v___x_1338_);
v___x_1340_ = v___x_1292_;
goto v_reusejp_1339_;
}
else
{
lean_object* v_reuseFailAlloc_1353_; 
v_reuseFailAlloc_1353_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1353_, 0, v___x_1338_);
lean_ctor_set(v_reuseFailAlloc_1353_, 1, v_k_1127_);
lean_ctor_set(v_reuseFailAlloc_1353_, 2, v_v_1128_);
lean_ctor_set(v_reuseFailAlloc_1353_, 3, v_l_1129_);
lean_ctor_set(v_reuseFailAlloc_1353_, 4, v_l_1281_);
v___x_1340_ = v_reuseFailAlloc_1353_;
goto v_reusejp_1339_;
}
v_reusejp_1339_:
{
lean_object* v___x_1342_; uint8_t v_isShared_1343_; uint8_t v_isSharedCheck_1347_; 
v_isSharedCheck_1347_ = !lean_is_exclusive(v_l_1129_);
if (v_isSharedCheck_1347_ == 0)
{
lean_object* v_unused_1348_; lean_object* v_unused_1349_; lean_object* v_unused_1350_; lean_object* v_unused_1351_; lean_object* v_unused_1352_; 
v_unused_1348_ = lean_ctor_get(v_l_1129_, 4);
lean_dec(v_unused_1348_);
v_unused_1349_ = lean_ctor_get(v_l_1129_, 3);
lean_dec(v_unused_1349_);
v_unused_1350_ = lean_ctor_get(v_l_1129_, 2);
lean_dec(v_unused_1350_);
v_unused_1351_ = lean_ctor_get(v_l_1129_, 1);
lean_dec(v_unused_1351_);
v_unused_1352_ = lean_ctor_get(v_l_1129_, 0);
lean_dec(v_unused_1352_);
v___x_1342_ = v_l_1129_;
v_isShared_1343_ = v_isSharedCheck_1347_;
goto v_resetjp_1341_;
}
else
{
lean_dec(v_l_1129_);
v___x_1342_ = lean_box(0);
v_isShared_1343_ = v_isSharedCheck_1347_;
goto v_resetjp_1341_;
}
v_resetjp_1341_:
{
lean_object* v___x_1345_; 
if (v_isShared_1343_ == 0)
{
lean_ctor_set(v___x_1342_, 4, v_r_1282_);
lean_ctor_set(v___x_1342_, 3, v___x_1340_);
lean_ctor_set(v___x_1342_, 2, v_v_1280_);
lean_ctor_set(v___x_1342_, 1, v_k_1279_);
lean_ctor_set(v___x_1342_, 0, v___x_1337_);
v___x_1345_ = v___x_1342_;
goto v_reusejp_1344_;
}
else
{
lean_object* v_reuseFailAlloc_1346_; 
v_reuseFailAlloc_1346_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1346_, 0, v___x_1337_);
lean_ctor_set(v_reuseFailAlloc_1346_, 1, v_k_1279_);
lean_ctor_set(v_reuseFailAlloc_1346_, 2, v_v_1280_);
lean_ctor_set(v_reuseFailAlloc_1346_, 3, v___x_1340_);
lean_ctor_set(v_reuseFailAlloc_1346_, 4, v_r_1282_);
v___x_1345_ = v_reuseFailAlloc_1346_;
goto v_reusejp_1344_;
}
v_reusejp_1344_:
{
return v___x_1345_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_1360_; 
v_l_1360_ = lean_ctor_get(v_impl_1275_, 3);
lean_inc(v_l_1360_);
if (lean_obj_tag(v_l_1360_) == 0)
{
lean_object* v_r_1361_; lean_object* v_k_1362_; lean_object* v_v_1363_; lean_object* v___x_1365_; uint8_t v_isShared_1366_; uint8_t v_isSharedCheck_1386_; 
v_r_1361_ = lean_ctor_get(v_impl_1275_, 4);
v_k_1362_ = lean_ctor_get(v_impl_1275_, 1);
v_v_1363_ = lean_ctor_get(v_impl_1275_, 2);
v_isSharedCheck_1386_ = !lean_is_exclusive(v_impl_1275_);
if (v_isSharedCheck_1386_ == 0)
{
lean_object* v_unused_1387_; lean_object* v_unused_1388_; 
v_unused_1387_ = lean_ctor_get(v_impl_1275_, 3);
lean_dec(v_unused_1387_);
v_unused_1388_ = lean_ctor_get(v_impl_1275_, 0);
lean_dec(v_unused_1388_);
v___x_1365_ = v_impl_1275_;
v_isShared_1366_ = v_isSharedCheck_1386_;
goto v_resetjp_1364_;
}
else
{
lean_inc(v_r_1361_);
lean_inc(v_v_1363_);
lean_inc(v_k_1362_);
lean_dec(v_impl_1275_);
v___x_1365_ = lean_box(0);
v_isShared_1366_ = v_isSharedCheck_1386_;
goto v_resetjp_1364_;
}
v_resetjp_1364_:
{
lean_object* v_k_1367_; lean_object* v_v_1368_; lean_object* v___x_1370_; uint8_t v_isShared_1371_; uint8_t v_isSharedCheck_1382_; 
v_k_1367_ = lean_ctor_get(v_l_1360_, 1);
v_v_1368_ = lean_ctor_get(v_l_1360_, 2);
v_isSharedCheck_1382_ = !lean_is_exclusive(v_l_1360_);
if (v_isSharedCheck_1382_ == 0)
{
lean_object* v_unused_1383_; lean_object* v_unused_1384_; lean_object* v_unused_1385_; 
v_unused_1383_ = lean_ctor_get(v_l_1360_, 4);
lean_dec(v_unused_1383_);
v_unused_1384_ = lean_ctor_get(v_l_1360_, 3);
lean_dec(v_unused_1384_);
v_unused_1385_ = lean_ctor_get(v_l_1360_, 0);
lean_dec(v_unused_1385_);
v___x_1370_ = v_l_1360_;
v_isShared_1371_ = v_isSharedCheck_1382_;
goto v_resetjp_1369_;
}
else
{
lean_inc(v_v_1368_);
lean_inc(v_k_1367_);
lean_dec(v_l_1360_);
v___x_1370_ = lean_box(0);
v_isShared_1371_ = v_isSharedCheck_1382_;
goto v_resetjp_1369_;
}
v_resetjp_1369_:
{
lean_object* v___x_1372_; lean_object* v___x_1374_; 
v___x_1372_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_1361_, 2);
if (v_isShared_1371_ == 0)
{
lean_ctor_set(v___x_1370_, 4, v_r_1361_);
lean_ctor_set(v___x_1370_, 3, v_r_1361_);
lean_ctor_set(v___x_1370_, 2, v_v_1128_);
lean_ctor_set(v___x_1370_, 1, v_k_1127_);
lean_ctor_set(v___x_1370_, 0, v___x_1276_);
v___x_1374_ = v___x_1370_;
goto v_reusejp_1373_;
}
else
{
lean_object* v_reuseFailAlloc_1381_; 
v_reuseFailAlloc_1381_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1381_, 0, v___x_1276_);
lean_ctor_set(v_reuseFailAlloc_1381_, 1, v_k_1127_);
lean_ctor_set(v_reuseFailAlloc_1381_, 2, v_v_1128_);
lean_ctor_set(v_reuseFailAlloc_1381_, 3, v_r_1361_);
lean_ctor_set(v_reuseFailAlloc_1381_, 4, v_r_1361_);
v___x_1374_ = v_reuseFailAlloc_1381_;
goto v_reusejp_1373_;
}
v_reusejp_1373_:
{
lean_object* v___x_1376_; 
lean_inc(v_r_1361_);
if (v_isShared_1366_ == 0)
{
lean_ctor_set(v___x_1365_, 3, v_r_1361_);
lean_ctor_set(v___x_1365_, 0, v___x_1276_);
v___x_1376_ = v___x_1365_;
goto v_reusejp_1375_;
}
else
{
lean_object* v_reuseFailAlloc_1380_; 
v_reuseFailAlloc_1380_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1380_, 0, v___x_1276_);
lean_ctor_set(v_reuseFailAlloc_1380_, 1, v_k_1362_);
lean_ctor_set(v_reuseFailAlloc_1380_, 2, v_v_1363_);
lean_ctor_set(v_reuseFailAlloc_1380_, 3, v_r_1361_);
lean_ctor_set(v_reuseFailAlloc_1380_, 4, v_r_1361_);
v___x_1376_ = v_reuseFailAlloc_1380_;
goto v_reusejp_1375_;
}
v_reusejp_1375_:
{
lean_object* v___x_1378_; 
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 4, v___x_1376_);
lean_ctor_set(v___x_1132_, 3, v___x_1374_);
lean_ctor_set(v___x_1132_, 2, v_v_1368_);
lean_ctor_set(v___x_1132_, 1, v_k_1367_);
lean_ctor_set(v___x_1132_, 0, v___x_1372_);
v___x_1378_ = v___x_1132_;
goto v_reusejp_1377_;
}
else
{
lean_object* v_reuseFailAlloc_1379_; 
v_reuseFailAlloc_1379_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1379_, 0, v___x_1372_);
lean_ctor_set(v_reuseFailAlloc_1379_, 1, v_k_1367_);
lean_ctor_set(v_reuseFailAlloc_1379_, 2, v_v_1368_);
lean_ctor_set(v_reuseFailAlloc_1379_, 3, v___x_1374_);
lean_ctor_set(v_reuseFailAlloc_1379_, 4, v___x_1376_);
v___x_1378_ = v_reuseFailAlloc_1379_;
goto v_reusejp_1377_;
}
v_reusejp_1377_:
{
return v___x_1378_;
}
}
}
}
}
}
else
{
lean_object* v_r_1389_; 
v_r_1389_ = lean_ctor_get(v_impl_1275_, 4);
lean_inc(v_r_1389_);
if (lean_obj_tag(v_r_1389_) == 0)
{
lean_object* v_k_1390_; lean_object* v_v_1391_; lean_object* v___x_1393_; uint8_t v_isShared_1394_; uint8_t v_isSharedCheck_1402_; 
v_k_1390_ = lean_ctor_get(v_impl_1275_, 1);
v_v_1391_ = lean_ctor_get(v_impl_1275_, 2);
v_isSharedCheck_1402_ = !lean_is_exclusive(v_impl_1275_);
if (v_isSharedCheck_1402_ == 0)
{
lean_object* v_unused_1403_; lean_object* v_unused_1404_; lean_object* v_unused_1405_; 
v_unused_1403_ = lean_ctor_get(v_impl_1275_, 4);
lean_dec(v_unused_1403_);
v_unused_1404_ = lean_ctor_get(v_impl_1275_, 3);
lean_dec(v_unused_1404_);
v_unused_1405_ = lean_ctor_get(v_impl_1275_, 0);
lean_dec(v_unused_1405_);
v___x_1393_ = v_impl_1275_;
v_isShared_1394_ = v_isSharedCheck_1402_;
goto v_resetjp_1392_;
}
else
{
lean_inc(v_v_1391_);
lean_inc(v_k_1390_);
lean_dec(v_impl_1275_);
v___x_1393_ = lean_box(0);
v_isShared_1394_ = v_isSharedCheck_1402_;
goto v_resetjp_1392_;
}
v_resetjp_1392_:
{
lean_object* v___x_1395_; lean_object* v___x_1397_; 
v___x_1395_ = lean_unsigned_to_nat(3u);
if (v_isShared_1394_ == 0)
{
lean_ctor_set(v___x_1393_, 4, v_l_1360_);
lean_ctor_set(v___x_1393_, 2, v_v_1128_);
lean_ctor_set(v___x_1393_, 1, v_k_1127_);
lean_ctor_set(v___x_1393_, 0, v___x_1276_);
v___x_1397_ = v___x_1393_;
goto v_reusejp_1396_;
}
else
{
lean_object* v_reuseFailAlloc_1401_; 
v_reuseFailAlloc_1401_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1401_, 0, v___x_1276_);
lean_ctor_set(v_reuseFailAlloc_1401_, 1, v_k_1127_);
lean_ctor_set(v_reuseFailAlloc_1401_, 2, v_v_1128_);
lean_ctor_set(v_reuseFailAlloc_1401_, 3, v_l_1360_);
lean_ctor_set(v_reuseFailAlloc_1401_, 4, v_l_1360_);
v___x_1397_ = v_reuseFailAlloc_1401_;
goto v_reusejp_1396_;
}
v_reusejp_1396_:
{
lean_object* v___x_1399_; 
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 4, v_r_1389_);
lean_ctor_set(v___x_1132_, 3, v___x_1397_);
lean_ctor_set(v___x_1132_, 2, v_v_1391_);
lean_ctor_set(v___x_1132_, 1, v_k_1390_);
lean_ctor_set(v___x_1132_, 0, v___x_1395_);
v___x_1399_ = v___x_1132_;
goto v_reusejp_1398_;
}
else
{
lean_object* v_reuseFailAlloc_1400_; 
v_reuseFailAlloc_1400_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1400_, 0, v___x_1395_);
lean_ctor_set(v_reuseFailAlloc_1400_, 1, v_k_1390_);
lean_ctor_set(v_reuseFailAlloc_1400_, 2, v_v_1391_);
lean_ctor_set(v_reuseFailAlloc_1400_, 3, v___x_1397_);
lean_ctor_set(v_reuseFailAlloc_1400_, 4, v_r_1389_);
v___x_1399_ = v_reuseFailAlloc_1400_;
goto v_reusejp_1398_;
}
v_reusejp_1398_:
{
return v___x_1399_;
}
}
}
}
else
{
lean_object* v___x_1406_; lean_object* v___x_1408_; 
v___x_1406_ = lean_unsigned_to_nat(2u);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 4, v_impl_1275_);
lean_ctor_set(v___x_1132_, 3, v_r_1389_);
lean_ctor_set(v___x_1132_, 0, v___x_1406_);
v___x_1408_ = v___x_1132_;
goto v_reusejp_1407_;
}
else
{
lean_object* v_reuseFailAlloc_1409_; 
v_reuseFailAlloc_1409_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1409_, 0, v___x_1406_);
lean_ctor_set(v_reuseFailAlloc_1409_, 1, v_k_1127_);
lean_ctor_set(v_reuseFailAlloc_1409_, 2, v_v_1128_);
lean_ctor_set(v_reuseFailAlloc_1409_, 3, v_r_1389_);
lean_ctor_set(v_reuseFailAlloc_1409_, 4, v_impl_1275_);
v___x_1408_ = v_reuseFailAlloc_1409_;
goto v_reusejp_1407_;
}
v_reusejp_1407_:
{
return v___x_1408_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_1411_; lean_object* v___x_1412_; 
v___x_1411_ = lean_unsigned_to_nat(1u);
v___x_1412_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1412_, 0, v___x_1411_);
lean_ctor_set(v___x_1412_, 1, v_k_1123_);
lean_ctor_set(v___x_1412_, 2, v_v_1124_);
lean_ctor_set(v___x_1412_, 3, v_t_1125_);
lean_ctor_set(v___x_1412_, 4, v_t_1125_);
return v___x_1412_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_insert(lean_object* v_s_1413_, lean_object* v_mvarId_1414_){
_start:
{
uint8_t v___x_1415_; 
v___x_1415_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg(v_mvarId_1414_, v_s_1413_);
if (v___x_1415_ == 0)
{
lean_object* v___x_1416_; lean_object* v___x_1417_; 
v___x_1416_ = lean_box(0);
v___x_1417_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_mvarId_1414_, v___x_1416_, v_s_1413_);
return v___x_1417_;
}
else
{
lean_dec(v_mvarId_1414_);
return v_s_1413_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0(lean_object* v_00_u03b2_1418_, lean_object* v_k_1419_, lean_object* v_t_1420_){
_start:
{
uint8_t v___x_1421_; 
v___x_1421_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___redArg(v_k_1419_, v_t_1420_);
return v___x_1421_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0___boxed(lean_object* v_00_u03b2_1422_, lean_object* v_k_1423_, lean_object* v_t_1424_){
_start:
{
uint8_t v_res_1425_; lean_object* v_r_1426_; 
v_res_1425_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_MVarIdSet_insert_spec__0(v_00_u03b2_1422_, v_k_1423_, v_t_1424_);
lean_dec(v_t_1424_);
lean_dec(v_k_1423_);
v_r_1426_ = lean_box(v_res_1425_);
return v_r_1426_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1(lean_object* v_00_u03b2_1427_, lean_object* v_k_1428_, lean_object* v_v_1429_, lean_object* v_t_1430_, lean_object* v_hl_1431_){
_start:
{
lean_object* v___x_1432_; 
v___x_1432_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_k_1428_, v_v_1429_, v_t_1430_);
return v___x_1432_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofList(lean_object* v_l_1433_){
_start:
{
lean_object* v___f_1434_; lean_object* v___x_1435_; 
v___f_1434_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_1435_ = l_Std_TreeSet_ofList___redArg(v_l_1433_, v___f_1434_);
return v___x_1435_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofList___boxed(lean_object* v_l_1436_){
_start:
{
lean_object* v_res_1437_; 
v_res_1437_ = l_Lean_MVarIdSet_ofList(v_l_1436_);
lean_dec(v_l_1436_);
return v_res_1437_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofArray(lean_object* v_l_1438_){
_start:
{
lean_object* v___f_1439_; lean_object* v___x_1440_; 
v___f_1439_ = ((lean_object*)(l_Lean_instSingletonFVarIdFVarIdSet___aux__1___closed__0));
v___x_1440_ = l_Std_TreeSet_ofArray___redArg(v_l_1438_, v___f_1439_);
return v___x_1440_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdSet_ofArray___boxed(lean_object* v_l_1441_){
_start:
{
lean_object* v_res_1442_; 
v_res_1442_ = l_Lean_MVarIdSet_ofArray(v_l_1441_);
lean_dec_ref(v_l_1441_);
return v_res_1442_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1___redArg(lean_object* v_inst_1443_, lean_object* v_m_1444_, lean_object* v_init_1445_, lean_object* v_f_1446_){
_start:
{
lean_object* v_toApplicative_1447_; lean_object* v_toBind_1448_; lean_object* v_toPure_1449_; lean_object* v___f_1450_; lean_object* v___x_1451_; lean_object* v___f_1452_; lean_object* v___x_1453_; 
v_toApplicative_1447_ = lean_ctor_get(v_inst_1443_, 0);
v_toBind_1448_ = lean_ctor_get(v_inst_1443_, 1);
lean_inc(v_toBind_1448_);
v_toPure_1449_ = lean_ctor_get(v_toApplicative_1447_, 1);
lean_inc(v_toPure_1449_);
v___f_1450_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1450_, 0, v_f_1446_);
v___x_1451_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1443_, v___f_1450_, v_init_1445_, v_m_1444_);
v___f_1452_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1452_, 0, v_toPure_1449_);
v___x_1453_ = lean_apply_4(v_toBind_1448_, lean_box(0), lean_box(0), v___x_1451_, v___f_1452_);
return v___x_1453_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1(lean_object* v_m_1454_, lean_object* v_inst_1455_, lean_object* v_00_u03b2_1456_, lean_object* v_m_1457_, lean_object* v_init_1458_, lean_object* v_f_1459_){
_start:
{
lean_object* v_toApplicative_1460_; lean_object* v_toBind_1461_; lean_object* v_toPure_1462_; lean_object* v___f_1463_; lean_object* v___x_1464_; lean_object* v___f_1465_; lean_object* v___x_1466_; 
v_toApplicative_1460_ = lean_ctor_get(v_inst_1455_, 0);
v_toBind_1461_ = lean_ctor_get(v_inst_1455_, 1);
lean_inc(v_toBind_1461_);
v_toPure_1462_ = lean_ctor_get(v_toApplicative_1460_, 1);
lean_inc(v_toPure_1462_);
v___f_1463_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1463_, 0, v_f_1459_);
v___x_1464_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1455_, v___f_1463_, v_init_1458_, v_m_1457_);
v___f_1465_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1465_, 0, v_toPure_1462_);
v___x_1466_ = lean_apply_4(v_toBind_1461_, lean_box(0), lean_box(0), v___x_1464_, v___f_1465_);
return v___x_1466_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad___redArg(lean_object* v_inst_1467_){
_start:
{
lean_object* v___x_1468_; 
v___x_1468_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_1468_, 0, lean_box(0));
lean_closure_set(v___x_1468_, 1, v_inst_1467_);
return v___x_1468_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdSetMVarIdOfMonad(lean_object* v_m_1469_, lean_object* v_inst_1470_){
_start:
{
lean_object* v___x_1471_; 
v___x_1471_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdSetMVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_1471_, 0, lean_box(0));
lean_closure_set(v___x_1471_, 1, v_inst_1470_);
return v___x_1471_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdMap_insert___redArg(lean_object* v_s_1472_, lean_object* v_mvarId_1473_, lean_object* v_a_1474_){
_start:
{
lean_object* v___x_1475_; 
v___x_1475_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_mvarId_1473_, v_a_1474_, v_s_1472_);
return v___x_1475_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarIdMap_insert(lean_object* v_00_u03b1_1476_, lean_object* v_s_1477_, lean_object* v_mvarId_1478_, lean_object* v_a_1479_){
_start:
{
lean_object* v___x_1480_; 
v___x_1480_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_mvarId_1478_, v_a_1479_, v_s_1477_);
return v___x_1480_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___aux__1___redArg(){
_start:
{
lean_object* v___x_1482_; 
v___x_1482_ = lean_box(1);
return v___x_1482_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___aux__1___redArg___boxed(lean_object* v___dummy_1483_){
_start:
{
lean_object* v_res_1484_; 
v_res_1484_ = l_Lean_instEmptyCollectionMVarIdMap___aux__1___redArg();
return v_res_1484_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___aux__1(lean_object* v_00_u03b1_1485_){
_start:
{
lean_object* v___x_1486_; 
v___x_1486_ = lean_box(1);
return v___x_1486_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___redArg(){
_start:
{
lean_object* v___x_1488_; 
v___x_1488_ = lean_box(1);
return v___x_1488_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap___redArg___boxed(lean_object* v___dummy_1489_){
_start:
{
lean_object* v_res_1490_; 
v_res_1490_ = l_Lean_instEmptyCollectionMVarIdMap___redArg();
return v_res_1490_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionMVarIdMap(lean_object* v_00_u03b1_1491_){
_start:
{
lean_object* v___x_1492_; 
v___x_1492_ = lean_box(1);
return v___x_1492_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg___lam__0(lean_object* v_f_1493_, lean_object* v_a_1494_, lean_object* v_b_1495_, lean_object* v_c_1496_){
_start:
{
lean_object* v___x_1497_; lean_object* v___x_1498_; 
v___x_1497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1497_, 0, v_a_1494_);
lean_ctor_set(v___x_1497_, 1, v_b_1495_);
v___x_1498_ = lean_apply_2(v_f_1493_, v___x_1497_, v_c_1496_);
return v___x_1498_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg(lean_object* v_inst_1499_, lean_object* v_m_1500_, lean_object* v_init_1501_, lean_object* v_f_1502_){
_start:
{
lean_object* v_toApplicative_1503_; lean_object* v_toBind_1504_; lean_object* v_toPure_1505_; lean_object* v___f_1506_; lean_object* v___x_1507_; lean_object* v___f_1508_; lean_object* v___x_1509_; 
v_toApplicative_1503_ = lean_ctor_get(v_inst_1499_, 0);
v_toBind_1504_ = lean_ctor_get(v_inst_1499_, 1);
lean_inc(v_toBind_1504_);
v_toPure_1505_ = lean_ctor_get(v_toApplicative_1503_, 1);
lean_inc(v_toPure_1505_);
v___f_1506_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1506_, 0, v_f_1502_);
v___x_1507_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1499_, v___f_1506_, v_init_1501_, v_m_1500_);
v___f_1508_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1508_, 0, v_toPure_1505_);
v___x_1509_ = lean_apply_4(v_toBind_1504_, lean_box(0), lean_box(0), v___x_1507_, v___f_1508_);
return v___x_1509_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1(lean_object* v_m_1510_, lean_object* v_00_u03b1_1511_, lean_object* v_inst_1512_, lean_object* v_00_u03b2_1513_, lean_object* v_m_1514_, lean_object* v_init_1515_, lean_object* v_f_1516_){
_start:
{
lean_object* v_toApplicative_1517_; lean_object* v_toBind_1518_; lean_object* v_toPure_1519_; lean_object* v___f_1520_; lean_object* v___x_1521_; lean_object* v___f_1522_; lean_object* v___x_1523_; 
v_toApplicative_1517_ = lean_ctor_get(v_inst_1512_, 0);
v_toBind_1518_ = lean_ctor_get(v_inst_1512_, 1);
lean_inc(v_toBind_1518_);
v_toPure_1519_ = lean_ctor_get(v_toApplicative_1517_, 1);
lean_inc(v_toPure_1519_);
v___f_1520_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1520_, 0, v_f_1516_);
v___x_1521_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_1512_, v___f_1520_, v_init_1515_, v_m_1514_);
v___f_1522_ = lean_alloc_closure((void*)(l_Lean_instForInFVarIdSetFVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1522_, 0, v_toPure_1519_);
v___x_1523_ = lean_apply_4(v_toBind_1518_, lean_box(0), lean_box(0), v___x_1521_, v___f_1522_);
return v___x_1523_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad___redArg(lean_object* v_inst_1524_){
_start:
{
lean_object* v___x_1525_; 
v___x_1525_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_1525_, 0, lean_box(0));
lean_closure_set(v___x_1525_, 1, lean_box(0));
lean_closure_set(v___x_1525_, 2, v_inst_1524_);
return v___x_1525_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInMVarIdMapProdMVarIdOfMonad(lean_object* v_m_1526_, lean_object* v_00_u03b1_1527_, lean_object* v_inst_1528_){
_start:
{
lean_object* v___x_1529_; 
v___x_1529_ = lean_alloc_closure((void*)(l_Lean_instForInMVarIdMapProdMVarIdOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_1529_, 0, lean_box(0));
lean_closure_set(v___x_1529_, 1, lean_box(0));
lean_closure_set(v___x_1529_, 2, v_inst_1528_);
return v___x_1529_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdMap___redArg(){
_start:
{
lean_object* v___x_1531_; 
v___x_1531_ = lean_box(1);
return v___x_1531_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdMap___redArg___boxed(lean_object* v___dummy_1532_){
_start:
{
lean_object* v_res_1533_; 
v_res_1533_ = l_Lean_instInhabitedMVarIdMap___redArg();
return v_res_1533_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMVarIdMap(lean_object* v_00_u03b1_1534_){
_start:
{
lean_object* v___x_1535_; 
v___x_1535_ = lean_box(1);
return v___x_1535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorIdx___impl(lean_object* v_x_1536_){
_start:
{
lean_object* v___x_1537_; 
v___x_1537_ = lean_obj_tag_nat(v_x_1536_);
return v___x_1537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorIdx___impl___boxed(lean_object* v_x_1538_){
_start:
{
lean_object* v_res_1539_; 
v_res_1539_ = l_Lean_Expr_ctorIdx___impl(v_x_1538_);
lean_dec_ref(v_x_1538_);
return v_res_1539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorElim___redArg(lean_object* v_t_1540_, lean_object* v_k_1541_){
_start:
{
switch(lean_obj_tag(v_t_1540_))
{
case 4:
{
lean_object* v_declName_1542_; lean_object* v_us_1543_; lean_object* v___x_1544_; 
v_declName_1542_ = lean_ctor_get(v_t_1540_, 0);
lean_inc(v_declName_1542_);
v_us_1543_ = lean_ctor_get(v_t_1540_, 1);
lean_inc(v_us_1543_);
lean_dec_ref_known(v_t_1540_, 2);
v___x_1544_ = lean_apply_2(v_k_1541_, v_declName_1542_, v_us_1543_);
return v___x_1544_;
}
case 5:
{
lean_object* v_fn_1545_; lean_object* v_arg_1546_; lean_object* v___x_1547_; 
v_fn_1545_ = lean_ctor_get(v_t_1540_, 0);
lean_inc_ref(v_fn_1545_);
v_arg_1546_ = lean_ctor_get(v_t_1540_, 1);
lean_inc_ref(v_arg_1546_);
lean_dec_ref_known(v_t_1540_, 2);
v___x_1547_ = lean_apply_2(v_k_1541_, v_fn_1545_, v_arg_1546_);
return v___x_1547_;
}
case 6:
{
lean_object* v_binderName_1548_; lean_object* v_binderType_1549_; lean_object* v_body_1550_; uint8_t v_binderInfo_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; 
v_binderName_1548_ = lean_ctor_get(v_t_1540_, 0);
lean_inc(v_binderName_1548_);
v_binderType_1549_ = lean_ctor_get(v_t_1540_, 1);
lean_inc_ref(v_binderType_1549_);
v_body_1550_ = lean_ctor_get(v_t_1540_, 2);
lean_inc_ref(v_body_1550_);
v_binderInfo_1551_ = lean_ctor_get_uint8(v_t_1540_, sizeof(void*)*3);
lean_dec_ref_known(v_t_1540_, 3);
v___x_1552_ = lean_box(v_binderInfo_1551_);
v___x_1553_ = lean_apply_4(v_k_1541_, v_binderName_1548_, v_binderType_1549_, v_body_1550_, v___x_1552_);
return v___x_1553_;
}
case 7:
{
lean_object* v_binderName_1554_; lean_object* v_binderType_1555_; lean_object* v_body_1556_; uint8_t v_binderInfo_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; 
v_binderName_1554_ = lean_ctor_get(v_t_1540_, 0);
lean_inc(v_binderName_1554_);
v_binderType_1555_ = lean_ctor_get(v_t_1540_, 1);
lean_inc_ref(v_binderType_1555_);
v_body_1556_ = lean_ctor_get(v_t_1540_, 2);
lean_inc_ref(v_body_1556_);
v_binderInfo_1557_ = lean_ctor_get_uint8(v_t_1540_, sizeof(void*)*3);
lean_dec_ref_known(v_t_1540_, 3);
v___x_1558_ = lean_box(v_binderInfo_1557_);
v___x_1559_ = lean_apply_4(v_k_1541_, v_binderName_1554_, v_binderType_1555_, v_body_1556_, v___x_1558_);
return v___x_1559_;
}
case 8:
{
lean_object* v_declName_1560_; lean_object* v_type_1561_; lean_object* v_value_1562_; lean_object* v_body_1563_; uint8_t v_nondep_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; 
v_declName_1560_ = lean_ctor_get(v_t_1540_, 0);
lean_inc(v_declName_1560_);
v_type_1561_ = lean_ctor_get(v_t_1540_, 1);
lean_inc_ref(v_type_1561_);
v_value_1562_ = lean_ctor_get(v_t_1540_, 2);
lean_inc_ref(v_value_1562_);
v_body_1563_ = lean_ctor_get(v_t_1540_, 3);
lean_inc_ref(v_body_1563_);
v_nondep_1564_ = lean_ctor_get_uint8(v_t_1540_, sizeof(void*)*4);
lean_dec_ref_known(v_t_1540_, 4);
v___x_1565_ = lean_box(v_nondep_1564_);
v___x_1566_ = lean_apply_5(v_k_1541_, v_declName_1560_, v_type_1561_, v_value_1562_, v_body_1563_, v___x_1565_);
return v___x_1566_;
}
case 9:
{
lean_object* v_a_1567_; lean_object* v___x_1568_; 
v_a_1567_ = lean_ctor_get(v_t_1540_, 0);
lean_inc_ref(v_a_1567_);
lean_dec_ref_known(v_t_1540_, 1);
v___x_1568_ = lean_apply_1(v_k_1541_, v_a_1567_);
return v___x_1568_;
}
case 10:
{
lean_object* v_data_1569_; lean_object* v_expr_1570_; lean_object* v___x_1571_; 
v_data_1569_ = lean_ctor_get(v_t_1540_, 0);
lean_inc(v_data_1569_);
v_expr_1570_ = lean_ctor_get(v_t_1540_, 1);
lean_inc_ref(v_expr_1570_);
lean_dec_ref_known(v_t_1540_, 2);
v___x_1571_ = lean_apply_2(v_k_1541_, v_data_1569_, v_expr_1570_);
return v___x_1571_;
}
case 11:
{
lean_object* v_typeName_1572_; lean_object* v_idx_1573_; lean_object* v_struct_1574_; lean_object* v___x_1575_; 
v_typeName_1572_ = lean_ctor_get(v_t_1540_, 0);
lean_inc(v_typeName_1572_);
v_idx_1573_ = lean_ctor_get(v_t_1540_, 1);
lean_inc(v_idx_1573_);
v_struct_1574_ = lean_ctor_get(v_t_1540_, 2);
lean_inc_ref(v_struct_1574_);
lean_dec_ref_known(v_t_1540_, 3);
v___x_1575_ = lean_apply_3(v_k_1541_, v_typeName_1572_, v_idx_1573_, v_struct_1574_);
return v___x_1575_;
}
default: 
{
lean_object* v_deBruijnIndex_1576_; lean_object* v___x_1577_; 
v_deBruijnIndex_1576_ = lean_ctor_get(v_t_1540_, 0);
lean_inc(v_deBruijnIndex_1576_);
lean_dec_ref(v_t_1540_);
v___x_1577_ = lean_apply_1(v_k_1541_, v_deBruijnIndex_1576_);
return v___x_1577_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorElim(lean_object* v_motive_1578_, lean_object* v_ctorIdx_1579_, lean_object* v_t_1580_, lean_object* v_h_1581_, lean_object* v_k_1582_){
_start:
{
lean_object* v___x_1583_; 
v___x_1583_ = l_Lean_Expr_ctorElim___redArg(v_t_1580_, v_k_1582_);
return v___x_1583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorElim___boxed(lean_object* v_motive_1584_, lean_object* v_ctorIdx_1585_, lean_object* v_t_1586_, lean_object* v_h_1587_, lean_object* v_k_1588_){
_start:
{
lean_object* v_res_1589_; 
v_res_1589_ = l_Lean_Expr_ctorElim(v_motive_1584_, v_ctorIdx_1585_, v_t_1586_, v_h_1587_, v_k_1588_);
lean_dec(v_ctorIdx_1585_);
return v_res_1589_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvar_elim___redArg(lean_object* v_t_1590_, lean_object* v_bvar_1591_){
_start:
{
lean_object* v___x_1592_; 
v___x_1592_ = l_Lean_Expr_ctorElim___redArg(v_t_1590_, v_bvar_1591_);
return v___x_1592_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvar_elim(lean_object* v_motive_1593_, lean_object* v_t_1594_, lean_object* v_h_1595_, lean_object* v_bvar_1596_){
_start:
{
lean_object* v___x_1597_; 
v___x_1597_ = l_Lean_Expr_ctorElim___redArg(v_t_1594_, v_bvar_1596_);
return v___x_1597_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvar_elim___redArg(lean_object* v_t_1598_, lean_object* v_fvar_1599_){
_start:
{
lean_object* v___x_1600_; 
v___x_1600_ = l_Lean_Expr_ctorElim___redArg(v_t_1598_, v_fvar_1599_);
return v___x_1600_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvar_elim(lean_object* v_motive_1601_, lean_object* v_t_1602_, lean_object* v_h_1603_, lean_object* v_fvar_1604_){
_start:
{
lean_object* v___x_1605_; 
v___x_1605_ = l_Lean_Expr_ctorElim___redArg(v_t_1602_, v_fvar_1604_);
return v___x_1605_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvar_elim___redArg(lean_object* v_t_1606_, lean_object* v_mvar_1607_){
_start:
{
lean_object* v___x_1608_; 
v___x_1608_ = l_Lean_Expr_ctorElim___redArg(v_t_1606_, v_mvar_1607_);
return v___x_1608_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvar_elim(lean_object* v_motive_1609_, lean_object* v_t_1610_, lean_object* v_h_1611_, lean_object* v_mvar_1612_){
_start:
{
lean_object* v___x_1613_; 
v___x_1613_ = l_Lean_Expr_ctorElim___redArg(v_t_1610_, v_mvar_1612_);
return v___x_1613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sort_elim___redArg(lean_object* v_t_1614_, lean_object* v_sort_1615_){
_start:
{
lean_object* v___x_1616_; 
v___x_1616_ = l_Lean_Expr_ctorElim___redArg(v_t_1614_, v_sort_1615_);
return v___x_1616_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sort_elim(lean_object* v_motive_1617_, lean_object* v_t_1618_, lean_object* v_h_1619_, lean_object* v_sort_1620_){
_start:
{
lean_object* v___x_1621_; 
v___x_1621_ = l_Lean_Expr_ctorElim___redArg(v_t_1618_, v_sort_1620_);
return v___x_1621_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_const_elim___redArg(lean_object* v_t_1622_, lean_object* v_const_1623_){
_start:
{
lean_object* v___x_1624_; 
v___x_1624_ = l_Lean_Expr_ctorElim___redArg(v_t_1622_, v_const_1623_);
return v___x_1624_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_const_elim(lean_object* v_motive_1625_, lean_object* v_t_1626_, lean_object* v_h_1627_, lean_object* v_const_1628_){
_start:
{
lean_object* v___x_1629_; 
v___x_1629_ = l_Lean_Expr_ctorElim___redArg(v_t_1626_, v_const_1628_);
return v___x_1629_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app_elim___redArg(lean_object* v_t_1630_, lean_object* v_app_1631_){
_start:
{
lean_object* v___x_1632_; 
v___x_1632_ = l_Lean_Expr_ctorElim___redArg(v_t_1630_, v_app_1631_);
return v___x_1632_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app_elim(lean_object* v_motive_1633_, lean_object* v_t_1634_, lean_object* v_h_1635_, lean_object* v_app_1636_){
_start:
{
lean_object* v___x_1637_; 
v___x_1637_ = l_Lean_Expr_ctorElim___redArg(v_t_1634_, v_app_1636_);
return v___x_1637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lam_elim___redArg(lean_object* v_t_1638_, lean_object* v_lam_1639_){
_start:
{
lean_object* v___x_1640_; 
v___x_1640_ = l_Lean_Expr_ctorElim___redArg(v_t_1638_, v_lam_1639_);
return v___x_1640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lam_elim(lean_object* v_motive_1641_, lean_object* v_t_1642_, lean_object* v_h_1643_, lean_object* v_lam_1644_){
_start:
{
lean_object* v___x_1645_; 
v___x_1645_ = l_Lean_Expr_ctorElim___redArg(v_t_1642_, v_lam_1644_);
return v___x_1645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallE_elim___redArg(lean_object* v_t_1646_, lean_object* v_forallE_1647_){
_start:
{
lean_object* v___x_1648_; 
v___x_1648_ = l_Lean_Expr_ctorElim___redArg(v_t_1646_, v_forallE_1647_);
return v___x_1648_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallE_elim(lean_object* v_motive_1649_, lean_object* v_t_1650_, lean_object* v_h_1651_, lean_object* v_forallE_1652_){
_start:
{
lean_object* v___x_1653_; 
v___x_1653_ = l_Lean_Expr_ctorElim___redArg(v_t_1650_, v_forallE_1652_);
return v___x_1653_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letE_elim___redArg(lean_object* v_t_1654_, lean_object* v_letE_1655_){
_start:
{
lean_object* v___x_1656_; 
v___x_1656_ = l_Lean_Expr_ctorElim___redArg(v_t_1654_, v_letE_1655_);
return v___x_1656_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letE_elim(lean_object* v_motive_1657_, lean_object* v_t_1658_, lean_object* v_h_1659_, lean_object* v_letE_1660_){
_start:
{
lean_object* v___x_1661_; 
v___x_1661_ = l_Lean_Expr_ctorElim___redArg(v_t_1658_, v_letE_1660_);
return v___x_1661_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lit_elim___redArg(lean_object* v_t_1662_, lean_object* v_lit_1663_){
_start:
{
lean_object* v___x_1664_; 
v___x_1664_ = l_Lean_Expr_ctorElim___redArg(v_t_1662_, v_lit_1663_);
return v___x_1664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lit_elim(lean_object* v_motive_1665_, lean_object* v_t_1666_, lean_object* v_h_1667_, lean_object* v_lit_1668_){
_start:
{
lean_object* v___x_1669_; 
v___x_1669_ = l_Lean_Expr_ctorElim___redArg(v_t_1666_, v_lit_1668_);
return v___x_1669_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdata_elim___redArg(lean_object* v_t_1670_, lean_object* v_mdata_1671_){
_start:
{
lean_object* v___x_1672_; 
v___x_1672_ = l_Lean_Expr_ctorElim___redArg(v_t_1670_, v_mdata_1671_);
return v___x_1672_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdata_elim(lean_object* v_motive_1673_, lean_object* v_t_1674_, lean_object* v_h_1675_, lean_object* v_mdata_1676_){
_start:
{
lean_object* v___x_1677_; 
v___x_1677_ = l_Lean_Expr_ctorElim___redArg(v_t_1674_, v_mdata_1676_);
return v___x_1677_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_proj_elim___redArg(lean_object* v_t_1678_, lean_object* v_proj_1679_){
_start:
{
lean_object* v___x_1680_; 
v___x_1680_ = l_Lean_Expr_ctorElim___redArg(v_t_1678_, v_proj_1679_);
return v___x_1680_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_proj_elim(lean_object* v_motive_1681_, lean_object* v_t_1682_, lean_object* v_h_1683_, lean_object* v_proj_1684_){
_start:
{
lean_object* v___x_1685_; 
v___x_1685_ = l_Lean_Expr_ctorElim___redArg(v_t_1682_, v_proj_1684_);
return v___x_1685_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_data___boxed(lean_object* v_a_00___x40___internal___hyg_1687_){
_start:
{
uint64_t v_res_1688_; lean_object* v_r_1689_; 
v_res_1688_ = lean_expr_data(v_a_00___x40___internal___hyg_1687_);
lean_dec_ref(v_a_00___x40___internal___hyg_1687_);
v_r_1689_ = lean_box_uint64(v_res_1688_);
return v_r_1689_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_casesOn___override___redArg(lean_object* v_t_1690_, lean_object* v_bvar_1691_, lean_object* v_fvar_1692_, lean_object* v_mvar_1693_, lean_object* v_sort_1694_, lean_object* v_const_1695_, lean_object* v_app_1696_, lean_object* v_lam_1697_, lean_object* v_forallE_1698_, lean_object* v_letE_1699_, lean_object* v_lit_1700_, lean_object* v_mdata_1701_, lean_object* v_proj_1702_){
_start:
{
switch(lean_obj_tag(v_t_1690_))
{
case 0:
{
lean_object* v_deBruijnIndex_1703_; lean_object* v___x_1704_; 
lean_dec(v_proj_1702_);
lean_dec(v_mdata_1701_);
lean_dec(v_lit_1700_);
lean_dec(v_letE_1699_);
lean_dec(v_forallE_1698_);
lean_dec(v_lam_1697_);
lean_dec(v_app_1696_);
lean_dec(v_const_1695_);
lean_dec(v_sort_1694_);
lean_dec(v_mvar_1693_);
lean_dec(v_fvar_1692_);
v_deBruijnIndex_1703_ = lean_ctor_get(v_t_1690_, 0);
lean_inc(v_deBruijnIndex_1703_);
lean_dec_ref_known(v_t_1690_, 1);
v___x_1704_ = lean_apply_1(v_bvar_1691_, v_deBruijnIndex_1703_);
return v___x_1704_;
}
case 1:
{
lean_object* v_fvarId_1705_; lean_object* v___x_1706_; 
lean_dec(v_proj_1702_);
lean_dec(v_mdata_1701_);
lean_dec(v_lit_1700_);
lean_dec(v_letE_1699_);
lean_dec(v_forallE_1698_);
lean_dec(v_lam_1697_);
lean_dec(v_app_1696_);
lean_dec(v_const_1695_);
lean_dec(v_sort_1694_);
lean_dec(v_mvar_1693_);
lean_dec(v_bvar_1691_);
v_fvarId_1705_ = lean_ctor_get(v_t_1690_, 0);
lean_inc(v_fvarId_1705_);
lean_dec_ref_known(v_t_1690_, 1);
v___x_1706_ = lean_apply_1(v_fvar_1692_, v_fvarId_1705_);
return v___x_1706_;
}
case 2:
{
lean_object* v_mvarId_1707_; lean_object* v___x_1708_; 
lean_dec(v_proj_1702_);
lean_dec(v_mdata_1701_);
lean_dec(v_lit_1700_);
lean_dec(v_letE_1699_);
lean_dec(v_forallE_1698_);
lean_dec(v_lam_1697_);
lean_dec(v_app_1696_);
lean_dec(v_const_1695_);
lean_dec(v_sort_1694_);
lean_dec(v_fvar_1692_);
lean_dec(v_bvar_1691_);
v_mvarId_1707_ = lean_ctor_get(v_t_1690_, 0);
lean_inc(v_mvarId_1707_);
lean_dec_ref_known(v_t_1690_, 1);
v___x_1708_ = lean_apply_1(v_mvar_1693_, v_mvarId_1707_);
return v___x_1708_;
}
case 3:
{
lean_object* v_u_1709_; lean_object* v___x_1710_; 
lean_dec(v_proj_1702_);
lean_dec(v_mdata_1701_);
lean_dec(v_lit_1700_);
lean_dec(v_letE_1699_);
lean_dec(v_forallE_1698_);
lean_dec(v_lam_1697_);
lean_dec(v_app_1696_);
lean_dec(v_const_1695_);
lean_dec(v_mvar_1693_);
lean_dec(v_fvar_1692_);
lean_dec(v_bvar_1691_);
v_u_1709_ = lean_ctor_get(v_t_1690_, 0);
lean_inc(v_u_1709_);
lean_dec_ref_known(v_t_1690_, 1);
v___x_1710_ = lean_apply_1(v_sort_1694_, v_u_1709_);
return v___x_1710_;
}
case 4:
{
lean_object* v_declName_1711_; lean_object* v_us_1712_; lean_object* v___x_1713_; 
lean_dec(v_proj_1702_);
lean_dec(v_mdata_1701_);
lean_dec(v_lit_1700_);
lean_dec(v_letE_1699_);
lean_dec(v_forallE_1698_);
lean_dec(v_lam_1697_);
lean_dec(v_app_1696_);
lean_dec(v_sort_1694_);
lean_dec(v_mvar_1693_);
lean_dec(v_fvar_1692_);
lean_dec(v_bvar_1691_);
v_declName_1711_ = lean_ctor_get(v_t_1690_, 0);
lean_inc(v_declName_1711_);
v_us_1712_ = lean_ctor_get(v_t_1690_, 1);
lean_inc(v_us_1712_);
lean_dec_ref_known(v_t_1690_, 2);
v___x_1713_ = lean_apply_2(v_const_1695_, v_declName_1711_, v_us_1712_);
return v___x_1713_;
}
case 5:
{
lean_object* v_fn_1714_; lean_object* v_arg_1715_; lean_object* v___x_1716_; 
lean_dec(v_proj_1702_);
lean_dec(v_mdata_1701_);
lean_dec(v_lit_1700_);
lean_dec(v_letE_1699_);
lean_dec(v_forallE_1698_);
lean_dec(v_lam_1697_);
lean_dec(v_const_1695_);
lean_dec(v_sort_1694_);
lean_dec(v_mvar_1693_);
lean_dec(v_fvar_1692_);
lean_dec(v_bvar_1691_);
v_fn_1714_ = lean_ctor_get(v_t_1690_, 0);
lean_inc_ref(v_fn_1714_);
v_arg_1715_ = lean_ctor_get(v_t_1690_, 1);
lean_inc_ref(v_arg_1715_);
lean_dec_ref_known(v_t_1690_, 2);
v___x_1716_ = lean_apply_2(v_app_1696_, v_fn_1714_, v_arg_1715_);
return v___x_1716_;
}
case 6:
{
lean_object* v_binderName_1717_; lean_object* v_binderType_1718_; lean_object* v_body_1719_; uint8_t v_binderInfo_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; 
lean_dec(v_proj_1702_);
lean_dec(v_mdata_1701_);
lean_dec(v_lit_1700_);
lean_dec(v_letE_1699_);
lean_dec(v_forallE_1698_);
lean_dec(v_app_1696_);
lean_dec(v_const_1695_);
lean_dec(v_sort_1694_);
lean_dec(v_mvar_1693_);
lean_dec(v_fvar_1692_);
lean_dec(v_bvar_1691_);
v_binderName_1717_ = lean_ctor_get(v_t_1690_, 0);
lean_inc(v_binderName_1717_);
v_binderType_1718_ = lean_ctor_get(v_t_1690_, 1);
lean_inc_ref(v_binderType_1718_);
v_body_1719_ = lean_ctor_get(v_t_1690_, 2);
lean_inc_ref(v_body_1719_);
v_binderInfo_1720_ = lean_ctor_get_uint8(v_t_1690_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_t_1690_, 3);
v___x_1721_ = lean_box(v_binderInfo_1720_);
v___x_1722_ = lean_apply_4(v_lam_1697_, v_binderName_1717_, v_binderType_1718_, v_body_1719_, v___x_1721_);
return v___x_1722_;
}
case 7:
{
lean_object* v_binderName_1723_; lean_object* v_binderType_1724_; lean_object* v_body_1725_; uint8_t v_binderInfo_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; 
lean_dec(v_proj_1702_);
lean_dec(v_mdata_1701_);
lean_dec(v_lit_1700_);
lean_dec(v_letE_1699_);
lean_dec(v_lam_1697_);
lean_dec(v_app_1696_);
lean_dec(v_const_1695_);
lean_dec(v_sort_1694_);
lean_dec(v_mvar_1693_);
lean_dec(v_fvar_1692_);
lean_dec(v_bvar_1691_);
v_binderName_1723_ = lean_ctor_get(v_t_1690_, 0);
lean_inc(v_binderName_1723_);
v_binderType_1724_ = lean_ctor_get(v_t_1690_, 1);
lean_inc_ref(v_binderType_1724_);
v_body_1725_ = lean_ctor_get(v_t_1690_, 2);
lean_inc_ref(v_body_1725_);
v_binderInfo_1726_ = lean_ctor_get_uint8(v_t_1690_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_t_1690_, 3);
v___x_1727_ = lean_box(v_binderInfo_1726_);
v___x_1728_ = lean_apply_4(v_forallE_1698_, v_binderName_1723_, v_binderType_1724_, v_body_1725_, v___x_1727_);
return v___x_1728_;
}
case 8:
{
lean_object* v_declName_1729_; lean_object* v_type_1730_; lean_object* v_value_1731_; lean_object* v_body_1732_; uint8_t v_nondep_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; 
lean_dec(v_proj_1702_);
lean_dec(v_mdata_1701_);
lean_dec(v_lit_1700_);
lean_dec(v_forallE_1698_);
lean_dec(v_lam_1697_);
lean_dec(v_app_1696_);
lean_dec(v_const_1695_);
lean_dec(v_sort_1694_);
lean_dec(v_mvar_1693_);
lean_dec(v_fvar_1692_);
lean_dec(v_bvar_1691_);
v_declName_1729_ = lean_ctor_get(v_t_1690_, 0);
lean_inc(v_declName_1729_);
v_type_1730_ = lean_ctor_get(v_t_1690_, 1);
lean_inc_ref(v_type_1730_);
v_value_1731_ = lean_ctor_get(v_t_1690_, 2);
lean_inc_ref(v_value_1731_);
v_body_1732_ = lean_ctor_get(v_t_1690_, 3);
lean_inc_ref(v_body_1732_);
v_nondep_1733_ = lean_ctor_get_uint8(v_t_1690_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_t_1690_, 4);
v___x_1734_ = lean_box(v_nondep_1733_);
v___x_1735_ = lean_apply_5(v_letE_1699_, v_declName_1729_, v_type_1730_, v_value_1731_, v_body_1732_, v___x_1734_);
return v___x_1735_;
}
case 9:
{
lean_object* v_a_1736_; lean_object* v___x_1737_; 
lean_dec(v_proj_1702_);
lean_dec(v_mdata_1701_);
lean_dec(v_letE_1699_);
lean_dec(v_forallE_1698_);
lean_dec(v_lam_1697_);
lean_dec(v_app_1696_);
lean_dec(v_const_1695_);
lean_dec(v_sort_1694_);
lean_dec(v_mvar_1693_);
lean_dec(v_fvar_1692_);
lean_dec(v_bvar_1691_);
v_a_1736_ = lean_ctor_get(v_t_1690_, 0);
lean_inc_ref(v_a_1736_);
lean_dec_ref_known(v_t_1690_, 1);
v___x_1737_ = lean_apply_1(v_lit_1700_, v_a_1736_);
return v___x_1737_;
}
case 10:
{
lean_object* v_data_1738_; lean_object* v_expr_1739_; lean_object* v___x_1740_; 
lean_dec(v_proj_1702_);
lean_dec(v_lit_1700_);
lean_dec(v_letE_1699_);
lean_dec(v_forallE_1698_);
lean_dec(v_lam_1697_);
lean_dec(v_app_1696_);
lean_dec(v_const_1695_);
lean_dec(v_sort_1694_);
lean_dec(v_mvar_1693_);
lean_dec(v_fvar_1692_);
lean_dec(v_bvar_1691_);
v_data_1738_ = lean_ctor_get(v_t_1690_, 0);
lean_inc(v_data_1738_);
v_expr_1739_ = lean_ctor_get(v_t_1690_, 1);
lean_inc_ref(v_expr_1739_);
lean_dec_ref_known(v_t_1690_, 2);
v___x_1740_ = lean_apply_2(v_mdata_1701_, v_data_1738_, v_expr_1739_);
return v___x_1740_;
}
default: 
{
lean_object* v_typeName_1741_; lean_object* v_idx_1742_; lean_object* v_struct_1743_; lean_object* v___x_1744_; 
lean_dec(v_mdata_1701_);
lean_dec(v_lit_1700_);
lean_dec(v_letE_1699_);
lean_dec(v_forallE_1698_);
lean_dec(v_lam_1697_);
lean_dec(v_app_1696_);
lean_dec(v_const_1695_);
lean_dec(v_sort_1694_);
lean_dec(v_mvar_1693_);
lean_dec(v_fvar_1692_);
lean_dec(v_bvar_1691_);
v_typeName_1741_ = lean_ctor_get(v_t_1690_, 0);
lean_inc(v_typeName_1741_);
v_idx_1742_ = lean_ctor_get(v_t_1690_, 1);
lean_inc(v_idx_1742_);
v_struct_1743_ = lean_ctor_get(v_t_1690_, 2);
lean_inc_ref(v_struct_1743_);
lean_dec_ref_known(v_t_1690_, 3);
v___x_1744_ = lean_apply_3(v_proj_1702_, v_typeName_1741_, v_idx_1742_, v_struct_1743_);
return v___x_1744_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_casesOn___override(lean_object* v_motive_1745_, lean_object* v_t_1746_, lean_object* v_bvar_1747_, lean_object* v_fvar_1748_, lean_object* v_mvar_1749_, lean_object* v_sort_1750_, lean_object* v_const_1751_, lean_object* v_app_1752_, lean_object* v_lam_1753_, lean_object* v_forallE_1754_, lean_object* v_letE_1755_, lean_object* v_lit_1756_, lean_object* v_mdata_1757_, lean_object* v_proj_1758_){
_start:
{
switch(lean_obj_tag(v_t_1746_))
{
case 0:
{
lean_object* v_deBruijnIndex_1759_; lean_object* v___x_1760_; 
lean_dec(v_proj_1758_);
lean_dec(v_mdata_1757_);
lean_dec(v_lit_1756_);
lean_dec(v_letE_1755_);
lean_dec(v_forallE_1754_);
lean_dec(v_lam_1753_);
lean_dec(v_app_1752_);
lean_dec(v_const_1751_);
lean_dec(v_sort_1750_);
lean_dec(v_mvar_1749_);
lean_dec(v_fvar_1748_);
v_deBruijnIndex_1759_ = lean_ctor_get(v_t_1746_, 0);
lean_inc(v_deBruijnIndex_1759_);
lean_dec_ref_known(v_t_1746_, 1);
v___x_1760_ = lean_apply_1(v_bvar_1747_, v_deBruijnIndex_1759_);
return v___x_1760_;
}
case 1:
{
lean_object* v_fvarId_1761_; lean_object* v___x_1762_; 
lean_dec(v_proj_1758_);
lean_dec(v_mdata_1757_);
lean_dec(v_lit_1756_);
lean_dec(v_letE_1755_);
lean_dec(v_forallE_1754_);
lean_dec(v_lam_1753_);
lean_dec(v_app_1752_);
lean_dec(v_const_1751_);
lean_dec(v_sort_1750_);
lean_dec(v_mvar_1749_);
lean_dec(v_bvar_1747_);
v_fvarId_1761_ = lean_ctor_get(v_t_1746_, 0);
lean_inc(v_fvarId_1761_);
lean_dec_ref_known(v_t_1746_, 1);
v___x_1762_ = lean_apply_1(v_fvar_1748_, v_fvarId_1761_);
return v___x_1762_;
}
case 2:
{
lean_object* v_mvarId_1763_; lean_object* v___x_1764_; 
lean_dec(v_proj_1758_);
lean_dec(v_mdata_1757_);
lean_dec(v_lit_1756_);
lean_dec(v_letE_1755_);
lean_dec(v_forallE_1754_);
lean_dec(v_lam_1753_);
lean_dec(v_app_1752_);
lean_dec(v_const_1751_);
lean_dec(v_sort_1750_);
lean_dec(v_fvar_1748_);
lean_dec(v_bvar_1747_);
v_mvarId_1763_ = lean_ctor_get(v_t_1746_, 0);
lean_inc(v_mvarId_1763_);
lean_dec_ref_known(v_t_1746_, 1);
v___x_1764_ = lean_apply_1(v_mvar_1749_, v_mvarId_1763_);
return v___x_1764_;
}
case 3:
{
lean_object* v_u_1765_; lean_object* v___x_1766_; 
lean_dec(v_proj_1758_);
lean_dec(v_mdata_1757_);
lean_dec(v_lit_1756_);
lean_dec(v_letE_1755_);
lean_dec(v_forallE_1754_);
lean_dec(v_lam_1753_);
lean_dec(v_app_1752_);
lean_dec(v_const_1751_);
lean_dec(v_mvar_1749_);
lean_dec(v_fvar_1748_);
lean_dec(v_bvar_1747_);
v_u_1765_ = lean_ctor_get(v_t_1746_, 0);
lean_inc(v_u_1765_);
lean_dec_ref_known(v_t_1746_, 1);
v___x_1766_ = lean_apply_1(v_sort_1750_, v_u_1765_);
return v___x_1766_;
}
case 4:
{
lean_object* v_declName_1767_; lean_object* v_us_1768_; lean_object* v___x_1769_; 
lean_dec(v_proj_1758_);
lean_dec(v_mdata_1757_);
lean_dec(v_lit_1756_);
lean_dec(v_letE_1755_);
lean_dec(v_forallE_1754_);
lean_dec(v_lam_1753_);
lean_dec(v_app_1752_);
lean_dec(v_sort_1750_);
lean_dec(v_mvar_1749_);
lean_dec(v_fvar_1748_);
lean_dec(v_bvar_1747_);
v_declName_1767_ = lean_ctor_get(v_t_1746_, 0);
lean_inc(v_declName_1767_);
v_us_1768_ = lean_ctor_get(v_t_1746_, 1);
lean_inc(v_us_1768_);
lean_dec_ref_known(v_t_1746_, 2);
v___x_1769_ = lean_apply_2(v_const_1751_, v_declName_1767_, v_us_1768_);
return v___x_1769_;
}
case 5:
{
lean_object* v_fn_1770_; lean_object* v_arg_1771_; lean_object* v___x_1772_; 
lean_dec(v_proj_1758_);
lean_dec(v_mdata_1757_);
lean_dec(v_lit_1756_);
lean_dec(v_letE_1755_);
lean_dec(v_forallE_1754_);
lean_dec(v_lam_1753_);
lean_dec(v_const_1751_);
lean_dec(v_sort_1750_);
lean_dec(v_mvar_1749_);
lean_dec(v_fvar_1748_);
lean_dec(v_bvar_1747_);
v_fn_1770_ = lean_ctor_get(v_t_1746_, 0);
lean_inc_ref(v_fn_1770_);
v_arg_1771_ = lean_ctor_get(v_t_1746_, 1);
lean_inc_ref(v_arg_1771_);
lean_dec_ref_known(v_t_1746_, 2);
v___x_1772_ = lean_apply_2(v_app_1752_, v_fn_1770_, v_arg_1771_);
return v___x_1772_;
}
case 6:
{
lean_object* v_binderName_1773_; lean_object* v_binderType_1774_; lean_object* v_body_1775_; uint8_t v_binderInfo_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; 
lean_dec(v_proj_1758_);
lean_dec(v_mdata_1757_);
lean_dec(v_lit_1756_);
lean_dec(v_letE_1755_);
lean_dec(v_forallE_1754_);
lean_dec(v_app_1752_);
lean_dec(v_const_1751_);
lean_dec(v_sort_1750_);
lean_dec(v_mvar_1749_);
lean_dec(v_fvar_1748_);
lean_dec(v_bvar_1747_);
v_binderName_1773_ = lean_ctor_get(v_t_1746_, 0);
lean_inc(v_binderName_1773_);
v_binderType_1774_ = lean_ctor_get(v_t_1746_, 1);
lean_inc_ref(v_binderType_1774_);
v_body_1775_ = lean_ctor_get(v_t_1746_, 2);
lean_inc_ref(v_body_1775_);
v_binderInfo_1776_ = lean_ctor_get_uint8(v_t_1746_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_t_1746_, 3);
v___x_1777_ = lean_box(v_binderInfo_1776_);
v___x_1778_ = lean_apply_4(v_lam_1753_, v_binderName_1773_, v_binderType_1774_, v_body_1775_, v___x_1777_);
return v___x_1778_;
}
case 7:
{
lean_object* v_binderName_1779_; lean_object* v_binderType_1780_; lean_object* v_body_1781_; uint8_t v_binderInfo_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; 
lean_dec(v_proj_1758_);
lean_dec(v_mdata_1757_);
lean_dec(v_lit_1756_);
lean_dec(v_letE_1755_);
lean_dec(v_lam_1753_);
lean_dec(v_app_1752_);
lean_dec(v_const_1751_);
lean_dec(v_sort_1750_);
lean_dec(v_mvar_1749_);
lean_dec(v_fvar_1748_);
lean_dec(v_bvar_1747_);
v_binderName_1779_ = lean_ctor_get(v_t_1746_, 0);
lean_inc(v_binderName_1779_);
v_binderType_1780_ = lean_ctor_get(v_t_1746_, 1);
lean_inc_ref(v_binderType_1780_);
v_body_1781_ = lean_ctor_get(v_t_1746_, 2);
lean_inc_ref(v_body_1781_);
v_binderInfo_1782_ = lean_ctor_get_uint8(v_t_1746_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_t_1746_, 3);
v___x_1783_ = lean_box(v_binderInfo_1782_);
v___x_1784_ = lean_apply_4(v_forallE_1754_, v_binderName_1779_, v_binderType_1780_, v_body_1781_, v___x_1783_);
return v___x_1784_;
}
case 8:
{
lean_object* v_declName_1785_; lean_object* v_type_1786_; lean_object* v_value_1787_; lean_object* v_body_1788_; uint8_t v_nondep_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; 
lean_dec(v_proj_1758_);
lean_dec(v_mdata_1757_);
lean_dec(v_lit_1756_);
lean_dec(v_forallE_1754_);
lean_dec(v_lam_1753_);
lean_dec(v_app_1752_);
lean_dec(v_const_1751_);
lean_dec(v_sort_1750_);
lean_dec(v_mvar_1749_);
lean_dec(v_fvar_1748_);
lean_dec(v_bvar_1747_);
v_declName_1785_ = lean_ctor_get(v_t_1746_, 0);
lean_inc(v_declName_1785_);
v_type_1786_ = lean_ctor_get(v_t_1746_, 1);
lean_inc_ref(v_type_1786_);
v_value_1787_ = lean_ctor_get(v_t_1746_, 2);
lean_inc_ref(v_value_1787_);
v_body_1788_ = lean_ctor_get(v_t_1746_, 3);
lean_inc_ref(v_body_1788_);
v_nondep_1789_ = lean_ctor_get_uint8(v_t_1746_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_t_1746_, 4);
v___x_1790_ = lean_box(v_nondep_1789_);
v___x_1791_ = lean_apply_5(v_letE_1755_, v_declName_1785_, v_type_1786_, v_value_1787_, v_body_1788_, v___x_1790_);
return v___x_1791_;
}
case 9:
{
lean_object* v_a_1792_; lean_object* v___x_1793_; 
lean_dec(v_proj_1758_);
lean_dec(v_mdata_1757_);
lean_dec(v_letE_1755_);
lean_dec(v_forallE_1754_);
lean_dec(v_lam_1753_);
lean_dec(v_app_1752_);
lean_dec(v_const_1751_);
lean_dec(v_sort_1750_);
lean_dec(v_mvar_1749_);
lean_dec(v_fvar_1748_);
lean_dec(v_bvar_1747_);
v_a_1792_ = lean_ctor_get(v_t_1746_, 0);
lean_inc_ref(v_a_1792_);
lean_dec_ref_known(v_t_1746_, 1);
v___x_1793_ = lean_apply_1(v_lit_1756_, v_a_1792_);
return v___x_1793_;
}
case 10:
{
lean_object* v_data_1794_; lean_object* v_expr_1795_; lean_object* v___x_1796_; 
lean_dec(v_proj_1758_);
lean_dec(v_lit_1756_);
lean_dec(v_letE_1755_);
lean_dec(v_forallE_1754_);
lean_dec(v_lam_1753_);
lean_dec(v_app_1752_);
lean_dec(v_const_1751_);
lean_dec(v_sort_1750_);
lean_dec(v_mvar_1749_);
lean_dec(v_fvar_1748_);
lean_dec(v_bvar_1747_);
v_data_1794_ = lean_ctor_get(v_t_1746_, 0);
lean_inc(v_data_1794_);
v_expr_1795_ = lean_ctor_get(v_t_1746_, 1);
lean_inc_ref(v_expr_1795_);
lean_dec_ref_known(v_t_1746_, 2);
v___x_1796_ = lean_apply_2(v_mdata_1757_, v_data_1794_, v_expr_1795_);
return v___x_1796_;
}
default: 
{
lean_object* v_typeName_1797_; lean_object* v_idx_1798_; lean_object* v_struct_1799_; lean_object* v___x_1800_; 
lean_dec(v_mdata_1757_);
lean_dec(v_lit_1756_);
lean_dec(v_letE_1755_);
lean_dec(v_forallE_1754_);
lean_dec(v_lam_1753_);
lean_dec(v_app_1752_);
lean_dec(v_const_1751_);
lean_dec(v_sort_1750_);
lean_dec(v_mvar_1749_);
lean_dec(v_fvar_1748_);
lean_dec(v_bvar_1747_);
v_typeName_1797_ = lean_ctor_get(v_t_1746_, 0);
lean_inc(v_typeName_1797_);
v_idx_1798_ = lean_ctor_get(v_t_1746_, 1);
lean_inc(v_idx_1798_);
v_struct_1799_ = lean_ctor_get(v_t_1746_, 2);
lean_inc_ref(v_struct_1799_);
lean_dec_ref_known(v_t_1746_, 3);
v___x_1800_ = lean_apply_3(v_proj_1758_, v_typeName_1797_, v_idx_1798_, v_struct_1799_);
return v___x_1800_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvar___override(lean_object* v_deBruijnIndex_1801_){
_start:
{
uint64_t v___x_1802_; uint64_t v___x_1803_; uint64_t v___x_1804_; uint32_t v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; uint32_t v___x_1808_; uint8_t v___x_1809_; uint64_t v___x_1810_; lean_object* v___x_1811_; 
v___x_1802_ = 7ULL;
v___x_1803_ = lean_uint64_of_nat(v_deBruijnIndex_1801_);
v___x_1804_ = lean_uint64_mix_hash(v___x_1802_, v___x_1803_);
v___x_1805_ = lean_uint64_to_uint32(v___x_1804_);
v___x_1806_ = lean_unsigned_to_nat(1u);
v___x_1807_ = lean_nat_add(v_deBruijnIndex_1801_, v___x_1806_);
v___x_1808_ = 0;
v___x_1809_ = 0;
v___x_1810_ = lean_expr_mk_data(v___x_1805_, v___x_1807_, v___x_1808_, v___x_1809_, v___x_1809_, v___x_1809_, v___x_1809_);
v___x_1811_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1811_, 0, v_deBruijnIndex_1801_);
lean_ctor_set_uint64(v___x_1811_, sizeof(void*)*1, v___x_1810_);
return v___x_1811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvar___override(lean_object* v_fvarId_1812_){
_start:
{
uint64_t v___x_1813_; uint64_t v___x_1814_; uint64_t v___x_1815_; uint32_t v___x_1816_; lean_object* v___x_1817_; uint32_t v___x_1818_; uint8_t v___x_1819_; uint8_t v___x_1820_; uint64_t v___x_1821_; lean_object* v___x_1822_; 
v___x_1813_ = 13ULL;
v___x_1814_ = l_Lean_instHashableFVarId_hash(v_fvarId_1812_);
v___x_1815_ = lean_uint64_mix_hash(v___x_1813_, v___x_1814_);
v___x_1816_ = lean_uint64_to_uint32(v___x_1815_);
v___x_1817_ = lean_unsigned_to_nat(0u);
v___x_1818_ = 0;
v___x_1819_ = 1;
v___x_1820_ = 0;
v___x_1821_ = lean_expr_mk_data(v___x_1816_, v___x_1817_, v___x_1818_, v___x_1819_, v___x_1820_, v___x_1820_, v___x_1820_);
v___x_1822_ = lean_alloc_ctor(1, 1, 8);
lean_ctor_set(v___x_1822_, 0, v_fvarId_1812_);
lean_ctor_set_uint64(v___x_1822_, sizeof(void*)*1, v___x_1821_);
return v___x_1822_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvar___override(lean_object* v_mvarId_1823_){
_start:
{
uint64_t v___x_1824_; uint64_t v___x_1825_; uint64_t v___x_1826_; uint32_t v___x_1827_; lean_object* v___x_1828_; uint32_t v___x_1829_; uint8_t v___x_1830_; uint8_t v___x_1831_; uint64_t v___x_1832_; lean_object* v___x_1833_; 
v___x_1824_ = 17ULL;
v___x_1825_ = l_Lean_instHashableMVarId_hash(v_mvarId_1823_);
v___x_1826_ = lean_uint64_mix_hash(v___x_1824_, v___x_1825_);
v___x_1827_ = lean_uint64_to_uint32(v___x_1826_);
v___x_1828_ = lean_unsigned_to_nat(0u);
v___x_1829_ = 0;
v___x_1830_ = 0;
v___x_1831_ = 1;
v___x_1832_ = lean_expr_mk_data(v___x_1827_, v___x_1828_, v___x_1829_, v___x_1830_, v___x_1831_, v___x_1830_, v___x_1830_);
v___x_1833_ = lean_alloc_ctor(2, 1, 8);
lean_ctor_set(v___x_1833_, 0, v_mvarId_1823_);
lean_ctor_set_uint64(v___x_1833_, sizeof(void*)*1, v___x_1832_);
return v___x_1833_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sort___override(lean_object* v_u_1834_){
_start:
{
uint64_t v___x_1835_; uint64_t v___x_1836_; uint64_t v___x_1837_; uint32_t v___x_1838_; lean_object* v___x_1839_; uint32_t v___x_1840_; uint8_t v___x_1841_; uint8_t v___x_1842_; uint8_t v___x_1843_; uint64_t v___x_1844_; lean_object* v___x_1845_; 
v___x_1835_ = 11ULL;
v___x_1836_ = l_Lean_Level_hash(v_u_1834_);
v___x_1837_ = lean_uint64_mix_hash(v___x_1835_, v___x_1836_);
v___x_1838_ = lean_uint64_to_uint32(v___x_1837_);
v___x_1839_ = lean_unsigned_to_nat(0u);
v___x_1840_ = 0;
v___x_1841_ = 0;
v___x_1842_ = l_Lean_Level_hasMVar(v_u_1834_);
v___x_1843_ = l_Lean_Level_hasParam(v_u_1834_);
v___x_1844_ = lean_expr_mk_data(v___x_1838_, v___x_1839_, v___x_1840_, v___x_1841_, v___x_1841_, v___x_1842_, v___x_1843_);
v___x_1845_ = lean_alloc_ctor(3, 1, 8);
lean_ctor_set(v___x_1845_, 0, v_u_1834_);
lean_ctor_set_uint64(v___x_1845_, sizeof(void*)*1, v___x_1844_);
return v___x_1845_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app___override(lean_object* v_fn_1846_, lean_object* v_arg_1847_){
_start:
{
uint64_t v___x_1848_; uint64_t v___x_1849_; uint64_t v___x_1850_; lean_object* v___x_1851_; 
v___x_1848_ = lean_expr_data(v_fn_1846_);
v___x_1849_ = lean_expr_data(v_arg_1847_);
v___x_1850_ = lean_expr_mk_app_data(v___x_1848_, v___x_1849_);
v___x_1851_ = lean_alloc_ctor(5, 2, 8);
lean_ctor_set(v___x_1851_, 0, v_fn_1846_);
lean_ctor_set(v___x_1851_, 1, v_arg_1847_);
lean_ctor_set_uint64(v___x_1851_, sizeof(void*)*2, v___x_1850_);
return v___x_1851_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lam___override(lean_object* v_binderName_1852_, lean_object* v_binderType_1853_, lean_object* v_body_1854_, uint8_t v_binderInfo_1855_){
_start:
{
uint32_t v___x_1856_; uint64_t v___x_1857_; uint32_t v___x_1858_; uint32_t v___x_1859_; uint64_t v___x_1860_; uint32_t v___x_1861_; uint32_t v___x_1862_; uint8_t v___y_1864_; lean_object* v___y_1865_; uint8_t v___y_1866_; uint8_t v___y_1867_; uint32_t v___y_1868_; uint8_t v___y_1869_; lean_object* v___y_1873_; uint8_t v___y_1874_; uint32_t v___y_1875_; uint8_t v___y_1876_; uint8_t v___y_1877_; lean_object* v___y_1881_; uint8_t v___y_1882_; uint32_t v___y_1883_; uint8_t v___y_1884_; lean_object* v___y_1888_; uint32_t v___y_1889_; uint8_t v___y_1890_; lean_object* v___y_1894_; uint32_t v___y_1895_; lean_object* v___y_1901_; uint32_t v___x_1907_; lean_object* v___x_1908_; uint32_t v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; uint8_t v___x_1913_; 
v___x_1856_ = 29;
v___x_1857_ = lean_expr_data(v_binderType_1853_);
v___x_1858_ = lean_uint64_to_uint32(v___x_1857_);
v___x_1859_ = lean_uint32_mix_hash(v___x_1856_, v___x_1858_);
v___x_1860_ = lean_expr_data(v_body_1854_);
v___x_1861_ = lean_uint64_to_uint32(v___x_1860_);
v___x_1862_ = lean_uint32_mix_hash(v___x_1859_, v___x_1861_);
v___x_1907_ = l_Lean_Expr_Data_looseBVarRange(v___x_1857_);
v___x_1908_ = lean_uint32_to_nat(v___x_1907_);
v___x_1909_ = l_Lean_Expr_Data_looseBVarRange(v___x_1860_);
v___x_1910_ = lean_uint32_to_nat(v___x_1909_);
v___x_1911_ = lean_unsigned_to_nat(1u);
v___x_1912_ = lean_nat_sub(v___x_1910_, v___x_1911_);
lean_dec(v___x_1910_);
v___x_1913_ = lean_nat_dec_le(v___x_1908_, v___x_1912_);
if (v___x_1913_ == 0)
{
lean_dec(v___x_1912_);
v___y_1901_ = v___x_1908_;
goto v___jp_1900_;
}
else
{
lean_dec(v___x_1908_);
v___y_1901_ = v___x_1912_;
goto v___jp_1900_;
}
v___jp_1863_:
{
uint64_t v___x_1870_; lean_object* v___x_1871_; 
v___x_1870_ = lean_expr_mk_data(v___x_1862_, v___y_1865_, v___y_1868_, v___y_1866_, v___y_1867_, v___y_1864_, v___y_1869_);
v___x_1871_ = lean_alloc_ctor(6, 3, 9);
lean_ctor_set(v___x_1871_, 0, v_binderName_1852_);
lean_ctor_set(v___x_1871_, 1, v_binderType_1853_);
lean_ctor_set(v___x_1871_, 2, v_body_1854_);
lean_ctor_set_uint64(v___x_1871_, sizeof(void*)*3, v___x_1870_);
lean_ctor_set_uint8(v___x_1871_, sizeof(void*)*3 + 8, v_binderInfo_1855_);
return v___x_1871_;
}
v___jp_1872_:
{
uint8_t v___x_1878_; 
v___x_1878_ = l_Lean_Expr_Data_hasLevelParam(v___x_1857_);
if (v___x_1878_ == 0)
{
uint8_t v___x_1879_; 
v___x_1879_ = l_Lean_Expr_Data_hasLevelParam(v___x_1860_);
v___y_1864_ = v___y_1877_;
v___y_1865_ = v___y_1873_;
v___y_1866_ = v___y_1874_;
v___y_1867_ = v___y_1876_;
v___y_1868_ = v___y_1875_;
v___y_1869_ = v___x_1879_;
goto v___jp_1863_;
}
else
{
v___y_1864_ = v___y_1877_;
v___y_1865_ = v___y_1873_;
v___y_1866_ = v___y_1874_;
v___y_1867_ = v___y_1876_;
v___y_1868_ = v___y_1875_;
v___y_1869_ = v___x_1878_;
goto v___jp_1863_;
}
}
v___jp_1880_:
{
uint8_t v___x_1885_; 
v___x_1885_ = l_Lean_Expr_Data_hasLevelMVar(v___x_1857_);
if (v___x_1885_ == 0)
{
uint8_t v___x_1886_; 
v___x_1886_ = l_Lean_Expr_Data_hasLevelMVar(v___x_1860_);
v___y_1873_ = v___y_1881_;
v___y_1874_ = v___y_1882_;
v___y_1875_ = v___y_1883_;
v___y_1876_ = v___y_1884_;
v___y_1877_ = v___x_1886_;
goto v___jp_1872_;
}
else
{
v___y_1873_ = v___y_1881_;
v___y_1874_ = v___y_1882_;
v___y_1875_ = v___y_1883_;
v___y_1876_ = v___y_1884_;
v___y_1877_ = v___x_1885_;
goto v___jp_1872_;
}
}
v___jp_1887_:
{
uint8_t v___x_1891_; 
v___x_1891_ = l_Lean_Expr_Data_hasExprMVar(v___x_1857_);
if (v___x_1891_ == 0)
{
uint8_t v___x_1892_; 
v___x_1892_ = l_Lean_Expr_Data_hasExprMVar(v___x_1860_);
v___y_1881_ = v___y_1888_;
v___y_1882_ = v___y_1890_;
v___y_1883_ = v___y_1889_;
v___y_1884_ = v___x_1892_;
goto v___jp_1880_;
}
else
{
v___y_1881_ = v___y_1888_;
v___y_1882_ = v___y_1890_;
v___y_1883_ = v___y_1889_;
v___y_1884_ = v___x_1891_;
goto v___jp_1880_;
}
}
v___jp_1893_:
{
uint32_t v___x_1896_; uint32_t v___x_1897_; uint8_t v___x_1898_; 
v___x_1896_ = 1;
v___x_1897_ = lean_uint32_add(v___y_1895_, v___x_1896_);
v___x_1898_ = l_Lean_Expr_Data_hasFVar(v___x_1857_);
if (v___x_1898_ == 0)
{
uint8_t v___x_1899_; 
v___x_1899_ = l_Lean_Expr_Data_hasFVar(v___x_1860_);
v___y_1888_ = v___y_1894_;
v___y_1889_ = v___x_1897_;
v___y_1890_ = v___x_1899_;
goto v___jp_1887_;
}
else
{
v___y_1888_ = v___y_1894_;
v___y_1889_ = v___x_1897_;
v___y_1890_ = v___x_1898_;
goto v___jp_1887_;
}
}
v___jp_1900_:
{
uint8_t v___x_1902_; uint32_t v___x_1903_; uint8_t v___x_1904_; uint32_t v___x_1905_; uint8_t v___x_1906_; 
v___x_1902_ = l_Lean_Expr_Data_approxDepth(v___x_1857_);
v___x_1903_ = lean_uint8_to_uint32(v___x_1902_);
v___x_1904_ = l_Lean_Expr_Data_approxDepth(v___x_1860_);
v___x_1905_ = lean_uint8_to_uint32(v___x_1904_);
v___x_1906_ = lean_uint32_dec_le(v___x_1903_, v___x_1905_);
if (v___x_1906_ == 0)
{
v___y_1894_ = v___y_1901_;
v___y_1895_ = v___x_1903_;
goto v___jp_1893_;
}
else
{
v___y_1894_ = v___y_1901_;
v___y_1895_ = v___x_1905_;
goto v___jp_1893_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lam___override___boxed(lean_object* v_binderName_1914_, lean_object* v_binderType_1915_, lean_object* v_body_1916_, lean_object* v_binderInfo_1917_){
_start:
{
uint8_t v_binderInfo_boxed_1918_; lean_object* v_res_1919_; 
v_binderInfo_boxed_1918_ = lean_unbox(v_binderInfo_1917_);
v_res_1919_ = l_Lean_Expr_lam___override(v_binderName_1914_, v_binderType_1915_, v_body_1916_, v_binderInfo_boxed_1918_);
return v_res_1919_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallE___override(lean_object* v_binderName_1920_, lean_object* v_binderType_1921_, lean_object* v_body_1922_, uint8_t v_binderInfo_1923_){
_start:
{
uint32_t v___x_1924_; uint64_t v___x_1925_; uint32_t v___x_1926_; uint32_t v___x_1927_; uint64_t v___x_1928_; uint32_t v___x_1929_; uint32_t v___x_1930_; lean_object* v___y_1932_; uint8_t v___y_1933_; uint8_t v___y_1934_; uint32_t v___y_1935_; uint8_t v___y_1936_; uint8_t v___y_1937_; lean_object* v___y_1941_; uint8_t v___y_1942_; uint32_t v___y_1943_; uint8_t v___y_1944_; uint8_t v___y_1945_; lean_object* v___y_1949_; uint8_t v___y_1950_; uint32_t v___y_1951_; uint8_t v___y_1952_; lean_object* v___y_1956_; uint32_t v___y_1957_; uint8_t v___y_1958_; lean_object* v___y_1962_; uint32_t v___y_1963_; lean_object* v___y_1969_; uint32_t v___x_1975_; lean_object* v___x_1976_; uint32_t v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; uint8_t v___x_1981_; 
v___x_1924_ = 31;
v___x_1925_ = lean_expr_data(v_binderType_1921_);
v___x_1926_ = lean_uint64_to_uint32(v___x_1925_);
v___x_1927_ = lean_uint32_mix_hash(v___x_1924_, v___x_1926_);
v___x_1928_ = lean_expr_data(v_body_1922_);
v___x_1929_ = lean_uint64_to_uint32(v___x_1928_);
v___x_1930_ = lean_uint32_mix_hash(v___x_1927_, v___x_1929_);
v___x_1975_ = l_Lean_Expr_Data_looseBVarRange(v___x_1925_);
v___x_1976_ = lean_uint32_to_nat(v___x_1975_);
v___x_1977_ = l_Lean_Expr_Data_looseBVarRange(v___x_1928_);
v___x_1978_ = lean_uint32_to_nat(v___x_1977_);
v___x_1979_ = lean_unsigned_to_nat(1u);
v___x_1980_ = lean_nat_sub(v___x_1978_, v___x_1979_);
lean_dec(v___x_1978_);
v___x_1981_ = lean_nat_dec_le(v___x_1976_, v___x_1980_);
if (v___x_1981_ == 0)
{
lean_dec(v___x_1980_);
v___y_1969_ = v___x_1976_;
goto v___jp_1968_;
}
else
{
lean_dec(v___x_1976_);
v___y_1969_ = v___x_1980_;
goto v___jp_1968_;
}
v___jp_1931_:
{
uint64_t v___x_1938_; lean_object* v___x_1939_; 
v___x_1938_ = lean_expr_mk_data(v___x_1930_, v___y_1932_, v___y_1935_, v___y_1934_, v___y_1936_, v___y_1933_, v___y_1937_);
v___x_1939_ = lean_alloc_ctor(7, 3, 9);
lean_ctor_set(v___x_1939_, 0, v_binderName_1920_);
lean_ctor_set(v___x_1939_, 1, v_binderType_1921_);
lean_ctor_set(v___x_1939_, 2, v_body_1922_);
lean_ctor_set_uint64(v___x_1939_, sizeof(void*)*3, v___x_1938_);
lean_ctor_set_uint8(v___x_1939_, sizeof(void*)*3 + 8, v_binderInfo_1923_);
return v___x_1939_;
}
v___jp_1940_:
{
uint8_t v___x_1946_; 
v___x_1946_ = l_Lean_Expr_Data_hasLevelParam(v___x_1925_);
if (v___x_1946_ == 0)
{
uint8_t v___x_1947_; 
v___x_1947_ = l_Lean_Expr_Data_hasLevelParam(v___x_1928_);
v___y_1932_ = v___y_1941_;
v___y_1933_ = v___y_1945_;
v___y_1934_ = v___y_1942_;
v___y_1935_ = v___y_1943_;
v___y_1936_ = v___y_1944_;
v___y_1937_ = v___x_1947_;
goto v___jp_1931_;
}
else
{
v___y_1932_ = v___y_1941_;
v___y_1933_ = v___y_1945_;
v___y_1934_ = v___y_1942_;
v___y_1935_ = v___y_1943_;
v___y_1936_ = v___y_1944_;
v___y_1937_ = v___x_1946_;
goto v___jp_1931_;
}
}
v___jp_1948_:
{
uint8_t v___x_1953_; 
v___x_1953_ = l_Lean_Expr_Data_hasLevelMVar(v___x_1925_);
if (v___x_1953_ == 0)
{
uint8_t v___x_1954_; 
v___x_1954_ = l_Lean_Expr_Data_hasLevelMVar(v___x_1928_);
v___y_1941_ = v___y_1949_;
v___y_1942_ = v___y_1950_;
v___y_1943_ = v___y_1951_;
v___y_1944_ = v___y_1952_;
v___y_1945_ = v___x_1954_;
goto v___jp_1940_;
}
else
{
v___y_1941_ = v___y_1949_;
v___y_1942_ = v___y_1950_;
v___y_1943_ = v___y_1951_;
v___y_1944_ = v___y_1952_;
v___y_1945_ = v___x_1953_;
goto v___jp_1940_;
}
}
v___jp_1955_:
{
uint8_t v___x_1959_; 
v___x_1959_ = l_Lean_Expr_Data_hasExprMVar(v___x_1925_);
if (v___x_1959_ == 0)
{
uint8_t v___x_1960_; 
v___x_1960_ = l_Lean_Expr_Data_hasExprMVar(v___x_1928_);
v___y_1949_ = v___y_1956_;
v___y_1950_ = v___y_1958_;
v___y_1951_ = v___y_1957_;
v___y_1952_ = v___x_1960_;
goto v___jp_1948_;
}
else
{
v___y_1949_ = v___y_1956_;
v___y_1950_ = v___y_1958_;
v___y_1951_ = v___y_1957_;
v___y_1952_ = v___x_1959_;
goto v___jp_1948_;
}
}
v___jp_1961_:
{
uint32_t v___x_1964_; uint32_t v___x_1965_; uint8_t v___x_1966_; 
v___x_1964_ = 1;
v___x_1965_ = lean_uint32_add(v___y_1963_, v___x_1964_);
v___x_1966_ = l_Lean_Expr_Data_hasFVar(v___x_1925_);
if (v___x_1966_ == 0)
{
uint8_t v___x_1967_; 
v___x_1967_ = l_Lean_Expr_Data_hasFVar(v___x_1928_);
v___y_1956_ = v___y_1962_;
v___y_1957_ = v___x_1965_;
v___y_1958_ = v___x_1967_;
goto v___jp_1955_;
}
else
{
v___y_1956_ = v___y_1962_;
v___y_1957_ = v___x_1965_;
v___y_1958_ = v___x_1966_;
goto v___jp_1955_;
}
}
v___jp_1968_:
{
uint8_t v___x_1970_; uint32_t v___x_1971_; uint8_t v___x_1972_; uint32_t v___x_1973_; uint8_t v___x_1974_; 
v___x_1970_ = l_Lean_Expr_Data_approxDepth(v___x_1925_);
v___x_1971_ = lean_uint8_to_uint32(v___x_1970_);
v___x_1972_ = l_Lean_Expr_Data_approxDepth(v___x_1928_);
v___x_1973_ = lean_uint8_to_uint32(v___x_1972_);
v___x_1974_ = lean_uint32_dec_le(v___x_1971_, v___x_1973_);
if (v___x_1974_ == 0)
{
v___y_1962_ = v___y_1969_;
v___y_1963_ = v___x_1971_;
goto v___jp_1961_;
}
else
{
v___y_1962_ = v___y_1969_;
v___y_1963_ = v___x_1973_;
goto v___jp_1961_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallE___override___boxed(lean_object* v_binderName_1982_, lean_object* v_binderType_1983_, lean_object* v_body_1984_, lean_object* v_binderInfo_1985_){
_start:
{
uint8_t v_binderInfo_boxed_1986_; lean_object* v_res_1987_; 
v_binderInfo_boxed_1986_ = lean_unbox(v_binderInfo_1985_);
v_res_1987_ = l_Lean_Expr_forallE___override(v_binderName_1982_, v_binderType_1983_, v_body_1984_, v_binderInfo_boxed_1986_);
return v_res_1987_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letE___override(lean_object* v_declName_1988_, lean_object* v_type_1989_, lean_object* v_value_1990_, lean_object* v_body_1991_, uint8_t v_nondep_1992_){
_start:
{
uint8_t v___y_1994_; lean_object* v___y_1995_; uint32_t v___y_1996_; uint8_t v___y_1997_; uint8_t v___y_1998_; uint32_t v___y_1999_; uint8_t v___y_2000_; uint8_t v___x_2003_; lean_object* v___y_2005_; uint64_t v___y_2006_; uint32_t v___y_2007_; uint64_t v___y_2008_; uint64_t v___y_2009_; uint8_t v___y_2010_; uint32_t v___y_2011_; uint8_t v___y_2012_; uint8_t v___y_2013_; lean_object* v___y_2018_; uint32_t v___y_2019_; uint64_t v___y_2020_; uint64_t v___y_2021_; uint64_t v___y_2022_; uint8_t v___y_2023_; uint32_t v___y_2024_; uint8_t v___y_2025_; lean_object* v___y_2030_; uint64_t v___y_2031_; uint32_t v___y_2032_; uint64_t v___y_2033_; uint64_t v___y_2034_; uint32_t v___y_2035_; uint8_t v___y_2036_; lean_object* v___y_2041_; uint32_t v___y_2042_; uint64_t v___y_2043_; uint64_t v___y_2044_; uint64_t v___y_2045_; uint32_t v___y_2046_; lean_object* v___y_2053_; uint64_t v___y_2054_; uint32_t v___y_2055_; uint64_t v___y_2056_; uint64_t v___y_2057_; uint32_t v___y_2058_; uint64_t v___y_2063_; uint32_t v___y_2064_; uint64_t v___y_2065_; uint64_t v___y_2066_; lean_object* v___y_2067_; uint32_t v___y_2074_; uint64_t v___y_2075_; uint64_t v___y_2076_; uint64_t v___y_2077_; lean_object* v___y_2078_; uint32_t v___y_2085_; 
v___x_2003_ = 1;
if (v_nondep_1992_ == 0)
{
uint32_t v___x_2100_; 
v___x_2100_ = 37;
v___y_2085_ = v___x_2100_;
goto v___jp_2084_;
}
else
{
uint32_t v___x_2101_; 
v___x_2101_ = 41;
v___y_2085_ = v___x_2101_;
goto v___jp_2084_;
}
v___jp_1993_:
{
uint64_t v___x_2001_; lean_object* v___x_2002_; 
v___x_2001_ = lean_expr_mk_data(v___y_1996_, v___y_1995_, v___y_1999_, v___y_1997_, v___y_1998_, v___y_1994_, v___y_2000_);
v___x_2002_ = lean_alloc_ctor(8, 4, 9);
lean_ctor_set(v___x_2002_, 0, v_declName_1988_);
lean_ctor_set(v___x_2002_, 1, v_type_1989_);
lean_ctor_set(v___x_2002_, 2, v_value_1990_);
lean_ctor_set(v___x_2002_, 3, v_body_1991_);
lean_ctor_set_uint64(v___x_2002_, sizeof(void*)*4, v___x_2001_);
lean_ctor_set_uint8(v___x_2002_, sizeof(void*)*4 + 8, v_nondep_1992_);
return v___x_2002_;
}
v___jp_2004_:
{
uint8_t v___x_2014_; 
v___x_2014_ = l_Lean_Expr_Data_hasLevelParam(v___y_2006_);
if (v___x_2014_ == 0)
{
uint8_t v___x_2015_; 
v___x_2015_ = l_Lean_Expr_Data_hasLevelParam(v___y_2009_);
if (v___x_2015_ == 0)
{
uint8_t v___x_2016_; 
v___x_2016_ = l_Lean_Expr_Data_hasLevelParam(v___y_2008_);
v___y_1994_ = v___y_2013_;
v___y_1995_ = v___y_2005_;
v___y_1996_ = v___y_2007_;
v___y_1997_ = v___y_2010_;
v___y_1998_ = v___y_2012_;
v___y_1999_ = v___y_2011_;
v___y_2000_ = v___x_2016_;
goto v___jp_1993_;
}
else
{
v___y_1994_ = v___y_2013_;
v___y_1995_ = v___y_2005_;
v___y_1996_ = v___y_2007_;
v___y_1997_ = v___y_2010_;
v___y_1998_ = v___y_2012_;
v___y_1999_ = v___y_2011_;
v___y_2000_ = v___x_2003_;
goto v___jp_1993_;
}
}
else
{
v___y_1994_ = v___y_2013_;
v___y_1995_ = v___y_2005_;
v___y_1996_ = v___y_2007_;
v___y_1997_ = v___y_2010_;
v___y_1998_ = v___y_2012_;
v___y_1999_ = v___y_2011_;
v___y_2000_ = v___x_2003_;
goto v___jp_1993_;
}
}
v___jp_2017_:
{
uint8_t v___x_2026_; 
v___x_2026_ = l_Lean_Expr_Data_hasLevelMVar(v___y_2020_);
if (v___x_2026_ == 0)
{
uint8_t v___x_2027_; 
v___x_2027_ = l_Lean_Expr_Data_hasLevelMVar(v___y_2022_);
if (v___x_2027_ == 0)
{
uint8_t v___x_2028_; 
v___x_2028_ = l_Lean_Expr_Data_hasLevelMVar(v___y_2021_);
v___y_2005_ = v___y_2018_;
v___y_2006_ = v___y_2020_;
v___y_2007_ = v___y_2019_;
v___y_2008_ = v___y_2021_;
v___y_2009_ = v___y_2022_;
v___y_2010_ = v___y_2023_;
v___y_2011_ = v___y_2024_;
v___y_2012_ = v___y_2025_;
v___y_2013_ = v___x_2028_;
goto v___jp_2004_;
}
else
{
v___y_2005_ = v___y_2018_;
v___y_2006_ = v___y_2020_;
v___y_2007_ = v___y_2019_;
v___y_2008_ = v___y_2021_;
v___y_2009_ = v___y_2022_;
v___y_2010_ = v___y_2023_;
v___y_2011_ = v___y_2024_;
v___y_2012_ = v___y_2025_;
v___y_2013_ = v___x_2003_;
goto v___jp_2004_;
}
}
else
{
v___y_2005_ = v___y_2018_;
v___y_2006_ = v___y_2020_;
v___y_2007_ = v___y_2019_;
v___y_2008_ = v___y_2021_;
v___y_2009_ = v___y_2022_;
v___y_2010_ = v___y_2023_;
v___y_2011_ = v___y_2024_;
v___y_2012_ = v___y_2025_;
v___y_2013_ = v___x_2003_;
goto v___jp_2004_;
}
}
v___jp_2029_:
{
uint8_t v___x_2037_; 
v___x_2037_ = l_Lean_Expr_Data_hasExprMVar(v___y_2031_);
if (v___x_2037_ == 0)
{
uint8_t v___x_2038_; 
v___x_2038_ = l_Lean_Expr_Data_hasExprMVar(v___y_2034_);
if (v___x_2038_ == 0)
{
uint8_t v___x_2039_; 
v___x_2039_ = l_Lean_Expr_Data_hasExprMVar(v___y_2033_);
v___y_2018_ = v___y_2030_;
v___y_2019_ = v___y_2032_;
v___y_2020_ = v___y_2031_;
v___y_2021_ = v___y_2033_;
v___y_2022_ = v___y_2034_;
v___y_2023_ = v___y_2036_;
v___y_2024_ = v___y_2035_;
v___y_2025_ = v___x_2039_;
goto v___jp_2017_;
}
else
{
v___y_2018_ = v___y_2030_;
v___y_2019_ = v___y_2032_;
v___y_2020_ = v___y_2031_;
v___y_2021_ = v___y_2033_;
v___y_2022_ = v___y_2034_;
v___y_2023_ = v___y_2036_;
v___y_2024_ = v___y_2035_;
v___y_2025_ = v___x_2003_;
goto v___jp_2017_;
}
}
else
{
v___y_2018_ = v___y_2030_;
v___y_2019_ = v___y_2032_;
v___y_2020_ = v___y_2031_;
v___y_2021_ = v___y_2033_;
v___y_2022_ = v___y_2034_;
v___y_2023_ = v___y_2036_;
v___y_2024_ = v___y_2035_;
v___y_2025_ = v___x_2003_;
goto v___jp_2017_;
}
}
v___jp_2040_:
{
uint32_t v___x_2047_; uint32_t v___x_2048_; uint8_t v___x_2049_; 
v___x_2047_ = 1;
v___x_2048_ = lean_uint32_add(v___y_2046_, v___x_2047_);
v___x_2049_ = l_Lean_Expr_Data_hasFVar(v___y_2043_);
if (v___x_2049_ == 0)
{
uint8_t v___x_2050_; 
v___x_2050_ = l_Lean_Expr_Data_hasFVar(v___y_2045_);
if (v___x_2050_ == 0)
{
uint8_t v___x_2051_; 
v___x_2051_ = l_Lean_Expr_Data_hasFVar(v___y_2044_);
v___y_2030_ = v___y_2041_;
v___y_2031_ = v___y_2043_;
v___y_2032_ = v___y_2042_;
v___y_2033_ = v___y_2044_;
v___y_2034_ = v___y_2045_;
v___y_2035_ = v___x_2048_;
v___y_2036_ = v___x_2051_;
goto v___jp_2029_;
}
else
{
v___y_2030_ = v___y_2041_;
v___y_2031_ = v___y_2043_;
v___y_2032_ = v___y_2042_;
v___y_2033_ = v___y_2044_;
v___y_2034_ = v___y_2045_;
v___y_2035_ = v___x_2048_;
v___y_2036_ = v___x_2003_;
goto v___jp_2029_;
}
}
else
{
v___y_2030_ = v___y_2041_;
v___y_2031_ = v___y_2043_;
v___y_2032_ = v___y_2042_;
v___y_2033_ = v___y_2044_;
v___y_2034_ = v___y_2045_;
v___y_2035_ = v___x_2048_;
v___y_2036_ = v___x_2003_;
goto v___jp_2029_;
}
}
v___jp_2052_:
{
uint8_t v___x_2059_; uint32_t v___x_2060_; uint8_t v___x_2061_; 
v___x_2059_ = l_Lean_Expr_Data_approxDepth(v___y_2056_);
v___x_2060_ = lean_uint8_to_uint32(v___x_2059_);
v___x_2061_ = lean_uint32_dec_le(v___y_2058_, v___x_2060_);
if (v___x_2061_ == 0)
{
v___y_2041_ = v___y_2053_;
v___y_2042_ = v___y_2055_;
v___y_2043_ = v___y_2054_;
v___y_2044_ = v___y_2056_;
v___y_2045_ = v___y_2057_;
v___y_2046_ = v___y_2058_;
goto v___jp_2040_;
}
else
{
v___y_2041_ = v___y_2053_;
v___y_2042_ = v___y_2055_;
v___y_2043_ = v___y_2054_;
v___y_2044_ = v___y_2056_;
v___y_2045_ = v___y_2057_;
v___y_2046_ = v___x_2060_;
goto v___jp_2040_;
}
}
v___jp_2062_:
{
uint8_t v___x_2068_; uint32_t v___x_2069_; uint8_t v___x_2070_; uint32_t v___x_2071_; uint8_t v___x_2072_; 
v___x_2068_ = l_Lean_Expr_Data_approxDepth(v___y_2063_);
v___x_2069_ = lean_uint8_to_uint32(v___x_2068_);
v___x_2070_ = l_Lean_Expr_Data_approxDepth(v___y_2066_);
v___x_2071_ = lean_uint8_to_uint32(v___x_2070_);
v___x_2072_ = lean_uint32_dec_le(v___x_2069_, v___x_2071_);
if (v___x_2072_ == 0)
{
v___y_2053_ = v___y_2067_;
v___y_2054_ = v___y_2063_;
v___y_2055_ = v___y_2064_;
v___y_2056_ = v___y_2065_;
v___y_2057_ = v___y_2066_;
v___y_2058_ = v___x_2069_;
goto v___jp_2052_;
}
else
{
v___y_2053_ = v___y_2067_;
v___y_2054_ = v___y_2063_;
v___y_2055_ = v___y_2064_;
v___y_2056_ = v___y_2065_;
v___y_2057_ = v___y_2066_;
v___y_2058_ = v___x_2071_;
goto v___jp_2052_;
}
}
v___jp_2073_:
{
uint32_t v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; uint8_t v___x_2083_; 
v___x_2079_ = l_Lean_Expr_Data_looseBVarRange(v___y_2076_);
v___x_2080_ = lean_uint32_to_nat(v___x_2079_);
v___x_2081_ = lean_unsigned_to_nat(1u);
v___x_2082_ = lean_nat_sub(v___x_2080_, v___x_2081_);
lean_dec(v___x_2080_);
v___x_2083_ = lean_nat_dec_le(v___y_2078_, v___x_2082_);
if (v___x_2083_ == 0)
{
lean_dec(v___x_2082_);
v___y_2063_ = v___y_2075_;
v___y_2064_ = v___y_2074_;
v___y_2065_ = v___y_2076_;
v___y_2066_ = v___y_2077_;
v___y_2067_ = v___y_2078_;
goto v___jp_2062_;
}
else
{
lean_dec(v___y_2078_);
v___y_2063_ = v___y_2075_;
v___y_2064_ = v___y_2074_;
v___y_2065_ = v___y_2076_;
v___y_2066_ = v___y_2077_;
v___y_2067_ = v___x_2082_;
goto v___jp_2062_;
}
}
v___jp_2084_:
{
uint64_t v___x_2086_; uint32_t v___x_2087_; uint32_t v___x_2088_; uint64_t v___x_2089_; uint32_t v___x_2090_; uint32_t v___x_2091_; uint64_t v___x_2092_; uint32_t v___x_2093_; uint32_t v___x_2094_; uint32_t v___x_2095_; lean_object* v___x_2096_; uint32_t v___x_2097_; lean_object* v___x_2098_; uint8_t v___x_2099_; 
v___x_2086_ = lean_expr_data(v_type_1989_);
v___x_2087_ = lean_uint64_to_uint32(v___x_2086_);
v___x_2088_ = lean_uint32_mix_hash(v___y_2085_, v___x_2087_);
v___x_2089_ = lean_expr_data(v_value_1990_);
v___x_2090_ = lean_uint64_to_uint32(v___x_2089_);
v___x_2091_ = lean_uint32_mix_hash(v___x_2088_, v___x_2090_);
v___x_2092_ = lean_expr_data(v_body_1991_);
v___x_2093_ = lean_uint64_to_uint32(v___x_2092_);
v___x_2094_ = lean_uint32_mix_hash(v___x_2091_, v___x_2093_);
v___x_2095_ = l_Lean_Expr_Data_looseBVarRange(v___x_2086_);
v___x_2096_ = lean_uint32_to_nat(v___x_2095_);
v___x_2097_ = l_Lean_Expr_Data_looseBVarRange(v___x_2089_);
v___x_2098_ = lean_uint32_to_nat(v___x_2097_);
v___x_2099_ = lean_nat_dec_le(v___x_2096_, v___x_2098_);
if (v___x_2099_ == 0)
{
lean_dec(v___x_2098_);
v___y_2074_ = v___x_2094_;
v___y_2075_ = v___x_2086_;
v___y_2076_ = v___x_2092_;
v___y_2077_ = v___x_2089_;
v___y_2078_ = v___x_2096_;
goto v___jp_2073_;
}
else
{
lean_dec(v___x_2096_);
v___y_2074_ = v___x_2094_;
v___y_2075_ = v___x_2086_;
v___y_2076_ = v___x_2092_;
v___y_2077_ = v___x_2089_;
v___y_2078_ = v___x_2098_;
goto v___jp_2073_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letE___override___boxed(lean_object* v_declName_2102_, lean_object* v_type_2103_, lean_object* v_value_2104_, lean_object* v_body_2105_, lean_object* v_nondep_2106_){
_start:
{
uint8_t v_nondep_boxed_2107_; lean_object* v_res_2108_; 
v_nondep_boxed_2107_ = lean_unbox(v_nondep_2106_);
v_res_2108_ = l_Lean_Expr_letE___override(v_declName_2102_, v_type_2103_, v_value_2104_, v_body_2105_, v_nondep_boxed_2107_);
return v_res_2108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lit___override(lean_object* v_a_2109_){
_start:
{
uint64_t v___x_2110_; uint64_t v___x_2111_; uint64_t v___x_2112_; uint32_t v___x_2113_; lean_object* v___x_2114_; uint32_t v___x_2115_; uint8_t v___x_2116_; uint64_t v___x_2117_; lean_object* v___x_2118_; 
v___x_2110_ = 3ULL;
v___x_2111_ = l_Lean_Literal_hash(v_a_2109_);
v___x_2112_ = lean_uint64_mix_hash(v___x_2110_, v___x_2111_);
v___x_2113_ = lean_uint64_to_uint32(v___x_2112_);
v___x_2114_ = lean_unsigned_to_nat(0u);
v___x_2115_ = 0;
v___x_2116_ = 0;
v___x_2117_ = lean_expr_mk_data(v___x_2113_, v___x_2114_, v___x_2115_, v___x_2116_, v___x_2116_, v___x_2116_, v___x_2116_);
v___x_2118_ = lean_alloc_ctor(9, 1, 8);
lean_ctor_set(v___x_2118_, 0, v_a_2109_);
lean_ctor_set_uint64(v___x_2118_, sizeof(void*)*1, v___x_2117_);
return v___x_2118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdata___override(lean_object* v_data_2119_, lean_object* v_expr_2120_){
_start:
{
uint32_t v___x_2121_; uint64_t v___x_2122_; uint32_t v___x_2123_; uint32_t v___x_2124_; uint32_t v___x_2125_; lean_object* v___x_2126_; uint8_t v___x_2127_; uint32_t v___x_2128_; uint32_t v___x_2129_; uint32_t v___x_2130_; uint8_t v___x_2131_; uint8_t v___x_2132_; uint8_t v___x_2133_; uint8_t v___x_2134_; uint64_t v___x_2135_; lean_object* v___x_2136_; 
v___x_2121_ = 19;
v___x_2122_ = lean_expr_data(v_expr_2120_);
v___x_2123_ = lean_uint64_to_uint32(v___x_2122_);
v___x_2124_ = lean_uint32_mix_hash(v___x_2121_, v___x_2123_);
v___x_2125_ = l_Lean_Expr_Data_looseBVarRange(v___x_2122_);
v___x_2126_ = lean_uint32_to_nat(v___x_2125_);
v___x_2127_ = l_Lean_Expr_Data_approxDepth(v___x_2122_);
v___x_2128_ = lean_uint8_to_uint32(v___x_2127_);
v___x_2129_ = 1;
v___x_2130_ = lean_uint32_add(v___x_2128_, v___x_2129_);
v___x_2131_ = l_Lean_Expr_Data_hasFVar(v___x_2122_);
v___x_2132_ = l_Lean_Expr_Data_hasExprMVar(v___x_2122_);
v___x_2133_ = l_Lean_Expr_Data_hasLevelMVar(v___x_2122_);
v___x_2134_ = l_Lean_Expr_Data_hasLevelParam(v___x_2122_);
v___x_2135_ = lean_expr_mk_data(v___x_2124_, v___x_2126_, v___x_2130_, v___x_2131_, v___x_2132_, v___x_2133_, v___x_2134_);
v___x_2136_ = lean_alloc_ctor(10, 2, 8);
lean_ctor_set(v___x_2136_, 0, v_data_2119_);
lean_ctor_set(v___x_2136_, 1, v_expr_2120_);
lean_ctor_set_uint64(v___x_2136_, sizeof(void*)*2, v___x_2135_);
return v___x_2136_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_proj___override(lean_object* v_typeName_2137_, lean_object* v_idx_2138_, lean_object* v_struct_2139_){
_start:
{
uint64_t v___x_2140_; uint64_t v___y_2142_; 
v___x_2140_ = 23ULL;
if (lean_obj_tag(v_typeName_2137_) == 0)
{
uint64_t v___x_2162_; 
v___x_2162_ = 1723ULL;
v___y_2142_ = v___x_2162_;
goto v___jp_2141_;
}
else
{
uint64_t v_hash_2163_; 
v_hash_2163_ = lean_ctor_get_uint64(v_typeName_2137_, sizeof(void*)*2);
v___y_2142_ = v_hash_2163_;
goto v___jp_2141_;
}
v___jp_2141_:
{
uint64_t v___x_2143_; uint64_t v___x_2144_; uint64_t v___x_2145_; uint32_t v___x_2146_; uint64_t v___x_2147_; uint32_t v___x_2148_; uint32_t v___x_2149_; uint32_t v___x_2150_; lean_object* v___x_2151_; uint8_t v___x_2152_; uint32_t v___x_2153_; uint32_t v___x_2154_; uint32_t v___x_2155_; uint8_t v___x_2156_; uint8_t v___x_2157_; uint8_t v___x_2158_; uint8_t v___x_2159_; uint64_t v___x_2160_; lean_object* v___x_2161_; 
v___x_2143_ = lean_uint64_of_nat(v_idx_2138_);
v___x_2144_ = lean_uint64_mix_hash(v___y_2142_, v___x_2143_);
v___x_2145_ = lean_uint64_mix_hash(v___x_2140_, v___x_2144_);
v___x_2146_ = lean_uint64_to_uint32(v___x_2145_);
v___x_2147_ = lean_expr_data(v_struct_2139_);
v___x_2148_ = lean_uint64_to_uint32(v___x_2147_);
v___x_2149_ = lean_uint32_mix_hash(v___x_2146_, v___x_2148_);
v___x_2150_ = l_Lean_Expr_Data_looseBVarRange(v___x_2147_);
v___x_2151_ = lean_uint32_to_nat(v___x_2150_);
v___x_2152_ = l_Lean_Expr_Data_approxDepth(v___x_2147_);
v___x_2153_ = lean_uint8_to_uint32(v___x_2152_);
v___x_2154_ = 1;
v___x_2155_ = lean_uint32_add(v___x_2153_, v___x_2154_);
v___x_2156_ = l_Lean_Expr_Data_hasFVar(v___x_2147_);
v___x_2157_ = l_Lean_Expr_Data_hasExprMVar(v___x_2147_);
v___x_2158_ = l_Lean_Expr_Data_hasLevelMVar(v___x_2147_);
v___x_2159_ = l_Lean_Expr_Data_hasLevelParam(v___x_2147_);
v___x_2160_ = lean_expr_mk_data(v___x_2149_, v___x_2151_, v___x_2155_, v___x_2156_, v___x_2157_, v___x_2158_, v___x_2159_);
v___x_2161_ = lean_alloc_ctor(11, 3, 8);
lean_ctor_set(v___x_2161_, 0, v_typeName_2137_);
lean_ctor_set(v___x_2161_, 1, v_idx_2138_);
lean_ctor_set(v___x_2161_, 2, v_struct_2139_);
lean_ctor_set_uint64(v___x_2161_, sizeof(void*)*3, v___x_2160_);
return v___x_2161_;
}
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Expr_const___override_spec__5(lean_object* v_x_2164_){
_start:
{
if (lean_obj_tag(v_x_2164_) == 0)
{
uint8_t v___x_2165_; 
v___x_2165_ = 0;
return v___x_2165_;
}
else
{
lean_object* v_head_2166_; lean_object* v_tail_2167_; uint8_t v___x_2168_; 
v_head_2166_ = lean_ctor_get(v_x_2164_, 0);
v_tail_2167_ = lean_ctor_get(v_x_2164_, 1);
v___x_2168_ = l_Lean_Level_hasMVar(v_head_2166_);
if (v___x_2168_ == 0)
{
v_x_2164_ = v_tail_2167_;
goto _start;
}
else
{
return v___x_2168_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Expr_const___override_spec__5___boxed(lean_object* v_x_2170_){
_start:
{
uint8_t v_res_2171_; lean_object* v_r_2172_; 
v_res_2171_ = l_List_any___at___00Lean_Expr_const___override_spec__5(v_x_2170_);
lean_dec(v_x_2170_);
v_r_2172_ = lean_box(v_res_2171_);
return v_r_2172_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Expr_const___override_spec__6(lean_object* v_x_2173_){
_start:
{
if (lean_obj_tag(v_x_2173_) == 0)
{
uint8_t v___x_2174_; 
v___x_2174_ = 0;
return v___x_2174_;
}
else
{
lean_object* v_head_2175_; lean_object* v_tail_2176_; uint8_t v___x_2177_; 
v_head_2175_ = lean_ctor_get(v_x_2173_, 0);
v_tail_2176_ = lean_ctor_get(v_x_2173_, 1);
v___x_2177_ = l_Lean_Level_hasParam(v_head_2175_);
if (v___x_2177_ == 0)
{
v_x_2173_ = v_tail_2176_;
goto _start;
}
else
{
return v___x_2177_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Expr_const___override_spec__6___boxed(lean_object* v_x_2179_){
_start:
{
uint8_t v_res_2180_; lean_object* v_r_2181_; 
v_res_2180_ = l_List_any___at___00Lean_Expr_const___override_spec__6(v_x_2179_);
lean_dec(v_x_2179_);
v_r_2181_ = lean_box(v_res_2180_);
return v_r_2181_;
}
}
LEAN_EXPORT uint64_t l_List_foldl___at___00Lean_Expr_const___override_spec__4(uint64_t v_x_2182_, lean_object* v_x_2183_){
_start:
{
if (lean_obj_tag(v_x_2183_) == 0)
{
return v_x_2182_;
}
else
{
lean_object* v_head_2184_; lean_object* v_tail_2185_; uint64_t v___x_2186_; uint64_t v___x_2187_; 
v_head_2184_ = lean_ctor_get(v_x_2183_, 0);
v_tail_2185_ = lean_ctor_get(v_x_2183_, 1);
v___x_2186_ = l_Lean_Level_hash(v_head_2184_);
v___x_2187_ = lean_uint64_mix_hash(v_x_2182_, v___x_2186_);
v_x_2182_ = v___x_2187_;
v_x_2183_ = v_tail_2185_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Expr_const___override_spec__4___boxed(lean_object* v_x_2189_, lean_object* v_x_2190_){
_start:
{
uint64_t v_x_1721__boxed_2191_; uint64_t v_res_2192_; lean_object* v_r_2193_; 
v_x_1721__boxed_2191_ = lean_unbox_uint64(v_x_2189_);
lean_dec_ref(v_x_2189_);
v_res_2192_ = l_List_foldl___at___00Lean_Expr_const___override_spec__4(v_x_1721__boxed_2191_, v_x_2190_);
lean_dec(v_x_2190_);
v_r_2193_ = lean_box_uint64(v_res_2192_);
return v_r_2193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_const___override(lean_object* v_declName_2194_, lean_object* v_us_2195_){
_start:
{
uint64_t v___x_2196_; uint64_t v___y_2198_; 
v___x_2196_ = 5ULL;
if (lean_obj_tag(v_declName_2194_) == 0)
{
uint64_t v___x_2211_; 
v___x_2211_ = 1723ULL;
v___y_2198_ = v___x_2211_;
goto v___jp_2197_;
}
else
{
uint64_t v_hash_2212_; 
v_hash_2212_ = lean_ctor_get_uint64(v_declName_2194_, sizeof(void*)*2);
v___y_2198_ = v_hash_2212_;
goto v___jp_2197_;
}
v___jp_2197_:
{
uint64_t v___x_2199_; uint64_t v___x_2200_; uint64_t v___x_2201_; uint64_t v___x_2202_; uint32_t v___x_2203_; lean_object* v___x_2204_; uint32_t v___x_2205_; uint8_t v___x_2206_; uint8_t v___x_2207_; uint8_t v___x_2208_; uint64_t v___x_2209_; lean_object* v___x_2210_; 
v___x_2199_ = 7ULL;
v___x_2200_ = l_List_foldl___at___00Lean_Expr_const___override_spec__4(v___x_2199_, v_us_2195_);
v___x_2201_ = lean_uint64_mix_hash(v___y_2198_, v___x_2200_);
v___x_2202_ = lean_uint64_mix_hash(v___x_2196_, v___x_2201_);
v___x_2203_ = lean_uint64_to_uint32(v___x_2202_);
v___x_2204_ = lean_unsigned_to_nat(0u);
v___x_2205_ = 0;
v___x_2206_ = 0;
v___x_2207_ = l_List_any___at___00Lean_Expr_const___override_spec__5(v_us_2195_);
v___x_2208_ = l_List_any___at___00Lean_Expr_const___override_spec__6(v_us_2195_);
v___x_2209_ = lean_expr_mk_data(v___x_2203_, v___x_2204_, v___x_2205_, v___x_2206_, v___x_2206_, v___x_2207_, v___x_2208_);
v___x_2210_ = lean_alloc_ctor(4, 2, 8);
lean_ctor_set(v___x_2210_, 0, v_declName_2194_);
lean_ctor_set(v___x_2210_, 1, v_us_2195_);
lean_ctor_set_uint64(v___x_2210_, sizeof(void*)*2, v___x_2209_);
return v___x_2210_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0___lam__0(lean_object* v___y_2213_){
_start:
{
lean_object* v___x_2214_; lean_object* v___x_2215_; 
v___x_2214_ = lean_unsigned_to_nat(0u);
v___x_2215_ = l_Lean_instReprLevel_repr(v___y_2213_, v___x_2214_);
return v___x_2215_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_2216_, lean_object* v_x_2217_, lean_object* v_x_2218_){
_start:
{
if (lean_obj_tag(v_x_2218_) == 0)
{
lean_dec(v_x_2216_);
return v_x_2217_;
}
else
{
lean_object* v_head_2219_; lean_object* v_tail_2220_; lean_object* v___x_2222_; uint8_t v_isShared_2223_; uint8_t v_isSharedCheck_2231_; 
v_head_2219_ = lean_ctor_get(v_x_2218_, 0);
v_tail_2220_ = lean_ctor_get(v_x_2218_, 1);
v_isSharedCheck_2231_ = !lean_is_exclusive(v_x_2218_);
if (v_isSharedCheck_2231_ == 0)
{
v___x_2222_ = v_x_2218_;
v_isShared_2223_ = v_isSharedCheck_2231_;
goto v_resetjp_2221_;
}
else
{
lean_inc(v_tail_2220_);
lean_inc(v_head_2219_);
lean_dec(v_x_2218_);
v___x_2222_ = lean_box(0);
v_isShared_2223_ = v_isSharedCheck_2231_;
goto v_resetjp_2221_;
}
v_resetjp_2221_:
{
lean_object* v___x_2225_; 
lean_inc(v_x_2216_);
if (v_isShared_2223_ == 0)
{
lean_ctor_set_tag(v___x_2222_, 5);
lean_ctor_set(v___x_2222_, 1, v_x_2216_);
lean_ctor_set(v___x_2222_, 0, v_x_2217_);
v___x_2225_ = v___x_2222_;
goto v_reusejp_2224_;
}
else
{
lean_object* v_reuseFailAlloc_2230_; 
v_reuseFailAlloc_2230_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2230_, 0, v_x_2217_);
lean_ctor_set(v_reuseFailAlloc_2230_, 1, v_x_2216_);
v___x_2225_ = v_reuseFailAlloc_2230_;
goto v_reusejp_2224_;
}
v_reusejp_2224_:
{
lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; 
v___x_2226_ = lean_unsigned_to_nat(0u);
v___x_2227_ = l_Lean_instReprLevel_repr(v_head_2219_, v___x_2226_);
v___x_2228_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2228_, 0, v___x_2225_);
lean_ctor_set(v___x_2228_, 1, v___x_2227_);
v_x_2217_ = v___x_2228_;
v_x_2218_ = v_tail_2220_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1(lean_object* v_x_2232_, lean_object* v_x_2233_, lean_object* v_x_2234_){
_start:
{
if (lean_obj_tag(v_x_2234_) == 0)
{
lean_dec(v_x_2232_);
return v_x_2233_;
}
else
{
lean_object* v_head_2235_; lean_object* v_tail_2236_; lean_object* v___x_2238_; uint8_t v_isShared_2239_; uint8_t v_isSharedCheck_2247_; 
v_head_2235_ = lean_ctor_get(v_x_2234_, 0);
v_tail_2236_ = lean_ctor_get(v_x_2234_, 1);
v_isSharedCheck_2247_ = !lean_is_exclusive(v_x_2234_);
if (v_isSharedCheck_2247_ == 0)
{
v___x_2238_ = v_x_2234_;
v_isShared_2239_ = v_isSharedCheck_2247_;
goto v_resetjp_2237_;
}
else
{
lean_inc(v_tail_2236_);
lean_inc(v_head_2235_);
lean_dec(v_x_2234_);
v___x_2238_ = lean_box(0);
v_isShared_2239_ = v_isSharedCheck_2247_;
goto v_resetjp_2237_;
}
v_resetjp_2237_:
{
lean_object* v___x_2241_; 
lean_inc(v_x_2232_);
if (v_isShared_2239_ == 0)
{
lean_ctor_set_tag(v___x_2238_, 5);
lean_ctor_set(v___x_2238_, 1, v_x_2232_);
lean_ctor_set(v___x_2238_, 0, v_x_2233_);
v___x_2241_ = v___x_2238_;
goto v_reusejp_2240_;
}
else
{
lean_object* v_reuseFailAlloc_2246_; 
v_reuseFailAlloc_2246_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2246_, 0, v_x_2233_);
lean_ctor_set(v_reuseFailAlloc_2246_, 1, v_x_2232_);
v___x_2241_ = v_reuseFailAlloc_2246_;
goto v_reusejp_2240_;
}
v_reusejp_2240_:
{
lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; 
v___x_2242_ = lean_unsigned_to_nat(0u);
v___x_2243_ = l_Lean_instReprLevel_repr(v_head_2235_, v___x_2242_);
v___x_2244_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2244_, 0, v___x_2241_);
lean_ctor_set(v___x_2244_, 1, v___x_2243_);
v___x_2245_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1_spec__3(v_x_2232_, v___x_2244_, v_tail_2236_);
return v___x_2245_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0(lean_object* v_x_2248_, lean_object* v_x_2249_){
_start:
{
if (lean_obj_tag(v_x_2248_) == 0)
{
lean_object* v___x_2250_; 
lean_dec(v_x_2249_);
v___x_2250_ = lean_box(0);
return v___x_2250_;
}
else
{
lean_object* v_tail_2251_; 
v_tail_2251_ = lean_ctor_get(v_x_2248_, 1);
if (lean_obj_tag(v_tail_2251_) == 0)
{
lean_object* v_head_2252_; lean_object* v___x_2253_; 
lean_dec(v_x_2249_);
v_head_2252_ = lean_ctor_get(v_x_2248_, 0);
lean_inc(v_head_2252_);
lean_dec_ref_known(v_x_2248_, 2);
v___x_2253_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0___lam__0(v_head_2252_);
return v___x_2253_;
}
else
{
lean_object* v_head_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; 
lean_inc_ref(v_tail_2251_);
v_head_2254_ = lean_ctor_get(v_x_2248_, 0);
lean_inc(v_head_2254_);
lean_dec_ref_known(v_x_2248_, 2);
v___x_2255_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0___lam__0(v_head_2254_);
v___x_2256_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0_spec__1(v_x_2249_, v___x_2255_, v_tail_2251_);
return v___x_2256_;
}
}
}
}
static lean_object* _init_l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_2268_; lean_object* v___x_2269_; 
v___x_2268_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__2));
v___x_2269_ = lean_string_length(v___x_2268_);
return v___x_2269_;
}
}
static lean_object* _init_l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_2270_; lean_object* v___x_2271_; 
v___x_2270_ = lean_obj_once(&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7, &l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7_once, _init_l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__7);
v___x_2271_ = lean_nat_to_int(v___x_2270_);
return v___x_2271_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg(lean_object* v_a_2276_){
_start:
{
if (lean_obj_tag(v_a_2276_) == 0)
{
lean_object* v___x_2277_; 
v___x_2277_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__1));
return v___x_2277_;
}
else
{
lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; uint8_t v___x_2286_; lean_object* v___x_2287_; 
v___x_2278_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__5));
v___x_2279_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__0(v_a_2276_, v___x_2278_);
v___x_2280_ = lean_obj_once(&l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8, &l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8_once, _init_l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__8);
v___x_2281_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__9));
v___x_2282_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2282_, 0, v___x_2281_);
lean_ctor_set(v___x_2282_, 1, v___x_2279_);
v___x_2283_ = ((lean_object*)(l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg___closed__10));
v___x_2284_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2284_, 0, v___x_2282_);
lean_ctor_set(v___x_2284_, 1, v___x_2283_);
v___x_2285_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2285_, 0, v___x_2280_);
lean_ctor_set(v___x_2285_, 1, v___x_2284_);
v___x_2286_ = 0;
v___x_2287_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2287_, 0, v___x_2285_);
lean_ctor_set_uint8(v___x_2287_, sizeof(void*)*1, v___x_2286_);
return v___x_2287_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprExpr_repr(lean_object* v_x_2360_, lean_object* v_prec_2361_){
_start:
{
switch(lean_obj_tag(v_x_2360_))
{
case 0:
{
lean_object* v_deBruijnIndex_2362_; lean_object* v___y_2364_; lean_object* v___x_2373_; uint8_t v___x_2374_; 
v_deBruijnIndex_2362_ = lean_ctor_get(v_x_2360_, 0);
lean_inc(v_deBruijnIndex_2362_);
lean_dec_ref_known(v_x_2360_, 1);
v___x_2373_ = lean_unsigned_to_nat(1024u);
v___x_2374_ = lean_nat_dec_le(v___x_2373_, v_prec_2361_);
if (v___x_2374_ == 0)
{
lean_object* v___x_2375_; 
v___x_2375_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2364_ = v___x_2375_;
goto v___jp_2363_;
}
else
{
lean_object* v___x_2376_; 
v___x_2376_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2364_ = v___x_2376_;
goto v___jp_2363_;
}
v___jp_2363_:
{
lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; uint8_t v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; 
v___x_2365_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__2));
v___x_2366_ = l_Nat_reprFast(v_deBruijnIndex_2362_);
lean_dec(v_deBruijnIndex_2362_);
v___x_2367_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2367_, 0, v___x_2366_);
v___x_2368_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2368_, 0, v___x_2365_);
lean_ctor_set(v___x_2368_, 1, v___x_2367_);
lean_inc(v___y_2364_);
v___x_2369_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2369_, 0, v___y_2364_);
lean_ctor_set(v___x_2369_, 1, v___x_2368_);
v___x_2370_ = 0;
v___x_2371_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2371_, 0, v___x_2369_);
lean_ctor_set_uint8(v___x_2371_, sizeof(void*)*1, v___x_2370_);
v___x_2372_ = l_Repr_addAppParen(v___x_2371_, v_prec_2361_);
return v___x_2372_;
}
}
case 1:
{
lean_object* v_fvarId_2377_; lean_object* v___y_2379_; lean_object* v___x_2388_; uint8_t v___x_2389_; 
v_fvarId_2377_ = lean_ctor_get(v_x_2360_, 0);
lean_inc(v_fvarId_2377_);
lean_dec_ref_known(v_x_2360_, 1);
v___x_2388_ = lean_unsigned_to_nat(1024u);
v___x_2389_ = lean_nat_dec_le(v___x_2388_, v_prec_2361_);
if (v___x_2389_ == 0)
{
lean_object* v___x_2390_; 
v___x_2390_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2379_ = v___x_2390_;
goto v___jp_2378_;
}
else
{
lean_object* v___x_2391_; 
v___x_2391_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2379_ = v___x_2391_;
goto v___jp_2378_;
}
v___jp_2378_:
{
lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; uint8_t v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; 
v___x_2380_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__5));
v___x_2381_ = lean_unsigned_to_nat(1024u);
v___x_2382_ = l_Lean_Name_reprPrec(v_fvarId_2377_, v___x_2381_);
v___x_2383_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2383_, 0, v___x_2380_);
lean_ctor_set(v___x_2383_, 1, v___x_2382_);
lean_inc(v___y_2379_);
v___x_2384_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2384_, 0, v___y_2379_);
lean_ctor_set(v___x_2384_, 1, v___x_2383_);
v___x_2385_ = 0;
v___x_2386_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2386_, 0, v___x_2384_);
lean_ctor_set_uint8(v___x_2386_, sizeof(void*)*1, v___x_2385_);
v___x_2387_ = l_Repr_addAppParen(v___x_2386_, v_prec_2361_);
return v___x_2387_;
}
}
case 2:
{
lean_object* v_mvarId_2392_; lean_object* v___y_2394_; lean_object* v___x_2403_; uint8_t v___x_2404_; 
v_mvarId_2392_ = lean_ctor_get(v_x_2360_, 0);
lean_inc(v_mvarId_2392_);
lean_dec_ref_known(v_x_2360_, 1);
v___x_2403_ = lean_unsigned_to_nat(1024u);
v___x_2404_ = lean_nat_dec_le(v___x_2403_, v_prec_2361_);
if (v___x_2404_ == 0)
{
lean_object* v___x_2405_; 
v___x_2405_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2394_ = v___x_2405_;
goto v___jp_2393_;
}
else
{
lean_object* v___x_2406_; 
v___x_2406_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2394_ = v___x_2406_;
goto v___jp_2393_;
}
v___jp_2393_:
{
lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; uint8_t v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; 
v___x_2395_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__8));
v___x_2396_ = lean_unsigned_to_nat(1024u);
v___x_2397_ = l_Lean_Name_reprPrec(v_mvarId_2392_, v___x_2396_);
v___x_2398_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2398_, 0, v___x_2395_);
lean_ctor_set(v___x_2398_, 1, v___x_2397_);
lean_inc(v___y_2394_);
v___x_2399_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2399_, 0, v___y_2394_);
lean_ctor_set(v___x_2399_, 1, v___x_2398_);
v___x_2400_ = 0;
v___x_2401_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2401_, 0, v___x_2399_);
lean_ctor_set_uint8(v___x_2401_, sizeof(void*)*1, v___x_2400_);
v___x_2402_ = l_Repr_addAppParen(v___x_2401_, v_prec_2361_);
return v___x_2402_;
}
}
case 3:
{
lean_object* v_u_2407_; lean_object* v___y_2409_; lean_object* v___x_2418_; uint8_t v___x_2419_; 
v_u_2407_ = lean_ctor_get(v_x_2360_, 0);
lean_inc(v_u_2407_);
lean_dec_ref_known(v_x_2360_, 1);
v___x_2418_ = lean_unsigned_to_nat(1024u);
v___x_2419_ = lean_nat_dec_le(v___x_2418_, v_prec_2361_);
if (v___x_2419_ == 0)
{
lean_object* v___x_2420_; 
v___x_2420_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2409_ = v___x_2420_;
goto v___jp_2408_;
}
else
{
lean_object* v___x_2421_; 
v___x_2421_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2409_ = v___x_2421_;
goto v___jp_2408_;
}
v___jp_2408_:
{
lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; uint8_t v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; 
v___x_2410_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__11));
v___x_2411_ = lean_unsigned_to_nat(1024u);
v___x_2412_ = l_Lean_instReprLevel_repr(v_u_2407_, v___x_2411_);
v___x_2413_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2413_, 0, v___x_2410_);
lean_ctor_set(v___x_2413_, 1, v___x_2412_);
lean_inc(v___y_2409_);
v___x_2414_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2414_, 0, v___y_2409_);
lean_ctor_set(v___x_2414_, 1, v___x_2413_);
v___x_2415_ = 0;
v___x_2416_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2416_, 0, v___x_2414_);
lean_ctor_set_uint8(v___x_2416_, sizeof(void*)*1, v___x_2415_);
v___x_2417_ = l_Repr_addAppParen(v___x_2416_, v_prec_2361_);
return v___x_2417_;
}
}
case 4:
{
lean_object* v_declName_2422_; lean_object* v_us_2423_; lean_object* v___y_2425_; lean_object* v___x_2438_; uint8_t v___x_2439_; 
v_declName_2422_ = lean_ctor_get(v_x_2360_, 0);
lean_inc(v_declName_2422_);
v_us_2423_ = lean_ctor_get(v_x_2360_, 1);
lean_inc(v_us_2423_);
lean_dec_ref_known(v_x_2360_, 2);
v___x_2438_ = lean_unsigned_to_nat(1024u);
v___x_2439_ = lean_nat_dec_le(v___x_2438_, v_prec_2361_);
if (v___x_2439_ == 0)
{
lean_object* v___x_2440_; 
v___x_2440_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2425_ = v___x_2440_;
goto v___jp_2424_;
}
else
{
lean_object* v___x_2441_; 
v___x_2441_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2425_ = v___x_2441_;
goto v___jp_2424_;
}
v___jp_2424_:
{
lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; uint8_t v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; 
v___x_2426_ = lean_box(1);
v___x_2427_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__14));
v___x_2428_ = lean_unsigned_to_nat(1024u);
v___x_2429_ = l_Lean_Name_reprPrec(v_declName_2422_, v___x_2428_);
v___x_2430_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2430_, 0, v___x_2427_);
lean_ctor_set(v___x_2430_, 1, v___x_2429_);
v___x_2431_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2431_, 0, v___x_2430_);
lean_ctor_set(v___x_2431_, 1, v___x_2426_);
v___x_2432_ = l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg(v_us_2423_);
v___x_2433_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2433_, 0, v___x_2431_);
lean_ctor_set(v___x_2433_, 1, v___x_2432_);
lean_inc(v___y_2425_);
v___x_2434_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2434_, 0, v___y_2425_);
lean_ctor_set(v___x_2434_, 1, v___x_2433_);
v___x_2435_ = 0;
v___x_2436_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2436_, 0, v___x_2434_);
lean_ctor_set_uint8(v___x_2436_, sizeof(void*)*1, v___x_2435_);
v___x_2437_ = l_Repr_addAppParen(v___x_2436_, v_prec_2361_);
return v___x_2437_;
}
}
case 5:
{
lean_object* v_fn_2442_; lean_object* v_arg_2443_; lean_object* v___x_2444_; lean_object* v___y_2446_; uint8_t v___x_2458_; 
v_fn_2442_ = lean_ctor_get(v_x_2360_, 0);
lean_inc_ref(v_fn_2442_);
v_arg_2443_ = lean_ctor_get(v_x_2360_, 1);
lean_inc_ref(v_arg_2443_);
lean_dec_ref_known(v_x_2360_, 2);
v___x_2444_ = lean_unsigned_to_nat(1024u);
v___x_2458_ = lean_nat_dec_le(v___x_2444_, v_prec_2361_);
if (v___x_2458_ == 0)
{
lean_object* v___x_2459_; 
v___x_2459_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2446_ = v___x_2459_;
goto v___jp_2445_;
}
else
{
lean_object* v___x_2460_; 
v___x_2460_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2446_ = v___x_2460_;
goto v___jp_2445_;
}
v___jp_2445_:
{
lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; uint8_t v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; 
v___x_2447_ = lean_box(1);
v___x_2448_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__17));
v___x_2449_ = l_Lean_instReprExpr_repr(v_fn_2442_, v___x_2444_);
v___x_2450_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2450_, 0, v___x_2448_);
lean_ctor_set(v___x_2450_, 1, v___x_2449_);
v___x_2451_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2451_, 0, v___x_2450_);
lean_ctor_set(v___x_2451_, 1, v___x_2447_);
v___x_2452_ = l_Lean_instReprExpr_repr(v_arg_2443_, v___x_2444_);
v___x_2453_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2453_, 0, v___x_2451_);
lean_ctor_set(v___x_2453_, 1, v___x_2452_);
lean_inc(v___y_2446_);
v___x_2454_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2454_, 0, v___y_2446_);
lean_ctor_set(v___x_2454_, 1, v___x_2453_);
v___x_2455_ = 0;
v___x_2456_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2456_, 0, v___x_2454_);
lean_ctor_set_uint8(v___x_2456_, sizeof(void*)*1, v___x_2455_);
v___x_2457_ = l_Repr_addAppParen(v___x_2456_, v_prec_2361_);
return v___x_2457_;
}
}
case 6:
{
lean_object* v_binderName_2461_; lean_object* v_binderType_2462_; lean_object* v_body_2463_; uint8_t v_binderInfo_2464_; lean_object* v___x_2465_; lean_object* v___y_2467_; uint8_t v___x_2485_; 
v_binderName_2461_ = lean_ctor_get(v_x_2360_, 0);
lean_inc(v_binderName_2461_);
v_binderType_2462_ = lean_ctor_get(v_x_2360_, 1);
lean_inc_ref(v_binderType_2462_);
v_body_2463_ = lean_ctor_get(v_x_2360_, 2);
lean_inc_ref(v_body_2463_);
v_binderInfo_2464_ = lean_ctor_get_uint8(v_x_2360_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_2360_, 3);
v___x_2465_ = lean_unsigned_to_nat(1024u);
v___x_2485_ = lean_nat_dec_le(v___x_2465_, v_prec_2361_);
if (v___x_2485_ == 0)
{
lean_object* v___x_2486_; 
v___x_2486_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2467_ = v___x_2486_;
goto v___jp_2466_;
}
else
{
lean_object* v___x_2487_; 
v___x_2487_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2467_ = v___x_2487_;
goto v___jp_2466_;
}
v___jp_2466_:
{
lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; uint8_t v___x_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; 
v___x_2468_ = lean_box(1);
v___x_2469_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__20));
v___x_2470_ = l_Lean_Name_reprPrec(v_binderName_2461_, v___x_2465_);
v___x_2471_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2471_, 0, v___x_2469_);
lean_ctor_set(v___x_2471_, 1, v___x_2470_);
v___x_2472_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2472_, 0, v___x_2471_);
lean_ctor_set(v___x_2472_, 1, v___x_2468_);
v___x_2473_ = l_Lean_instReprExpr_repr(v_binderType_2462_, v___x_2465_);
v___x_2474_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2474_, 0, v___x_2472_);
lean_ctor_set(v___x_2474_, 1, v___x_2473_);
v___x_2475_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2475_, 0, v___x_2474_);
lean_ctor_set(v___x_2475_, 1, v___x_2468_);
v___x_2476_ = l_Lean_instReprExpr_repr(v_body_2463_, v___x_2465_);
v___x_2477_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2477_, 0, v___x_2475_);
lean_ctor_set(v___x_2477_, 1, v___x_2476_);
v___x_2478_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2478_, 0, v___x_2477_);
lean_ctor_set(v___x_2478_, 1, v___x_2468_);
v___x_2479_ = l_Lean_instReprBinderInfo_repr(v_binderInfo_2464_, v___x_2465_);
v___x_2480_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2480_, 0, v___x_2478_);
lean_ctor_set(v___x_2480_, 1, v___x_2479_);
lean_inc(v___y_2467_);
v___x_2481_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2481_, 0, v___y_2467_);
lean_ctor_set(v___x_2481_, 1, v___x_2480_);
v___x_2482_ = 0;
v___x_2483_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2483_, 0, v___x_2481_);
lean_ctor_set_uint8(v___x_2483_, sizeof(void*)*1, v___x_2482_);
v___x_2484_ = l_Repr_addAppParen(v___x_2483_, v_prec_2361_);
return v___x_2484_;
}
}
case 7:
{
lean_object* v_binderName_2488_; lean_object* v_binderType_2489_; lean_object* v_body_2490_; uint8_t v_binderInfo_2491_; lean_object* v___x_2492_; lean_object* v___y_2494_; uint8_t v___x_2512_; 
v_binderName_2488_ = lean_ctor_get(v_x_2360_, 0);
lean_inc(v_binderName_2488_);
v_binderType_2489_ = lean_ctor_get(v_x_2360_, 1);
lean_inc_ref(v_binderType_2489_);
v_body_2490_ = lean_ctor_get(v_x_2360_, 2);
lean_inc_ref(v_body_2490_);
v_binderInfo_2491_ = lean_ctor_get_uint8(v_x_2360_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_2360_, 3);
v___x_2492_ = lean_unsigned_to_nat(1024u);
v___x_2512_ = lean_nat_dec_le(v___x_2492_, v_prec_2361_);
if (v___x_2512_ == 0)
{
lean_object* v___x_2513_; 
v___x_2513_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2494_ = v___x_2513_;
goto v___jp_2493_;
}
else
{
lean_object* v___x_2514_; 
v___x_2514_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2494_ = v___x_2514_;
goto v___jp_2493_;
}
v___jp_2493_:
{
lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; uint8_t v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; 
v___x_2495_ = lean_box(1);
v___x_2496_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__23));
v___x_2497_ = l_Lean_Name_reprPrec(v_binderName_2488_, v___x_2492_);
v___x_2498_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2498_, 0, v___x_2496_);
lean_ctor_set(v___x_2498_, 1, v___x_2497_);
v___x_2499_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2499_, 0, v___x_2498_);
lean_ctor_set(v___x_2499_, 1, v___x_2495_);
v___x_2500_ = l_Lean_instReprExpr_repr(v_binderType_2489_, v___x_2492_);
v___x_2501_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2501_, 0, v___x_2499_);
lean_ctor_set(v___x_2501_, 1, v___x_2500_);
v___x_2502_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2502_, 0, v___x_2501_);
lean_ctor_set(v___x_2502_, 1, v___x_2495_);
v___x_2503_ = l_Lean_instReprExpr_repr(v_body_2490_, v___x_2492_);
v___x_2504_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2504_, 0, v___x_2502_);
lean_ctor_set(v___x_2504_, 1, v___x_2503_);
v___x_2505_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2505_, 0, v___x_2504_);
lean_ctor_set(v___x_2505_, 1, v___x_2495_);
v___x_2506_ = l_Lean_instReprBinderInfo_repr(v_binderInfo_2491_, v___x_2492_);
v___x_2507_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2507_, 0, v___x_2505_);
lean_ctor_set(v___x_2507_, 1, v___x_2506_);
lean_inc(v___y_2494_);
v___x_2508_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2508_, 0, v___y_2494_);
lean_ctor_set(v___x_2508_, 1, v___x_2507_);
v___x_2509_ = 0;
v___x_2510_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2510_, 0, v___x_2508_);
lean_ctor_set_uint8(v___x_2510_, sizeof(void*)*1, v___x_2509_);
v___x_2511_ = l_Repr_addAppParen(v___x_2510_, v_prec_2361_);
return v___x_2511_;
}
}
case 8:
{
lean_object* v_declName_2515_; lean_object* v_type_2516_; lean_object* v_value_2517_; lean_object* v_body_2518_; uint8_t v_nondep_2519_; lean_object* v___x_2520_; lean_object* v___y_2522_; uint8_t v___x_2543_; 
v_declName_2515_ = lean_ctor_get(v_x_2360_, 0);
lean_inc(v_declName_2515_);
v_type_2516_ = lean_ctor_get(v_x_2360_, 1);
lean_inc_ref(v_type_2516_);
v_value_2517_ = lean_ctor_get(v_x_2360_, 2);
lean_inc_ref(v_value_2517_);
v_body_2518_ = lean_ctor_get(v_x_2360_, 3);
lean_inc_ref(v_body_2518_);
v_nondep_2519_ = lean_ctor_get_uint8(v_x_2360_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_x_2360_, 4);
v___x_2520_ = lean_unsigned_to_nat(1024u);
v___x_2543_ = lean_nat_dec_le(v___x_2520_, v_prec_2361_);
if (v___x_2543_ == 0)
{
lean_object* v___x_2544_; 
v___x_2544_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2522_ = v___x_2544_;
goto v___jp_2521_;
}
else
{
lean_object* v___x_2545_; 
v___x_2545_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2522_ = v___x_2545_;
goto v___jp_2521_;
}
v___jp_2521_:
{
lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; uint8_t v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; 
v___x_2523_ = lean_box(1);
v___x_2524_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__26));
v___x_2525_ = l_Lean_Name_reprPrec(v_declName_2515_, v___x_2520_);
v___x_2526_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2526_, 0, v___x_2524_);
lean_ctor_set(v___x_2526_, 1, v___x_2525_);
v___x_2527_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2527_, 0, v___x_2526_);
lean_ctor_set(v___x_2527_, 1, v___x_2523_);
v___x_2528_ = l_Lean_instReprExpr_repr(v_type_2516_, v___x_2520_);
v___x_2529_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2529_, 0, v___x_2527_);
lean_ctor_set(v___x_2529_, 1, v___x_2528_);
v___x_2530_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2530_, 0, v___x_2529_);
lean_ctor_set(v___x_2530_, 1, v___x_2523_);
v___x_2531_ = l_Lean_instReprExpr_repr(v_value_2517_, v___x_2520_);
v___x_2532_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2532_, 0, v___x_2530_);
lean_ctor_set(v___x_2532_, 1, v___x_2531_);
v___x_2533_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2533_, 0, v___x_2532_);
lean_ctor_set(v___x_2533_, 1, v___x_2523_);
v___x_2534_ = l_Lean_instReprExpr_repr(v_body_2518_, v___x_2520_);
v___x_2535_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2535_, 0, v___x_2533_);
lean_ctor_set(v___x_2535_, 1, v___x_2534_);
v___x_2536_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2536_, 0, v___x_2535_);
lean_ctor_set(v___x_2536_, 1, v___x_2523_);
v___x_2537_ = l_Bool_repr___redArg(v_nondep_2519_);
v___x_2538_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2538_, 0, v___x_2536_);
lean_ctor_set(v___x_2538_, 1, v___x_2537_);
lean_inc(v___y_2522_);
v___x_2539_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2539_, 0, v___y_2522_);
lean_ctor_set(v___x_2539_, 1, v___x_2538_);
v___x_2540_ = 0;
v___x_2541_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2541_, 0, v___x_2539_);
lean_ctor_set_uint8(v___x_2541_, sizeof(void*)*1, v___x_2540_);
v___x_2542_ = l_Repr_addAppParen(v___x_2541_, v_prec_2361_);
return v___x_2542_;
}
}
case 9:
{
lean_object* v_a_2546_; lean_object* v___y_2548_; lean_object* v___x_2557_; uint8_t v___x_2558_; 
v_a_2546_ = lean_ctor_get(v_x_2360_, 0);
lean_inc_ref(v_a_2546_);
lean_dec_ref_known(v_x_2360_, 1);
v___x_2557_ = lean_unsigned_to_nat(1024u);
v___x_2558_ = lean_nat_dec_le(v___x_2557_, v_prec_2361_);
if (v___x_2558_ == 0)
{
lean_object* v___x_2559_; 
v___x_2559_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2548_ = v___x_2559_;
goto v___jp_2547_;
}
else
{
lean_object* v___x_2560_; 
v___x_2560_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2548_ = v___x_2560_;
goto v___jp_2547_;
}
v___jp_2547_:
{
lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; uint8_t v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; 
v___x_2549_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__29));
v___x_2550_ = lean_unsigned_to_nat(1024u);
v___x_2551_ = l_Lean_instReprLiteral_repr(v_a_2546_, v___x_2550_);
v___x_2552_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2552_, 0, v___x_2549_);
lean_ctor_set(v___x_2552_, 1, v___x_2551_);
lean_inc(v___y_2548_);
v___x_2553_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2553_, 0, v___y_2548_);
lean_ctor_set(v___x_2553_, 1, v___x_2552_);
v___x_2554_ = 0;
v___x_2555_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2555_, 0, v___x_2553_);
lean_ctor_set_uint8(v___x_2555_, sizeof(void*)*1, v___x_2554_);
v___x_2556_ = l_Repr_addAppParen(v___x_2555_, v_prec_2361_);
return v___x_2556_;
}
}
case 10:
{
lean_object* v_data_2561_; lean_object* v_expr_2562_; lean_object* v___x_2563_; lean_object* v___y_2565_; uint8_t v___x_2577_; 
v_data_2561_ = lean_ctor_get(v_x_2360_, 0);
lean_inc(v_data_2561_);
v_expr_2562_ = lean_ctor_get(v_x_2360_, 1);
lean_inc_ref(v_expr_2562_);
lean_dec_ref_known(v_x_2360_, 2);
v___x_2563_ = lean_unsigned_to_nat(1024u);
v___x_2577_ = lean_nat_dec_le(v___x_2563_, v_prec_2361_);
if (v___x_2577_ == 0)
{
lean_object* v___x_2578_; 
v___x_2578_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2565_ = v___x_2578_;
goto v___jp_2564_;
}
else
{
lean_object* v___x_2579_; 
v___x_2579_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2565_ = v___x_2579_;
goto v___jp_2564_;
}
v___jp_2564_:
{
lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; uint8_t v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; 
v___x_2566_ = lean_box(1);
v___x_2567_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__32));
v___x_2568_ = l_Lean_instReprKVMap_repr___redArg(v_data_2561_);
v___x_2569_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2569_, 0, v___x_2567_);
lean_ctor_set(v___x_2569_, 1, v___x_2568_);
v___x_2570_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2570_, 0, v___x_2569_);
lean_ctor_set(v___x_2570_, 1, v___x_2566_);
v___x_2571_ = l_Lean_instReprExpr_repr(v_expr_2562_, v___x_2563_);
v___x_2572_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2572_, 0, v___x_2570_);
lean_ctor_set(v___x_2572_, 1, v___x_2571_);
lean_inc(v___y_2565_);
v___x_2573_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2573_, 0, v___y_2565_);
lean_ctor_set(v___x_2573_, 1, v___x_2572_);
v___x_2574_ = 0;
v___x_2575_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2575_, 0, v___x_2573_);
lean_ctor_set_uint8(v___x_2575_, sizeof(void*)*1, v___x_2574_);
v___x_2576_ = l_Repr_addAppParen(v___x_2575_, v_prec_2361_);
return v___x_2576_;
}
}
default: 
{
lean_object* v_typeName_2580_; lean_object* v_idx_2581_; lean_object* v_struct_2582_; lean_object* v___x_2583_; lean_object* v___y_2585_; uint8_t v___x_2601_; 
v_typeName_2580_ = lean_ctor_get(v_x_2360_, 0);
lean_inc(v_typeName_2580_);
v_idx_2581_ = lean_ctor_get(v_x_2360_, 1);
lean_inc(v_idx_2581_);
v_struct_2582_ = lean_ctor_get(v_x_2360_, 2);
lean_inc_ref(v_struct_2582_);
lean_dec_ref_known(v_x_2360_, 3);
v___x_2583_ = lean_unsigned_to_nat(1024u);
v___x_2601_ = lean_nat_dec_le(v___x_2583_, v_prec_2361_);
if (v___x_2601_ == 0)
{
lean_object* v___x_2602_; 
v___x_2602_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__3, &l_Lean_instReprLiteral_repr___closed__3_once, _init_l_Lean_instReprLiteral_repr___closed__3);
v___y_2585_ = v___x_2602_;
goto v___jp_2584_;
}
else
{
lean_object* v___x_2603_; 
v___x_2603_ = lean_obj_once(&l_Lean_instReprLiteral_repr___closed__4, &l_Lean_instReprLiteral_repr___closed__4_once, _init_l_Lean_instReprLiteral_repr___closed__4);
v___y_2585_ = v___x_2603_;
goto v___jp_2584_;
}
v___jp_2584_:
{
lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; uint8_t v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; 
v___x_2586_ = lean_box(1);
v___x_2587_ = ((lean_object*)(l_Lean_instReprExpr_repr___closed__35));
v___x_2588_ = l_Lean_Name_reprPrec(v_typeName_2580_, v___x_2583_);
v___x_2589_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2589_, 0, v___x_2587_);
lean_ctor_set(v___x_2589_, 1, v___x_2588_);
v___x_2590_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2590_, 0, v___x_2589_);
lean_ctor_set(v___x_2590_, 1, v___x_2586_);
v___x_2591_ = l_Nat_reprFast(v_idx_2581_);
lean_dec(v_idx_2581_);
v___x_2592_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2592_, 0, v___x_2591_);
v___x_2593_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2593_, 0, v___x_2590_);
lean_ctor_set(v___x_2593_, 1, v___x_2592_);
v___x_2594_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2594_, 0, v___x_2593_);
lean_ctor_set(v___x_2594_, 1, v___x_2586_);
v___x_2595_ = l_Lean_instReprExpr_repr(v_struct_2582_, v___x_2583_);
v___x_2596_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2596_, 0, v___x_2594_);
lean_ctor_set(v___x_2596_, 1, v___x_2595_);
lean_inc(v___y_2585_);
v___x_2597_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2597_, 0, v___y_2585_);
lean_ctor_set(v___x_2597_, 1, v___x_2596_);
v___x_2598_ = 0;
v___x_2599_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2599_, 0, v___x_2597_);
lean_ctor_set_uint8(v___x_2599_, sizeof(void*)*1, v___x_2598_);
v___x_2600_ = l_Repr_addAppParen(v___x_2599_, v_prec_2361_);
return v___x_2600_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprExpr_repr___boxed(lean_object* v_x_2604_, lean_object* v_prec_2605_){
_start:
{
lean_object* v_res_2606_; 
v_res_2606_ = l_Lean_instReprExpr_repr(v_x_2604_, v_prec_2605_);
lean_dec(v_prec_2605_);
return v_res_2606_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00List_repr___at___00Lean_instReprExpr_repr_spec__0_spec__1(lean_object* v_a_2607_){
_start:
{
lean_object* v___x_2608_; 
v___x_2608_ = lean_nat_to_int(v_a_2607_);
return v___x_2608_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0(lean_object* v_a_2609_, lean_object* v_n_2610_){
_start:
{
lean_object* v___x_2611_; 
v___x_2611_ = l_List_repr___at___00Lean_instReprExpr_repr_spec__0___redArg(v_a_2609_);
return v___x_2611_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprExpr_repr_spec__0___boxed(lean_object* v_a_2612_, lean_object* v_n_2613_){
_start:
{
lean_object* v_res_2614_; 
v_res_2614_ = l_List_repr___at___00Lean_instReprExpr_repr_spec__0(v_a_2612_, v_n_2613_);
lean_dec(v_n_2613_);
return v_res_2614_;
}
}
static lean_object* _init_l_Lean_instInhabitedExpr___closed__2(void){
_start:
{
lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; 
v___x_2620_ = lean_box(0);
v___x_2621_ = ((lean_object*)(l_Lean_instInhabitedExpr___closed__1));
v___x_2622_ = l_Lean_Expr_const___override(v___x_2621_, v___x_2620_);
return v___x_2622_;
}
}
static lean_object* _init_l_Lean_instInhabitedExpr(void){
_start:
{
lean_object* v___x_2623_; 
v___x_2623_ = lean_obj_once(&l_Lean_instInhabitedExpr___closed__2, &l_Lean_instInhabitedExpr___closed__2_once, _init_l_Lean_instInhabitedExpr___closed__2);
return v___x_2623_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorName(lean_object* v_x_2636_){
_start:
{
switch(lean_obj_tag(v_x_2636_))
{
case 0:
{
lean_object* v___x_2637_; 
v___x_2637_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__0));
return v___x_2637_;
}
case 1:
{
lean_object* v___x_2638_; 
v___x_2638_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__1));
return v___x_2638_;
}
case 2:
{
lean_object* v___x_2639_; 
v___x_2639_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__2));
return v___x_2639_;
}
case 3:
{
lean_object* v___x_2640_; 
v___x_2640_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__3));
return v___x_2640_;
}
case 4:
{
lean_object* v___x_2641_; 
v___x_2641_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__4));
return v___x_2641_;
}
case 5:
{
lean_object* v___x_2642_; 
v___x_2642_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__5));
return v___x_2642_;
}
case 6:
{
lean_object* v___x_2643_; 
v___x_2643_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__6));
return v___x_2643_;
}
case 7:
{
lean_object* v___x_2644_; 
v___x_2644_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__7));
return v___x_2644_;
}
case 8:
{
lean_object* v___x_2645_; 
v___x_2645_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__8));
return v___x_2645_;
}
case 9:
{
lean_object* v___x_2646_; 
v___x_2646_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__9));
return v___x_2646_;
}
case 10:
{
lean_object* v___x_2647_; 
v___x_2647_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__10));
return v___x_2647_;
}
default: 
{
lean_object* v___x_2648_; 
v___x_2648_ = ((lean_object*)(l_Lean_Expr_ctorName___closed__11));
return v___x_2648_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorName___boxed(lean_object* v_x_2649_){
_start:
{
lean_object* v_res_2650_; 
v_res_2650_ = l_Lean_Expr_ctorName(v_x_2649_);
lean_dec_ref(v_x_2649_);
return v_res_2650_;
}
}
LEAN_EXPORT uint64_t l_Lean_Expr_hash(lean_object* v_e_2651_){
_start:
{
uint64_t v___x_2652_; uint32_t v___x_2653_; uint64_t v___x_2654_; 
v___x_2652_ = lean_expr_data(v_e_2651_);
v___x_2653_ = lean_uint64_to_uint32(v___x_2652_);
v___x_2654_ = lean_uint32_to_uint64(v___x_2653_);
return v___x_2654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hash___boxed(lean_object* v_e_2655_){
_start:
{
uint64_t v_res_2656_; lean_object* v_r_2657_; 
v_res_2656_ = l_Lean_Expr_hash(v_e_2655_);
lean_dec_ref(v_e_2655_);
v_r_2657_ = lean_box_uint64(v_res_2656_);
return v_r_2657_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasFVar(lean_object* v_e_2660_){
_start:
{
uint64_t v___x_2661_; uint8_t v___x_2662_; 
v___x_2661_ = lean_expr_data(v_e_2660_);
v___x_2662_ = l_Lean_Expr_Data_hasFVar(v___x_2661_);
return v___x_2662_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasFVar___boxed(lean_object* v_e_2663_){
_start:
{
uint8_t v_res_2664_; lean_object* v_r_2665_; 
v_res_2664_ = l_Lean_Expr_hasFVar(v_e_2663_);
lean_dec_ref(v_e_2663_);
v_r_2665_ = lean_box(v_res_2664_);
return v_r_2665_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasExprMVar(lean_object* v_e_2666_){
_start:
{
uint64_t v___x_2667_; uint8_t v___x_2668_; 
v___x_2667_ = lean_expr_data(v_e_2666_);
v___x_2668_ = l_Lean_Expr_Data_hasExprMVar(v___x_2667_);
return v___x_2668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasExprMVar___boxed(lean_object* v_e_2669_){
_start:
{
uint8_t v_res_2670_; lean_object* v_r_2671_; 
v_res_2670_ = l_Lean_Expr_hasExprMVar(v_e_2669_);
lean_dec_ref(v_e_2669_);
v_r_2671_ = lean_box(v_res_2670_);
return v_r_2671_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasLevelMVar(lean_object* v_e_2672_){
_start:
{
uint64_t v___x_2673_; uint8_t v___x_2674_; 
v___x_2673_ = lean_expr_data(v_e_2672_);
v___x_2674_ = l_Lean_Expr_Data_hasLevelMVar(v___x_2673_);
return v___x_2674_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelMVar___boxed(lean_object* v_e_2675_){
_start:
{
uint8_t v_res_2676_; lean_object* v_r_2677_; 
v_res_2676_ = l_Lean_Expr_hasLevelMVar(v_e_2675_);
lean_dec_ref(v_e_2675_);
v_r_2677_ = lean_box(v_res_2676_);
return v_r_2677_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasMVar(lean_object* v_e_2678_){
_start:
{
uint64_t v_d_2679_; uint8_t v___x_2680_; 
v_d_2679_ = lean_expr_data(v_e_2678_);
v___x_2680_ = l_Lean_Expr_Data_hasExprMVar(v_d_2679_);
if (v___x_2680_ == 0)
{
uint8_t v___x_2681_; 
v___x_2681_ = l_Lean_Expr_Data_hasLevelMVar(v_d_2679_);
return v___x_2681_;
}
else
{
return v___x_2680_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasMVar___boxed(lean_object* v_e_2682_){
_start:
{
uint8_t v_res_2683_; lean_object* v_r_2684_; 
v_res_2683_ = l_Lean_Expr_hasMVar(v_e_2682_);
lean_dec_ref(v_e_2682_);
v_r_2684_ = lean_box(v_res_2683_);
return v_r_2684_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasLevelParam(lean_object* v_e_2685_){
_start:
{
uint64_t v___x_2686_; uint8_t v___x_2687_; 
v___x_2686_ = lean_expr_data(v_e_2685_);
v___x_2687_ = l_Lean_Expr_Data_hasLevelParam(v___x_2686_);
return v___x_2687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelParam___boxed(lean_object* v_e_2688_){
_start:
{
uint8_t v_res_2689_; lean_object* v_r_2690_; 
v_res_2689_ = l_Lean_Expr_hasLevelParam(v_e_2688_);
lean_dec_ref(v_e_2688_);
v_r_2690_ = lean_box(v_res_2689_);
return v_r_2690_;
}
}
LEAN_EXPORT uint32_t l_Lean_Expr_approxDepth(lean_object* v_e_2691_){
_start:
{
uint64_t v___x_2692_; uint8_t v___x_2693_; uint32_t v___x_2694_; 
v___x_2692_ = lean_expr_data(v_e_2691_);
v___x_2693_ = l_Lean_Expr_Data_approxDepth(v___x_2692_);
v___x_2694_ = lean_uint8_to_uint32(v___x_2693_);
return v___x_2694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_approxDepth___boxed(lean_object* v_e_2695_){
_start:
{
uint32_t v_res_2696_; lean_object* v_r_2697_; 
v_res_2696_ = l_Lean_Expr_approxDepth(v_e_2695_);
lean_dec_ref(v_e_2695_);
v_r_2697_ = lean_box_uint32(v_res_2696_);
return v_r_2697_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarRange(lean_object* v_e_2698_){
_start:
{
uint64_t v___x_2699_; uint32_t v___x_2700_; lean_object* v___x_2701_; 
v___x_2699_ = lean_expr_data(v_e_2698_);
v___x_2700_ = l_Lean_Expr_Data_looseBVarRange(v___x_2699_);
v___x_2701_ = lean_uint32_to_nat(v___x_2700_);
return v___x_2701_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarRange___boxed(lean_object* v_e_2702_){
_start:
{
lean_object* v_res_2703_; 
v_res_2703_ = l_Lean_Expr_looseBVarRange(v_e_2702_);
lean_dec_ref(v_e_2702_);
return v_res_2703_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_binderInfo(lean_object* v_e_2704_){
_start:
{
switch(lean_obj_tag(v_e_2704_))
{
case 6:
{
uint8_t v_binderInfo_2705_; 
v_binderInfo_2705_ = lean_ctor_get_uint8(v_e_2704_, sizeof(void*)*3 + 8);
return v_binderInfo_2705_;
}
case 7:
{
uint8_t v_binderInfo_2706_; 
v_binderInfo_2706_ = lean_ctor_get_uint8(v_e_2704_, sizeof(void*)*3 + 8);
return v_binderInfo_2706_;
}
default: 
{
uint8_t v___x_2707_; 
v___x_2707_ = 0;
return v___x_2707_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_binderInfo___boxed(lean_object* v_e_2708_){
_start:
{
uint8_t v_res_2709_; lean_object* v_r_2710_; 
v_res_2709_ = l_Lean_Expr_binderInfo(v_e_2708_);
lean_dec_ref(v_e_2708_);
v_r_2710_ = lean_box(v_res_2709_);
return v_r_2710_;
}
}
LEAN_EXPORT uint64_t lean_expr_hash(lean_object* v_a_2711_){
_start:
{
uint64_t v___x_2712_; 
v___x_2712_ = l_Lean_Expr_hash(v_a_2711_);
lean_dec_ref(v_a_2711_);
return v___x_2712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hashEx___boxed(lean_object* v_a_2713_){
_start:
{
uint64_t v_res_2714_; lean_object* v_r_2715_; 
v_res_2714_ = lean_expr_hash(v_a_2713_);
v_r_2715_ = lean_box_uint64(v_res_2714_);
return v_r_2715_;
}
}
LEAN_EXPORT uint8_t lean_expr_has_fvar(lean_object* v_e_2716_){
_start:
{
uint8_t v___x_2717_; 
v___x_2717_ = l_Lean_Expr_hasFVar(v_e_2716_);
lean_dec_ref(v_e_2716_);
return v___x_2717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasFVarEx___boxed(lean_object* v_e_2718_){
_start:
{
uint8_t v_res_2719_; lean_object* v_r_2720_; 
v_res_2719_ = lean_expr_has_fvar(v_e_2718_);
v_r_2720_ = lean_box(v_res_2719_);
return v_r_2720_;
}
}
LEAN_EXPORT uint8_t lean_expr_has_expr_mvar(lean_object* v_e_2721_){
_start:
{
uint8_t v___x_2722_; 
v___x_2722_ = l_Lean_Expr_hasExprMVar(v_e_2721_);
lean_dec_ref(v_e_2721_);
return v___x_2722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasExprMVarEx___boxed(lean_object* v_e_2723_){
_start:
{
uint8_t v_res_2724_; lean_object* v_r_2725_; 
v_res_2724_ = lean_expr_has_expr_mvar(v_e_2723_);
v_r_2725_ = lean_box(v_res_2724_);
return v_r_2725_;
}
}
LEAN_EXPORT uint8_t lean_expr_has_level_mvar(lean_object* v_e_2726_){
_start:
{
uint8_t v___x_2727_; 
v___x_2727_ = l_Lean_Expr_hasLevelMVar(v_e_2726_);
lean_dec_ref(v_e_2726_);
return v___x_2727_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelMVarEx___boxed(lean_object* v_e_2728_){
_start:
{
uint8_t v_res_2729_; lean_object* v_r_2730_; 
v_res_2729_ = lean_expr_has_level_mvar(v_e_2728_);
v_r_2730_ = lean_box(v_res_2729_);
return v_r_2730_;
}
}
LEAN_EXPORT uint8_t lean_expr_has_level_param(lean_object* v_e_2731_){
_start:
{
uint8_t v___x_2732_; 
v___x_2732_ = l_Lean_Expr_hasLevelParam(v_e_2731_);
lean_dec_ref(v_e_2731_);
return v___x_2732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLevelParamEx___boxed(lean_object* v_e_2733_){
_start:
{
uint8_t v_res_2734_; lean_object* v_r_2735_; 
v_res_2734_ = lean_expr_has_level_param(v_e_2733_);
v_r_2735_ = lean_box(v_res_2734_);
return v_r_2735_;
}
}
LEAN_EXPORT uint32_t lean_expr_loose_bvar_range(lean_object* v_e_2736_){
_start:
{
uint64_t v___x_2737_; uint32_t v___x_2738_; 
v___x_2737_ = lean_expr_data(v_e_2736_);
lean_dec_ref(v_e_2736_);
v___x_2738_ = l_Lean_Expr_Data_looseBVarRange(v___x_2737_);
return v___x_2738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarRangeEx___boxed(lean_object* v_e_2739_){
_start:
{
uint32_t v_res_2740_; lean_object* v_r_2741_; 
v_res_2740_ = lean_expr_loose_bvar_range(v_e_2739_);
v_r_2741_ = lean_box_uint32(v_res_2740_);
return v_r_2741_;
}
}
LEAN_EXPORT uint8_t lean_expr_binder_info(lean_object* v_e_2742_){
_start:
{
uint8_t v___x_2743_; 
v___x_2743_ = l_Lean_Expr_binderInfo(v_e_2742_);
lean_dec_ref(v_e_2742_);
return v___x_2743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_binderInfoEx___boxed(lean_object* v_e_2744_){
_start:
{
uint8_t v_res_2745_; lean_object* v_r_2746_; 
v_res_2745_ = lean_expr_binder_info(v_e_2744_);
v_r_2746_ = lean_box(v_res_2745_);
return v_r_2746_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkConst(lean_object* v_declName_2747_, lean_object* v_us_2748_){
_start:
{
lean_object* v___x_2749_; 
v___x_2749_ = l_Lean_Expr_const___override(v_declName_2747_, v_us_2748_);
return v___x_2749_;
}
}
static lean_object* _init_l_Lean_Literal_type___closed__2(void){
_start:
{
lean_object* v___x_2753_; lean_object* v___x_2754_; lean_object* v___x_2755_; 
v___x_2753_ = lean_box(0);
v___x_2754_ = ((lean_object*)(l_Lean_Literal_type___closed__1));
v___x_2755_ = l_Lean_Expr_const___override(v___x_2754_, v___x_2753_);
return v___x_2755_;
}
}
static lean_object* _init_l_Lean_Literal_type___closed__5(void){
_start:
{
lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; 
v___x_2759_ = lean_box(0);
v___x_2760_ = ((lean_object*)(l_Lean_Literal_type___closed__4));
v___x_2761_ = l_Lean_Expr_const___override(v___x_2760_, v___x_2759_);
return v___x_2761_;
}
}
static lean_object* _init_l_Lean_Literal_type___closed__8(void){
_start:
{
lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; 
v___x_2765_ = lean_box(0);
v___x_2766_ = ((lean_object*)(l_Lean_Literal_type___closed__7));
v___x_2767_ = l_Lean_Expr_const___override(v___x_2766_, v___x_2765_);
return v___x_2767_;
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_type(lean_object* v_x_2768_){
_start:
{
switch(lean_obj_tag(v_x_2768_))
{
case 0:
{
lean_object* v___x_2769_; 
v___x_2769_ = lean_obj_once(&l_Lean_Literal_type___closed__2, &l_Lean_Literal_type___closed__2_once, _init_l_Lean_Literal_type___closed__2);
return v___x_2769_;
}
case 1:
{
lean_object* v___x_2770_; 
v___x_2770_ = lean_obj_once(&l_Lean_Literal_type___closed__5, &l_Lean_Literal_type___closed__5_once, _init_l_Lean_Literal_type___closed__5);
return v___x_2770_;
}
default: 
{
lean_object* v___x_2771_; 
v___x_2771_ = lean_obj_once(&l_Lean_Literal_type___closed__8, &l_Lean_Literal_type___closed__8_once, _init_l_Lean_Literal_type___closed__8);
return v___x_2771_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Literal_type___boxed(lean_object* v_x_2772_){
_start:
{
lean_object* v_res_2773_; 
v_res_2773_ = l_Lean_Literal_type(v_x_2772_);
lean_dec_ref(v_x_2772_);
return v_res_2773_;
}
}
LEAN_EXPORT lean_object* lean_lit_type(lean_object* v_a_2774_){
_start:
{
lean_object* v___x_2775_; 
v___x_2775_ = l_Lean_Literal_type(v_a_2774_);
lean_dec_ref(v_a_2774_);
return v___x_2775_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkBVar(lean_object* v_idx_2776_){
_start:
{
lean_object* v___x_2777_; 
v___x_2777_ = l_Lean_Expr_bvar___override(v_idx_2776_);
return v___x_2777_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSort(lean_object* v_u_2778_){
_start:
{
lean_object* v___x_2779_; 
v___x_2779_ = l_Lean_Expr_sort___override(v_u_2778_);
return v___x_2779_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFVar(lean_object* v_fvarId_2780_){
_start:
{
lean_object* v___x_2781_; 
v___x_2781_ = l_Lean_Expr_fvar___override(v_fvarId_2780_);
return v___x_2781_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMVar(lean_object* v_mvarId_2782_){
_start:
{
lean_object* v___x_2783_; 
v___x_2783_ = l_Lean_Expr_mvar___override(v_mvarId_2782_);
return v___x_2783_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMData(lean_object* v_m_2784_, lean_object* v_e_2785_){
_start:
{
lean_object* v___x_2786_; 
v___x_2786_ = l_Lean_Expr_mdata___override(v_m_2784_, v_e_2785_);
return v___x_2786_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkProj(lean_object* v_structName_2787_, lean_object* v_idx_2788_, lean_object* v_struct_2789_){
_start:
{
lean_object* v___x_2790_; 
v___x_2790_ = l_Lean_Expr_proj___override(v_structName_2787_, v_idx_2788_, v_struct_2789_);
return v___x_2790_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp(lean_object* v_f_2791_, lean_object* v_a_2792_){
_start:
{
lean_object* v___x_2793_; 
v___x_2793_ = l_Lean_Expr_app___override(v_f_2791_, v_a_2792_);
return v___x_2793_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLambda(lean_object* v_x_2794_, uint8_t v_bi_2795_, lean_object* v_t_2796_, lean_object* v_b_2797_){
_start:
{
lean_object* v___x_2798_; 
v___x_2798_ = l_Lean_Expr_lam___override(v_x_2794_, v_t_2796_, v_b_2797_, v_bi_2795_);
return v___x_2798_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLambda___boxed(lean_object* v_x_2799_, lean_object* v_bi_2800_, lean_object* v_t_2801_, lean_object* v_b_2802_){
_start:
{
uint8_t v_bi_boxed_2803_; lean_object* v_res_2804_; 
v_bi_boxed_2803_ = lean_unbox(v_bi_2800_);
v_res_2804_ = l_Lean_mkLambda(v_x_2799_, v_bi_boxed_2803_, v_t_2801_, v_b_2802_);
return v_res_2804_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkForall(lean_object* v_x_2805_, uint8_t v_bi_2806_, lean_object* v_t_2807_, lean_object* v_b_2808_){
_start:
{
lean_object* v___x_2809_; 
v___x_2809_ = l_Lean_Expr_forallE___override(v_x_2805_, v_t_2807_, v_b_2808_, v_bi_2806_);
return v___x_2809_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkForall___boxed(lean_object* v_x_2810_, lean_object* v_bi_2811_, lean_object* v_t_2812_, lean_object* v_b_2813_){
_start:
{
uint8_t v_bi_boxed_2814_; lean_object* v_res_2815_; 
v_bi_boxed_2814_ = lean_unbox(v_bi_2811_);
v_res_2815_ = l_Lean_mkForall(v_x_2810_, v_bi_boxed_2814_, v_t_2812_, v_b_2813_);
return v_res_2815_;
}
}
static lean_object* _init_l_Lean_mkSimpleThunkType___closed__4(void){
_start:
{
lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; 
v___x_2822_ = lean_box(0);
v___x_2823_ = ((lean_object*)(l_Lean_mkSimpleThunkType___closed__3));
v___x_2824_ = l_Lean_Expr_const___override(v___x_2823_, v___x_2822_);
return v___x_2824_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSimpleThunkType(lean_object* v_type_2825_){
_start:
{
lean_object* v___x_2826_; uint8_t v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; 
v___x_2826_ = ((lean_object*)(l_Lean_mkSimpleThunkType___closed__1));
v___x_2827_ = 0;
v___x_2828_ = lean_obj_once(&l_Lean_mkSimpleThunkType___closed__4, &l_Lean_mkSimpleThunkType___closed__4_once, _init_l_Lean_mkSimpleThunkType___closed__4);
v___x_2829_ = l_Lean_Expr_forallE___override(v___x_2826_, v___x_2828_, v_type_2825_, v___x_2827_);
return v___x_2829_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkSimpleThunk(lean_object* v_type_2830_){
_start:
{
lean_object* v___x_2831_; uint8_t v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; 
v___x_2831_ = ((lean_object*)(l_Lean_mkSimpleThunkType___closed__1));
v___x_2832_ = 0;
v___x_2833_ = lean_obj_once(&l_Lean_mkSimpleThunkType___closed__4, &l_Lean_mkSimpleThunkType___closed__4_once, _init_l_Lean_mkSimpleThunkType___closed__4);
v___x_2834_ = l_Lean_Expr_lam___override(v___x_2831_, v___x_2833_, v_type_2830_, v___x_2832_);
return v___x_2834_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLet(lean_object* v_x_2835_, lean_object* v_t_2836_, lean_object* v_v_2837_, lean_object* v_b_2838_, uint8_t v_nondep_2839_){
_start:
{
lean_object* v___x_2840_; 
v___x_2840_ = l_Lean_Expr_letE___override(v_x_2835_, v_t_2836_, v_v_2837_, v_b_2838_, v_nondep_2839_);
return v___x_2840_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLet___boxed(lean_object* v_x_2841_, lean_object* v_t_2842_, lean_object* v_v_2843_, lean_object* v_b_2844_, lean_object* v_nondep_2845_){
_start:
{
uint8_t v_nondep_boxed_2846_; lean_object* v_res_2847_; 
v_nondep_boxed_2846_ = lean_unbox(v_nondep_2845_);
v_res_2847_ = l_Lean_mkLet(v_x_2841_, v_t_2842_, v_v_2843_, v_b_2844_, v_nondep_boxed_2846_);
return v_res_2847_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkHave(lean_object* v_x_2848_, lean_object* v_t_2849_, lean_object* v_v_2850_, lean_object* v_b_2851_){
_start:
{
uint8_t v___x_2852_; lean_object* v___x_2853_; 
v___x_2852_ = 1;
v___x_2853_ = l_Lean_Expr_letE___override(v_x_2848_, v_t_2849_, v_v_2850_, v_b_2851_, v___x_2852_);
return v___x_2853_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppB(lean_object* v_f_2854_, lean_object* v_a_2855_, lean_object* v_b_2856_){
_start:
{
lean_object* v___x_2857_; lean_object* v___x_2858_; 
v___x_2857_ = l_Lean_Expr_app___override(v_f_2854_, v_a_2855_);
v___x_2858_ = l_Lean_Expr_app___override(v___x_2857_, v_b_2856_);
return v___x_2858_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp2(lean_object* v_f_2859_, lean_object* v_a_2860_, lean_object* v_b_2861_){
_start:
{
lean_object* v___x_2862_; 
v___x_2862_ = l_Lean_mkAppB(v_f_2859_, v_a_2860_, v_b_2861_);
return v___x_2862_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp3(lean_object* v_f_2863_, lean_object* v_a_2864_, lean_object* v_b_2865_, lean_object* v_c_2866_){
_start:
{
lean_object* v___x_2867_; lean_object* v___x_2868_; 
v___x_2867_ = l_Lean_mkAppB(v_f_2863_, v_a_2864_, v_b_2865_);
v___x_2868_ = l_Lean_Expr_app___override(v___x_2867_, v_c_2866_);
return v___x_2868_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp4(lean_object* v_f_2869_, lean_object* v_a_2870_, lean_object* v_b_2871_, lean_object* v_c_2872_, lean_object* v_d_2873_){
_start:
{
lean_object* v___x_2874_; lean_object* v___x_2875_; 
v___x_2874_ = l_Lean_mkAppB(v_f_2869_, v_a_2870_, v_b_2871_);
v___x_2875_ = l_Lean_mkAppB(v___x_2874_, v_c_2872_, v_d_2873_);
return v___x_2875_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp5(lean_object* v_f_2876_, lean_object* v_a_2877_, lean_object* v_b_2878_, lean_object* v_c_2879_, lean_object* v_d_2880_, lean_object* v_e_2881_){
_start:
{
lean_object* v___x_2882_; lean_object* v___x_2883_; 
v___x_2882_ = l_Lean_mkApp4(v_f_2876_, v_a_2877_, v_b_2878_, v_c_2879_, v_d_2880_);
v___x_2883_ = l_Lean_Expr_app___override(v___x_2882_, v_e_2881_);
return v___x_2883_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp6(lean_object* v_f_2884_, lean_object* v_a_2885_, lean_object* v_b_2886_, lean_object* v_c_2887_, lean_object* v_d_2888_, lean_object* v_e_u2081_2889_, lean_object* v_e_u2082_2890_){
_start:
{
lean_object* v___x_2891_; lean_object* v___x_2892_; 
v___x_2891_ = l_Lean_mkApp4(v_f_2884_, v_a_2885_, v_b_2886_, v_c_2887_, v_d_2888_);
v___x_2892_ = l_Lean_mkAppB(v___x_2891_, v_e_u2081_2889_, v_e_u2082_2890_);
return v___x_2892_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp7(lean_object* v_f_2893_, lean_object* v_a_2894_, lean_object* v_b_2895_, lean_object* v_c_2896_, lean_object* v_d_2897_, lean_object* v_e_u2081_2898_, lean_object* v_e_u2082_2899_, lean_object* v_e_u2083_2900_){
_start:
{
lean_object* v___x_2901_; lean_object* v___x_2902_; 
v___x_2901_ = l_Lean_mkApp4(v_f_2893_, v_a_2894_, v_b_2895_, v_c_2896_, v_d_2897_);
v___x_2902_ = l_Lean_mkApp3(v___x_2901_, v_e_u2081_2898_, v_e_u2082_2899_, v_e_u2083_2900_);
return v___x_2902_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp8(lean_object* v_f_2903_, lean_object* v_a_2904_, lean_object* v_b_2905_, lean_object* v_c_2906_, lean_object* v_d_2907_, lean_object* v_e_u2081_2908_, lean_object* v_e_u2082_2909_, lean_object* v_e_u2083_2910_, lean_object* v_e_u2084_2911_){
_start:
{
lean_object* v___x_2912_; lean_object* v___x_2913_; 
v___x_2912_ = l_Lean_mkApp4(v_f_2903_, v_a_2904_, v_b_2905_, v_c_2906_, v_d_2907_);
v___x_2913_ = l_Lean_mkApp4(v___x_2912_, v_e_u2081_2908_, v_e_u2082_2909_, v_e_u2083_2910_, v_e_u2084_2911_);
return v___x_2913_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp9(lean_object* v_f_2914_, lean_object* v_a_2915_, lean_object* v_b_2916_, lean_object* v_c_2917_, lean_object* v_d_2918_, lean_object* v_e_u2081_2919_, lean_object* v_e_u2082_2920_, lean_object* v_e_u2083_2921_, lean_object* v_e_u2084_2922_, lean_object* v_e_u2085_2923_){
_start:
{
lean_object* v___x_2924_; lean_object* v___x_2925_; 
v___x_2924_ = l_Lean_mkApp4(v_f_2914_, v_a_2915_, v_b_2916_, v_c_2917_, v_d_2918_);
v___x_2925_ = l_Lean_mkApp5(v___x_2924_, v_e_u2081_2919_, v_e_u2082_2920_, v_e_u2083_2921_, v_e_u2084_2922_, v_e_u2085_2923_);
return v___x_2925_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkApp10(lean_object* v_f_2926_, lean_object* v_a_2927_, lean_object* v_b_2928_, lean_object* v_c_2929_, lean_object* v_d_2930_, lean_object* v_e_u2081_2931_, lean_object* v_e_u2082_2932_, lean_object* v_e_u2083_2933_, lean_object* v_e_u2084_2934_, lean_object* v_e_u2085_2935_, lean_object* v_e_u2086_2936_){
_start:
{
lean_object* v___x_2937_; lean_object* v___x_2938_; 
v___x_2937_ = l_Lean_mkApp4(v_f_2926_, v_a_2927_, v_b_2928_, v_c_2929_, v_d_2930_);
v___x_2938_ = l_Lean_mkApp6(v___x_2937_, v_e_u2081_2931_, v_e_u2082_2932_, v_e_u2083_2933_, v_e_u2084_2934_, v_e_u2085_2935_, v_e_u2086_2936_);
return v___x_2938_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLit(lean_object* v_l_2939_){
_start:
{
lean_object* v___x_2940_; 
v___x_2940_ = l_Lean_Expr_lit___override(v_l_2939_);
return v___x_2940_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkRawNatLit(lean_object* v_n_2941_){
_start:
{
lean_object* v___x_2942_; lean_object* v___x_2943_; 
v___x_2942_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2942_, 0, v_n_2941_);
v___x_2943_ = l_Lean_Expr_lit___override(v___x_2942_);
return v___x_2943_;
}
}
static lean_object* _init_l_Lean_mkInstOfNatNat___closed__2(void){
_start:
{
lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; 
v___x_2947_ = lean_box(0);
v___x_2948_ = ((lean_object*)(l_Lean_mkInstOfNatNat___closed__1));
v___x_2949_ = l_Lean_Expr_const___override(v___x_2948_, v___x_2947_);
return v___x_2949_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkInstOfNatNat(lean_object* v_n_2950_){
_start:
{
lean_object* v___x_2951_; lean_object* v___x_2952_; 
v___x_2951_ = lean_obj_once(&l_Lean_mkInstOfNatNat___closed__2, &l_Lean_mkInstOfNatNat___closed__2_once, _init_l_Lean_mkInstOfNatNat___closed__2);
v___x_2952_ = l_Lean_Expr_app___override(v___x_2951_, v_n_2950_);
return v___x_2952_;
}
}
static lean_object* _init_l_Lean_mkNatLitCore___closed__4(void){
_start:
{
lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; 
v___x_2961_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_2962_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__2));
v___x_2963_ = l_Lean_Expr_const___override(v___x_2962_, v___x_2961_);
return v___x_2963_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatLitCore(lean_object* v_n_2964_){
_start:
{
lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; 
v___x_2965_ = lean_obj_once(&l_Lean_mkNatLitCore___closed__4, &l_Lean_mkNatLitCore___closed__4_once, _init_l_Lean_mkNatLitCore___closed__4);
v___x_2966_ = lean_obj_once(&l_Lean_Literal_type___closed__2, &l_Lean_Literal_type___closed__2_once, _init_l_Lean_Literal_type___closed__2);
lean_inc_ref(v_n_2964_);
v___x_2967_ = l_Lean_mkInstOfNatNat(v_n_2964_);
v___x_2968_ = l_Lean_mkApp3(v___x_2965_, v___x_2966_, v_n_2964_, v___x_2967_);
return v___x_2968_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatLit(lean_object* v_n_2969_){
_start:
{
lean_object* v___x_2970_; lean_object* v___x_2971_; 
v___x_2970_ = l_Lean_mkRawNatLit(v_n_2969_);
v___x_2971_ = l_Lean_mkNatLitCore(v___x_2970_);
return v___x_2971_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkStrLit(lean_object* v_s_2972_){
_start:
{
lean_object* v___x_2973_; lean_object* v___x_2974_; 
v___x_2973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2973_, 0, v_s_2972_);
v___x_2974_ = l_Lean_Expr_lit___override(v___x_2973_);
return v___x_2974_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_bvar(lean_object* v_idx_2975_){
_start:
{
lean_object* v___x_2976_; 
v___x_2976_ = l_Lean_Expr_bvar___override(v_idx_2975_);
return v___x_2976_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_fvar(lean_object* v_fvarId_2977_){
_start:
{
lean_object* v___x_2978_; 
v___x_2978_ = l_Lean_Expr_fvar___override(v_fvarId_2977_);
return v___x_2978_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_sort(lean_object* v_u_2979_){
_start:
{
lean_object* v___x_2980_; 
v___x_2980_ = l_Lean_Expr_sort___override(v_u_2979_);
return v___x_2980_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_const(lean_object* v_c_2981_, lean_object* v_lvls_2982_){
_start:
{
lean_object* v___x_2983_; 
v___x_2983_ = l_Lean_Expr_const___override(v_c_2981_, v_lvls_2982_);
return v___x_2983_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_app(lean_object* v_f_2984_, lean_object* v_a_2985_){
_start:
{
lean_object* v___x_2986_; 
v___x_2986_ = l_Lean_Expr_app___override(v_f_2984_, v_a_2985_);
return v___x_2986_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_lambda(lean_object* v_n_2987_, lean_object* v_d_2988_, lean_object* v_b_2989_, uint8_t v_bi_2990_){
_start:
{
lean_object* v___x_2991_; 
v___x_2991_ = l_Lean_Expr_lam___override(v_n_2987_, v_d_2988_, v_b_2989_, v_bi_2990_);
return v___x_2991_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLambdaEx___boxed(lean_object* v_n_2992_, lean_object* v_d_2993_, lean_object* v_b_2994_, lean_object* v_bi_2995_){
_start:
{
uint8_t v_bi_boxed_2996_; lean_object* v_res_2997_; 
v_bi_boxed_2996_ = lean_unbox(v_bi_2995_);
v_res_2997_ = lean_expr_mk_lambda(v_n_2992_, v_d_2993_, v_b_2994_, v_bi_boxed_2996_);
return v_res_2997_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_forall(lean_object* v_n_2998_, lean_object* v_d_2999_, lean_object* v_b_3000_, uint8_t v_bi_3001_){
_start:
{
lean_object* v___x_3002_; 
v___x_3002_ = l_Lean_Expr_forallE___override(v_n_2998_, v_d_2999_, v_b_3000_, v_bi_3001_);
return v___x_3002_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkForallEx___boxed(lean_object* v_n_3003_, lean_object* v_d_3004_, lean_object* v_b_3005_, lean_object* v_bi_3006_){
_start:
{
uint8_t v_bi_boxed_3007_; lean_object* v_res_3008_; 
v_bi_boxed_3007_ = lean_unbox(v_bi_3006_);
v_res_3008_ = lean_expr_mk_forall(v_n_3003_, v_d_3004_, v_b_3005_, v_bi_boxed_3007_);
return v_res_3008_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_let(lean_object* v_n_3009_, lean_object* v_t_3010_, lean_object* v_v_3011_, lean_object* v_b_3012_, uint8_t v_nondep_3013_){
_start:
{
lean_object* v___x_3014_; 
v___x_3014_ = l_Lean_Expr_letE___override(v_n_3009_, v_t_3010_, v_v_3011_, v_b_3012_, v_nondep_3013_);
return v___x_3014_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLetEx___boxed(lean_object* v_n_3015_, lean_object* v_t_3016_, lean_object* v_v_3017_, lean_object* v_b_3018_, lean_object* v_nondep_3019_){
_start:
{
uint8_t v_nondep_boxed_3020_; lean_object* v_res_3021_; 
v_nondep_boxed_3020_ = lean_unbox(v_nondep_3019_);
v_res_3021_ = lean_expr_mk_let(v_n_3015_, v_t_3016_, v_v_3017_, v_b_3018_, v_nondep_boxed_3020_);
return v_res_3021_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_lit(lean_object* v_l_3022_){
_start:
{
lean_object* v___x_3023_; 
v___x_3023_ = l_Lean_Expr_lit___override(v_l_3022_);
return v___x_3023_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_mdata(lean_object* v_m_3024_, lean_object* v_e_3025_){
_start:
{
lean_object* v___x_3026_; 
v___x_3026_ = l_Lean_Expr_mdata___override(v_m_3024_, v_e_3025_);
return v___x_3026_;
}
}
LEAN_EXPORT lean_object* lean_expr_mk_proj(lean_object* v_structName_3027_, lean_object* v_idx_3028_, lean_object* v_struct_3029_){
_start:
{
lean_object* v___x_3030_; 
v___x_3030_ = l_Lean_Expr_proj___override(v_structName_3027_, v_idx_3028_, v_struct_3029_);
return v___x_3030_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0(lean_object* v_as_3031_, size_t v_i_3032_, size_t v_stop_3033_, lean_object* v_b_3034_){
_start:
{
uint8_t v___x_3035_; 
v___x_3035_ = lean_usize_dec_eq(v_i_3032_, v_stop_3033_);
if (v___x_3035_ == 0)
{
lean_object* v___x_3036_; lean_object* v___x_3037_; size_t v___x_3038_; size_t v___x_3039_; 
v___x_3036_ = lean_array_uget_borrowed(v_as_3031_, v_i_3032_);
lean_inc(v___x_3036_);
v___x_3037_ = l_Lean_Expr_app___override(v_b_3034_, v___x_3036_);
v___x_3038_ = ((size_t)1ULL);
v___x_3039_ = lean_usize_add(v_i_3032_, v___x_3038_);
v_i_3032_ = v___x_3039_;
v_b_3034_ = v___x_3037_;
goto _start;
}
else
{
return v_b_3034_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0___boxed(lean_object* v_as_3041_, lean_object* v_i_3042_, lean_object* v_stop_3043_, lean_object* v_b_3044_){
_start:
{
size_t v_i_boxed_3045_; size_t v_stop_boxed_3046_; lean_object* v_res_3047_; 
v_i_boxed_3045_ = lean_unbox_usize(v_i_3042_);
lean_dec(v_i_3042_);
v_stop_boxed_3046_ = lean_unbox_usize(v_stop_3043_);
lean_dec(v_stop_3043_);
v_res_3047_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0(v_as_3041_, v_i_boxed_3045_, v_stop_boxed_3046_, v_b_3044_);
lean_dec_ref(v_as_3041_);
return v_res_3047_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppN(lean_object* v_f_3048_, lean_object* v_args_3049_){
_start:
{
lean_object* v___x_3050_; lean_object* v___x_3051_; uint8_t v___x_3052_; 
v___x_3050_ = lean_unsigned_to_nat(0u);
v___x_3051_ = lean_array_get_size(v_args_3049_);
v___x_3052_ = lean_nat_dec_lt(v___x_3050_, v___x_3051_);
if (v___x_3052_ == 0)
{
return v_f_3048_;
}
else
{
size_t v___x_3053_; size_t v___x_3054_; lean_object* v___x_3055_; 
v___x_3053_ = ((size_t)0ULL);
v___x_3054_ = lean_usize_of_nat(v___x_3051_);
v___x_3055_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkAppN_spec__0(v_args_3049_, v___x_3053_, v___x_3054_, v_f_3048_);
return v___x_3055_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppN___boxed(lean_object* v_f_3056_, lean_object* v_args_3057_){
_start:
{
lean_object* v_res_3058_; 
v_res_3058_ = l_Lean_mkAppN(v_f_3056_, v_args_3057_);
lean_dec_ref(v_args_3057_);
return v_res_3058_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_mkAppRangeAux(lean_object* v_n_3059_, lean_object* v_args_3060_, lean_object* v_i_3061_, lean_object* v_e_3062_){
_start:
{
uint8_t v___x_3063_; 
v___x_3063_ = lean_nat_dec_lt(v_i_3061_, v_n_3059_);
if (v___x_3063_ == 0)
{
lean_dec(v_i_3061_);
return v_e_3062_;
}
else
{
lean_object* v___x_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3068_; 
v___x_3064_ = l_Lean_instInhabitedExpr;
v___x_3065_ = lean_unsigned_to_nat(1u);
v___x_3066_ = lean_nat_add(v_i_3061_, v___x_3065_);
v___x_3067_ = lean_array_get_borrowed(v___x_3064_, v_args_3060_, v_i_3061_);
lean_dec(v_i_3061_);
lean_inc(v___x_3067_);
v___x_3068_ = l_Lean_Expr_app___override(v_e_3062_, v___x_3067_);
v_i_3061_ = v___x_3066_;
v_e_3062_ = v___x_3068_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_mkAppRangeAux___boxed(lean_object* v_n_3070_, lean_object* v_args_3071_, lean_object* v_i_3072_, lean_object* v_e_3073_){
_start:
{
lean_object* v_res_3074_; 
v_res_3074_ = l___private_Lean_Expr_0__Lean_mkAppRangeAux(v_n_3070_, v_args_3071_, v_i_3072_, v_e_3073_);
lean_dec_ref(v_args_3071_);
lean_dec(v_n_3070_);
return v_res_3074_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppRange(lean_object* v_f_3075_, lean_object* v_i_3076_, lean_object* v_j_3077_, lean_object* v_args_3078_){
_start:
{
lean_object* v___x_3079_; 
v___x_3079_ = l___private_Lean_Expr_0__Lean_mkAppRangeAux(v_j_3077_, v_args_3078_, v_i_3076_, v_f_3075_);
return v___x_3079_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppRange___boxed(lean_object* v_f_3080_, lean_object* v_i_3081_, lean_object* v_j_3082_, lean_object* v_args_3083_){
_start:
{
lean_object* v_res_3084_; 
v_res_3084_ = l_Lean_mkAppRange(v_f_3080_, v_i_3081_, v_j_3082_, v_args_3083_);
lean_dec_ref(v_args_3083_);
lean_dec(v_j_3082_);
return v_res_3084_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0(lean_object* v_as_3085_, size_t v_i_3086_, size_t v_stop_3087_, lean_object* v_b_3088_){
_start:
{
uint8_t v___x_3089_; 
v___x_3089_ = lean_usize_dec_eq(v_i_3086_, v_stop_3087_);
if (v___x_3089_ == 0)
{
size_t v___x_3090_; size_t v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; 
v___x_3090_ = ((size_t)1ULL);
v___x_3091_ = lean_usize_sub(v_i_3086_, v___x_3090_);
v___x_3092_ = lean_array_uget_borrowed(v_as_3085_, v___x_3091_);
lean_inc(v___x_3092_);
v___x_3093_ = l_Lean_Expr_app___override(v_b_3088_, v___x_3092_);
v_i_3086_ = v___x_3091_;
v_b_3088_ = v___x_3093_;
goto _start;
}
else
{
return v_b_3088_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0___boxed(lean_object* v_as_3095_, lean_object* v_i_3096_, lean_object* v_stop_3097_, lean_object* v_b_3098_){
_start:
{
size_t v_i_boxed_3099_; size_t v_stop_boxed_3100_; lean_object* v_res_3101_; 
v_i_boxed_3099_ = lean_unbox_usize(v_i_3096_);
lean_dec(v_i_3096_);
v_stop_boxed_3100_ = lean_unbox_usize(v_stop_3097_);
lean_dec(v_stop_3097_);
v_res_3101_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0(v_as_3095_, v_i_boxed_3099_, v_stop_boxed_3100_, v_b_3098_);
lean_dec_ref(v_as_3095_);
return v_res_3101_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppRev(lean_object* v_fn_3102_, lean_object* v_revArgs_3103_){
_start:
{
lean_object* v___x_3104_; lean_object* v___x_3105_; uint8_t v___x_3106_; 
v___x_3104_ = lean_array_get_size(v_revArgs_3103_);
v___x_3105_ = lean_unsigned_to_nat(0u);
v___x_3106_ = lean_nat_dec_lt(v___x_3105_, v___x_3104_);
if (v___x_3106_ == 0)
{
return v_fn_3102_;
}
else
{
size_t v___x_3107_; size_t v___x_3108_; lean_object* v___x_3109_; 
v___x_3107_ = lean_usize_of_nat(v___x_3104_);
v___x_3108_ = ((size_t)0ULL);
v___x_3109_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_mkAppRev_spec__0(v_revArgs_3103_, v___x_3107_, v___x_3108_, v_fn_3102_);
return v___x_3109_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAppRev___boxed(lean_object* v_fn_3110_, lean_object* v_revArgs_3111_){
_start:
{
lean_object* v_res_3112_; 
v_res_3112_ = l_Lean_mkAppRev(v_fn_3110_, v_revArgs_3111_);
lean_dec_ref(v_revArgs_3111_);
return v_res_3112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_dbgToString___boxed(lean_object* v_e_3114_){
_start:
{
lean_object* v_res_3115_; 
v_res_3115_ = lean_expr_dbg_to_string(v_e_3114_);
lean_dec_ref(v_e_3114_);
return v_res_3115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_quickLt___boxed(lean_object* v_a_3118_, lean_object* v_b_3119_){
_start:
{
uint8_t v_res_3120_; lean_object* v_r_3121_; 
v_res_3120_ = lean_expr_quick_lt(v_a_3118_, v_b_3119_);
lean_dec_ref(v_b_3119_);
lean_dec_ref(v_a_3118_);
v_r_3121_ = lean_box(v_res_3120_);
return v_r_3121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lt___boxed(lean_object* v_a_3124_, lean_object* v_b_3125_){
_start:
{
uint8_t v_res_3126_; lean_object* v_r_3127_; 
v_res_3126_ = lean_expr_lt(v_a_3124_, v_b_3125_);
lean_dec_ref(v_b_3125_);
lean_dec_ref(v_a_3124_);
v_r_3127_ = lean_box(v_res_3126_);
return v_r_3127_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_quickComp(lean_object* v_a_3128_, lean_object* v_b_3129_){
_start:
{
uint8_t v___x_3130_; 
v___x_3130_ = lean_expr_quick_lt(v_a_3128_, v_b_3129_);
if (v___x_3130_ == 0)
{
uint8_t v___x_3131_; 
v___x_3131_ = lean_expr_quick_lt(v_b_3129_, v_a_3128_);
if (v___x_3131_ == 0)
{
uint8_t v___x_3132_; 
v___x_3132_ = 1;
return v___x_3132_;
}
else
{
uint8_t v___x_3133_; 
v___x_3133_ = 2;
return v___x_3133_;
}
}
else
{
uint8_t v___x_3134_; 
v___x_3134_ = 0;
return v___x_3134_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_quickComp___boxed(lean_object* v_a_3135_, lean_object* v_b_3136_){
_start:
{
uint8_t v_res_3137_; lean_object* v_r_3138_; 
v_res_3137_ = l_Lean_Expr_quickComp(v_a_3135_, v_b_3136_);
lean_dec_ref(v_b_3136_);
lean_dec_ref(v_a_3135_);
v_r_3138_ = lean_box(v_res_3137_);
return v_r_3138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_eqv___boxed(lean_object* v_a_3141_, lean_object* v_b_3142_){
_start:
{
uint8_t v_res_3143_; lean_object* v_r_3144_; 
v_res_3143_ = lean_expr_eqv(v_a_3141_, v_b_3142_);
lean_dec_ref(v_b_3142_);
lean_dec_ref(v_a_3141_);
v_r_3144_ = lean_box(v_res_3143_);
return v_r_3144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_equal___boxed(lean_object* v_a_3149_, lean_object* v_b_3150_){
_start:
{
uint8_t v_res_3151_; lean_object* v_r_3152_; 
v_res_3151_ = lean_expr_equal(v_a_3149_, v_b_3150_);
lean_dec_ref(v_b_3150_);
lean_dec_ref(v_a_3149_);
v_r_3152_ = lean_box(v_res_3151_);
return v_r_3152_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_eqvBudgeted___boxed(lean_object* v_a_3157_, lean_object* v_b_3158_, lean_object* v_budget_3159_, lean_object* v_a_00___x40___internal___hyg_3160_){
_start:
{
size_t v_budget_boxed_3161_; uint8_t v_res_3162_; lean_object* v_r_3163_; 
v_budget_boxed_3161_ = lean_unbox_usize(v_budget_3159_);
lean_dec(v_budget_3159_);
v_res_3162_ = lean_expr_eqv_budgeted(v_a_3157_, v_b_3158_, v_budget_boxed_3161_);
lean_dec_ref(v_b_3158_);
lean_dec_ref(v_a_3157_);
v_r_3163_ = lean_box(v_res_3162_);
return v_r_3163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_equalBudgeted___boxed(lean_object* v_a_3168_, lean_object* v_b_3169_, lean_object* v_budget_3170_, lean_object* v_a_00___x40___internal___hyg_3171_){
_start:
{
size_t v_budget_boxed_3172_; uint8_t v_res_3173_; lean_object* v_r_3174_; 
v_budget_boxed_3172_ = lean_unbox_usize(v_budget_3170_);
lean_dec(v_budget_3170_);
v_res_3173_ = lean_expr_equal_budgeted(v_a_3168_, v_b_3169_, v_budget_boxed_3172_);
lean_dec_ref(v_b_3169_);
lean_dec_ref(v_a_3168_);
v_r_3174_ = lean_box(v_res_3173_);
return v_r_3174_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isSort(lean_object* v_x_3175_){
_start:
{
if (lean_obj_tag(v_x_3175_) == 3)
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
LEAN_EXPORT lean_object* l_Lean_Expr_isSort___boxed(lean_object* v_x_3178_){
_start:
{
uint8_t v_res_3179_; lean_object* v_r_3180_; 
v_res_3179_ = l_Lean_Expr_isSort(v_x_3178_);
lean_dec_ref(v_x_3178_);
v_r_3180_ = lean_box(v_res_3179_);
return v_r_3180_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isType(lean_object* v_x_3181_){
_start:
{
if (lean_obj_tag(v_x_3181_) == 3)
{
lean_object* v_u_3182_; 
v_u_3182_ = lean_ctor_get(v_x_3181_, 0);
if (lean_obj_tag(v_u_3182_) == 1)
{
uint8_t v___x_3183_; 
v___x_3183_ = 1;
return v___x_3183_;
}
else
{
uint8_t v___x_3184_; 
v___x_3184_ = 0;
return v___x_3184_;
}
}
else
{
uint8_t v___x_3185_; 
v___x_3185_ = 0;
return v___x_3185_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isType___boxed(lean_object* v_x_3186_){
_start:
{
uint8_t v_res_3187_; lean_object* v_r_3188_; 
v_res_3187_ = l_Lean_Expr_isType(v_x_3186_);
lean_dec_ref(v_x_3186_);
v_r_3188_ = lean_box(v_res_3187_);
return v_r_3188_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isType0(lean_object* v_x_3189_){
_start:
{
if (lean_obj_tag(v_x_3189_) == 3)
{
lean_object* v_u_3190_; 
v_u_3190_ = lean_ctor_get(v_x_3189_, 0);
if (lean_obj_tag(v_u_3190_) == 1)
{
lean_object* v_a_3191_; 
v_a_3191_ = lean_ctor_get(v_u_3190_, 0);
if (lean_obj_tag(v_a_3191_) == 0)
{
uint8_t v___x_3192_; 
v___x_3192_ = 1;
return v___x_3192_;
}
else
{
uint8_t v___x_3193_; 
v___x_3193_ = 0;
return v___x_3193_;
}
}
else
{
uint8_t v___x_3194_; 
v___x_3194_ = 0;
return v___x_3194_;
}
}
else
{
uint8_t v___x_3195_; 
v___x_3195_ = 0;
return v___x_3195_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isType0___boxed(lean_object* v_x_3196_){
_start:
{
uint8_t v_res_3197_; lean_object* v_r_3198_; 
v_res_3197_ = l_Lean_Expr_isType0(v_x_3196_);
lean_dec_ref(v_x_3196_);
v_r_3198_ = lean_box(v_res_3197_);
return v_r_3198_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isProp(lean_object* v_x_3199_){
_start:
{
if (lean_obj_tag(v_x_3199_) == 3)
{
lean_object* v_u_3200_; 
v_u_3200_ = lean_ctor_get(v_x_3199_, 0);
if (lean_obj_tag(v_u_3200_) == 0)
{
uint8_t v___x_3201_; 
v___x_3201_ = 1;
return v___x_3201_;
}
else
{
uint8_t v___x_3202_; 
v___x_3202_ = 0;
return v___x_3202_;
}
}
else
{
uint8_t v___x_3203_; 
v___x_3203_ = 0;
return v___x_3203_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isProp___boxed(lean_object* v_x_3204_){
_start:
{
uint8_t v_res_3205_; lean_object* v_r_3206_; 
v_res_3205_ = l_Lean_Expr_isProp(v_x_3204_);
lean_dec_ref(v_x_3204_);
v_r_3206_ = lean_box(v_res_3205_);
return v_r_3206_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isBVar(lean_object* v_x_3207_){
_start:
{
if (lean_obj_tag(v_x_3207_) == 0)
{
uint8_t v___x_3208_; 
v___x_3208_ = 1;
return v___x_3208_;
}
else
{
uint8_t v___x_3209_; 
v___x_3209_ = 0;
return v___x_3209_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isBVar___boxed(lean_object* v_x_3210_){
_start:
{
uint8_t v_res_3211_; lean_object* v_r_3212_; 
v_res_3211_ = l_Lean_Expr_isBVar(v_x_3210_);
lean_dec_ref(v_x_3210_);
v_r_3212_ = lean_box(v_res_3211_);
return v_r_3212_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isMVar(lean_object* v_x_3213_){
_start:
{
if (lean_obj_tag(v_x_3213_) == 2)
{
uint8_t v___x_3214_; 
v___x_3214_ = 1;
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
LEAN_EXPORT lean_object* l_Lean_Expr_isMVar___boxed(lean_object* v_x_3216_){
_start:
{
uint8_t v_res_3217_; lean_object* v_r_3218_; 
v_res_3217_ = l_Lean_Expr_isMVar(v_x_3216_);
lean_dec_ref(v_x_3216_);
v_r_3218_ = lean_box(v_res_3217_);
return v_r_3218_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isFVar(lean_object* v_x_3219_){
_start:
{
if (lean_obj_tag(v_x_3219_) == 1)
{
uint8_t v___x_3220_; 
v___x_3220_ = 1;
return v___x_3220_;
}
else
{
uint8_t v___x_3221_; 
v___x_3221_ = 0;
return v___x_3221_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isFVar___boxed(lean_object* v_x_3222_){
_start:
{
uint8_t v_res_3223_; lean_object* v_r_3224_; 
v_res_3223_ = l_Lean_Expr_isFVar(v_x_3222_);
lean_dec_ref(v_x_3222_);
v_r_3224_ = lean_box(v_res_3223_);
return v_r_3224_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isApp(lean_object* v_x_3225_){
_start:
{
if (lean_obj_tag(v_x_3225_) == 5)
{
uint8_t v___x_3226_; 
v___x_3226_ = 1;
return v___x_3226_;
}
else
{
uint8_t v___x_3227_; 
v___x_3227_ = 0;
return v___x_3227_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isApp___boxed(lean_object* v_x_3228_){
_start:
{
uint8_t v_res_3229_; lean_object* v_r_3230_; 
v_res_3229_ = l_Lean_Expr_isApp(v_x_3228_);
lean_dec_ref(v_x_3228_);
v_r_3230_ = lean_box(v_res_3229_);
return v_r_3230_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isProj(lean_object* v_x_3231_){
_start:
{
if (lean_obj_tag(v_x_3231_) == 11)
{
uint8_t v___x_3232_; 
v___x_3232_ = 1;
return v___x_3232_;
}
else
{
uint8_t v___x_3233_; 
v___x_3233_ = 0;
return v___x_3233_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isProj___boxed(lean_object* v_x_3234_){
_start:
{
uint8_t v_res_3235_; lean_object* v_r_3236_; 
v_res_3235_ = l_Lean_Expr_isProj(v_x_3234_);
lean_dec_ref(v_x_3234_);
v_r_3236_ = lean_box(v_res_3235_);
return v_r_3236_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isConst(lean_object* v_x_3237_){
_start:
{
if (lean_obj_tag(v_x_3237_) == 4)
{
uint8_t v___x_3238_; 
v___x_3238_ = 1;
return v___x_3238_;
}
else
{
uint8_t v___x_3239_; 
v___x_3239_ = 0;
return v___x_3239_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isConst___boxed(lean_object* v_x_3240_){
_start:
{
uint8_t v_res_3241_; lean_object* v_r_3242_; 
v_res_3241_ = l_Lean_Expr_isConst(v_x_3240_);
lean_dec_ref(v_x_3240_);
v_r_3242_ = lean_box(v_res_3241_);
return v_r_3242_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isConstOf(lean_object* v_x_3243_, lean_object* v_x_3244_){
_start:
{
if (lean_obj_tag(v_x_3243_) == 4)
{
lean_object* v_declName_3245_; uint8_t v___x_3246_; 
v_declName_3245_ = lean_ctor_get(v_x_3243_, 0);
v___x_3246_ = lean_name_eq(v_declName_3245_, v_x_3244_);
return v___x_3246_;
}
else
{
uint8_t v___x_3247_; 
v___x_3247_ = 0;
return v___x_3247_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isConstOf___boxed(lean_object* v_x_3248_, lean_object* v_x_3249_){
_start:
{
uint8_t v_res_3250_; lean_object* v_r_3251_; 
v_res_3250_ = l_Lean_Expr_isConstOf(v_x_3248_, v_x_3249_);
lean_dec(v_x_3249_);
lean_dec_ref(v_x_3248_);
v_r_3251_ = lean_box(v_res_3250_);
return v_r_3251_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isFVarOf(lean_object* v_x_3252_, lean_object* v_x_3253_){
_start:
{
if (lean_obj_tag(v_x_3252_) == 1)
{
lean_object* v_fvarId_3254_; uint8_t v___x_3255_; 
v_fvarId_3254_ = lean_ctor_get(v_x_3252_, 0);
v___x_3255_ = lean_name_eq(v_fvarId_3254_, v_x_3253_);
return v___x_3255_;
}
else
{
uint8_t v___x_3256_; 
v___x_3256_ = 0;
return v___x_3256_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isFVarOf___boxed(lean_object* v_x_3257_, lean_object* v_x_3258_){
_start:
{
uint8_t v_res_3259_; lean_object* v_r_3260_; 
v_res_3259_ = l_Lean_Expr_isFVarOf(v_x_3257_, v_x_3258_);
lean_dec(v_x_3258_);
lean_dec_ref(v_x_3257_);
v_r_3260_ = lean_box(v_res_3259_);
return v_r_3260_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isForall(lean_object* v_x_3261_){
_start:
{
if (lean_obj_tag(v_x_3261_) == 7)
{
uint8_t v___x_3262_; 
v___x_3262_ = 1;
return v___x_3262_;
}
else
{
uint8_t v___x_3263_; 
v___x_3263_ = 0;
return v___x_3263_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isForall___boxed(lean_object* v_x_3264_){
_start:
{
uint8_t v_res_3265_; lean_object* v_r_3266_; 
v_res_3265_ = l_Lean_Expr_isForall(v_x_3264_);
lean_dec_ref(v_x_3264_);
v_r_3266_ = lean_box(v_res_3265_);
return v_r_3266_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isLambda(lean_object* v_x_3267_){
_start:
{
if (lean_obj_tag(v_x_3267_) == 6)
{
uint8_t v___x_3268_; 
v___x_3268_ = 1;
return v___x_3268_;
}
else
{
uint8_t v___x_3269_; 
v___x_3269_ = 0;
return v___x_3269_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isLambda___boxed(lean_object* v_x_3270_){
_start:
{
uint8_t v_res_3271_; lean_object* v_r_3272_; 
v_res_3271_ = l_Lean_Expr_isLambda(v_x_3270_);
lean_dec_ref(v_x_3270_);
v_r_3272_ = lean_box(v_res_3271_);
return v_r_3272_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isBinding(lean_object* v_x_3273_){
_start:
{
switch(lean_obj_tag(v_x_3273_))
{
case 6:
{
uint8_t v___x_3274_; 
v___x_3274_ = 1;
return v___x_3274_;
}
case 7:
{
uint8_t v___x_3275_; 
v___x_3275_ = 1;
return v___x_3275_;
}
default: 
{
uint8_t v___x_3276_; 
v___x_3276_ = 0;
return v___x_3276_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isBinding___boxed(lean_object* v_x_3277_){
_start:
{
uint8_t v_res_3278_; lean_object* v_r_3279_; 
v_res_3278_ = l_Lean_Expr_isBinding(v_x_3277_);
lean_dec_ref(v_x_3277_);
v_r_3279_ = lean_box(v_res_3278_);
return v_r_3279_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isLet(lean_object* v_x_3280_){
_start:
{
if (lean_obj_tag(v_x_3280_) == 8)
{
uint8_t v___x_3281_; 
v___x_3281_ = 1;
return v___x_3281_;
}
else
{
uint8_t v___x_3282_; 
v___x_3282_ = 0;
return v___x_3282_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isLet___boxed(lean_object* v_x_3283_){
_start:
{
uint8_t v_res_3284_; lean_object* v_r_3285_; 
v_res_3284_ = l_Lean_Expr_isLet(v_x_3283_);
lean_dec_ref(v_x_3283_);
v_r_3285_ = lean_box(v_res_3284_);
return v_r_3285_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isHave(lean_object* v_x_3286_){
_start:
{
if (lean_obj_tag(v_x_3286_) == 8)
{
uint8_t v_nondep_3287_; 
v_nondep_3287_ = lean_ctor_get_uint8(v_x_3286_, sizeof(void*)*4 + 8);
return v_nondep_3287_;
}
else
{
uint8_t v___x_3288_; 
v___x_3288_ = 0;
return v___x_3288_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isHave___boxed(lean_object* v_x_3289_){
_start:
{
uint8_t v_res_3290_; lean_object* v_r_3291_; 
v_res_3290_ = l_Lean_Expr_isHave(v_x_3289_);
lean_dec_ref(v_x_3289_);
v_r_3291_ = lean_box(v_res_3290_);
return v_r_3291_;
}
}
LEAN_EXPORT uint8_t lean_expr_is_have(lean_object* v_a_3292_){
_start:
{
uint8_t v___x_3293_; 
v___x_3293_ = l_Lean_Expr_isHave(v_a_3292_);
lean_dec_ref(v_a_3292_);
return v___x_3293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isHaveEx___boxed(lean_object* v_a_3294_){
_start:
{
uint8_t v_res_3295_; lean_object* v_r_3296_; 
v_res_3295_ = lean_expr_is_have(v_a_3294_);
v_r_3296_ = lean_box(v_res_3295_);
return v_r_3296_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isMData(lean_object* v_x_3297_){
_start:
{
if (lean_obj_tag(v_x_3297_) == 10)
{
uint8_t v___x_3298_; 
v___x_3298_ = 1;
return v___x_3298_;
}
else
{
uint8_t v___x_3299_; 
v___x_3299_ = 0;
return v___x_3299_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isMData___boxed(lean_object* v_x_3300_){
_start:
{
uint8_t v_res_3301_; lean_object* v_r_3302_; 
v_res_3301_ = l_Lean_Expr_isMData(v_x_3300_);
lean_dec_ref(v_x_3300_);
v_r_3302_ = lean_box(v_res_3301_);
return v_r_3302_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isLit(lean_object* v_x_3303_){
_start:
{
if (lean_obj_tag(v_x_3303_) == 9)
{
uint8_t v___x_3304_; 
v___x_3304_ = 1;
return v___x_3304_;
}
else
{
uint8_t v___x_3305_; 
v___x_3305_ = 0;
return v___x_3305_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isLit___boxed(lean_object* v_x_3306_){
_start:
{
uint8_t v_res_3307_; lean_object* v_r_3308_; 
v_res_3307_ = l_Lean_Expr_isLit(v_x_3306_);
lean_dec_ref(v_x_3306_);
v_r_3308_ = lean_box(v_res_3307_);
return v_r_3308_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_appFn_x21_spec__0(lean_object* v_msg_3309_){
_start:
{
lean_object* v___x_3310_; lean_object* v___x_3311_; 
v___x_3310_ = l_Lean_instInhabitedExpr;
v___x_3311_ = lean_panic_fn_borrowed(v___x_3310_, v_msg_3309_);
return v___x_3311_;
}
}
static lean_object* _init_l_Lean_Expr_appFn_x21___closed__3(void){
_start:
{
lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; lean_object* v___x_3320_; 
v___x_3315_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_3316_ = lean_unsigned_to_nat(15u);
v___x_3317_ = lean_unsigned_to_nat(983u);
v___x_3318_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__1));
v___x_3319_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3320_ = l_mkPanicMessageWithDecl(v___x_3319_, v___x_3318_, v___x_3317_, v___x_3316_, v___x_3315_);
return v___x_3320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21(lean_object* v_x_3321_){
_start:
{
if (lean_obj_tag(v_x_3321_) == 5)
{
lean_object* v_fn_3322_; 
v_fn_3322_ = lean_ctor_get(v_x_3321_, 0);
lean_inc_ref(v_fn_3322_);
return v_fn_3322_;
}
else
{
lean_object* v___x_3323_; lean_object* v___x_3324_; 
v___x_3323_ = lean_obj_once(&l_Lean_Expr_appFn_x21___closed__3, &l_Lean_Expr_appFn_x21___closed__3_once, _init_l_Lean_Expr_appFn_x21___closed__3);
v___x_3324_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3323_);
return v___x_3324_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21___boxed(lean_object* v_x_3325_){
_start:
{
lean_object* v_res_3326_; 
v_res_3326_ = l_Lean_Expr_appFn_x21(v_x_3325_);
lean_dec_ref(v_x_3325_);
return v_res_3326_;
}
}
static lean_object* _init_l_Lean_Expr_appArg_x21___closed__1(void){
_start:
{
lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3333_; 
v___x_3328_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_3329_ = lean_unsigned_to_nat(15u);
v___x_3330_ = lean_unsigned_to_nat(987u);
v___x_3331_ = ((lean_object*)(l_Lean_Expr_appArg_x21___closed__0));
v___x_3332_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3333_ = l_mkPanicMessageWithDecl(v___x_3332_, v___x_3331_, v___x_3330_, v___x_3329_, v___x_3328_);
return v___x_3333_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21(lean_object* v_x_3334_){
_start:
{
if (lean_obj_tag(v_x_3334_) == 5)
{
lean_object* v_arg_3335_; 
v_arg_3335_ = lean_ctor_get(v_x_3334_, 1);
lean_inc_ref(v_arg_3335_);
return v_arg_3335_;
}
else
{
lean_object* v___x_3336_; lean_object* v___x_3337_; 
v___x_3336_ = lean_obj_once(&l_Lean_Expr_appArg_x21___closed__1, &l_Lean_Expr_appArg_x21___closed__1_once, _init_l_Lean_Expr_appArg_x21___closed__1);
v___x_3337_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3336_);
return v___x_3337_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21___boxed(lean_object* v_x_3338_){
_start:
{
lean_object* v_res_3339_; 
v_res_3339_ = l_Lean_Expr_appArg_x21(v_x_3338_);
lean_dec_ref(v_x_3338_);
return v_res_3339_;
}
}
static lean_object* _init_l_Lean_Expr_appFn_x21_x27___closed__1(void){
_start:
{
lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; 
v___x_3341_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_3342_ = lean_unsigned_to_nat(17u);
v___x_3343_ = lean_unsigned_to_nat(992u);
v___x_3344_ = ((lean_object*)(l_Lean_Expr_appFn_x21_x27___closed__0));
v___x_3345_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3346_ = l_mkPanicMessageWithDecl(v___x_3345_, v___x_3344_, v___x_3343_, v___x_3342_, v___x_3341_);
return v___x_3346_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21_x27(lean_object* v_x_3347_){
_start:
{
switch(lean_obj_tag(v_x_3347_))
{
case 5:
{
lean_object* v_fn_3348_; 
v_fn_3348_ = lean_ctor_get(v_x_3347_, 0);
lean_inc_ref(v_fn_3348_);
return v_fn_3348_;
}
case 10:
{
lean_object* v_expr_3349_; 
v_expr_3349_ = lean_ctor_get(v_x_3347_, 1);
v_x_3347_ = v_expr_3349_;
goto _start;
}
default: 
{
lean_object* v___x_3351_; lean_object* v___x_3352_; 
v___x_3351_ = lean_obj_once(&l_Lean_Expr_appFn_x21_x27___closed__1, &l_Lean_Expr_appFn_x21_x27___closed__1_once, _init_l_Lean_Expr_appFn_x21_x27___closed__1);
v___x_3352_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3351_);
return v___x_3352_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn_x21_x27___boxed(lean_object* v_x_3353_){
_start:
{
lean_object* v_res_3354_; 
v_res_3354_ = l_Lean_Expr_appFn_x21_x27(v_x_3353_);
lean_dec_ref(v_x_3353_);
return v_res_3354_;
}
}
static lean_object* _init_l_Lean_Expr_appArg_x21_x27___closed__1(void){
_start:
{
lean_object* v___x_3356_; lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; lean_object* v___x_3361_; 
v___x_3356_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_3357_ = lean_unsigned_to_nat(17u);
v___x_3358_ = lean_unsigned_to_nat(997u);
v___x_3359_ = ((lean_object*)(l_Lean_Expr_appArg_x21_x27___closed__0));
v___x_3360_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3361_ = l_mkPanicMessageWithDecl(v___x_3360_, v___x_3359_, v___x_3358_, v___x_3357_, v___x_3356_);
return v___x_3361_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21_x27(lean_object* v_x_3362_){
_start:
{
switch(lean_obj_tag(v_x_3362_))
{
case 5:
{
lean_object* v_arg_3363_; 
v_arg_3363_ = lean_ctor_get(v_x_3362_, 1);
lean_inc_ref(v_arg_3363_);
return v_arg_3363_;
}
case 10:
{
lean_object* v_expr_3364_; 
v_expr_3364_ = lean_ctor_get(v_x_3362_, 1);
v_x_3362_ = v_expr_3364_;
goto _start;
}
default: 
{
lean_object* v___x_3366_; lean_object* v___x_3367_; 
v___x_3366_ = lean_obj_once(&l_Lean_Expr_appArg_x21_x27___closed__1, &l_Lean_Expr_appArg_x21_x27___closed__1_once, _init_l_Lean_Expr_appArg_x21_x27___closed__1);
v___x_3367_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3366_);
return v___x_3367_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg_x21_x27___boxed(lean_object* v_x_3368_){
_start:
{
lean_object* v_res_3369_; 
v_res_3369_ = l_Lean_Expr_appArg_x21_x27(v_x_3368_);
lean_dec_ref(v_x_3368_);
return v_res_3369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg___redArg(lean_object* v_e_3370_){
_start:
{
lean_object* v_arg_3371_; 
v_arg_3371_ = lean_ctor_get(v_e_3370_, 1);
lean_inc_ref(v_arg_3371_);
return v_arg_3371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg___redArg___boxed(lean_object* v_e_3372_){
_start:
{
lean_object* v_res_3373_; 
v_res_3373_ = l_Lean_Expr_appArg___redArg(v_e_3372_);
lean_dec_ref(v_e_3372_);
return v_res_3373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg(lean_object* v_e_3374_, lean_object* v_h_3375_){
_start:
{
lean_object* v_arg_3376_; 
v_arg_3376_ = lean_ctor_get(v_e_3374_, 1);
lean_inc_ref(v_arg_3376_);
return v_arg_3376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appArg___boxed(lean_object* v_e_3377_, lean_object* v_h_3378_){
_start:
{
lean_object* v_res_3379_; 
v_res_3379_ = l_Lean_Expr_appArg(v_e_3377_, v_h_3378_);
lean_dec_ref(v_e_3377_);
return v_res_3379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn___redArg(lean_object* v_e_3380_){
_start:
{
lean_object* v_fn_3381_; 
v_fn_3381_ = lean_ctor_get(v_e_3380_, 0);
lean_inc_ref(v_fn_3381_);
return v_fn_3381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn___redArg___boxed(lean_object* v_e_3382_){
_start:
{
lean_object* v_res_3383_; 
v_res_3383_ = l_Lean_Expr_appFn___redArg(v_e_3382_);
lean_dec_ref(v_e_3382_);
return v_res_3383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn(lean_object* v_e_3384_, lean_object* v_h_3385_){
_start:
{
lean_object* v_fn_3386_; 
v_fn_3386_ = lean_ctor_get(v_e_3384_, 0);
lean_inc_ref(v_fn_3386_);
return v_fn_3386_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFn___boxed(lean_object* v_e_3387_, lean_object* v_h_3388_){
_start:
{
lean_object* v_res_3389_; 
v_res_3389_ = l_Lean_Expr_appFn(v_e_3387_, v_h_3388_);
lean_dec_ref(v_e_3387_);
return v_res_3389_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_sortLevel_x21_spec__0(lean_object* v_msg_3390_){
_start:
{
lean_object* v___x_3391_; lean_object* v___x_3392_; 
v___x_3391_ = lean_box(0);
v___x_3392_ = lean_panic_fn_borrowed(v___x_3391_, v_msg_3390_);
return v___x_3392_;
}
}
static lean_object* _init_l_Lean_Expr_sortLevel_x21___closed__2(void){
_start:
{
lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; 
v___x_3395_ = ((lean_object*)(l_Lean_Expr_sortLevel_x21___closed__1));
v___x_3396_ = lean_unsigned_to_nat(14u);
v___x_3397_ = lean_unsigned_to_nat(1009u);
v___x_3398_ = ((lean_object*)(l_Lean_Expr_sortLevel_x21___closed__0));
v___x_3399_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3400_ = l_mkPanicMessageWithDecl(v___x_3399_, v___x_3398_, v___x_3397_, v___x_3396_, v___x_3395_);
return v___x_3400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sortLevel_x21(lean_object* v_x_3401_){
_start:
{
if (lean_obj_tag(v_x_3401_) == 3)
{
lean_object* v_u_3402_; 
v_u_3402_ = lean_ctor_get(v_x_3401_, 0);
lean_inc(v_u_3402_);
return v_u_3402_;
}
else
{
lean_object* v___x_3403_; lean_object* v___x_3404_; 
v___x_3403_ = lean_obj_once(&l_Lean_Expr_sortLevel_x21___closed__2, &l_Lean_Expr_sortLevel_x21___closed__2_once, _init_l_Lean_Expr_sortLevel_x21___closed__2);
v___x_3404_ = l_panic___at___00Lean_Expr_sortLevel_x21_spec__0(v___x_3403_);
return v___x_3404_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sortLevel_x21___boxed(lean_object* v_x_3405_){
_start:
{
lean_object* v_res_3406_; 
v_res_3406_ = l_Lean_Expr_sortLevel_x21(v_x_3405_);
lean_dec_ref(v_x_3405_);
return v_res_3406_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_litValue_x21_spec__0(lean_object* v_msg_3407_){
_start:
{
lean_object* v___x_3408_; lean_object* v___x_3409_; 
v___x_3408_ = ((lean_object*)(l_Lean_instInhabitedLiteral_default));
v___x_3409_ = lean_panic_fn_borrowed(v___x_3408_, v_msg_3407_);
return v___x_3409_;
}
}
static lean_object* _init_l_Lean_Expr_litValue_x21___closed__2(void){
_start:
{
lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; 
v___x_3412_ = ((lean_object*)(l_Lean_Expr_litValue_x21___closed__1));
v___x_3413_ = lean_unsigned_to_nat(13u);
v___x_3414_ = lean_unsigned_to_nat(1013u);
v___x_3415_ = ((lean_object*)(l_Lean_Expr_litValue_x21___closed__0));
v___x_3416_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3417_ = l_mkPanicMessageWithDecl(v___x_3416_, v___x_3415_, v___x_3414_, v___x_3413_, v___x_3412_);
return v___x_3417_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_litValue_x21(lean_object* v_x_3418_){
_start:
{
if (lean_obj_tag(v_x_3418_) == 9)
{
lean_object* v_a_3419_; 
v_a_3419_ = lean_ctor_get(v_x_3418_, 0);
lean_inc_ref(v_a_3419_);
return v_a_3419_;
}
else
{
lean_object* v___x_3420_; lean_object* v___x_3421_; 
v___x_3420_ = lean_obj_once(&l_Lean_Expr_litValue_x21___closed__2, &l_Lean_Expr_litValue_x21___closed__2_once, _init_l_Lean_Expr_litValue_x21___closed__2);
v___x_3421_ = l_panic___at___00Lean_Expr_litValue_x21_spec__0(v___x_3420_);
return v___x_3421_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_litValue_x21___boxed(lean_object* v_x_3422_){
_start:
{
lean_object* v_res_3423_; 
v_res_3423_ = l_Lean_Expr_litValue_x21(v_x_3422_);
lean_dec_ref(v_x_3422_);
return v_res_3423_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isRawNatLit(lean_object* v_x_3424_){
_start:
{
if (lean_obj_tag(v_x_3424_) == 9)
{
lean_object* v_a_3425_; 
v_a_3425_ = lean_ctor_get(v_x_3424_, 0);
if (lean_obj_tag(v_a_3425_) == 0)
{
uint8_t v___x_3426_; 
v___x_3426_ = 1;
return v___x_3426_;
}
else
{
uint8_t v___x_3427_; 
v___x_3427_ = 0;
return v___x_3427_;
}
}
else
{
uint8_t v___x_3428_; 
v___x_3428_ = 0;
return v___x_3428_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isRawNatLit___boxed(lean_object* v_x_3429_){
_start:
{
uint8_t v_res_3430_; lean_object* v_r_3431_; 
v_res_3430_ = l_Lean_Expr_isRawNatLit(v_x_3429_);
lean_dec_ref(v_x_3429_);
v_r_3431_ = lean_box(v_res_3430_);
return v_r_3431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_rawNatLit_x3f(lean_object* v_x_3432_){
_start:
{
if (lean_obj_tag(v_x_3432_) == 9)
{
lean_object* v_a_3433_; 
v_a_3433_ = lean_ctor_get(v_x_3432_, 0);
lean_inc_ref(v_a_3433_);
lean_dec_ref_known(v_x_3432_, 1);
if (lean_obj_tag(v_a_3433_) == 0)
{
lean_object* v_val_3434_; lean_object* v___x_3436_; uint8_t v_isShared_3437_; uint8_t v_isSharedCheck_3441_; 
v_val_3434_ = lean_ctor_get(v_a_3433_, 0);
v_isSharedCheck_3441_ = !lean_is_exclusive(v_a_3433_);
if (v_isSharedCheck_3441_ == 0)
{
v___x_3436_ = v_a_3433_;
v_isShared_3437_ = v_isSharedCheck_3441_;
goto v_resetjp_3435_;
}
else
{
lean_inc(v_val_3434_);
lean_dec(v_a_3433_);
v___x_3436_ = lean_box(0);
v_isShared_3437_ = v_isSharedCheck_3441_;
goto v_resetjp_3435_;
}
v_resetjp_3435_:
{
lean_object* v___x_3439_; 
if (v_isShared_3437_ == 0)
{
lean_ctor_set_tag(v___x_3436_, 1);
v___x_3439_ = v___x_3436_;
goto v_reusejp_3438_;
}
else
{
lean_object* v_reuseFailAlloc_3440_; 
v_reuseFailAlloc_3440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3440_, 0, v_val_3434_);
v___x_3439_ = v_reuseFailAlloc_3440_;
goto v_reusejp_3438_;
}
v_reusejp_3438_:
{
return v___x_3439_;
}
}
}
else
{
lean_object* v___x_3442_; 
lean_dec_ref(v_a_3433_);
v___x_3442_ = lean_box(0);
return v___x_3442_;
}
}
else
{
lean_object* v___x_3443_; 
lean_dec_ref(v_x_3432_);
v___x_3443_ = lean_box(0);
return v___x_3443_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isStringLit(lean_object* v_x_3444_){
_start:
{
if (lean_obj_tag(v_x_3444_) == 9)
{
lean_object* v_a_3445_; 
v_a_3445_ = lean_ctor_get(v_x_3444_, 0);
if (lean_obj_tag(v_a_3445_) == 1)
{
uint8_t v___x_3446_; 
v___x_3446_ = 1;
return v___x_3446_;
}
else
{
uint8_t v___x_3447_; 
v___x_3447_ = 0;
return v___x_3447_;
}
}
else
{
uint8_t v___x_3448_; 
v___x_3448_ = 0;
return v___x_3448_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isStringLit___boxed(lean_object* v_x_3449_){
_start:
{
uint8_t v_res_3450_; lean_object* v_r_3451_; 
v_res_3450_ = l_Lean_Expr_isStringLit(v_x_3449_);
lean_dec_ref(v_x_3449_);
v_r_3451_ = lean_box(v_res_3450_);
return v_r_3451_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isByteArrayLit(lean_object* v_x_3452_){
_start:
{
if (lean_obj_tag(v_x_3452_) == 9)
{
lean_object* v_a_3453_; 
v_a_3453_ = lean_ctor_get(v_x_3452_, 0);
if (lean_obj_tag(v_a_3453_) == 2)
{
uint8_t v___x_3454_; 
v___x_3454_ = 1;
return v___x_3454_;
}
else
{
uint8_t v___x_3455_; 
v___x_3455_ = 0;
return v___x_3455_;
}
}
else
{
uint8_t v___x_3456_; 
v___x_3456_ = 0;
return v___x_3456_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isByteArrayLit___boxed(lean_object* v_x_3457_){
_start:
{
uint8_t v_res_3458_; lean_object* v_r_3459_; 
v_res_3458_ = l_Lean_Expr_isByteArrayLit(v_x_3457_);
lean_dec_ref(v_x_3457_);
v_r_3459_ = lean_box(v_res_3458_);
return v_r_3459_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isCharLit(lean_object* v_x_3464_){
_start:
{
if (lean_obj_tag(v_x_3464_) == 5)
{
lean_object* v_fn_3465_; 
v_fn_3465_ = lean_ctor_get(v_x_3464_, 0);
if (lean_obj_tag(v_fn_3465_) == 4)
{
lean_object* v_arg_3466_; lean_object* v_declName_3467_; lean_object* v___x_3468_; uint8_t v___x_3469_; 
v_arg_3466_ = lean_ctor_get(v_x_3464_, 1);
v_declName_3467_ = lean_ctor_get(v_fn_3465_, 0);
v___x_3468_ = ((lean_object*)(l_Lean_Expr_isCharLit___closed__1));
v___x_3469_ = lean_name_eq(v_declName_3467_, v___x_3468_);
if (v___x_3469_ == 0)
{
return v___x_3469_;
}
else
{
uint8_t v___x_3470_; 
v___x_3470_ = l_Lean_Expr_isRawNatLit(v_arg_3466_);
return v___x_3470_;
}
}
else
{
uint8_t v___x_3471_; 
v___x_3471_ = 0;
return v___x_3471_;
}
}
else
{
uint8_t v___x_3472_; 
v___x_3472_ = 0;
return v___x_3472_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isCharLit___boxed(lean_object* v_x_3473_){
_start:
{
uint8_t v_res_3474_; lean_object* v_r_3475_; 
v_res_3474_ = l_Lean_Expr_isCharLit(v_x_3473_);
lean_dec_ref(v_x_3473_);
v_r_3475_ = lean_box(v_res_3474_);
return v_r_3475_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_constName_x21_spec__0(lean_object* v_msg_3476_){
_start:
{
lean_object* v___x_3477_; lean_object* v___x_3478_; 
v___x_3477_ = lean_box(0);
v___x_3478_ = lean_panic_fn_borrowed(v___x_3477_, v_msg_3476_);
return v___x_3478_;
}
}
static lean_object* _init_l_Lean_Expr_constName_x21___closed__2(void){
_start:
{
lean_object* v___x_3481_; lean_object* v___x_3482_; lean_object* v___x_3483_; lean_object* v___x_3484_; lean_object* v___x_3485_; lean_object* v___x_3486_; 
v___x_3481_ = ((lean_object*)(l_Lean_Expr_constName_x21___closed__1));
v___x_3482_ = lean_unsigned_to_nat(17u);
v___x_3483_ = lean_unsigned_to_nat(1041u);
v___x_3484_ = ((lean_object*)(l_Lean_Expr_constName_x21___closed__0));
v___x_3485_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3486_ = l_mkPanicMessageWithDecl(v___x_3485_, v___x_3484_, v___x_3483_, v___x_3482_, v___x_3481_);
return v___x_3486_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x21(lean_object* v_x_3487_){
_start:
{
if (lean_obj_tag(v_x_3487_) == 4)
{
lean_object* v_declName_3488_; 
v_declName_3488_ = lean_ctor_get(v_x_3487_, 0);
lean_inc(v_declName_3488_);
return v_declName_3488_;
}
else
{
lean_object* v___x_3489_; lean_object* v___x_3490_; 
v___x_3489_ = lean_obj_once(&l_Lean_Expr_constName_x21___closed__2, &l_Lean_Expr_constName_x21___closed__2_once, _init_l_Lean_Expr_constName_x21___closed__2);
v___x_3490_ = l_panic___at___00Lean_Expr_constName_x21_spec__0(v___x_3489_);
return v___x_3490_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x21___boxed(lean_object* v_x_3491_){
_start:
{
lean_object* v_res_3492_; 
v_res_3492_ = l_Lean_Expr_constName_x21(v_x_3491_);
lean_dec_ref(v_x_3491_);
return v_res_3492_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x3f(lean_object* v_x_3493_){
_start:
{
if (lean_obj_tag(v_x_3493_) == 4)
{
lean_object* v_declName_3494_; lean_object* v___x_3495_; 
v_declName_3494_ = lean_ctor_get(v_x_3493_, 0);
lean_inc(v_declName_3494_);
v___x_3495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3495_, 0, v_declName_3494_);
return v___x_3495_;
}
else
{
lean_object* v___x_3496_; 
v___x_3496_ = lean_box(0);
return v___x_3496_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName_x3f___boxed(lean_object* v_x_3497_){
_start:
{
lean_object* v_res_3498_; 
v_res_3498_ = l_Lean_Expr_constName_x3f(v_x_3497_);
lean_dec_ref(v_x_3497_);
return v_res_3498_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName(lean_object* v_e_3499_){
_start:
{
lean_object* v___x_3500_; 
v___x_3500_ = l_Lean_Expr_constName_x3f(v_e_3499_);
if (lean_obj_tag(v___x_3500_) == 0)
{
lean_object* v___x_3501_; 
v___x_3501_ = lean_box(0);
return v___x_3501_;
}
else
{
lean_object* v_val_3502_; 
v_val_3502_ = lean_ctor_get(v___x_3500_, 0);
lean_inc(v_val_3502_);
lean_dec_ref_known(v___x_3500_, 1);
return v_val_3502_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constName___boxed(lean_object* v_e_3503_){
_start:
{
lean_object* v_res_3504_; 
v_res_3504_ = l_Lean_Expr_constName(v_e_3503_);
lean_dec_ref(v_e_3503_);
return v_res_3504_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_constLevels_x21_spec__0(lean_object* v_msg_3505_){
_start:
{
lean_object* v___x_3506_; lean_object* v___x_3507_; 
v___x_3506_ = lean_box(0);
v___x_3507_ = lean_panic_fn_borrowed(v___x_3506_, v_msg_3505_);
return v___x_3507_;
}
}
static lean_object* _init_l_Lean_Expr_constLevels_x21___closed__1(void){
_start:
{
lean_object* v___x_3509_; lean_object* v___x_3510_; lean_object* v___x_3511_; lean_object* v___x_3512_; lean_object* v___x_3513_; lean_object* v___x_3514_; 
v___x_3509_ = ((lean_object*)(l_Lean_Expr_constName_x21___closed__1));
v___x_3510_ = lean_unsigned_to_nat(18u);
v___x_3511_ = lean_unsigned_to_nat(1061u);
v___x_3512_ = ((lean_object*)(l_Lean_Expr_constLevels_x21___closed__0));
v___x_3513_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3514_ = l_mkPanicMessageWithDecl(v___x_3513_, v___x_3512_, v___x_3511_, v___x_3510_, v___x_3509_);
return v___x_3514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constLevels_x21(lean_object* v_x_3515_){
_start:
{
if (lean_obj_tag(v_x_3515_) == 4)
{
lean_object* v_us_3516_; 
v_us_3516_ = lean_ctor_get(v_x_3515_, 1);
lean_inc(v_us_3516_);
return v_us_3516_;
}
else
{
lean_object* v___x_3517_; lean_object* v___x_3518_; 
v___x_3517_ = lean_obj_once(&l_Lean_Expr_constLevels_x21___closed__1, &l_Lean_Expr_constLevels_x21___closed__1_once, _init_l_Lean_Expr_constLevels_x21___closed__1);
v___x_3518_ = l_panic___at___00Lean_Expr_constLevels_x21_spec__0(v___x_3517_);
return v___x_3518_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_constLevels_x21___boxed(lean_object* v_x_3519_){
_start:
{
lean_object* v_res_3520_; 
v_res_3520_ = l_Lean_Expr_constLevels_x21(v_x_3519_);
lean_dec_ref(v_x_3519_);
return v_res_3520_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_bvarIdx_x21_spec__0(lean_object* v_msg_3521_){
_start:
{
lean_object* v___x_3522_; lean_object* v___x_3523_; 
v___x_3522_ = lean_unsigned_to_nat(0u);
v___x_3523_ = lean_panic_fn_borrowed(v___x_3522_, v_msg_3521_);
return v___x_3523_;
}
}
static lean_object* _init_l_Lean_Expr_bvarIdx_x21___closed__2(void){
_start:
{
lean_object* v___x_3526_; lean_object* v___x_3527_; lean_object* v___x_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; 
v___x_3526_ = ((lean_object*)(l_Lean_Expr_bvarIdx_x21___closed__1));
v___x_3527_ = lean_unsigned_to_nat(16u);
v___x_3528_ = lean_unsigned_to_nat(1065u);
v___x_3529_ = ((lean_object*)(l_Lean_Expr_bvarIdx_x21___closed__0));
v___x_3530_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3531_ = l_mkPanicMessageWithDecl(v___x_3530_, v___x_3529_, v___x_3528_, v___x_3527_, v___x_3526_);
return v___x_3531_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvarIdx_x21(lean_object* v_x_3532_){
_start:
{
if (lean_obj_tag(v_x_3532_) == 0)
{
lean_object* v_deBruijnIndex_3533_; 
v_deBruijnIndex_3533_ = lean_ctor_get(v_x_3532_, 0);
lean_inc(v_deBruijnIndex_3533_);
return v_deBruijnIndex_3533_;
}
else
{
lean_object* v___x_3534_; lean_object* v___x_3535_; 
v___x_3534_ = lean_obj_once(&l_Lean_Expr_bvarIdx_x21___closed__2, &l_Lean_Expr_bvarIdx_x21___closed__2_once, _init_l_Lean_Expr_bvarIdx_x21___closed__2);
v___x_3535_ = l_panic___at___00Lean_Expr_bvarIdx_x21_spec__0(v___x_3534_);
return v___x_3535_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bvarIdx_x21___boxed(lean_object* v_x_3536_){
_start:
{
lean_object* v_res_3537_; 
v_res_3537_ = l_Lean_Expr_bvarIdx_x21(v_x_3536_);
lean_dec_ref(v_x_3536_);
return v_res_3537_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_fvarId_x21_spec__0(lean_object* v_msg_3538_){
_start:
{
lean_object* v___x_3539_; lean_object* v___x_3540_; 
v___x_3539_ = lean_box(0);
v___x_3540_ = lean_panic_fn_borrowed(v___x_3539_, v_msg_3538_);
return v___x_3540_;
}
}
static lean_object* _init_l_Lean_Expr_fvarId_x21___closed__2(void){
_start:
{
lean_object* v___x_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; lean_object* v___x_3546_; lean_object* v___x_3547_; lean_object* v___x_3548_; 
v___x_3543_ = ((lean_object*)(l_Lean_Expr_fvarId_x21___closed__1));
v___x_3544_ = lean_unsigned_to_nat(14u);
v___x_3545_ = lean_unsigned_to_nat(1069u);
v___x_3546_ = ((lean_object*)(l_Lean_Expr_fvarId_x21___closed__0));
v___x_3547_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3548_ = l_mkPanicMessageWithDecl(v___x_3547_, v___x_3546_, v___x_3545_, v___x_3544_, v___x_3543_);
return v___x_3548_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x21(lean_object* v_x_3549_){
_start:
{
if (lean_obj_tag(v_x_3549_) == 1)
{
lean_object* v_fvarId_3550_; 
v_fvarId_3550_ = lean_ctor_get(v_x_3549_, 0);
lean_inc(v_fvarId_3550_);
return v_fvarId_3550_;
}
else
{
lean_object* v___x_3551_; lean_object* v___x_3552_; 
v___x_3551_ = lean_obj_once(&l_Lean_Expr_fvarId_x21___closed__2, &l_Lean_Expr_fvarId_x21___closed__2_once, _init_l_Lean_Expr_fvarId_x21___closed__2);
v___x_3552_ = l_panic___at___00Lean_Expr_fvarId_x21_spec__0(v___x_3551_);
return v___x_3552_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x21___boxed(lean_object* v_x_3553_){
_start:
{
lean_object* v_res_3554_; 
v_res_3554_ = l_Lean_Expr_fvarId_x21(v_x_3553_);
lean_dec_ref(v_x_3553_);
return v_res_3554_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x3f(lean_object* v_x_3555_){
_start:
{
if (lean_obj_tag(v_x_3555_) == 1)
{
lean_object* v_fvarId_3556_; lean_object* v___x_3557_; 
v_fvarId_3556_ = lean_ctor_get(v_x_3555_, 0);
lean_inc(v_fvarId_3556_);
v___x_3557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3557_, 0, v_fvarId_3556_);
return v___x_3557_;
}
else
{
lean_object* v___x_3558_; 
v___x_3558_ = lean_box(0);
return v___x_3558_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_fvarId_x3f___boxed(lean_object* v_x_3559_){
_start:
{
lean_object* v_res_3560_; 
v_res_3560_ = l_Lean_Expr_fvarId_x3f(v_x_3559_);
lean_dec_ref(v_x_3559_);
return v_res_3560_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_mvarId_x21_spec__0(lean_object* v_msg_3561_){
_start:
{
lean_object* v___x_3562_; lean_object* v___x_3563_; 
v___x_3562_ = lean_box(0);
v___x_3563_ = lean_panic_fn_borrowed(v___x_3562_, v_msg_3561_);
return v___x_3563_;
}
}
static lean_object* _init_l_Lean_Expr_mvarId_x21___closed__2(void){
_start:
{
lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; lean_object* v___x_3569_; lean_object* v___x_3570_; lean_object* v___x_3571_; 
v___x_3566_ = ((lean_object*)(l_Lean_Expr_mvarId_x21___closed__1));
v___x_3567_ = lean_unsigned_to_nat(14u);
v___x_3568_ = lean_unsigned_to_nat(1077u);
v___x_3569_ = ((lean_object*)(l_Lean_Expr_mvarId_x21___closed__0));
v___x_3570_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3571_ = l_mkPanicMessageWithDecl(v___x_3570_, v___x_3569_, v___x_3568_, v___x_3567_, v___x_3566_);
return v___x_3571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvarId_x21(lean_object* v_x_3572_){
_start:
{
if (lean_obj_tag(v_x_3572_) == 2)
{
lean_object* v_mvarId_3573_; 
v_mvarId_3573_ = lean_ctor_get(v_x_3572_, 0);
lean_inc(v_mvarId_3573_);
return v_mvarId_3573_;
}
else
{
lean_object* v___x_3574_; lean_object* v___x_3575_; 
v___x_3574_ = lean_obj_once(&l_Lean_Expr_mvarId_x21___closed__2, &l_Lean_Expr_mvarId_x21___closed__2_once, _init_l_Lean_Expr_mvarId_x21___closed__2);
v___x_3575_ = l_panic___at___00Lean_Expr_mvarId_x21_spec__0(v___x_3574_);
return v___x_3575_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mvarId_x21___boxed(lean_object* v_x_3576_){
_start:
{
lean_object* v_res_3577_; 
v_res_3577_ = l_Lean_Expr_mvarId_x21(v_x_3576_);
lean_dec_ref(v_x_3576_);
return v_res_3577_;
}
}
static lean_object* _init_l_Lean_Expr_bindingName_x21___closed__2(void){
_start:
{
lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; lean_object* v___x_3585_; 
v___x_3580_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__1));
v___x_3581_ = lean_unsigned_to_nat(23u);
v___x_3582_ = lean_unsigned_to_nat(1082u);
v___x_3583_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__0));
v___x_3584_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3585_ = l_mkPanicMessageWithDecl(v___x_3584_, v___x_3583_, v___x_3582_, v___x_3581_, v___x_3580_);
return v___x_3585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingName_x21(lean_object* v_x_3586_){
_start:
{
switch(lean_obj_tag(v_x_3586_))
{
case 6:
{
lean_object* v_binderName_3587_; 
v_binderName_3587_ = lean_ctor_get(v_x_3586_, 0);
lean_inc(v_binderName_3587_);
return v_binderName_3587_;
}
case 7:
{
lean_object* v_binderName_3588_; 
v_binderName_3588_ = lean_ctor_get(v_x_3586_, 0);
lean_inc(v_binderName_3588_);
return v_binderName_3588_;
}
default: 
{
lean_object* v___x_3589_; lean_object* v___x_3590_; 
v___x_3589_ = lean_obj_once(&l_Lean_Expr_bindingName_x21___closed__2, &l_Lean_Expr_bindingName_x21___closed__2_once, _init_l_Lean_Expr_bindingName_x21___closed__2);
v___x_3590_ = l_panic___at___00Lean_Expr_constName_x21_spec__0(v___x_3589_);
return v___x_3590_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingName_x21___boxed(lean_object* v_x_3591_){
_start:
{
lean_object* v_res_3592_; 
v_res_3592_ = l_Lean_Expr_bindingName_x21(v_x_3591_);
lean_dec_ref(v_x_3591_);
return v_res_3592_;
}
}
static lean_object* _init_l_Lean_Expr_bindingDomain_x21___closed__1(void){
_start:
{
lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; 
v___x_3594_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__1));
v___x_3595_ = lean_unsigned_to_nat(23u);
v___x_3596_ = lean_unsigned_to_nat(1087u);
v___x_3597_ = ((lean_object*)(l_Lean_Expr_bindingDomain_x21___closed__0));
v___x_3598_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3599_ = l_mkPanicMessageWithDecl(v___x_3598_, v___x_3597_, v___x_3596_, v___x_3595_, v___x_3594_);
return v___x_3599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingDomain_x21(lean_object* v_x_3600_){
_start:
{
switch(lean_obj_tag(v_x_3600_))
{
case 6:
{
lean_object* v_binderType_3601_; 
v_binderType_3601_ = lean_ctor_get(v_x_3600_, 1);
lean_inc_ref(v_binderType_3601_);
return v_binderType_3601_;
}
case 7:
{
lean_object* v_binderType_3602_; 
v_binderType_3602_ = lean_ctor_get(v_x_3600_, 1);
lean_inc_ref(v_binderType_3602_);
return v_binderType_3602_;
}
default: 
{
lean_object* v___x_3603_; lean_object* v___x_3604_; 
v___x_3603_ = lean_obj_once(&l_Lean_Expr_bindingDomain_x21___closed__1, &l_Lean_Expr_bindingDomain_x21___closed__1_once, _init_l_Lean_Expr_bindingDomain_x21___closed__1);
v___x_3604_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3603_);
return v___x_3604_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingDomain_x21___boxed(lean_object* v_x_3605_){
_start:
{
lean_object* v_res_3606_; 
v_res_3606_ = l_Lean_Expr_bindingDomain_x21(v_x_3605_);
lean_dec_ref(v_x_3605_);
return v_res_3606_;
}
}
static lean_object* _init_l_Lean_Expr_bindingBody_x21___closed__1(void){
_start:
{
lean_object* v___x_3608_; lean_object* v___x_3609_; lean_object* v___x_3610_; lean_object* v___x_3611_; lean_object* v___x_3612_; lean_object* v___x_3613_; 
v___x_3608_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__1));
v___x_3609_ = lean_unsigned_to_nat(23u);
v___x_3610_ = lean_unsigned_to_nat(1092u);
v___x_3611_ = ((lean_object*)(l_Lean_Expr_bindingBody_x21___closed__0));
v___x_3612_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3613_ = l_mkPanicMessageWithDecl(v___x_3612_, v___x_3611_, v___x_3610_, v___x_3609_, v___x_3608_);
return v___x_3613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingBody_x21(lean_object* v_x_3614_){
_start:
{
switch(lean_obj_tag(v_x_3614_))
{
case 6:
{
lean_object* v_body_3615_; 
v_body_3615_ = lean_ctor_get(v_x_3614_, 2);
lean_inc_ref(v_body_3615_);
return v_body_3615_;
}
case 7:
{
lean_object* v_body_3616_; 
v_body_3616_ = lean_ctor_get(v_x_3614_, 2);
lean_inc_ref(v_body_3616_);
return v_body_3616_;
}
default: 
{
lean_object* v___x_3617_; lean_object* v___x_3618_; 
v___x_3617_ = lean_obj_once(&l_Lean_Expr_bindingBody_x21___closed__1, &l_Lean_Expr_bindingBody_x21___closed__1_once, _init_l_Lean_Expr_bindingBody_x21___closed__1);
v___x_3618_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3617_);
return v___x_3618_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingBody_x21___boxed(lean_object* v_x_3619_){
_start:
{
lean_object* v_res_3620_; 
v_res_3620_ = l_Lean_Expr_bindingBody_x21(v_x_3619_);
lean_dec_ref(v_x_3619_);
return v_res_3620_;
}
}
LEAN_EXPORT uint8_t l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0(lean_object* v_msg_3621_){
_start:
{
uint8_t v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; uint8_t v___x_3625_; 
v___x_3622_ = 0;
v___x_3623_ = lean_box(v___x_3622_);
v___x_3624_ = lean_panic_fn_borrowed(v___x_3623_, v_msg_3621_);
lean_dec(v___x_3623_);
v___x_3625_ = lean_unbox(v___x_3624_);
lean_dec(v___x_3624_);
return v___x_3625_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0___boxed(lean_object* v_msg_3626_){
_start:
{
uint8_t v_res_3627_; lean_object* v_r_3628_; 
v_res_3627_ = l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0(v_msg_3626_);
v_r_3628_ = lean_box(v_res_3627_);
return v_r_3628_;
}
}
static lean_object* _init_l_Lean_Expr_bindingInfo_x21___closed__1(void){
_start:
{
lean_object* v___x_3630_; lean_object* v___x_3631_; lean_object* v___x_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; 
v___x_3630_ = ((lean_object*)(l_Lean_Expr_bindingName_x21___closed__1));
v___x_3631_ = lean_unsigned_to_nat(24u);
v___x_3632_ = lean_unsigned_to_nat(1097u);
v___x_3633_ = ((lean_object*)(l_Lean_Expr_bindingInfo_x21___closed__0));
v___x_3634_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3635_ = l_mkPanicMessageWithDecl(v___x_3634_, v___x_3633_, v___x_3632_, v___x_3631_, v___x_3630_);
return v___x_3635_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_bindingInfo_x21(lean_object* v_x_3636_){
_start:
{
switch(lean_obj_tag(v_x_3636_))
{
case 6:
{
uint8_t v_binderInfo_3637_; 
v_binderInfo_3637_ = lean_ctor_get_uint8(v_x_3636_, sizeof(void*)*3 + 8);
return v_binderInfo_3637_;
}
case 7:
{
uint8_t v_binderInfo_3638_; 
v_binderInfo_3638_ = lean_ctor_get_uint8(v_x_3636_, sizeof(void*)*3 + 8);
return v_binderInfo_3638_;
}
default: 
{
lean_object* v___x_3639_; uint8_t v___x_3640_; 
v___x_3639_ = lean_obj_once(&l_Lean_Expr_bindingInfo_x21___closed__1, &l_Lean_Expr_bindingInfo_x21___closed__1_once, _init_l_Lean_Expr_bindingInfo_x21___closed__1);
v___x_3640_ = l_panic___at___00Lean_Expr_bindingInfo_x21_spec__0(v___x_3639_);
return v___x_3640_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_bindingInfo_x21___boxed(lean_object* v_x_3641_){
_start:
{
uint8_t v_res_3642_; lean_object* v_r_3643_; 
v_res_3642_ = l_Lean_Expr_bindingInfo_x21(v_x_3641_);
lean_dec_ref(v_x_3641_);
v_r_3643_ = lean_box(v_res_3642_);
return v_r_3643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallName___redArg(lean_object* v_x_3644_){
_start:
{
lean_object* v_binderName_3645_; 
v_binderName_3645_ = lean_ctor_get(v_x_3644_, 0);
lean_inc(v_binderName_3645_);
return v_binderName_3645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallName___redArg___boxed(lean_object* v_x_3646_){
_start:
{
lean_object* v_res_3647_; 
v_res_3647_ = l_Lean_Expr_forallName___redArg(v_x_3646_);
lean_dec_ref(v_x_3646_);
return v_res_3647_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallName(lean_object* v_x_3648_, lean_object* v_x_3649_){
_start:
{
lean_object* v_binderName_3650_; 
v_binderName_3650_ = lean_ctor_get(v_x_3648_, 0);
lean_inc(v_binderName_3650_);
return v_binderName_3650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallName___boxed(lean_object* v_x_3651_, lean_object* v_x_3652_){
_start:
{
lean_object* v_res_3653_; 
v_res_3653_ = l_Lean_Expr_forallName(v_x_3651_, v_x_3652_);
lean_dec_ref(v_x_3651_);
return v_res_3653_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain___redArg(lean_object* v_x_3654_){
_start:
{
lean_object* v_binderType_3655_; 
v_binderType_3655_ = lean_ctor_get(v_x_3654_, 1);
lean_inc_ref(v_binderType_3655_);
return v_binderType_3655_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain___redArg___boxed(lean_object* v_x_3656_){
_start:
{
lean_object* v_res_3657_; 
v_res_3657_ = l_Lean_Expr_forallDomain___redArg(v_x_3656_);
lean_dec_ref(v_x_3656_);
return v_res_3657_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain(lean_object* v_x_3658_, lean_object* v_x_3659_){
_start:
{
lean_object* v_binderType_3660_; 
v_binderType_3660_ = lean_ctor_get(v_x_3658_, 1);
lean_inc_ref(v_binderType_3660_);
return v_binderType_3660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallDomain___boxed(lean_object* v_x_3661_, lean_object* v_x_3662_){
_start:
{
lean_object* v_res_3663_; 
v_res_3663_ = l_Lean_Expr_forallDomain(v_x_3661_, v_x_3662_);
lean_dec_ref(v_x_3661_);
return v_res_3663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody___redArg(lean_object* v_x_3664_){
_start:
{
lean_object* v_body_3665_; 
v_body_3665_ = lean_ctor_get(v_x_3664_, 2);
lean_inc_ref(v_body_3665_);
return v_body_3665_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody___redArg___boxed(lean_object* v_x_3666_){
_start:
{
lean_object* v_res_3667_; 
v_res_3667_ = l_Lean_Expr_forallBody___redArg(v_x_3666_);
lean_dec_ref(v_x_3666_);
return v_res_3667_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody(lean_object* v_x_3668_, lean_object* v_x_3669_){
_start:
{
lean_object* v_body_3670_; 
v_body_3670_ = lean_ctor_get(v_x_3668_, 2);
lean_inc_ref(v_body_3670_);
return v_body_3670_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallBody___boxed(lean_object* v_x_3671_, lean_object* v_x_3672_){
_start:
{
lean_object* v_res_3673_; 
v_res_3673_ = l_Lean_Expr_forallBody(v_x_3671_, v_x_3672_);
lean_dec_ref(v_x_3671_);
return v_res_3673_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_forallInfo___redArg(lean_object* v_x_3674_){
_start:
{
uint8_t v_binderInfo_3675_; 
v_binderInfo_3675_ = lean_ctor_get_uint8(v_x_3674_, sizeof(void*)*3 + 8);
return v_binderInfo_3675_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallInfo___redArg___boxed(lean_object* v_x_3676_){
_start:
{
uint8_t v_res_3677_; lean_object* v_r_3678_; 
v_res_3677_ = l_Lean_Expr_forallInfo___redArg(v_x_3676_);
lean_dec_ref(v_x_3676_);
v_r_3678_ = lean_box(v_res_3677_);
return v_r_3678_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_forallInfo(lean_object* v_x_3679_, lean_object* v_x_3680_){
_start:
{
uint8_t v_binderInfo_3681_; 
v_binderInfo_3681_ = lean_ctor_get_uint8(v_x_3679_, sizeof(void*)*3 + 8);
return v_binderInfo_3681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_forallInfo___boxed(lean_object* v_x_3682_, lean_object* v_x_3683_){
_start:
{
uint8_t v_res_3684_; lean_object* v_r_3685_; 
v_res_3684_ = l_Lean_Expr_forallInfo(v_x_3682_, v_x_3683_);
lean_dec_ref(v_x_3682_);
v_r_3685_ = lean_box(v_res_3684_);
return v_r_3685_;
}
}
static lean_object* _init_l_Lean_Expr_letName_x21___closed__2(void){
_start:
{
lean_object* v___x_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; 
v___x_3688_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3689_ = lean_unsigned_to_nat(17u);
v___x_3690_ = lean_unsigned_to_nat(1113u);
v___x_3691_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__0));
v___x_3692_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3693_ = l_mkPanicMessageWithDecl(v___x_3692_, v___x_3691_, v___x_3690_, v___x_3689_, v___x_3688_);
return v___x_3693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letName_x21(lean_object* v_x_3694_){
_start:
{
if (lean_obj_tag(v_x_3694_) == 8)
{
lean_object* v_declName_3695_; 
v_declName_3695_ = lean_ctor_get(v_x_3694_, 0);
lean_inc(v_declName_3695_);
return v_declName_3695_;
}
else
{
lean_object* v___x_3696_; lean_object* v___x_3697_; 
v___x_3696_ = lean_obj_once(&l_Lean_Expr_letName_x21___closed__2, &l_Lean_Expr_letName_x21___closed__2_once, _init_l_Lean_Expr_letName_x21___closed__2);
v___x_3697_ = l_panic___at___00Lean_Expr_constName_x21_spec__0(v___x_3696_);
return v___x_3697_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letName_x21___boxed(lean_object* v_x_3698_){
_start:
{
lean_object* v_res_3699_; 
v_res_3699_ = l_Lean_Expr_letName_x21(v_x_3698_);
lean_dec_ref(v_x_3698_);
return v_res_3699_;
}
}
static lean_object* _init_l_Lean_Expr_letType_x21___closed__1(void){
_start:
{
lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v___x_3706_; 
v___x_3701_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3702_ = lean_unsigned_to_nat(19u);
v___x_3703_ = lean_unsigned_to_nat(1117u);
v___x_3704_ = ((lean_object*)(l_Lean_Expr_letType_x21___closed__0));
v___x_3705_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3706_ = l_mkPanicMessageWithDecl(v___x_3705_, v___x_3704_, v___x_3703_, v___x_3702_, v___x_3701_);
return v___x_3706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letType_x21(lean_object* v_x_3707_){
_start:
{
if (lean_obj_tag(v_x_3707_) == 8)
{
lean_object* v_type_3708_; 
v_type_3708_ = lean_ctor_get(v_x_3707_, 1);
lean_inc_ref(v_type_3708_);
return v_type_3708_;
}
else
{
lean_object* v___x_3709_; lean_object* v___x_3710_; 
v___x_3709_ = lean_obj_once(&l_Lean_Expr_letType_x21___closed__1, &l_Lean_Expr_letType_x21___closed__1_once, _init_l_Lean_Expr_letType_x21___closed__1);
v___x_3710_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3709_);
return v___x_3710_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letType_x21___boxed(lean_object* v_x_3711_){
_start:
{
lean_object* v_res_3712_; 
v_res_3712_ = l_Lean_Expr_letType_x21(v_x_3711_);
lean_dec_ref(v_x_3711_);
return v_res_3712_;
}
}
static lean_object* _init_l_Lean_Expr_letValue_x21___closed__1(void){
_start:
{
lean_object* v___x_3714_; lean_object* v___x_3715_; lean_object* v___x_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; 
v___x_3714_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3715_ = lean_unsigned_to_nat(21u);
v___x_3716_ = lean_unsigned_to_nat(1121u);
v___x_3717_ = ((lean_object*)(l_Lean_Expr_letValue_x21___closed__0));
v___x_3718_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3719_ = l_mkPanicMessageWithDecl(v___x_3718_, v___x_3717_, v___x_3716_, v___x_3715_, v___x_3714_);
return v___x_3719_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letValue_x21(lean_object* v_x_3720_){
_start:
{
if (lean_obj_tag(v_x_3720_) == 8)
{
lean_object* v_value_3721_; 
v_value_3721_ = lean_ctor_get(v_x_3720_, 2);
lean_inc_ref(v_value_3721_);
return v_value_3721_;
}
else
{
lean_object* v___x_3722_; lean_object* v___x_3723_; 
v___x_3722_ = lean_obj_once(&l_Lean_Expr_letValue_x21___closed__1, &l_Lean_Expr_letValue_x21___closed__1_once, _init_l_Lean_Expr_letValue_x21___closed__1);
v___x_3723_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3722_);
return v___x_3723_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letValue_x21___boxed(lean_object* v_x_3724_){
_start:
{
lean_object* v_res_3725_; 
v_res_3725_ = l_Lean_Expr_letValue_x21(v_x_3724_);
lean_dec_ref(v_x_3724_);
return v_res_3725_;
}
}
static lean_object* _init_l_Lean_Expr_letBody_x21___closed__1(void){
_start:
{
lean_object* v___x_3727_; lean_object* v___x_3728_; lean_object* v___x_3729_; lean_object* v___x_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; 
v___x_3727_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3728_ = lean_unsigned_to_nat(23u);
v___x_3729_ = lean_unsigned_to_nat(1125u);
v___x_3730_ = ((lean_object*)(l_Lean_Expr_letBody_x21___closed__0));
v___x_3731_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3732_ = l_mkPanicMessageWithDecl(v___x_3731_, v___x_3730_, v___x_3729_, v___x_3728_, v___x_3727_);
return v___x_3732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letBody_x21(lean_object* v_x_3733_){
_start:
{
if (lean_obj_tag(v_x_3733_) == 8)
{
lean_object* v_body_3734_; 
v_body_3734_ = lean_ctor_get(v_x_3733_, 3);
lean_inc_ref(v_body_3734_);
return v_body_3734_;
}
else
{
lean_object* v___x_3735_; lean_object* v___x_3736_; 
v___x_3735_ = lean_obj_once(&l_Lean_Expr_letBody_x21___closed__1, &l_Lean_Expr_letBody_x21___closed__1_once, _init_l_Lean_Expr_letBody_x21___closed__1);
v___x_3736_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3735_);
return v___x_3736_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letBody_x21___boxed(lean_object* v_x_3737_){
_start:
{
lean_object* v_res_3738_; 
v_res_3738_ = l_Lean_Expr_letBody_x21(v_x_3737_);
lean_dec_ref(v_x_3737_);
return v_res_3738_;
}
}
LEAN_EXPORT uint8_t l_panic___at___00Lean_Expr_letNondep_x21_spec__0(lean_object* v_msg_3739_){
_start:
{
uint8_t v___x_3740_; lean_object* v___x_3741_; lean_object* v___x_3742_; uint8_t v___x_3743_; 
v___x_3740_ = 0;
v___x_3741_ = lean_box(v___x_3740_);
v___x_3742_ = lean_panic_fn_borrowed(v___x_3741_, v_msg_3739_);
lean_dec(v___x_3741_);
v___x_3743_ = lean_unbox(v___x_3742_);
lean_dec(v___x_3742_);
return v___x_3743_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Expr_letNondep_x21_spec__0___boxed(lean_object* v_msg_3744_){
_start:
{
uint8_t v_res_3745_; lean_object* v_r_3746_; 
v_res_3745_ = l_panic___at___00Lean_Expr_letNondep_x21_spec__0(v_msg_3744_);
v_r_3746_ = lean_box(v_res_3745_);
return v_r_3746_;
}
}
static lean_object* _init_l_Lean_Expr_letNondep_x21___closed__1(void){
_start:
{
lean_object* v___x_3748_; lean_object* v___x_3749_; lean_object* v___x_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; 
v___x_3748_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_3749_ = lean_unsigned_to_nat(27u);
v___x_3750_ = lean_unsigned_to_nat(1129u);
v___x_3751_ = ((lean_object*)(l_Lean_Expr_letNondep_x21___closed__0));
v___x_3752_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3753_ = l_mkPanicMessageWithDecl(v___x_3752_, v___x_3751_, v___x_3750_, v___x_3749_, v___x_3748_);
return v___x_3753_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_letNondep_x21(lean_object* v_x_3754_){
_start:
{
if (lean_obj_tag(v_x_3754_) == 8)
{
uint8_t v_nondep_3755_; 
v_nondep_3755_ = lean_ctor_get_uint8(v_x_3754_, sizeof(void*)*4 + 8);
return v_nondep_3755_;
}
else
{
lean_object* v___x_3756_; uint8_t v___x_3757_; 
v___x_3756_ = lean_obj_once(&l_Lean_Expr_letNondep_x21___closed__1, &l_Lean_Expr_letNondep_x21___closed__1_once, _init_l_Lean_Expr_letNondep_x21___closed__1);
v___x_3757_ = l_panic___at___00Lean_Expr_letNondep_x21_spec__0(v___x_3756_);
return v___x_3757_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_letNondep_x21___boxed(lean_object* v_x_3758_){
_start:
{
uint8_t v_res_3759_; lean_object* v_r_3760_; 
v_res_3759_ = l_Lean_Expr_letNondep_x21(v_x_3758_);
lean_dec_ref(v_x_3758_);
v_r_3760_ = lean_box(v_res_3759_);
return v_r_3760_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_consumeMData(lean_object* v_x_3761_){
_start:
{
if (lean_obj_tag(v_x_3761_) == 10)
{
lean_object* v_expr_3762_; 
v_expr_3762_ = lean_ctor_get(v_x_3761_, 1);
v_x_3761_ = v_expr_3762_;
goto _start;
}
else
{
lean_inc_ref(v_x_3761_);
return v_x_3761_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_consumeMData___boxed(lean_object* v_x_3764_){
_start:
{
lean_object* v_res_3765_; 
v_res_3765_ = l_Lean_Expr_consumeMData(v_x_3764_);
lean_dec_ref(v_x_3764_);
return v_res_3765_;
}
}
static lean_object* _init_l_Lean_Expr_mdataExpr_x21___closed__2(void){
_start:
{
lean_object* v___x_3768_; lean_object* v___x_3769_; lean_object* v___x_3770_; lean_object* v___x_3771_; lean_object* v___x_3772_; lean_object* v___x_3773_; 
v___x_3768_ = ((lean_object*)(l_Lean_Expr_mdataExpr_x21___closed__1));
v___x_3769_ = lean_unsigned_to_nat(17u);
v___x_3770_ = lean_unsigned_to_nat(1137u);
v___x_3771_ = ((lean_object*)(l_Lean_Expr_mdataExpr_x21___closed__0));
v___x_3772_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3773_ = l_mkPanicMessageWithDecl(v___x_3772_, v___x_3771_, v___x_3770_, v___x_3769_, v___x_3768_);
return v___x_3773_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdataExpr_x21(lean_object* v_x_3774_){
_start:
{
if (lean_obj_tag(v_x_3774_) == 10)
{
lean_object* v_expr_3775_; 
v_expr_3775_ = lean_ctor_get(v_x_3774_, 1);
lean_inc_ref(v_expr_3775_);
return v_expr_3775_;
}
else
{
lean_object* v___x_3776_; lean_object* v___x_3777_; 
v___x_3776_ = lean_obj_once(&l_Lean_Expr_mdataExpr_x21___closed__2, &l_Lean_Expr_mdataExpr_x21___closed__2_once, _init_l_Lean_Expr_mdataExpr_x21___closed__2);
v___x_3777_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3776_);
return v___x_3777_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mdataExpr_x21___boxed(lean_object* v_x_3778_){
_start:
{
lean_object* v_res_3779_; 
v_res_3779_ = l_Lean_Expr_mdataExpr_x21(v_x_3778_);
lean_dec_ref(v_x_3778_);
return v_res_3779_;
}
}
static lean_object* _init_l_Lean_Expr_projExpr_x21___closed__2(void){
_start:
{
lean_object* v___x_3782_; lean_object* v___x_3783_; lean_object* v___x_3784_; lean_object* v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3787_; 
v___x_3782_ = ((lean_object*)(l_Lean_Expr_projExpr_x21___closed__1));
v___x_3783_ = lean_unsigned_to_nat(18u);
v___x_3784_ = lean_unsigned_to_nat(1141u);
v___x_3785_ = ((lean_object*)(l_Lean_Expr_projExpr_x21___closed__0));
v___x_3786_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3787_ = l_mkPanicMessageWithDecl(v___x_3786_, v___x_3785_, v___x_3784_, v___x_3783_, v___x_3782_);
return v___x_3787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_projExpr_x21(lean_object* v_x_3788_){
_start:
{
if (lean_obj_tag(v_x_3788_) == 11)
{
lean_object* v_struct_3789_; 
v_struct_3789_ = lean_ctor_get(v_x_3788_, 2);
lean_inc_ref(v_struct_3789_);
return v_struct_3789_;
}
else
{
lean_object* v___x_3790_; lean_object* v___x_3791_; 
v___x_3790_ = lean_obj_once(&l_Lean_Expr_projExpr_x21___closed__2, &l_Lean_Expr_projExpr_x21___closed__2_once, _init_l_Lean_Expr_projExpr_x21___closed__2);
v___x_3791_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_3790_);
return v___x_3791_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_projExpr_x21___boxed(lean_object* v_x_3792_){
_start:
{
lean_object* v_res_3793_; 
v_res_3793_ = l_Lean_Expr_projExpr_x21(v_x_3792_);
lean_dec_ref(v_x_3792_);
return v_res_3793_;
}
}
static lean_object* _init_l_Lean_Expr_projIdx_x21___closed__1(void){
_start:
{
lean_object* v___x_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; 
v___x_3795_ = ((lean_object*)(l_Lean_Expr_projExpr_x21___closed__1));
v___x_3796_ = lean_unsigned_to_nat(18u);
v___x_3797_ = lean_unsigned_to_nat(1145u);
v___x_3798_ = ((lean_object*)(l_Lean_Expr_projIdx_x21___closed__0));
v___x_3799_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_3800_ = l_mkPanicMessageWithDecl(v___x_3799_, v___x_3798_, v___x_3797_, v___x_3796_, v___x_3795_);
return v___x_3800_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_projIdx_x21(lean_object* v_x_3801_){
_start:
{
if (lean_obj_tag(v_x_3801_) == 11)
{
lean_object* v_idx_3802_; 
v_idx_3802_ = lean_ctor_get(v_x_3801_, 1);
lean_inc(v_idx_3802_);
return v_idx_3802_;
}
else
{
lean_object* v___x_3803_; lean_object* v___x_3804_; 
v___x_3803_ = lean_obj_once(&l_Lean_Expr_projIdx_x21___closed__1, &l_Lean_Expr_projIdx_x21___closed__1_once, _init_l_Lean_Expr_projIdx_x21___closed__1);
v___x_3804_ = l_panic___at___00Lean_Expr_bvarIdx_x21_spec__0(v___x_3803_);
return v___x_3804_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_projIdx_x21___boxed(lean_object* v_x_3805_){
_start:
{
lean_object* v_res_3806_; 
v_res_3806_ = l_Lean_Expr_projIdx_x21(v_x_3805_);
lean_dec_ref(v_x_3805_);
return v_res_3806_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBody(lean_object* v_x_3807_){
_start:
{
if (lean_obj_tag(v_x_3807_) == 7)
{
lean_object* v_body_3808_; 
v_body_3808_ = lean_ctor_get(v_x_3807_, 2);
v_x_3807_ = v_body_3808_;
goto _start;
}
else
{
lean_inc_ref(v_x_3807_);
return v_x_3807_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBody___boxed(lean_object* v_x_3810_){
_start:
{
lean_object* v_res_3811_; 
v_res_3811_ = l_Lean_Expr_getForallBody(v_x_3810_);
lean_dec_ref(v_x_3810_);
return v_res_3811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBodyMaxDepth(lean_object* v_x_3812_, lean_object* v_x_3813_){
_start:
{
lean_object* v_zero_3814_; uint8_t v_isZero_3815_; 
v_zero_3814_ = lean_unsigned_to_nat(0u);
v_isZero_3815_ = lean_nat_dec_eq(v_x_3812_, v_zero_3814_);
if (v_isZero_3815_ == 1)
{
lean_dec(v_x_3812_);
lean_inc_ref(v_x_3813_);
return v_x_3813_;
}
else
{
if (lean_obj_tag(v_x_3813_) == 7)
{
lean_object* v_body_3816_; lean_object* v_one_3817_; lean_object* v_n_3818_; 
v_body_3816_ = lean_ctor_get(v_x_3813_, 2);
v_one_3817_ = lean_unsigned_to_nat(1u);
v_n_3818_ = lean_nat_sub(v_x_3812_, v_one_3817_);
lean_dec(v_x_3812_);
v_x_3812_ = v_n_3818_;
v_x_3813_ = v_body_3816_;
goto _start;
}
else
{
lean_dec(v_x_3812_);
lean_inc_ref(v_x_3813_);
return v_x_3813_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBodyMaxDepth___boxed(lean_object* v_x_3820_, lean_object* v_x_3821_){
_start:
{
lean_object* v_res_3822_; 
v_res_3822_ = l_Lean_Expr_getForallBodyMaxDepth(v_x_3820_, v_x_3821_);
lean_dec_ref(v_x_3821_);
return v_res_3822_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBinderNames(lean_object* v_x_3823_){
_start:
{
if (lean_obj_tag(v_x_3823_) == 7)
{
lean_object* v_binderName_3824_; lean_object* v_body_3825_; lean_object* v___x_3826_; lean_object* v___x_3827_; 
v_binderName_3824_ = lean_ctor_get(v_x_3823_, 0);
v_body_3825_ = lean_ctor_get(v_x_3823_, 2);
v___x_3826_ = l_Lean_Expr_getForallBinderNames(v_body_3825_);
lean_inc(v_binderName_3824_);
v___x_3827_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3827_, 0, v_binderName_3824_);
lean_ctor_set(v___x_3827_, 1, v___x_3826_);
return v___x_3827_;
}
else
{
lean_object* v___x_3828_; 
v___x_3828_ = lean_box(0);
return v___x_3828_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallBinderNames___boxed(lean_object* v_x_3829_){
_start:
{
lean_object* v_res_3830_; 
v_res_3830_ = l_Lean_Expr_getForallBinderNames(v_x_3829_);
lean_dec_ref(v_x_3829_);
return v_res_3830_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadForalls(lean_object* v_x_3831_){
_start:
{
switch(lean_obj_tag(v_x_3831_))
{
case 7:
{
lean_object* v_body_3832_; lean_object* v___x_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; 
v_body_3832_ = lean_ctor_get(v_x_3831_, 2);
v___x_3833_ = l_Lean_Expr_getNumHeadForalls(v_body_3832_);
v___x_3834_ = lean_unsigned_to_nat(1u);
v___x_3835_ = lean_nat_add(v___x_3833_, v___x_3834_);
lean_dec(v___x_3833_);
return v___x_3835_;
}
case 10:
{
lean_object* v_expr_3836_; 
v_expr_3836_ = lean_ctor_get(v_x_3831_, 1);
v_x_3831_ = v_expr_3836_;
goto _start;
}
default: 
{
lean_object* v___x_3838_; 
v___x_3838_ = lean_unsigned_to_nat(0u);
return v___x_3838_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadForalls___boxed(lean_object* v_x_3839_){
_start:
{
lean_object* v_res_3840_; 
v_res_3840_ = l_Lean_Expr_getNumHeadForalls(v_x_3839_);
lean_dec_ref(v_x_3839_);
return v_res_3840_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn(lean_object* v_x_3841_){
_start:
{
if (lean_obj_tag(v_x_3841_) == 5)
{
lean_object* v_fn_3842_; 
v_fn_3842_ = lean_ctor_get(v_x_3841_, 0);
v_x_3841_ = v_fn_3842_;
goto _start;
}
else
{
lean_inc_ref(v_x_3841_);
return v_x_3841_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn___boxed(lean_object* v_x_3844_){
_start:
{
lean_object* v_res_3845_; 
v_res_3845_ = l_Lean_Expr_getAppFn(v_x_3844_);
lean_dec_ref(v_x_3844_);
return v_res_3845_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn_x27(lean_object* v_x_3846_){
_start:
{
switch(lean_obj_tag(v_x_3846_))
{
case 5:
{
lean_object* v_fn_3847_; 
v_fn_3847_ = lean_ctor_get(v_x_3846_, 0);
v_x_3846_ = v_fn_3847_;
goto _start;
}
case 10:
{
lean_object* v_expr_3849_; 
v_expr_3849_ = lean_ctor_get(v_x_3846_, 1);
v_x_3846_ = v_expr_3849_;
goto _start;
}
default: 
{
lean_inc_ref(v_x_3846_);
return v_x_3846_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFn_x27___boxed(lean_object* v_x_3851_){
_start:
{
lean_object* v_res_3852_; 
v_res_3852_ = l_Lean_Expr_getAppFn_x27(v_x_3851_);
lean_dec_ref(v_x_3851_);
return v_res_3852_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAppOf(lean_object* v_e_3853_, lean_object* v_n_3854_){
_start:
{
lean_object* v___x_3855_; 
v___x_3855_ = l_Lean_Expr_getAppFn(v_e_3853_);
if (lean_obj_tag(v___x_3855_) == 4)
{
lean_object* v_declName_3856_; uint8_t v___x_3857_; 
v_declName_3856_ = lean_ctor_get(v___x_3855_, 0);
lean_inc(v_declName_3856_);
lean_dec_ref_known(v___x_3855_, 2);
v___x_3857_ = lean_name_eq(v_declName_3856_, v_n_3854_);
lean_dec(v_declName_3856_);
return v___x_3857_;
}
else
{
uint8_t v___x_3858_; 
lean_dec_ref(v___x_3855_);
v___x_3858_ = 0;
return v___x_3858_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAppOf___boxed(lean_object* v_e_3859_, lean_object* v_n_3860_){
_start:
{
uint8_t v_res_3861_; lean_object* v_r_3862_; 
v_res_3861_ = l_Lean_Expr_isAppOf(v_e_3859_, v_n_3860_);
lean_dec(v_n_3860_);
lean_dec_ref(v_e_3859_);
v_r_3862_ = lean_box(v_res_3861_);
return v_r_3862_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAppOfArity(lean_object* v_x_3863_, lean_object* v_x_3864_, lean_object* v_x_3865_){
_start:
{
switch(lean_obj_tag(v_x_3863_))
{
case 4:
{
lean_object* v_declName_3866_; lean_object* v___x_3867_; uint8_t v___x_3868_; 
v_declName_3866_ = lean_ctor_get(v_x_3863_, 0);
v___x_3867_ = lean_unsigned_to_nat(0u);
v___x_3868_ = lean_nat_dec_eq(v_x_3865_, v___x_3867_);
lean_dec(v_x_3865_);
if (v___x_3868_ == 0)
{
return v___x_3868_;
}
else
{
uint8_t v___x_3869_; 
v___x_3869_ = lean_name_eq(v_declName_3866_, v_x_3864_);
return v___x_3869_;
}
}
case 5:
{
lean_object* v_fn_3870_; lean_object* v_zero_3871_; uint8_t v_isZero_3872_; 
v_fn_3870_ = lean_ctor_get(v_x_3863_, 0);
v_zero_3871_ = lean_unsigned_to_nat(0u);
v_isZero_3872_ = lean_nat_dec_eq(v_x_3865_, v_zero_3871_);
if (v_isZero_3872_ == 1)
{
uint8_t v___x_3873_; 
lean_dec(v_x_3865_);
v___x_3873_ = 0;
return v___x_3873_;
}
else
{
lean_object* v_one_3874_; lean_object* v_n_3875_; 
v_one_3874_ = lean_unsigned_to_nat(1u);
v_n_3875_ = lean_nat_sub(v_x_3865_, v_one_3874_);
lean_dec(v_x_3865_);
v_x_3863_ = v_fn_3870_;
v_x_3865_ = v_n_3875_;
goto _start;
}
}
default: 
{
uint8_t v___x_3877_; 
lean_dec(v_x_3865_);
v___x_3877_ = 0;
return v___x_3877_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAppOfArity___boxed(lean_object* v_x_3878_, lean_object* v_x_3879_, lean_object* v_x_3880_){
_start:
{
uint8_t v_res_3881_; lean_object* v_r_3882_; 
v_res_3881_ = l_Lean_Expr_isAppOfArity(v_x_3878_, v_x_3879_, v_x_3880_);
lean_dec(v_x_3879_);
lean_dec_ref(v_x_3878_);
v_r_3882_ = lean_box(v_res_3881_);
return v_r_3882_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAppOfArity_x27(lean_object* v_x_3883_, lean_object* v_x_3884_, lean_object* v_x_3885_){
_start:
{
switch(lean_obj_tag(v_x_3883_))
{
case 4:
{
lean_object* v_declName_3886_; lean_object* v___x_3887_; uint8_t v___x_3888_; 
v_declName_3886_ = lean_ctor_get(v_x_3883_, 0);
v___x_3887_ = lean_unsigned_to_nat(0u);
v___x_3888_ = lean_nat_dec_eq(v_x_3885_, v___x_3887_);
lean_dec(v_x_3885_);
if (v___x_3888_ == 0)
{
return v___x_3888_;
}
else
{
uint8_t v___x_3889_; 
v___x_3889_ = lean_name_eq(v_declName_3886_, v_x_3884_);
return v___x_3889_;
}
}
case 5:
{
lean_object* v_fn_3890_; lean_object* v_zero_3891_; uint8_t v_isZero_3892_; 
v_fn_3890_ = lean_ctor_get(v_x_3883_, 0);
v_zero_3891_ = lean_unsigned_to_nat(0u);
v_isZero_3892_ = lean_nat_dec_eq(v_x_3885_, v_zero_3891_);
if (v_isZero_3892_ == 1)
{
uint8_t v___x_3893_; 
lean_dec(v_x_3885_);
v___x_3893_ = 0;
return v___x_3893_;
}
else
{
lean_object* v_one_3894_; lean_object* v_n_3895_; 
v_one_3894_ = lean_unsigned_to_nat(1u);
v_n_3895_ = lean_nat_sub(v_x_3885_, v_one_3894_);
lean_dec(v_x_3885_);
v_x_3883_ = v_fn_3890_;
v_x_3885_ = v_n_3895_;
goto _start;
}
}
case 10:
{
lean_object* v_expr_3897_; 
v_expr_3897_ = lean_ctor_get(v_x_3883_, 1);
v_x_3883_ = v_expr_3897_;
goto _start;
}
default: 
{
uint8_t v___x_3899_; 
lean_dec(v_x_3885_);
v___x_3899_ = 0;
return v___x_3899_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAppOfArity_x27___boxed(lean_object* v_x_3900_, lean_object* v_x_3901_, lean_object* v_x_3902_){
_start:
{
uint8_t v_res_3903_; lean_object* v_r_3904_; 
v_res_3903_ = l_Lean_Expr_isAppOfArity_x27(v_x_3900_, v_x_3901_, v_x_3902_);
lean_dec(v_x_3901_);
lean_dec_ref(v_x_3900_);
v_r_3904_ = lean_box(v_res_3903_);
return v_r_3904_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux(lean_object* v_x_3905_, lean_object* v_x_3906_){
_start:
{
if (lean_obj_tag(v_x_3905_) == 5)
{
lean_object* v_fn_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; 
v_fn_3907_ = lean_ctor_get(v_x_3905_, 0);
v___x_3908_ = lean_unsigned_to_nat(1u);
v___x_3909_ = lean_nat_add(v_x_3906_, v___x_3908_);
lean_dec(v_x_3906_);
v_x_3905_ = v_fn_3907_;
v_x_3906_ = v___x_3909_;
goto _start;
}
else
{
return v_x_3906_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux___boxed(lean_object* v_x_3911_, lean_object* v_x_3912_){
_start:
{
lean_object* v_res_3913_; 
v_res_3913_ = l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux(v_x_3911_, v_x_3912_);
lean_dec_ref(v_x_3911_);
return v_res_3913_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs(lean_object* v_e_3914_){
_start:
{
lean_object* v___x_3915_; lean_object* v___x_3916_; 
v___x_3915_ = lean_unsigned_to_nat(0u);
v___x_3916_ = l___private_Lean_Expr_0__Lean_Expr_getAppNumArgsAux(v_e_3914_, v___x_3915_);
return v___x_3916_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs___boxed(lean_object* v_e_3917_){
_start:
{
lean_object* v_res_3918_; 
v_res_3918_ = l_Lean_Expr_getAppNumArgs(v_e_3917_);
lean_dec_ref(v_e_3917_);
return v_res_3918_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go(lean_object* v_a_3919_, lean_object* v_a_3920_){
_start:
{
switch(lean_obj_tag(v_a_3919_))
{
case 5:
{
lean_object* v_fn_3921_; lean_object* v___x_3922_; lean_object* v___x_3923_; 
v_fn_3921_ = lean_ctor_get(v_a_3919_, 0);
v___x_3922_ = lean_unsigned_to_nat(1u);
v___x_3923_ = lean_nat_add(v_a_3920_, v___x_3922_);
lean_dec(v_a_3920_);
v_a_3919_ = v_fn_3921_;
v_a_3920_ = v___x_3923_;
goto _start;
}
case 10:
{
lean_object* v_expr_3925_; 
v_expr_3925_ = lean_ctor_get(v_a_3919_, 1);
v_a_3919_ = v_expr_3925_;
goto _start;
}
default: 
{
return v_a_3920_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go___boxed(lean_object* v_a_3927_, lean_object* v_a_3928_){
_start:
{
lean_object* v_res_3929_; 
v_res_3929_ = l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go(v_a_3927_, v_a_3928_);
lean_dec_ref(v_a_3927_);
return v_res_3929_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs_x27(lean_object* v_e_3930_){
_start:
{
lean_object* v___x_3931_; lean_object* v___x_3932_; 
v___x_3931_ = lean_unsigned_to_nat(0u);
v___x_3932_ = l___private_Lean_Expr_0__Lean_Expr_getAppNumArgs_x27_go(v_e_3930_, v___x_3931_);
return v___x_3932_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppNumArgs_x27___boxed(lean_object* v_e_3933_){
_start:
{
lean_object* v_res_3934_; 
v_res_3934_ = l_Lean_Expr_getAppNumArgs_x27(v_e_3933_);
lean_dec_ref(v_e_3933_);
return v_res_3934_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppFn(lean_object* v_x_3935_, lean_object* v_x_3936_){
_start:
{
lean_object* v_zero_3937_; uint8_t v_isZero_3938_; 
v_zero_3937_ = lean_unsigned_to_nat(0u);
v_isZero_3938_ = lean_nat_dec_eq(v_x_3935_, v_zero_3937_);
if (v_isZero_3938_ == 1)
{
lean_dec(v_x_3935_);
lean_inc_ref(v_x_3936_);
return v_x_3936_;
}
else
{
if (lean_obj_tag(v_x_3936_) == 5)
{
lean_object* v_fn_3939_; lean_object* v_one_3940_; lean_object* v_n_3941_; 
v_fn_3939_ = lean_ctor_get(v_x_3936_, 0);
v_one_3940_ = lean_unsigned_to_nat(1u);
v_n_3941_ = lean_nat_sub(v_x_3935_, v_one_3940_);
lean_dec(v_x_3935_);
v_x_3935_ = v_n_3941_;
v_x_3936_ = v_fn_3939_;
goto _start;
}
else
{
lean_dec(v_x_3935_);
lean_inc_ref(v_x_3936_);
return v_x_3936_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppFn___boxed(lean_object* v_x_3943_, lean_object* v_x_3944_){
_start:
{
lean_object* v_res_3945_; 
v_res_3945_ = l_Lean_Expr_getBoundedAppFn(v_x_3943_, v_x_3944_);
lean_dec_ref(v_x_3944_);
return v_res_3945_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object* v_x_3946_, lean_object* v_x_3947_, lean_object* v_x_3948_){
_start:
{
if (lean_obj_tag(v_x_3946_) == 5)
{
lean_object* v_fn_3949_; lean_object* v_arg_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; 
v_fn_3949_ = lean_ctor_get(v_x_3946_, 0);
lean_inc_ref(v_fn_3949_);
v_arg_3950_ = lean_ctor_get(v_x_3946_, 1);
lean_inc_ref(v_arg_3950_);
lean_dec_ref_known(v_x_3946_, 2);
v___x_3951_ = lean_array_set(v_x_3947_, v_x_3948_, v_arg_3950_);
v___x_3952_ = lean_unsigned_to_nat(1u);
v___x_3953_ = lean_nat_sub(v_x_3948_, v___x_3952_);
lean_dec(v_x_3948_);
v_x_3946_ = v_fn_3949_;
v_x_3947_ = v___x_3951_;
v_x_3948_ = v___x_3953_;
goto _start;
}
else
{
lean_dec(v_x_3948_);
lean_dec_ref(v_x_3946_);
return v_x_3947_;
}
}
}
static lean_object* _init_l_Lean_Expr_getAppArgs___closed__0(void){
_start:
{
lean_object* v___x_3955_; lean_object* v_dummy_3956_; 
v___x_3955_ = lean_box(0);
v_dummy_3956_ = l_Lean_Expr_sort___override(v___x_3955_);
return v_dummy_3956_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgs(lean_object* v_e_3957_){
_start:
{
lean_object* v_dummy_3958_; lean_object* v_nargs_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; lean_object* v___x_3962_; lean_object* v___x_3963_; 
v_dummy_3958_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v_nargs_3959_ = l_Lean_Expr_getAppNumArgs(v_e_3957_);
lean_inc(v_nargs_3959_);
v___x_3960_ = lean_mk_array(v_nargs_3959_, v_dummy_3958_);
v___x_3961_ = lean_unsigned_to_nat(1u);
v___x_3962_ = lean_nat_sub(v_nargs_3959_, v___x_3961_);
lean_dec(v_nargs_3959_);
v___x_3963_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_e_3957_, v___x_3960_, v___x_3962_);
return v___x_3963_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getBoundedAppArgsAux(lean_object* v_x_3964_, lean_object* v_x_3965_, lean_object* v_x_3966_){
_start:
{
if (lean_obj_tag(v_x_3964_) == 5)
{
lean_object* v_fn_3967_; lean_object* v_arg_3968_; lean_object* v_zero_3969_; uint8_t v_isZero_3970_; 
v_fn_3967_ = lean_ctor_get(v_x_3964_, 0);
lean_inc_ref(v_fn_3967_);
v_arg_3968_ = lean_ctor_get(v_x_3964_, 1);
lean_inc_ref(v_arg_3968_);
lean_dec_ref_known(v_x_3964_, 2);
v_zero_3969_ = lean_unsigned_to_nat(0u);
v_isZero_3970_ = lean_nat_dec_eq(v_x_3966_, v_zero_3969_);
if (v_isZero_3970_ == 1)
{
lean_dec_ref(v_arg_3968_);
lean_dec_ref(v_fn_3967_);
lean_dec(v_x_3966_);
return v_x_3965_;
}
else
{
lean_object* v_one_3971_; lean_object* v_n_3972_; lean_object* v___x_3973_; 
v_one_3971_ = lean_unsigned_to_nat(1u);
v_n_3972_ = lean_nat_sub(v_x_3966_, v_one_3971_);
lean_dec(v_x_3966_);
v___x_3973_ = lean_array_set(v_x_3965_, v_n_3972_, v_arg_3968_);
v_x_3964_ = v_fn_3967_;
v_x_3965_ = v___x_3973_;
v_x_3966_ = v_n_3972_;
goto _start;
}
}
else
{
lean_dec(v_x_3966_);
lean_dec_ref(v_x_3964_);
return v_x_3965_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getBoundedAppArgs(lean_object* v_maxArgs_3975_, lean_object* v_e_3976_){
_start:
{
lean_object* v_dummy_3977_; lean_object* v___y_3979_; lean_object* v___x_3982_; uint8_t v___x_3983_; 
v_dummy_3977_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v___x_3982_ = l_Lean_Expr_getAppNumArgs(v_e_3976_);
v___x_3983_ = lean_nat_dec_le(v_maxArgs_3975_, v___x_3982_);
if (v___x_3983_ == 0)
{
lean_dec(v_maxArgs_3975_);
v___y_3979_ = v___x_3982_;
goto v___jp_3978_;
}
else
{
lean_dec(v___x_3982_);
v___y_3979_ = v_maxArgs_3975_;
goto v___jp_3978_;
}
v___jp_3978_:
{
lean_object* v___x_3980_; lean_object* v___x_3981_; 
lean_inc(v___y_3979_);
v___x_3980_ = lean_mk_array(v___y_3979_, v_dummy_3977_);
v___x_3981_ = l___private_Lean_Expr_0__Lean_Expr_getBoundedAppArgsAux(v_e_3976_, v___x_3980_, v___y_3979_);
return v___x_3981_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(lean_object* v_x_3984_, lean_object* v_x_3985_){
_start:
{
if (lean_obj_tag(v_x_3984_) == 5)
{
lean_object* v_fn_3986_; lean_object* v_arg_3987_; lean_object* v___x_3988_; 
v_fn_3986_ = lean_ctor_get(v_x_3984_, 0);
lean_inc_ref(v_fn_3986_);
v_arg_3987_ = lean_ctor_get(v_x_3984_, 1);
lean_inc_ref(v_arg_3987_);
lean_dec_ref_known(v_x_3984_, 2);
v___x_3988_ = lean_array_push(v_x_3985_, v_arg_3987_);
v_x_3984_ = v_fn_3986_;
v_x_3985_ = v___x_3988_;
goto _start;
}
else
{
lean_dec_ref(v_x_3984_);
return v_x_3985_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppRevArgs(lean_object* v_e_3990_){
_start:
{
lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; 
v___x_3991_ = l_Lean_Expr_getAppNumArgs(v_e_3990_);
v___x_3992_ = lean_mk_empty_array_with_capacity(v___x_3991_);
lean_dec(v___x_3991_);
v___x_3993_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_e_3990_, v___x_3992_);
return v___x_3993_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___redArg(lean_object* v_k_3994_, lean_object* v_x_3995_, lean_object* v_x_3996_, lean_object* v_x_3997_){
_start:
{
if (lean_obj_tag(v_x_3995_) == 5)
{
lean_object* v_fn_3998_; lean_object* v_arg_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; 
v_fn_3998_ = lean_ctor_get(v_x_3995_, 0);
lean_inc_ref(v_fn_3998_);
v_arg_3999_ = lean_ctor_get(v_x_3995_, 1);
lean_inc_ref(v_arg_3999_);
lean_dec_ref_known(v_x_3995_, 2);
v___x_4000_ = lean_array_set(v_x_3996_, v_x_3997_, v_arg_3999_);
v___x_4001_ = lean_unsigned_to_nat(1u);
v___x_4002_ = lean_nat_sub(v_x_3997_, v___x_4001_);
lean_dec(v_x_3997_);
v_x_3995_ = v_fn_3998_;
v_x_3996_ = v___x_4000_;
v_x_3997_ = v___x_4002_;
goto _start;
}
else
{
lean_object* v___x_4004_; 
lean_dec(v_x_3997_);
v___x_4004_ = lean_apply_2(v_k_3994_, v_x_3995_, v_x_3996_);
return v___x_4004_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux(lean_object* v_00_u03b1_4005_, lean_object* v_k_4006_, lean_object* v_x_4007_, lean_object* v_x_4008_, lean_object* v_x_4009_){
_start:
{
lean_object* v___x_4010_; 
v___x_4010_ = l_Lean_Expr_withAppAux___redArg(v_k_4006_, v_x_4007_, v_x_4008_, v_x_4009_);
return v___x_4010_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withApp___redArg(lean_object* v_e_4011_, lean_object* v_k_4012_){
_start:
{
lean_object* v_dummy_4013_; lean_object* v_nargs_4014_; lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; 
v_dummy_4013_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v_nargs_4014_ = l_Lean_Expr_getAppNumArgs(v_e_4011_);
lean_inc(v_nargs_4014_);
v___x_4015_ = lean_mk_array(v_nargs_4014_, v_dummy_4013_);
v___x_4016_ = lean_unsigned_to_nat(1u);
v___x_4017_ = lean_nat_sub(v_nargs_4014_, v___x_4016_);
lean_dec(v_nargs_4014_);
v___x_4018_ = l_Lean_Expr_withAppAux___redArg(v_k_4012_, v_e_4011_, v___x_4015_, v___x_4017_);
return v___x_4018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withApp(lean_object* v_00_u03b1_4019_, lean_object* v_e_4020_, lean_object* v_k_4021_){
_start:
{
lean_object* v_dummy_4022_; lean_object* v_nargs_4023_; lean_object* v___x_4024_; lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; 
v_dummy_4022_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v_nargs_4023_ = l_Lean_Expr_getAppNumArgs(v_e_4020_);
lean_inc(v_nargs_4023_);
v___x_4024_ = lean_mk_array(v_nargs_4023_, v_dummy_4022_);
v___x_4025_ = lean_unsigned_to_nat(1u);
v___x_4026_ = lean_nat_sub(v_nargs_4023_, v___x_4025_);
lean_dec(v_nargs_4023_);
v___x_4027_ = l_Lean_Expr_withAppAux___redArg(v_k_4021_, v_e_4020_, v___x_4024_, v___x_4026_);
return v___x_4027_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Expr_getAppFnArgs_spec__0(lean_object* v_x_4028_, lean_object* v_x_4029_, lean_object* v_x_4030_){
_start:
{
if (lean_obj_tag(v_x_4028_) == 5)
{
lean_object* v_fn_4031_; lean_object* v_arg_4032_; lean_object* v___x_4033_; lean_object* v___x_4034_; lean_object* v___x_4035_; 
v_fn_4031_ = lean_ctor_get(v_x_4028_, 0);
lean_inc_ref(v_fn_4031_);
v_arg_4032_ = lean_ctor_get(v_x_4028_, 1);
lean_inc_ref(v_arg_4032_);
lean_dec_ref_known(v_x_4028_, 2);
v___x_4033_ = lean_array_set(v_x_4029_, v_x_4030_, v_arg_4032_);
v___x_4034_ = lean_unsigned_to_nat(1u);
v___x_4035_ = lean_nat_sub(v_x_4030_, v___x_4034_);
lean_dec(v_x_4030_);
v_x_4028_ = v_fn_4031_;
v_x_4029_ = v___x_4033_;
v_x_4030_ = v___x_4035_;
goto _start;
}
else
{
lean_object* v___x_4037_; lean_object* v___x_4038_; 
lean_dec(v_x_4030_);
v___x_4037_ = l_Lean_Expr_constName(v_x_4028_);
lean_dec_ref(v_x_4028_);
v___x_4038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4038_, 0, v___x_4037_);
lean_ctor_set(v___x_4038_, 1, v_x_4029_);
return v___x_4038_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppFnArgs(lean_object* v_e_4039_){
_start:
{
lean_object* v_dummy_4040_; lean_object* v_nargs_4041_; lean_object* v___x_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; lean_object* v___x_4045_; 
v_dummy_4040_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v_nargs_4041_ = l_Lean_Expr_getAppNumArgs(v_e_4039_);
lean_inc(v_nargs_4041_);
v___x_4042_ = lean_mk_array(v_nargs_4041_, v_dummy_4040_);
v___x_4043_ = lean_unsigned_to_nat(1u);
v___x_4044_ = lean_nat_sub(v_nargs_4041_, v___x_4043_);
lean_dec(v_nargs_4041_);
v___x_4045_ = l_Lean_Expr_withAppAux___at___00Lean_Expr_getAppFnArgs_spec__0(v_e_4039_, v___x_4042_, v___x_4044_);
return v___x_4045_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0(void){
_start:
{
lean_object* v___x_4046_; 
v___x_4046_ = l_Array_instInhabited___redArg();
return v___x_4046_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0(lean_object* v_msg_4047_){
_start:
{
lean_object* v___x_4048_; lean_object* v___x_4049_; 
v___x_4048_ = lean_obj_once(&l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0, &l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0___closed__0);
v___x_4049_ = lean_panic_fn_borrowed(v___x_4048_, v_msg_4047_);
return v___x_4049_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2(void){
_start:
{
lean_object* v___x_4052_; lean_object* v___x_4053_; lean_object* v___x_4054_; lean_object* v___x_4055_; lean_object* v___x_4056_; lean_object* v___x_4057_; 
v___x_4052_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__1));
v___x_4053_ = lean_unsigned_to_nat(27u);
v___x_4054_ = lean_unsigned_to_nat(1302u);
v___x_4055_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__0));
v___x_4056_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_4057_ = l_mkPanicMessageWithDecl(v___x_4056_, v___x_4055_, v___x_4054_, v___x_4053_, v___x_4052_);
return v___x_4057_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(lean_object* v_a_4058_, lean_object* v_a_4059_, lean_object* v_a_4060_){
_start:
{
lean_object* v_zero_4061_; uint8_t v_isZero_4062_; 
v_zero_4061_ = lean_unsigned_to_nat(0u);
v_isZero_4062_ = lean_nat_dec_eq(v_a_4058_, v_zero_4061_);
if (v_isZero_4062_ == 1)
{
lean_dec_ref(v_a_4059_);
lean_dec(v_a_4058_);
return v_a_4060_;
}
else
{
if (lean_obj_tag(v_a_4059_) == 5)
{
lean_object* v_fn_4063_; lean_object* v_arg_4064_; lean_object* v_one_4065_; lean_object* v_n_4066_; lean_object* v___x_4067_; 
v_fn_4063_ = lean_ctor_get(v_a_4059_, 0);
lean_inc_ref(v_fn_4063_);
v_arg_4064_ = lean_ctor_get(v_a_4059_, 1);
lean_inc_ref(v_arg_4064_);
lean_dec_ref_known(v_a_4059_, 2);
v_one_4065_ = lean_unsigned_to_nat(1u);
v_n_4066_ = lean_nat_sub(v_a_4058_, v_one_4065_);
lean_dec(v_a_4058_);
v___x_4067_ = lean_array_set(v_a_4060_, v_n_4066_, v_arg_4064_);
v_a_4058_ = v_n_4066_;
v_a_4059_ = v_fn_4063_;
v_a_4060_ = v___x_4067_;
goto _start;
}
else
{
lean_object* v___x_4069_; lean_object* v___x_4070_; 
lean_dec_ref(v_a_4060_);
lean_dec_ref(v_a_4059_);
lean_dec(v_a_4058_);
v___x_4069_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2, &l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop___closed__2);
v___x_4070_ = l_panic___at___00__private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop_spec__0(v___x_4069_);
return v___x_4070_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppArgsN(lean_object* v_e_4071_, lean_object* v_n_4072_){
_start:
{
lean_object* v_dummy_4073_; lean_object* v___x_4074_; lean_object* v___x_4075_; 
v_dummy_4073_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
lean_inc(v_n_4072_);
v___x_4074_ = lean_mk_array(v_n_4072_, v_dummy_4073_);
v___x_4075_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(v_n_4072_, v_e_4071_, v___x_4074_);
return v___x_4075_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_stripArgsN(lean_object* v_e_4076_, lean_object* v_n_4077_){
_start:
{
lean_object* v_zero_4078_; uint8_t v_isZero_4079_; 
v_zero_4078_ = lean_unsigned_to_nat(0u);
v_isZero_4079_ = lean_nat_dec_eq(v_n_4077_, v_zero_4078_);
if (v_isZero_4079_ == 1)
{
lean_dec(v_n_4077_);
lean_inc_ref(v_e_4076_);
return v_e_4076_;
}
else
{
if (lean_obj_tag(v_e_4076_) == 5)
{
lean_object* v_fn_4080_; lean_object* v_one_4081_; lean_object* v_n_4082_; 
v_fn_4080_ = lean_ctor_get(v_e_4076_, 0);
v_one_4081_ = lean_unsigned_to_nat(1u);
v_n_4082_ = lean_nat_sub(v_n_4077_, v_one_4081_);
lean_dec(v_n_4077_);
v_e_4076_ = v_fn_4080_;
v_n_4077_ = v_n_4082_;
goto _start;
}
else
{
lean_dec(v_n_4077_);
lean_inc_ref(v_e_4076_);
return v_e_4076_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_stripArgsN___boxed(lean_object* v_e_4084_, lean_object* v_n_4085_){
_start:
{
lean_object* v_res_4086_; 
v_res_4086_ = l_Lean_Expr_stripArgsN(v_e_4084_, v_n_4085_);
lean_dec_ref(v_e_4084_);
return v_res_4086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppPrefix(lean_object* v_e_4087_, lean_object* v_n_4088_){
_start:
{
lean_object* v___x_4089_; lean_object* v___x_4090_; lean_object* v___x_4091_; 
v___x_4089_ = l_Lean_Expr_getAppNumArgs(v_e_4087_);
v___x_4090_ = lean_nat_sub(v___x_4089_, v_n_4088_);
lean_dec(v___x_4089_);
v___x_4091_ = l_Lean_Expr_stripArgsN(v_e_4087_, v___x_4090_);
return v___x_4091_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAppPrefix___boxed(lean_object* v_e_4092_, lean_object* v_n_4093_){
_start:
{
lean_object* v_res_4094_; 
v_res_4094_ = l_Lean_Expr_getAppPrefix(v_e_4092_, v_n_4093_);
lean_dec(v_n_4093_);
lean_dec_ref(v_e_4092_);
return v_res_4094_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg___lam__0(lean_object* v_args_4095_, lean_object* v_inst_4096_, lean_object* v_f_4097_, lean_object* v_x_4098_){
_start:
{
size_t v_sz_4099_; size_t v___x_4100_; lean_object* v___x_4101_; 
v_sz_4099_ = lean_array_size(v_args_4095_);
v___x_4100_ = ((size_t)0ULL);
v___x_4101_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_4096_, v_f_4097_, v_sz_4099_, v___x_4100_, v_args_4095_);
return v___x_4101_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg___lam__1(lean_object* v_toFunctor_4103_, lean_object* v_inst_4104_, lean_object* v_f_4105_, lean_object* v_toSeq_4106_, lean_object* v_fn_4107_, lean_object* v_args_4108_){
_start:
{
lean_object* v_map_4109_; lean_object* v___f_4110_; lean_object* v___x_4111_; lean_object* v___x_4112_; lean_object* v___x_4113_; lean_object* v___x_4114_; 
v_map_4109_ = lean_ctor_get(v_toFunctor_4103_, 0);
lean_inc(v_map_4109_);
lean_dec_ref(v_toFunctor_4103_);
lean_inc(v_f_4105_);
v___f_4110_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseApp___redArg___lam__0), 4, 3);
lean_closure_set(v___f_4110_, 0, v_args_4108_);
lean_closure_set(v___f_4110_, 1, v_inst_4104_);
lean_closure_set(v___f_4110_, 2, v_f_4105_);
v___x_4111_ = ((lean_object*)(l_Lean_Expr_traverseApp___redArg___lam__1___closed__0));
v___x_4112_ = lean_apply_1(v_f_4105_, v_fn_4107_);
v___x_4113_ = lean_apply_4(v_map_4109_, lean_box(0), lean_box(0), v___x_4111_, v___x_4112_);
v___x_4114_ = lean_apply_4(v_toSeq_4106_, lean_box(0), lean_box(0), v___x_4113_, v___f_4110_);
return v___x_4114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp___redArg(lean_object* v_inst_4115_, lean_object* v_f_4116_, lean_object* v_e_4117_){
_start:
{
lean_object* v_toApplicative_4118_; lean_object* v_toFunctor_4119_; lean_object* v_toSeq_4120_; lean_object* v___f_4121_; lean_object* v_dummy_4122_; lean_object* v_nargs_4123_; lean_object* v___x_4124_; lean_object* v___x_4125_; lean_object* v___x_4126_; lean_object* v___x_4127_; 
v_toApplicative_4118_ = lean_ctor_get(v_inst_4115_, 0);
v_toFunctor_4119_ = lean_ctor_get(v_toApplicative_4118_, 0);
lean_inc_ref(v_toFunctor_4119_);
v_toSeq_4120_ = lean_ctor_get(v_toApplicative_4118_, 2);
lean_inc(v_toSeq_4120_);
v___f_4121_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseApp___redArg___lam__1), 6, 4);
lean_closure_set(v___f_4121_, 0, v_toFunctor_4119_);
lean_closure_set(v___f_4121_, 1, v_inst_4115_);
lean_closure_set(v___f_4121_, 2, v_f_4116_);
lean_closure_set(v___f_4121_, 3, v_toSeq_4120_);
v_dummy_4122_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v_nargs_4123_ = l_Lean_Expr_getAppNumArgs(v_e_4117_);
lean_inc(v_nargs_4123_);
v___x_4124_ = lean_mk_array(v_nargs_4123_, v_dummy_4122_);
v___x_4125_ = lean_unsigned_to_nat(1u);
v___x_4126_ = lean_nat_sub(v_nargs_4123_, v___x_4125_);
lean_dec(v_nargs_4123_);
v___x_4127_ = l_Lean_Expr_withAppAux___redArg(v___f_4121_, v_e_4117_, v___x_4124_, v___x_4126_);
return v___x_4127_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseApp(lean_object* v_M_4128_, lean_object* v_inst_4129_, lean_object* v_f_4130_, lean_object* v_e_4131_){
_start:
{
lean_object* v___x_4132_; 
v___x_4132_ = l_Lean_Expr_traverseApp___redArg(v_inst_4129_, v_f_4130_, v_e_4131_);
return v___x_4132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(lean_object* v_k_4133_, lean_object* v_x_4134_, lean_object* v_x_4135_){
_start:
{
if (lean_obj_tag(v_x_4134_) == 5)
{
lean_object* v_fn_4136_; lean_object* v_arg_4137_; lean_object* v___x_4138_; 
v_fn_4136_ = lean_ctor_get(v_x_4134_, 0);
lean_inc_ref(v_fn_4136_);
v_arg_4137_ = lean_ctor_get(v_x_4134_, 1);
lean_inc_ref(v_arg_4137_);
lean_dec_ref_known(v_x_4134_, 2);
v___x_4138_ = lean_array_push(v_x_4135_, v_arg_4137_);
v_x_4134_ = v_fn_4136_;
v_x_4135_ = v___x_4138_;
goto _start;
}
else
{
lean_object* v___x_4140_; 
v___x_4140_ = lean_apply_2(v_k_4133_, v_x_4134_, v_x_4135_);
return v___x_4140_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux(lean_object* v_00_u03b1_4141_, lean_object* v_k_4142_, lean_object* v_x_4143_, lean_object* v_x_4144_){
_start:
{
lean_object* v___x_4145_; 
v___x_4145_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(v_k_4142_, v_x_4143_, v_x_4144_);
return v___x_4145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppRev___redArg(lean_object* v_e_4146_, lean_object* v_k_4147_){
_start:
{
lean_object* v___x_4148_; lean_object* v___x_4149_; lean_object* v___x_4150_; 
v___x_4148_ = l_Lean_Expr_getAppNumArgs(v_e_4146_);
v___x_4149_ = lean_mk_empty_array_with_capacity(v___x_4148_);
lean_dec(v___x_4148_);
v___x_4150_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(v_k_4147_, v_e_4146_, v___x_4149_);
return v___x_4150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppRev(lean_object* v_00_u03b1_4151_, lean_object* v_e_4152_, lean_object* v_k_4153_){
_start:
{
lean_object* v___x_4154_; lean_object* v___x_4155_; lean_object* v___x_4156_; 
v___x_4154_ = l_Lean_Expr_getAppNumArgs(v_e_4152_);
v___x_4155_ = lean_mk_empty_array_with_capacity(v___x_4154_);
lean_dec(v___x_4154_);
v___x_4156_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___redArg(v_k_4153_, v_e_4152_, v___x_4155_);
return v___x_4156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArgD(lean_object* v_x_4157_, lean_object* v_x_4158_, lean_object* v_x_4159_){
_start:
{
if (lean_obj_tag(v_x_4157_) == 5)
{
lean_object* v_fn_4160_; lean_object* v_arg_4161_; lean_object* v_zero_4162_; uint8_t v_isZero_4163_; 
v_fn_4160_ = lean_ctor_get(v_x_4157_, 0);
v_arg_4161_ = lean_ctor_get(v_x_4157_, 1);
v_zero_4162_ = lean_unsigned_to_nat(0u);
v_isZero_4163_ = lean_nat_dec_eq(v_x_4158_, v_zero_4162_);
if (v_isZero_4163_ == 1)
{
lean_dec(v_x_4158_);
lean_inc_ref(v_arg_4161_);
return v_arg_4161_;
}
else
{
lean_object* v_one_4164_; lean_object* v_n_4165_; 
v_one_4164_ = lean_unsigned_to_nat(1u);
v_n_4165_ = lean_nat_sub(v_x_4158_, v_one_4164_);
lean_dec(v_x_4158_);
v_x_4157_ = v_fn_4160_;
v_x_4158_ = v_n_4165_;
goto _start;
}
}
else
{
lean_dec(v_x_4158_);
lean_inc_ref(v_x_4159_);
return v_x_4159_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArgD___boxed(lean_object* v_x_4167_, lean_object* v_x_4168_, lean_object* v_x_4169_){
_start:
{
lean_object* v_res_4170_; 
v_res_4170_ = l_Lean_Expr_getRevArgD(v_x_4167_, v_x_4168_, v_x_4169_);
lean_dec_ref(v_x_4169_);
lean_dec_ref(v_x_4167_);
return v_res_4170_;
}
}
static lean_object* _init_l_Lean_Expr_getRevArg_x21___closed__2(void){
_start:
{
lean_object* v___x_4173_; lean_object* v___x_4174_; lean_object* v___x_4175_; lean_object* v___x_4176_; lean_object* v___x_4177_; lean_object* v___x_4178_; 
v___x_4173_ = ((lean_object*)(l_Lean_Expr_getRevArg_x21___closed__1));
v___x_4174_ = lean_unsigned_to_nat(20u);
v___x_4175_ = lean_unsigned_to_nat(1343u);
v___x_4176_ = ((lean_object*)(l_Lean_Expr_getRevArg_x21___closed__0));
v___x_4177_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_4178_ = l_mkPanicMessageWithDecl(v___x_4177_, v___x_4176_, v___x_4175_, v___x_4174_, v___x_4173_);
return v___x_4178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21(lean_object* v_x_4179_, lean_object* v_x_4180_){
_start:
{
if (lean_obj_tag(v_x_4179_) == 5)
{
lean_object* v_fn_4181_; lean_object* v_arg_4182_; lean_object* v_zero_4183_; uint8_t v_isZero_4184_; 
v_fn_4181_ = lean_ctor_get(v_x_4179_, 0);
v_arg_4182_ = lean_ctor_get(v_x_4179_, 1);
v_zero_4183_ = lean_unsigned_to_nat(0u);
v_isZero_4184_ = lean_nat_dec_eq(v_x_4180_, v_zero_4183_);
if (v_isZero_4184_ == 1)
{
lean_dec(v_x_4180_);
lean_inc_ref(v_arg_4182_);
return v_arg_4182_;
}
else
{
lean_object* v_one_4185_; lean_object* v_n_4186_; 
v_one_4185_ = lean_unsigned_to_nat(1u);
v_n_4186_ = lean_nat_sub(v_x_4180_, v_one_4185_);
lean_dec(v_x_4180_);
v_x_4179_ = v_fn_4181_;
v_x_4180_ = v_n_4186_;
goto _start;
}
}
else
{
lean_object* v___x_4188_; lean_object* v___x_4189_; 
lean_dec(v_x_4180_);
v___x_4188_ = lean_obj_once(&l_Lean_Expr_getRevArg_x21___closed__2, &l_Lean_Expr_getRevArg_x21___closed__2_once, _init_l_Lean_Expr_getRevArg_x21___closed__2);
v___x_4189_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_4188_);
return v___x_4189_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21___boxed(lean_object* v_x_4190_, lean_object* v_x_4191_){
_start:
{
lean_object* v_res_4192_; 
v_res_4192_ = l_Lean_Expr_getRevArg_x21(v_x_4190_, v_x_4191_);
lean_dec_ref(v_x_4190_);
return v_res_4192_;
}
}
static lean_object* _init_l_Lean_Expr_getRevArg_x21_x27___closed__1(void){
_start:
{
lean_object* v___x_4194_; lean_object* v___x_4195_; lean_object* v___x_4196_; lean_object* v___x_4197_; lean_object* v___x_4198_; lean_object* v___x_4199_; 
v___x_4194_ = ((lean_object*)(l_Lean_Expr_getRevArg_x21___closed__1));
v___x_4195_ = lean_unsigned_to_nat(20u);
v___x_4196_ = lean_unsigned_to_nat(1350u);
v___x_4197_ = ((lean_object*)(l_Lean_Expr_getRevArg_x21_x27___closed__0));
v___x_4198_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_4199_ = l_mkPanicMessageWithDecl(v___x_4198_, v___x_4197_, v___x_4196_, v___x_4195_, v___x_4194_);
return v___x_4199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21_x27(lean_object* v_x_4200_, lean_object* v_x_4201_){
_start:
{
switch(lean_obj_tag(v_x_4200_))
{
case 5:
{
lean_object* v_fn_4202_; lean_object* v_arg_4203_; lean_object* v_zero_4204_; uint8_t v_isZero_4205_; 
v_fn_4202_ = lean_ctor_get(v_x_4200_, 0);
v_arg_4203_ = lean_ctor_get(v_x_4200_, 1);
v_zero_4204_ = lean_unsigned_to_nat(0u);
v_isZero_4205_ = lean_nat_dec_eq(v_x_4201_, v_zero_4204_);
if (v_isZero_4205_ == 1)
{
lean_dec(v_x_4201_);
lean_inc_ref(v_arg_4203_);
return v_arg_4203_;
}
else
{
lean_object* v_one_4206_; lean_object* v_n_4207_; 
v_one_4206_ = lean_unsigned_to_nat(1u);
v_n_4207_ = lean_nat_sub(v_x_4201_, v_one_4206_);
lean_dec(v_x_4201_);
v_x_4200_ = v_fn_4202_;
v_x_4201_ = v_n_4207_;
goto _start;
}
}
case 10:
{
lean_object* v_expr_4209_; 
v_expr_4209_ = lean_ctor_get(v_x_4200_, 1);
v_x_4200_ = v_expr_4209_;
goto _start;
}
default: 
{
lean_object* v___x_4211_; lean_object* v___x_4212_; 
lean_dec(v_x_4201_);
v___x_4211_ = lean_obj_once(&l_Lean_Expr_getRevArg_x21_x27___closed__1, &l_Lean_Expr_getRevArg_x21_x27___closed__1_once, _init_l_Lean_Expr_getRevArg_x21_x27___closed__1);
v___x_4212_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_4211_);
return v___x_4212_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getRevArg_x21_x27___boxed(lean_object* v_x_4213_, lean_object* v_x_4214_){
_start:
{
lean_object* v_res_4215_; 
v_res_4215_ = l_Lean_Expr_getRevArg_x21_x27(v_x_4213_, v_x_4214_);
lean_dec_ref(v_x_4213_);
return v_res_4215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21(lean_object* v_e_4216_, lean_object* v_i_4217_, lean_object* v_n_4218_){
_start:
{
lean_object* v___x_4219_; lean_object* v___x_4220_; lean_object* v___x_4221_; lean_object* v___x_4222_; 
v___x_4219_ = lean_nat_sub(v_n_4218_, v_i_4217_);
v___x_4220_ = lean_unsigned_to_nat(1u);
v___x_4221_ = lean_nat_sub(v___x_4219_, v___x_4220_);
lean_dec(v___x_4219_);
v___x_4222_ = l_Lean_Expr_getRevArg_x21(v_e_4216_, v___x_4221_);
return v___x_4222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21___boxed(lean_object* v_e_4223_, lean_object* v_i_4224_, lean_object* v_n_4225_){
_start:
{
lean_object* v_res_4226_; 
v_res_4226_ = l_Lean_Expr_getArg_x21(v_e_4223_, v_i_4224_, v_n_4225_);
lean_dec(v_n_4225_);
lean_dec(v_i_4224_);
lean_dec_ref(v_e_4223_);
return v_res_4226_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21_x27(lean_object* v_e_4227_, lean_object* v_i_4228_, lean_object* v_n_4229_){
_start:
{
lean_object* v___x_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; 
v___x_4230_ = lean_nat_sub(v_n_4229_, v_i_4228_);
v___x_4231_ = lean_unsigned_to_nat(1u);
v___x_4232_ = lean_nat_sub(v___x_4230_, v___x_4231_);
lean_dec(v___x_4230_);
v___x_4233_ = l_Lean_Expr_getRevArg_x21_x27(v_e_4227_, v___x_4232_);
return v___x_4233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArg_x21_x27___boxed(lean_object* v_e_4234_, lean_object* v_i_4235_, lean_object* v_n_4236_){
_start:
{
lean_object* v_res_4237_; 
v_res_4237_ = l_Lean_Expr_getArg_x21_x27(v_e_4234_, v_i_4235_, v_n_4236_);
lean_dec(v_n_4236_);
lean_dec(v_i_4235_);
lean_dec_ref(v_e_4234_);
return v_res_4237_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArgD(lean_object* v_e_4238_, lean_object* v_i_4239_, lean_object* v_v_u2080_4240_, lean_object* v_n_4241_){
_start:
{
lean_object* v___x_4242_; lean_object* v___x_4243_; lean_object* v___x_4244_; lean_object* v___x_4245_; 
v___x_4242_ = lean_nat_sub(v_n_4241_, v_i_4239_);
v___x_4243_ = lean_unsigned_to_nat(1u);
v___x_4244_ = lean_nat_sub(v___x_4242_, v___x_4243_);
lean_dec(v___x_4242_);
v___x_4245_ = l_Lean_Expr_getRevArgD(v_e_4238_, v___x_4244_, v_v_u2080_4240_);
return v___x_4245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getArgD___boxed(lean_object* v_e_4246_, lean_object* v_i_4247_, lean_object* v_v_u2080_4248_, lean_object* v_n_4249_){
_start:
{
lean_object* v_res_4250_; 
v_res_4250_ = l_Lean_Expr_getArgD(v_e_4246_, v_i_4247_, v_v_u2080_4248_, v_n_4249_);
lean_dec(v_n_4249_);
lean_dec_ref(v_v_u2080_4248_);
lean_dec(v_i_4247_);
lean_dec_ref(v_e_4246_);
return v_res_4250_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasLooseBVars(lean_object* v_e_4251_){
_start:
{
lean_object* v___x_4252_; lean_object* v___x_4253_; uint8_t v___x_4254_; 
v___x_4252_ = lean_unsigned_to_nat(0u);
v___x_4253_ = l_Lean_Expr_looseBVarRange(v_e_4251_);
v___x_4254_ = lean_nat_dec_lt(v___x_4252_, v___x_4253_);
lean_dec(v___x_4253_);
return v___x_4254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLooseBVars___boxed(lean_object* v_e_4255_){
_start:
{
uint8_t v_res_4256_; lean_object* v_r_4257_; 
v_res_4256_ = l_Lean_Expr_hasLooseBVars(v_e_4255_);
lean_dec_ref(v_e_4255_);
v_r_4257_ = lean_box(v_res_4256_);
return v_r_4257_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isArrow(lean_object* v_e_4258_){
_start:
{
if (lean_obj_tag(v_e_4258_) == 7)
{
lean_object* v_body_4259_; uint8_t v___x_4260_; 
v_body_4259_ = lean_ctor_get(v_e_4258_, 2);
v___x_4260_ = l_Lean_Expr_hasLooseBVars(v_body_4259_);
if (v___x_4260_ == 0)
{
uint8_t v___x_4261_; 
v___x_4261_ = 1;
return v___x_4261_;
}
else
{
uint8_t v___x_4262_; 
v___x_4262_ = 0;
return v___x_4262_;
}
}
else
{
uint8_t v___x_4263_; 
v___x_4263_ = 0;
return v___x_4263_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isArrow___boxed(lean_object* v_e_4264_){
_start:
{
uint8_t v_res_4265_; lean_object* v_r_4266_; 
v_res_4265_ = l_Lean_Expr_isArrow(v_e_4264_);
lean_dec_ref(v_e_4264_);
v_r_4266_ = lean_box(v_res_4265_);
return v_r_4266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLooseBVar___boxed(lean_object* v_e_4269_, lean_object* v_bvarIdx_4270_){
_start:
{
uint8_t v_res_4271_; lean_object* v_r_4272_; 
v_res_4271_ = lean_expr_has_loose_bvar(v_e_4269_, v_bvarIdx_4270_);
lean_dec(v_bvarIdx_4270_);
lean_dec_ref(v_e_4269_);
v_r_4272_ = lean_box(v_res_4271_);
return v_r_4272_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasLooseBVarInExplicitDomain(lean_object* v_e_4273_, lean_object* v_bvarIdx_4274_, uint8_t v_considerRange_4275_){
_start:
{
if (lean_obj_tag(v_e_4273_) == 7)
{
lean_object* v_binderType_4276_; lean_object* v_body_4277_; uint8_t v_binderInfo_4278_; uint8_t v___x_4283_; 
v_binderType_4276_ = lean_ctor_get(v_e_4273_, 1);
v_body_4277_ = lean_ctor_get(v_e_4273_, 2);
v_binderInfo_4278_ = lean_ctor_get_uint8(v_e_4273_, sizeof(void*)*3 + 8);
v___x_4283_ = lean_expr_has_loose_bvar(v_binderType_4276_, v_bvarIdx_4274_);
if (v___x_4283_ == 0)
{
goto v___jp_4279_;
}
else
{
uint8_t v___x_4284_; 
v___x_4284_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_4278_);
if (v___x_4284_ == 0)
{
lean_object* v___x_4285_; uint8_t v___x_4286_; 
v___x_4285_ = lean_unsigned_to_nat(0u);
v___x_4286_ = l_Lean_Expr_hasLooseBVarInExplicitDomain(v_body_4277_, v___x_4285_, v_considerRange_4275_);
if (v___x_4286_ == 0)
{
goto v___jp_4279_;
}
else
{
lean_dec(v_bvarIdx_4274_);
return v___x_4286_;
}
}
else
{
lean_dec(v_bvarIdx_4274_);
return v___x_4284_;
}
}
v___jp_4279_:
{
lean_object* v___x_4280_; lean_object* v___x_4281_; 
v___x_4280_ = lean_unsigned_to_nat(1u);
v___x_4281_ = lean_nat_add(v_bvarIdx_4274_, v___x_4280_);
lean_dec(v_bvarIdx_4274_);
v_e_4273_ = v_body_4277_;
v_bvarIdx_4274_ = v___x_4281_;
goto _start;
}
}
else
{
if (v_considerRange_4275_ == 0)
{
lean_dec(v_bvarIdx_4274_);
return v_considerRange_4275_;
}
else
{
uint8_t v___x_4287_; 
v___x_4287_ = lean_expr_has_loose_bvar(v_e_4273_, v_bvarIdx_4274_);
lean_dec(v_bvarIdx_4274_);
return v___x_4287_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasLooseBVarInExplicitDomain___boxed(lean_object* v_e_4288_, lean_object* v_bvarIdx_4289_, lean_object* v_considerRange_4290_){
_start:
{
uint8_t v_considerRange_boxed_4291_; uint8_t v_res_4292_; lean_object* v_r_4293_; 
v_considerRange_boxed_4291_ = lean_unbox(v_considerRange_4290_);
v_res_4292_ = l_Lean_Expr_hasLooseBVarInExplicitDomain(v_e_4288_, v_bvarIdx_4289_, v_considerRange_boxed_4291_);
lean_dec_ref(v_e_4288_);
v_r_4293_ = lean_box(v_res_4292_);
return v_r_4293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_lowerLooseBVars___boxed(lean_object* v_e_4297_, lean_object* v_s_4298_, lean_object* v_d_4299_){
_start:
{
lean_object* v_res_4300_; 
v_res_4300_ = lean_expr_lower_loose_bvars(v_e_4297_, v_s_4298_, v_d_4299_);
lean_dec(v_d_4299_);
lean_dec(v_s_4298_);
lean_dec_ref(v_e_4297_);
return v_res_4300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_liftLooseBVars___boxed(lean_object* v_e_4304_, lean_object* v_s_4305_, lean_object* v_d_4306_){
_start:
{
lean_object* v_res_4307_; 
v_res_4307_ = lean_expr_lift_loose_bvars(v_e_4304_, v_s_4305_, v_d_4306_);
lean_dec(v_d_4306_);
lean_dec(v_s_4305_);
lean_dec_ref(v_e_4304_);
return v_res_4307_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_inferImplicit(lean_object* v_e_4308_, lean_object* v_numParams_4309_, uint8_t v_considerRange_4310_){
_start:
{
if (lean_obj_tag(v_e_4308_) == 7)
{
lean_object* v_binderName_4311_; lean_object* v_binderType_4312_; lean_object* v_body_4313_; uint8_t v_binderInfo_4314_; lean_object* v_zero_4315_; uint8_t v_isZero_4316_; 
v_binderName_4311_ = lean_ctor_get(v_e_4308_, 0);
v_binderType_4312_ = lean_ctor_get(v_e_4308_, 1);
v_body_4313_ = lean_ctor_get(v_e_4308_, 2);
v_binderInfo_4314_ = lean_ctor_get_uint8(v_e_4308_, sizeof(void*)*3 + 8);
v_zero_4315_ = lean_unsigned_to_nat(0u);
v_isZero_4316_ = lean_nat_dec_eq(v_numParams_4309_, v_zero_4315_);
if (v_isZero_4316_ == 1)
{
return v_e_4308_;
}
else
{
lean_object* v_one_4317_; lean_object* v_n_4318_; lean_object* v_b_4319_; uint8_t v___x_4320_; 
lean_inc_ref(v_body_4313_);
lean_inc_ref(v_binderType_4312_);
lean_inc(v_binderName_4311_);
lean_dec_ref_known(v_e_4308_, 3);
v_one_4317_ = lean_unsigned_to_nat(1u);
v_n_4318_ = lean_nat_sub(v_numParams_4309_, v_one_4317_);
v_b_4319_ = l_Lean_Expr_inferImplicit(v_body_4313_, v_n_4318_, v_considerRange_4310_);
lean_dec(v_n_4318_);
v___x_4320_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_4314_);
if (v___x_4320_ == 0)
{
lean_object* v___x_4321_; 
v___x_4321_ = l_Lean_Expr_forallE___override(v_binderName_4311_, v_binderType_4312_, v_b_4319_, v_binderInfo_4314_);
return v___x_4321_;
}
else
{
uint8_t v___x_4322_; 
v___x_4322_ = l_Lean_Expr_hasLooseBVarInExplicitDomain(v_b_4319_, v_zero_4315_, v_considerRange_4310_);
if (v___x_4322_ == 0)
{
lean_object* v___x_4323_; 
v___x_4323_ = l_Lean_Expr_forallE___override(v_binderName_4311_, v_binderType_4312_, v_b_4319_, v_binderInfo_4314_);
return v___x_4323_;
}
else
{
uint8_t v___x_4324_; lean_object* v___x_4325_; 
v___x_4324_ = 1;
v___x_4325_ = l_Lean_Expr_forallE___override(v_binderName_4311_, v_binderType_4312_, v_b_4319_, v___x_4324_);
return v___x_4325_;
}
}
}
}
else
{
return v_e_4308_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_inferImplicit___boxed(lean_object* v_e_4326_, lean_object* v_numParams_4327_, lean_object* v_considerRange_4328_){
_start:
{
uint8_t v_considerRange_boxed_4329_; lean_object* v_res_4330_; 
v_considerRange_boxed_4329_ = lean_unbox(v_considerRange_4328_);
v_res_4330_ = l_Lean_Expr_inferImplicit(v_e_4326_, v_numParams_4327_, v_considerRange_boxed_4329_);
lean_dec(v_numParams_4327_);
return v_res_4330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_explicitToImplicit(lean_object* v_x_4331_){
_start:
{
switch(lean_obj_tag(v_x_4331_))
{
case 6:
{
lean_object* v_binderName_4332_; lean_object* v_binderType_4333_; lean_object* v_body_4334_; uint8_t v_binderInfo_4335_; lean_object* v___x_4336_; uint8_t v___x_4337_; 
v_binderName_4332_ = lean_ctor_get(v_x_4331_, 0);
lean_inc(v_binderName_4332_);
v_binderType_4333_ = lean_ctor_get(v_x_4331_, 1);
lean_inc_ref(v_binderType_4333_);
v_body_4334_ = lean_ctor_get(v_x_4331_, 2);
lean_inc_ref(v_body_4334_);
v_binderInfo_4335_ = lean_ctor_get_uint8(v_x_4331_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_4331_, 3);
v___x_4336_ = l_Lean_Expr_explicitToImplicit(v_body_4334_);
v___x_4337_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_4335_);
if (v___x_4337_ == 0)
{
lean_object* v___x_4338_; 
v___x_4338_ = l_Lean_Expr_lam___override(v_binderName_4332_, v_binderType_4333_, v___x_4336_, v_binderInfo_4335_);
return v___x_4338_;
}
else
{
uint8_t v___x_4339_; lean_object* v___x_4340_; 
v___x_4339_ = 1;
v___x_4340_ = l_Lean_Expr_lam___override(v_binderName_4332_, v_binderType_4333_, v___x_4336_, v___x_4339_);
return v___x_4340_;
}
}
case 7:
{
lean_object* v_binderName_4341_; lean_object* v_binderType_4342_; lean_object* v_body_4343_; uint8_t v_binderInfo_4344_; lean_object* v___x_4345_; uint8_t v___x_4346_; 
v_binderName_4341_ = lean_ctor_get(v_x_4331_, 0);
lean_inc(v_binderName_4341_);
v_binderType_4342_ = lean_ctor_get(v_x_4331_, 1);
lean_inc_ref(v_binderType_4342_);
v_body_4343_ = lean_ctor_get(v_x_4331_, 2);
lean_inc_ref(v_body_4343_);
v_binderInfo_4344_ = lean_ctor_get_uint8(v_x_4331_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_4331_, 3);
v___x_4345_ = l_Lean_Expr_explicitToImplicit(v_body_4343_);
v___x_4346_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_4344_);
if (v___x_4346_ == 0)
{
lean_object* v___x_4347_; 
v___x_4347_ = l_Lean_Expr_forallE___override(v_binderName_4341_, v_binderType_4342_, v___x_4345_, v_binderInfo_4344_);
return v___x_4347_;
}
else
{
uint8_t v___x_4348_; lean_object* v___x_4349_; 
v___x_4348_ = 1;
v___x_4349_ = l_Lean_Expr_forallE___override(v_binderName_4341_, v_binderType_4342_, v___x_4345_, v___x_4348_);
return v___x_4349_;
}
}
default: 
{
return v_x_4331_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallBinderInfos(lean_object* v_e_4350_, lean_object* v_binderInfos_x3f_4351_){
_start:
{
if (lean_obj_tag(v_e_4350_) == 7)
{
if (lean_obj_tag(v_binderInfos_x3f_4351_) == 0)
{
return v_e_4350_;
}
else
{
lean_object* v_binderName_4352_; lean_object* v_binderType_4353_; lean_object* v_body_4354_; uint8_t v_binderInfo_4355_; lean_object* v_head_4356_; lean_object* v_tail_4357_; lean_object* v_b_4358_; 
v_binderName_4352_ = lean_ctor_get(v_e_4350_, 0);
lean_inc(v_binderName_4352_);
v_binderType_4353_ = lean_ctor_get(v_e_4350_, 1);
lean_inc_ref(v_binderType_4353_);
v_body_4354_ = lean_ctor_get(v_e_4350_, 2);
lean_inc_ref(v_body_4354_);
v_binderInfo_4355_ = lean_ctor_get_uint8(v_e_4350_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_4350_, 3);
v_head_4356_ = lean_ctor_get(v_binderInfos_x3f_4351_, 0);
v_tail_4357_ = lean_ctor_get(v_binderInfos_x3f_4351_, 1);
v_b_4358_ = l_Lean_Expr_updateForallBinderInfos(v_body_4354_, v_tail_4357_);
if (lean_obj_tag(v_head_4356_) == 0)
{
lean_object* v___x_4359_; 
v___x_4359_ = l_Lean_Expr_forallE___override(v_binderName_4352_, v_binderType_4353_, v_b_4358_, v_binderInfo_4355_);
return v___x_4359_;
}
else
{
lean_object* v_val_4360_; uint8_t v___x_4361_; lean_object* v___x_4362_; 
v_val_4360_ = lean_ctor_get(v_head_4356_, 0);
v___x_4361_ = lean_unbox(v_val_4360_);
v___x_4362_ = l_Lean_Expr_forallE___override(v_binderName_4352_, v_binderType_4353_, v_b_4358_, v___x_4361_);
return v___x_4362_;
}
}
}
else
{
return v_e_4350_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallBinderInfos___boxed(lean_object* v_e_4363_, lean_object* v_binderInfos_x3f_4364_){
_start:
{
lean_object* v_res_4365_; 
v_res_4365_ = l_Lean_Expr_updateForallBinderInfos(v_e_4363_, v_binderInfos_x3f_4364_);
lean_dec(v_binderInfos_x3f_4364_);
return v_res_4365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateBinderNames(lean_object* v_e_4366_, lean_object* v_binderNames_x3f_4367_){
_start:
{
switch(lean_obj_tag(v_e_4366_))
{
case 6:
{
if (lean_obj_tag(v_binderNames_x3f_4367_) == 0)
{
return v_e_4366_;
}
else
{
lean_object* v_binderName_4368_; lean_object* v_binderType_4369_; lean_object* v_body_4370_; uint8_t v_binderInfo_4371_; lean_object* v_head_4372_; lean_object* v_tail_4373_; lean_object* v_b_4374_; 
v_binderName_4368_ = lean_ctor_get(v_e_4366_, 0);
lean_inc(v_binderName_4368_);
v_binderType_4369_ = lean_ctor_get(v_e_4366_, 1);
lean_inc_ref(v_binderType_4369_);
v_body_4370_ = lean_ctor_get(v_e_4366_, 2);
lean_inc_ref(v_body_4370_);
v_binderInfo_4371_ = lean_ctor_get_uint8(v_e_4366_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_4366_, 3);
v_head_4372_ = lean_ctor_get(v_binderNames_x3f_4367_, 0);
lean_inc(v_head_4372_);
v_tail_4373_ = lean_ctor_get(v_binderNames_x3f_4367_, 1);
lean_inc(v_tail_4373_);
lean_dec_ref_known(v_binderNames_x3f_4367_, 2);
v_b_4374_ = l_Lean_Expr_updateBinderNames(v_body_4370_, v_tail_4373_);
if (lean_obj_tag(v_head_4372_) == 0)
{
lean_object* v___x_4375_; 
v___x_4375_ = l_Lean_Expr_lam___override(v_binderName_4368_, v_binderType_4369_, v_b_4374_, v_binderInfo_4371_);
return v___x_4375_;
}
else
{
lean_object* v_val_4376_; lean_object* v___x_4377_; 
lean_dec(v_binderName_4368_);
v_val_4376_ = lean_ctor_get(v_head_4372_, 0);
lean_inc(v_val_4376_);
lean_dec_ref_known(v_head_4372_, 1);
v___x_4377_ = l_Lean_Expr_lam___override(v_val_4376_, v_binderType_4369_, v_b_4374_, v_binderInfo_4371_);
return v___x_4377_;
}
}
}
case 7:
{
if (lean_obj_tag(v_binderNames_x3f_4367_) == 0)
{
return v_e_4366_;
}
else
{
lean_object* v_binderName_4378_; lean_object* v_binderType_4379_; lean_object* v_body_4380_; uint8_t v_binderInfo_4381_; lean_object* v_head_4382_; lean_object* v_tail_4383_; lean_object* v_b_4384_; 
v_binderName_4378_ = lean_ctor_get(v_e_4366_, 0);
lean_inc(v_binderName_4378_);
v_binderType_4379_ = lean_ctor_get(v_e_4366_, 1);
lean_inc_ref(v_binderType_4379_);
v_body_4380_ = lean_ctor_get(v_e_4366_, 2);
lean_inc_ref(v_body_4380_);
v_binderInfo_4381_ = lean_ctor_get_uint8(v_e_4366_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_4366_, 3);
v_head_4382_ = lean_ctor_get(v_binderNames_x3f_4367_, 0);
lean_inc(v_head_4382_);
v_tail_4383_ = lean_ctor_get(v_binderNames_x3f_4367_, 1);
lean_inc(v_tail_4383_);
lean_dec_ref_known(v_binderNames_x3f_4367_, 2);
v_b_4384_ = l_Lean_Expr_updateBinderNames(v_body_4380_, v_tail_4383_);
if (lean_obj_tag(v_head_4382_) == 0)
{
lean_object* v___x_4385_; 
v___x_4385_ = l_Lean_Expr_forallE___override(v_binderName_4378_, v_binderType_4379_, v_b_4384_, v_binderInfo_4381_);
return v___x_4385_;
}
else
{
lean_object* v_val_4386_; lean_object* v___x_4387_; 
lean_dec(v_binderName_4378_);
v_val_4386_ = lean_ctor_get(v_head_4382_, 0);
lean_inc(v_val_4386_);
lean_dec_ref_known(v_head_4382_, 1);
v___x_4387_ = l_Lean_Expr_forallE___override(v_val_4386_, v_binderType_4379_, v_b_4384_, v_binderInfo_4381_);
return v___x_4387_;
}
}
}
default: 
{
lean_dec(v_binderNames_x3f_4367_);
return v_e_4366_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiate___boxed(lean_object* v_e_4390_, lean_object* v_subst_4391_){
_start:
{
lean_object* v_res_4392_; 
v_res_4392_ = lean_expr_instantiate(v_e_4390_, v_subst_4391_);
lean_dec_ref(v_subst_4391_);
lean_dec_ref(v_e_4390_);
return v_res_4392_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiate1___boxed(lean_object* v_e_4395_, lean_object* v_subst_4396_){
_start:
{
lean_object* v_res_4397_; 
v_res_4397_ = lean_expr_instantiate1(v_e_4395_, v_subst_4396_);
lean_dec_ref(v_subst_4396_);
lean_dec_ref(v_e_4395_);
return v_res_4397_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateRev___boxed(lean_object* v_e_4400_, lean_object* v_subst_4401_){
_start:
{
lean_object* v_res_4402_; 
v_res_4402_ = lean_expr_instantiate_rev(v_e_4400_, v_subst_4401_);
lean_dec_ref(v_subst_4401_);
lean_dec_ref(v_e_4400_);
return v_res_4402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateRange___boxed(lean_object* v_e_4407_, lean_object* v_beginIdx_4408_, lean_object* v_endIdx_4409_, lean_object* v_subst_4410_){
_start:
{
lean_object* v_res_4411_; 
v_res_4411_ = lean_expr_instantiate_range(v_e_4407_, v_beginIdx_4408_, v_endIdx_4409_, v_subst_4410_);
lean_dec_ref(v_subst_4410_);
lean_dec(v_endIdx_4409_);
lean_dec(v_beginIdx_4408_);
lean_dec_ref(v_e_4407_);
return v_res_4411_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateRevRange___boxed(lean_object* v_e_4416_, lean_object* v_beginIdx_4417_, lean_object* v_endIdx_4418_, lean_object* v_subst_4419_){
_start:
{
lean_object* v_res_4420_; 
v_res_4420_ = lean_expr_instantiate_rev_range(v_e_4416_, v_beginIdx_4417_, v_endIdx_4418_, v_subst_4419_);
lean_dec_ref(v_subst_4419_);
lean_dec(v_endIdx_4418_);
lean_dec(v_beginIdx_4417_);
lean_dec_ref(v_e_4416_);
return v_res_4420_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_abstract___boxed(lean_object* v_e_4423_, lean_object* v_xs_4424_){
_start:
{
lean_object* v_res_4425_; 
v_res_4425_ = lean_expr_abstract(v_e_4423_, v_xs_4424_);
lean_dec_ref(v_xs_4424_);
lean_dec_ref(v_e_4423_);
return v_res_4425_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_abstractRange___boxed(lean_object* v_e_4429_, lean_object* v_n_4430_, lean_object* v_xs_4431_){
_start:
{
lean_object* v_res_4432_; 
v_res_4432_ = lean_expr_abstract_range(v_e_4429_, v_n_4430_, v_xs_4431_);
lean_dec_ref(v_xs_4431_);
lean_dec(v_n_4430_);
lean_dec_ref(v_e_4429_);
return v_res_4432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVar(lean_object* v_e_4433_, lean_object* v_fvar_4434_, lean_object* v_v_4435_){
_start:
{
lean_object* v___x_4436_; lean_object* v___x_4437_; lean_object* v___x_4438_; lean_object* v___x_4439_; lean_object* v___x_4440_; 
v___x_4436_ = lean_unsigned_to_nat(1u);
v___x_4437_ = lean_mk_empty_array_with_capacity(v___x_4436_);
v___x_4438_ = lean_array_push(v___x_4437_, v_fvar_4434_);
v___x_4439_ = lean_expr_abstract(v_e_4433_, v___x_4438_);
lean_dec_ref(v___x_4438_);
v___x_4440_ = lean_expr_instantiate1(v___x_4439_, v_v_4435_);
lean_dec_ref(v___x_4439_);
return v___x_4440_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVar___boxed(lean_object* v_e_4441_, lean_object* v_fvar_4442_, lean_object* v_v_4443_){
_start:
{
lean_object* v_res_4444_; 
v_res_4444_ = l_Lean_Expr_replaceFVar(v_e_4441_, v_fvar_4442_, v_v_4443_);
lean_dec_ref(v_v_4443_);
lean_dec_ref(v_e_4441_);
return v_res_4444_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVarId(lean_object* v_e_4445_, lean_object* v_fvarId_4446_, lean_object* v_v_4447_){
_start:
{
lean_object* v___x_4448_; lean_object* v___x_4449_; 
v___x_4448_ = l_Lean_Expr_fvar___override(v_fvarId_4446_);
v___x_4449_ = l_Lean_Expr_replaceFVar(v_e_4445_, v___x_4448_, v_v_4447_);
return v___x_4449_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVarId___boxed(lean_object* v_e_4450_, lean_object* v_fvarId_4451_, lean_object* v_v_4452_){
_start:
{
lean_object* v_res_4453_; 
v_res_4453_ = l_Lean_Expr_replaceFVarId(v_e_4450_, v_fvarId_4451_, v_v_4452_);
lean_dec_ref(v_v_4452_);
lean_dec_ref(v_e_4450_);
return v_res_4453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVars(lean_object* v_e_4454_, lean_object* v_fvars_4455_, lean_object* v_vs_4456_){
_start:
{
lean_object* v___x_4457_; lean_object* v___x_4458_; 
v___x_4457_ = lean_expr_abstract(v_e_4454_, v_fvars_4455_);
v___x_4458_ = lean_expr_instantiate_rev(v___x_4457_, v_vs_4456_);
lean_dec_ref(v___x_4457_);
return v___x_4458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFVars___boxed(lean_object* v_e_4459_, lean_object* v_fvars_4460_, lean_object* v_vs_4461_){
_start:
{
lean_object* v_res_4462_; 
v_res_4462_ = l_Lean_Expr_replaceFVars(v_e_4459_, v_fvars_4460_, v_vs_4461_);
lean_dec_ref(v_vs_4461_);
lean_dec_ref(v_fvars_4460_);
lean_dec_ref(v_e_4459_);
return v_res_4462_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAtomic(lean_object* v_x_4465_){
_start:
{
switch(lean_obj_tag(v_x_4465_))
{
case 5:
{
uint8_t v___x_4466_; 
v___x_4466_ = 0;
return v___x_4466_;
}
case 6:
{
uint8_t v___x_4467_; 
v___x_4467_ = 0;
return v___x_4467_;
}
case 7:
{
uint8_t v___x_4468_; 
v___x_4468_ = 0;
return v___x_4468_;
}
case 8:
{
uint8_t v___x_4469_; 
v___x_4469_ = 0;
return v___x_4469_;
}
case 10:
{
uint8_t v___x_4470_; 
v___x_4470_ = 0;
return v___x_4470_;
}
case 11:
{
uint8_t v___x_4471_; 
v___x_4471_ = 0;
return v___x_4471_;
}
default: 
{
uint8_t v___x_4472_; 
v___x_4472_ = 1;
return v___x_4472_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAtomic___boxed(lean_object* v_x_4473_){
_start:
{
uint8_t v_res_4474_; lean_object* v_r_4475_; 
v_res_4474_ = l_Lean_Expr_isAtomic(v_x_4473_);
lean_dec_ref(v_x_4473_);
v_r_4475_ = lean_box(v_res_4474_);
return v_r_4475_;
}
}
static lean_object* _init_l_Lean_mkDecIsTrue___closed__3(void){
_start:
{
lean_object* v___x_4481_; lean_object* v___x_4482_; lean_object* v___x_4483_; 
v___x_4481_ = lean_box(0);
v___x_4482_ = ((lean_object*)(l_Lean_mkDecIsTrue___closed__2));
v___x_4483_ = l_Lean_Expr_const___override(v___x_4482_, v___x_4481_);
return v___x_4483_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDecIsTrue(lean_object* v_pred_4484_, lean_object* v_proof_4485_){
_start:
{
lean_object* v___x_4486_; lean_object* v___x_4487_; 
v___x_4486_ = lean_obj_once(&l_Lean_mkDecIsTrue___closed__3, &l_Lean_mkDecIsTrue___closed__3_once, _init_l_Lean_mkDecIsTrue___closed__3);
v___x_4487_ = l_Lean_mkAppB(v___x_4486_, v_pred_4484_, v_proof_4485_);
return v___x_4487_;
}
}
static lean_object* _init_l_Lean_mkDecIsFalse___closed__2(void){
_start:
{
lean_object* v___x_4492_; lean_object* v___x_4493_; lean_object* v___x_4494_; 
v___x_4492_ = lean_box(0);
v___x_4493_ = ((lean_object*)(l_Lean_mkDecIsFalse___closed__1));
v___x_4494_ = l_Lean_Expr_const___override(v___x_4493_, v___x_4492_);
return v___x_4494_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDecIsFalse(lean_object* v_pred_4495_, lean_object* v_proof_4496_){
_start:
{
lean_object* v___x_4497_; lean_object* v___x_4498_; 
v___x_4497_ = lean_obj_once(&l_Lean_mkDecIsFalse___closed__2, &l_Lean_mkDecIsFalse___closed__2_once, _init_l_Lean_mkDecIsFalse___closed__2);
v___x_4498_ = l_Lean_mkAppB(v___x_4497_, v_pred_4495_, v_proof_4496_);
return v___x_4498_;
}
}
static lean_object* _init_l_Lean_instInhabitedExprStructEq_default(void){
_start:
{
lean_object* v___x_4499_; 
v___x_4499_ = lean_obj_once(&l_Lean_instInhabitedExpr___closed__2, &l_Lean_instInhabitedExpr___closed__2_once, _init_l_Lean_instInhabitedExpr___closed__2);
return v___x_4499_;
}
}
static lean_object* _init_l_Lean_instInhabitedExprStructEq(void){
_start:
{
lean_object* v___x_4500_; 
v___x_4500_ = l_Lean_instInhabitedExprStructEq_default;
return v___x_4500_;
}
}
LEAN_EXPORT lean_object* l_Lean_instCoeExprExprStructEq___lam__0(lean_object* v_val_4501_){
_start:
{
lean_inc_ref(v_val_4501_);
return v_val_4501_;
}
}
LEAN_EXPORT lean_object* l_Lean_instCoeExprExprStructEq___lam__0___boxed(lean_object* v_val_4502_){
_start:
{
lean_object* v_res_4503_; 
v_res_4503_ = l_Lean_instCoeExprExprStructEq___lam__0(v_val_4502_);
lean_dec_ref(v_val_4502_);
return v_res_4503_;
}
}
LEAN_EXPORT uint8_t l_Lean_ExprStructEq_beq(lean_object* v_x_4506_, lean_object* v_x_4507_){
_start:
{
uint8_t v___x_4508_; 
v___x_4508_ = lean_expr_equal(v_x_4506_, v_x_4507_);
return v___x_4508_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExprStructEq_beq___boxed(lean_object* v_x_4509_, lean_object* v_x_4510_){
_start:
{
uint8_t v_res_4511_; lean_object* v_r_4512_; 
v_res_4511_ = l_Lean_ExprStructEq_beq(v_x_4509_, v_x_4510_);
lean_dec_ref(v_x_4510_);
lean_dec_ref(v_x_4509_);
v_r_4512_ = lean_box(v_res_4511_);
return v_r_4512_;
}
}
LEAN_EXPORT uint64_t l_Lean_ExprStructEq_hash(lean_object* v_x_4513_){
_start:
{
uint64_t v___x_4514_; 
v___x_4514_ = l_Lean_Expr_hash(v_x_4513_);
return v___x_4514_;
}
}
LEAN_EXPORT lean_object* l_Lean_ExprStructEq_hash___boxed(lean_object* v_x_4515_){
_start:
{
uint64_t v_res_4516_; lean_object* v_r_4517_; 
v_res_4516_ = l_Lean_ExprStructEq_hash(v_x_4515_);
lean_dec_ref(v_x_4515_);
v_r_4517_ = lean_box_uint64(v_res_4516_);
return v_r_4517_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux(lean_object* v_revArgs_4524_, lean_object* v_start_4525_, lean_object* v_b_4526_, lean_object* v_i_4527_){
_start:
{
uint8_t v___x_4528_; 
v___x_4528_ = lean_nat_dec_le(v_i_4527_, v_start_4525_);
if (v___x_4528_ == 0)
{
lean_object* v___x_4529_; lean_object* v___x_4530_; lean_object* v_i_4531_; lean_object* v___x_4532_; lean_object* v___x_4533_; 
v___x_4529_ = l_Lean_instInhabitedExpr;
v___x_4530_ = lean_unsigned_to_nat(1u);
v_i_4531_ = lean_nat_sub(v_i_4527_, v___x_4530_);
lean_dec(v_i_4527_);
v___x_4532_ = lean_array_get_borrowed(v___x_4529_, v_revArgs_4524_, v_i_4531_);
lean_inc(v___x_4532_);
v___x_4533_ = l_Lean_Expr_app___override(v_b_4526_, v___x_4532_);
v_b_4526_ = v___x_4533_;
v_i_4527_ = v_i_4531_;
goto _start;
}
else
{
lean_dec(v_i_4527_);
return v_b_4526_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux___boxed(lean_object* v_revArgs_4535_, lean_object* v_start_4536_, lean_object* v_b_4537_, lean_object* v_i_4538_){
_start:
{
lean_object* v_res_4539_; 
v_res_4539_ = l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux(v_revArgs_4535_, v_start_4536_, v_b_4537_, v_i_4538_);
lean_dec(v_start_4536_);
lean_dec_ref(v_revArgs_4535_);
return v_res_4539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkAppRevRange(lean_object* v_f_4540_, lean_object* v_beginIdx_4541_, lean_object* v_endIdx_4542_, lean_object* v_revArgs_4543_){
_start:
{
lean_object* v___x_4544_; 
v___x_4544_ = l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux(v_revArgs_4543_, v_beginIdx_4541_, v_f_4540_, v_endIdx_4542_);
return v___x_4544_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mkAppRevRange___boxed(lean_object* v_f_4545_, lean_object* v_beginIdx_4546_, lean_object* v_endIdx_4547_, lean_object* v_revArgs_4548_){
_start:
{
lean_object* v_res_4549_; 
v_res_4549_ = l_Lean_Expr_mkAppRevRange(v_f_4545_, v_beginIdx_4546_, v_endIdx_4547_, v_revArgs_4548_);
lean_dec_ref(v_revArgs_4548_);
lean_dec(v_beginIdx_4546_);
return v_res_4549_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_betaRev_go(lean_object* v_revArgs_4550_, uint8_t v_useZeta_4551_, uint8_t v_preserveMData_4552_, lean_object* v_sz_4553_, lean_object* v_e_4554_, lean_object* v_i_4555_){
_start:
{
switch(lean_obj_tag(v_e_4554_))
{
case 6:
{
lean_object* v_body_4561_; lean_object* v___x_4562_; lean_object* v___x_4563_; uint8_t v___x_4564_; 
v_body_4561_ = lean_ctor_get(v_e_4554_, 2);
lean_inc_ref(v_body_4561_);
lean_dec_ref_known(v_e_4554_, 3);
v___x_4562_ = lean_unsigned_to_nat(1u);
v___x_4563_ = lean_nat_add(v_i_4555_, v___x_4562_);
lean_dec(v_i_4555_);
v___x_4564_ = lean_nat_dec_lt(v___x_4563_, v_sz_4553_);
if (v___x_4564_ == 0)
{
lean_object* v___x_4565_; 
lean_dec(v___x_4563_);
v___x_4565_ = lean_expr_instantiate(v_body_4561_, v_revArgs_4550_);
lean_dec_ref(v_body_4561_);
return v___x_4565_;
}
else
{
v_e_4554_ = v_body_4561_;
v_i_4555_ = v___x_4563_;
goto _start;
}
}
case 8:
{
if (v_useZeta_4551_ == 0)
{
goto v___jp_4556_;
}
else
{
lean_object* v_value_4567_; lean_object* v_body_4568_; uint8_t v___x_4569_; 
v_value_4567_ = lean_ctor_get(v_e_4554_, 2);
v_body_4568_ = lean_ctor_get(v_e_4554_, 3);
v___x_4569_ = lean_nat_dec_lt(v_i_4555_, v_sz_4553_);
if (v___x_4569_ == 0)
{
goto v___jp_4556_;
}
else
{
lean_object* v___x_4570_; 
lean_inc_ref(v_body_4568_);
lean_inc_ref(v_value_4567_);
lean_dec_ref_known(v_e_4554_, 4);
v___x_4570_ = lean_expr_instantiate1(v_body_4568_, v_value_4567_);
lean_dec_ref(v_value_4567_);
lean_dec_ref(v_body_4568_);
v_e_4554_ = v___x_4570_;
goto _start;
}
}
}
case 10:
{
if (v_preserveMData_4552_ == 0)
{
lean_object* v_expr_4572_; 
v_expr_4572_ = lean_ctor_get(v_e_4554_, 1);
lean_inc_ref(v_expr_4572_);
lean_dec_ref_known(v_e_4554_, 2);
v_e_4554_ = v_expr_4572_;
goto _start;
}
else
{
goto v___jp_4556_;
}
}
default: 
{
goto v___jp_4556_;
}
}
v___jp_4556_:
{
lean_object* v_n_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; lean_object* v___x_4560_; 
v_n_4557_ = lean_nat_sub(v_sz_4553_, v_i_4555_);
lean_dec(v_i_4555_);
v___x_4558_ = lean_expr_instantiate_range(v_e_4554_, v_n_4557_, v_sz_4553_, v_revArgs_4550_);
lean_dec_ref(v_e_4554_);
v___x_4559_ = lean_unsigned_to_nat(0u);
v___x_4560_ = l___private_Lean_Expr_0__Lean_Expr_mkAppRevRangeAux(v_revArgs_4550_, v___x_4559_, v___x_4558_, v_n_4557_);
return v___x_4560_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_betaRev_go___boxed(lean_object* v_revArgs_4574_, lean_object* v_useZeta_4575_, lean_object* v_preserveMData_4576_, lean_object* v_sz_4577_, lean_object* v_e_4578_, lean_object* v_i_4579_){
_start:
{
uint8_t v_useZeta_boxed_4580_; uint8_t v_preserveMData_boxed_4581_; lean_object* v_res_4582_; 
v_useZeta_boxed_4580_ = lean_unbox(v_useZeta_4575_);
v_preserveMData_boxed_4581_ = lean_unbox(v_preserveMData_4576_);
v_res_4582_ = l___private_Lean_Expr_0__Lean_Expr_betaRev_go(v_revArgs_4574_, v_useZeta_boxed_4580_, v_preserveMData_boxed_4581_, v_sz_4577_, v_e_4578_, v_i_4579_);
lean_dec(v_sz_4577_);
lean_dec_ref(v_revArgs_4574_);
return v_res_4582_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_betaRev(lean_object* v_f_4583_, lean_object* v_revArgs_4584_, uint8_t v_useZeta_4585_, uint8_t v_preserveMData_4586_){
_start:
{
lean_object* v_sz_4587_; lean_object* v___x_4588_; uint8_t v___x_4589_; 
v_sz_4587_ = lean_array_get_size(v_revArgs_4584_);
v___x_4588_ = lean_unsigned_to_nat(0u);
v___x_4589_ = lean_nat_dec_eq(v_sz_4587_, v___x_4588_);
if (v___x_4589_ == 0)
{
lean_object* v___x_4590_; 
v___x_4590_ = l___private_Lean_Expr_0__Lean_Expr_betaRev_go(v_revArgs_4584_, v_useZeta_4585_, v_preserveMData_4586_, v_sz_4587_, v_f_4583_, v___x_4588_);
return v___x_4590_;
}
else
{
return v_f_4583_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_betaRev___boxed(lean_object* v_f_4591_, lean_object* v_revArgs_4592_, lean_object* v_useZeta_4593_, lean_object* v_preserveMData_4594_){
_start:
{
uint8_t v_useZeta_boxed_4595_; uint8_t v_preserveMData_boxed_4596_; lean_object* v_res_4597_; 
v_useZeta_boxed_4595_ = lean_unbox(v_useZeta_4593_);
v_preserveMData_boxed_4596_ = lean_unbox(v_preserveMData_4594_);
v_res_4597_ = l_Lean_Expr_betaRev(v_f_4591_, v_revArgs_4592_, v_useZeta_boxed_4595_, v_preserveMData_boxed_4596_);
lean_dec_ref(v_revArgs_4592_);
return v_res_4597_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_beta(lean_object* v_f_4598_, lean_object* v_args_4599_){
_start:
{
lean_object* v___x_4600_; uint8_t v___x_4601_; lean_object* v___x_4602_; 
v___x_4600_ = l_Array_reverse___redArg(v_args_4599_);
v___x_4601_ = 0;
v___x_4602_ = l_Lean_Expr_betaRev(v_f_4598_, v___x_4600_, v___x_4601_, v___x_4601_);
lean_dec_ref(v___x_4600_);
return v___x_4602_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadLambdas(lean_object* v_x_4603_){
_start:
{
switch(lean_obj_tag(v_x_4603_))
{
case 6:
{
lean_object* v_body_4604_; lean_object* v___x_4605_; lean_object* v___x_4606_; lean_object* v___x_4607_; 
v_body_4604_ = lean_ctor_get(v_x_4603_, 2);
v___x_4605_ = l_Lean_Expr_getNumHeadLambdas(v_body_4604_);
v___x_4606_ = lean_unsigned_to_nat(1u);
v___x_4607_ = lean_nat_add(v___x_4605_, v___x_4606_);
lean_dec(v___x_4605_);
return v___x_4607_;
}
case 10:
{
lean_object* v_expr_4608_; 
v_expr_4608_ = lean_ctor_get(v_x_4603_, 1);
v_x_4603_ = v_expr_4608_;
goto _start;
}
default: 
{
lean_object* v___x_4610_; 
v___x_4610_ = lean_unsigned_to_nat(0u);
return v___x_4610_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getNumHeadLambdas___boxed(lean_object* v_x_4611_){
_start:
{
lean_object* v_res_4612_; 
v_res_4612_ = l_Lean_Expr_getNumHeadLambdas(v_x_4611_);
lean_dec_ref(v_x_4611_);
return v_res_4612_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getLambdaBody(lean_object* v_x_4613_){
_start:
{
switch(lean_obj_tag(v_x_4613_))
{
case 6:
{
lean_object* v_body_4614_; 
v_body_4614_ = lean_ctor_get(v_x_4613_, 2);
v_x_4613_ = v_body_4614_;
goto _start;
}
case 10:
{
lean_object* v_expr_4616_; 
v_expr_4616_ = lean_ctor_get(v_x_4613_, 1);
v_x_4613_ = v_expr_4616_;
goto _start;
}
default: 
{
lean_inc_ref(v_x_4613_);
return v_x_4613_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getLambdaBody___boxed(lean_object* v_x_4618_){
_start:
{
lean_object* v_res_4619_; 
v_res_4619_ = l_Lean_Expr_getLambdaBody(v_x_4618_);
lean_dec_ref(v_x_4618_);
return v_res_4619_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isHeadBetaTargetFn(uint8_t v_useZeta_4620_, lean_object* v_x_4621_){
_start:
{
switch(lean_obj_tag(v_x_4621_))
{
case 6:
{
uint8_t v___x_4622_; 
v___x_4622_ = 1;
return v___x_4622_;
}
case 8:
{
if (v_useZeta_4620_ == 0)
{
return v_useZeta_4620_;
}
else
{
lean_object* v_body_4623_; 
v_body_4623_ = lean_ctor_get(v_x_4621_, 3);
v_x_4621_ = v_body_4623_;
goto _start;
}
}
case 10:
{
lean_object* v_expr_4625_; 
v_expr_4625_ = lean_ctor_get(v_x_4621_, 1);
v_x_4621_ = v_expr_4625_;
goto _start;
}
default: 
{
uint8_t v___x_4627_; 
v___x_4627_ = 0;
return v___x_4627_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isHeadBetaTargetFn___boxed(lean_object* v_useZeta_4628_, lean_object* v_x_4629_){
_start:
{
uint8_t v_useZeta_boxed_4630_; uint8_t v_res_4631_; lean_object* v_r_4632_; 
v_useZeta_boxed_4630_ = lean_unbox(v_useZeta_4628_);
v_res_4631_ = l_Lean_Expr_isHeadBetaTargetFn(v_useZeta_boxed_4630_, v_x_4629_);
lean_dec_ref(v_x_4629_);
v_r_4632_ = lean_box(v_res_4631_);
return v_r_4632_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_headBeta(lean_object* v_e_4633_){
_start:
{
lean_object* v_f_4634_; uint8_t v___x_4635_; uint8_t v___x_4636_; 
v_f_4634_ = l_Lean_Expr_getAppFn(v_e_4633_);
v___x_4635_ = 0;
v___x_4636_ = l_Lean_Expr_isHeadBetaTargetFn(v___x_4635_, v_f_4634_);
if (v___x_4636_ == 0)
{
lean_dec_ref(v_f_4634_);
return v_e_4633_;
}
else
{
lean_object* v___x_4637_; lean_object* v___x_4638_; lean_object* v___x_4639_; lean_object* v___x_4640_; 
v___x_4637_ = l_Lean_Expr_getAppNumArgs(v_e_4633_);
v___x_4638_ = lean_mk_empty_array_with_capacity(v___x_4637_);
lean_dec(v___x_4637_);
v___x_4639_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_e_4633_, v___x_4638_);
v___x_4640_ = l_Lean_Expr_betaRev(v_f_4634_, v___x_4639_, v___x_4635_, v___x_4635_);
lean_dec_ref(v___x_4639_);
return v___x_4640_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isHeadBetaTarget(lean_object* v_e_4641_, uint8_t v_useZeta_4642_){
_start:
{
uint8_t v___x_4643_; 
v___x_4643_ = l_Lean_Expr_isApp(v_e_4641_);
if (v___x_4643_ == 0)
{
return v___x_4643_;
}
else
{
lean_object* v___x_4644_; uint8_t v___x_4645_; 
v___x_4644_ = l_Lean_Expr_getAppFn(v_e_4641_);
v___x_4645_ = l_Lean_Expr_isHeadBetaTargetFn(v_useZeta_4642_, v___x_4644_);
lean_dec_ref(v___x_4644_);
return v___x_4645_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isHeadBetaTarget___boxed(lean_object* v_e_4646_, lean_object* v_useZeta_4647_){
_start:
{
uint8_t v_useZeta_boxed_4648_; uint8_t v_res_4649_; lean_object* v_r_4650_; 
v_useZeta_boxed_4648_ = lean_unbox(v_useZeta_4647_);
v_res_4649_ = l_Lean_Expr_isHeadBetaTarget(v_e_4646_, v_useZeta_boxed_4648_);
lean_dec_ref(v_e_4646_);
v_r_4650_ = lean_box(v_res_4649_);
return v_r_4650_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_etaExpandedBody(lean_object* v_x_4651_, lean_object* v_x_4652_, lean_object* v_x_4653_){
_start:
{
lean_object* v_f_4655_; 
if (lean_obj_tag(v_x_4651_) == 5)
{
lean_object* v_arg_4659_; 
v_arg_4659_ = lean_ctor_get(v_x_4651_, 1);
if (lean_obj_tag(v_arg_4659_) == 0)
{
lean_object* v_fn_4660_; lean_object* v_deBruijnIndex_4661_; lean_object* v_zero_4662_; uint8_t v_isZero_4663_; 
v_fn_4660_ = lean_ctor_get(v_x_4651_, 0);
v_deBruijnIndex_4661_ = lean_ctor_get(v_arg_4659_, 0);
v_zero_4662_ = lean_unsigned_to_nat(0u);
v_isZero_4663_ = lean_nat_dec_eq(v_x_4652_, v_zero_4662_);
if (v_isZero_4663_ == 1)
{
lean_dec(v_x_4653_);
lean_dec(v_x_4652_);
v_f_4655_ = v_x_4651_;
goto v___jp_4654_;
}
else
{
uint8_t v___x_4664_; 
lean_inc(v_deBruijnIndex_4661_);
lean_inc_ref(v_fn_4660_);
lean_dec_ref_known(v_x_4651_, 2);
v___x_4664_ = lean_nat_dec_eq(v_deBruijnIndex_4661_, v_x_4653_);
lean_dec(v_deBruijnIndex_4661_);
if (v___x_4664_ == 0)
{
lean_object* v___x_4665_; 
lean_dec_ref(v_fn_4660_);
lean_dec(v_x_4653_);
lean_dec(v_x_4652_);
v___x_4665_ = lean_box(0);
return v___x_4665_;
}
else
{
lean_object* v_one_4666_; lean_object* v_n_4667_; lean_object* v___x_4668_; 
v_one_4666_ = lean_unsigned_to_nat(1u);
v_n_4667_ = lean_nat_sub(v_x_4652_, v_one_4666_);
lean_dec(v_x_4652_);
v___x_4668_ = lean_nat_add(v_x_4653_, v_one_4666_);
lean_dec(v_x_4653_);
v_x_4651_ = v_fn_4660_;
v_x_4652_ = v_n_4667_;
v_x_4653_ = v___x_4668_;
goto _start;
}
}
}
else
{
lean_object* v_zero_4670_; uint8_t v_isZero_4671_; 
lean_dec(v_x_4653_);
v_zero_4670_ = lean_unsigned_to_nat(0u);
v_isZero_4671_ = lean_nat_dec_eq(v_x_4652_, v_zero_4670_);
lean_dec(v_x_4652_);
if (v_isZero_4671_ == 1)
{
v_f_4655_ = v_x_4651_;
goto v___jp_4654_;
}
else
{
lean_object* v___x_4672_; 
lean_dec_ref_known(v_x_4651_, 2);
v___x_4672_ = lean_box(0);
return v___x_4672_;
}
}
}
else
{
lean_object* v_zero_4673_; uint8_t v_isZero_4674_; 
lean_dec(v_x_4653_);
v_zero_4673_ = lean_unsigned_to_nat(0u);
v_isZero_4674_ = lean_nat_dec_eq(v_x_4652_, v_zero_4673_);
lean_dec(v_x_4652_);
if (v_isZero_4674_ == 1)
{
v_f_4655_ = v_x_4651_;
goto v___jp_4654_;
}
else
{
lean_object* v___x_4675_; 
lean_dec_ref(v_x_4651_);
v___x_4675_ = lean_box(0);
return v___x_4675_;
}
}
v___jp_4654_:
{
uint8_t v___x_4656_; 
v___x_4656_ = l_Lean_Expr_hasLooseBVars(v_f_4655_);
if (v___x_4656_ == 0)
{
lean_object* v___x_4657_; 
v___x_4657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4657_, 0, v_f_4655_);
return v___x_4657_;
}
else
{
lean_object* v___x_4658_; 
lean_dec_ref(v_f_4655_);
v___x_4658_ = lean_box(0);
return v___x_4658_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_etaExpandedAux(lean_object* v_x_4676_, lean_object* v_x_4677_){
_start:
{
if (lean_obj_tag(v_x_4676_) == 6)
{
lean_object* v_body_4678_; lean_object* v___x_4679_; lean_object* v___x_4680_; 
v_body_4678_ = lean_ctor_get(v_x_4676_, 2);
lean_inc_ref(v_body_4678_);
lean_dec_ref_known(v_x_4676_, 3);
v___x_4679_ = lean_unsigned_to_nat(1u);
v___x_4680_ = lean_nat_add(v_x_4677_, v___x_4679_);
lean_dec(v_x_4677_);
v_x_4676_ = v_body_4678_;
v_x_4677_ = v___x_4680_;
goto _start;
}
else
{
lean_object* v___x_4682_; lean_object* v___x_4683_; 
v___x_4682_ = lean_unsigned_to_nat(0u);
v___x_4683_ = l___private_Lean_Expr_0__Lean_Expr_etaExpandedBody(v_x_4676_, v_x_4677_, v___x_4682_);
return v___x_4683_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_etaExpanded_x3f(lean_object* v_e_4684_){
_start:
{
lean_object* v___x_4685_; lean_object* v___x_4686_; 
v___x_4685_ = lean_unsigned_to_nat(0u);
v___x_4686_ = l___private_Lean_Expr_0__Lean_Expr_etaExpandedAux(v_e_4684_, v___x_4685_);
return v___x_4686_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_etaExpandedStrict_x3f(lean_object* v_x_4687_){
_start:
{
if (lean_obj_tag(v_x_4687_) == 6)
{
lean_object* v_body_4688_; lean_object* v___x_4689_; lean_object* v___x_4690_; 
v_body_4688_ = lean_ctor_get(v_x_4687_, 2);
lean_inc_ref(v_body_4688_);
lean_dec_ref_known(v_x_4687_, 3);
v___x_4689_ = lean_unsigned_to_nat(1u);
v___x_4690_ = l___private_Lean_Expr_0__Lean_Expr_etaExpandedAux(v_body_4688_, v___x_4689_);
return v___x_4690_;
}
else
{
lean_object* v___x_4691_; 
lean_dec_ref(v_x_4687_);
v___x_4691_ = lean_box(0);
return v___x_4691_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getOptParamDefault_x3f(lean_object* v_e_4695_){
_start:
{
lean_object* v___x_4696_; lean_object* v___x_4697_; uint8_t v___x_4698_; 
v___x_4696_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4697_ = lean_unsigned_to_nat(2u);
v___x_4698_ = l_Lean_Expr_isAppOfArity(v_e_4695_, v___x_4696_, v___x_4697_);
if (v___x_4698_ == 0)
{
lean_object* v___x_4699_; 
v___x_4699_ = lean_box(0);
return v___x_4699_;
}
else
{
lean_object* v___x_4700_; lean_object* v___x_4701_; 
v___x_4700_ = l_Lean_Expr_appArg_x21(v_e_4695_);
v___x_4701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4701_, 0, v___x_4700_);
return v___x_4701_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getOptParamDefault_x3f___boxed(lean_object* v_e_4702_){
_start:
{
lean_object* v_res_4703_; 
v_res_4703_ = l_Lean_Expr_getOptParamDefault_x3f(v_e_4702_);
lean_dec_ref(v_e_4702_);
return v_res_4703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAutoParamTactic_x3f(lean_object* v_e_4707_){
_start:
{
lean_object* v___x_4708_; lean_object* v___x_4709_; uint8_t v___x_4710_; 
v___x_4708_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4709_ = lean_unsigned_to_nat(2u);
v___x_4710_ = l_Lean_Expr_isAppOfArity(v_e_4707_, v___x_4708_, v___x_4709_);
if (v___x_4710_ == 0)
{
lean_object* v___x_4711_; 
v___x_4711_ = lean_box(0);
return v___x_4711_;
}
else
{
lean_object* v___x_4712_; lean_object* v___x_4713_; 
v___x_4712_ = l_Lean_Expr_appArg_x21(v_e_4707_);
v___x_4713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4713_, 0, v___x_4712_);
return v___x_4713_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getAutoParamTactic_x3f___boxed(lean_object* v_e_4714_){
_start:
{
lean_object* v_res_4715_; 
v_res_4715_ = l_Lean_Expr_getAutoParamTactic_x3f(v_e_4714_);
lean_dec_ref(v_e_4714_);
return v_res_4715_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isOutParam(lean_object* v_e_4719_){
_start:
{
lean_object* v___x_4720_; lean_object* v___x_4721_; uint8_t v___x_4722_; 
v___x_4720_ = ((lean_object*)(l_Lean_Expr_isOutParam___closed__1));
v___x_4721_ = lean_unsigned_to_nat(1u);
v___x_4722_ = l_Lean_Expr_isAppOfArity(v_e_4719_, v___x_4720_, v___x_4721_);
return v___x_4722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isOutParam___boxed(lean_object* v_e_4723_){
_start:
{
uint8_t v_res_4724_; lean_object* v_r_4725_; 
v_res_4724_ = l_Lean_Expr_isOutParam(v_e_4723_);
lean_dec_ref(v_e_4723_);
v_r_4725_ = lean_box(v_res_4724_);
return v_r_4725_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isSemiOutParam(lean_object* v_e_4729_){
_start:
{
lean_object* v___x_4730_; lean_object* v___x_4731_; uint8_t v___x_4732_; 
v___x_4730_ = ((lean_object*)(l_Lean_Expr_isSemiOutParam___closed__1));
v___x_4731_ = lean_unsigned_to_nat(1u);
v___x_4732_ = l_Lean_Expr_isAppOfArity(v_e_4729_, v___x_4730_, v___x_4731_);
return v___x_4732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isSemiOutParam___boxed(lean_object* v_e_4733_){
_start:
{
uint8_t v_res_4734_; lean_object* v_r_4735_; 
v_res_4734_ = l_Lean_Expr_isSemiOutParam(v_e_4733_);
lean_dec_ref(v_e_4733_);
v_r_4735_ = lean_box(v_res_4734_);
return v_r_4735_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isOptParam(lean_object* v_e_4736_){
_start:
{
lean_object* v___x_4737_; lean_object* v___x_4738_; uint8_t v___x_4739_; 
v___x_4737_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4738_ = lean_unsigned_to_nat(2u);
v___x_4739_ = l_Lean_Expr_isAppOfArity(v_e_4736_, v___x_4737_, v___x_4738_);
return v___x_4739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isOptParam___boxed(lean_object* v_e_4740_){
_start:
{
uint8_t v_res_4741_; lean_object* v_r_4742_; 
v_res_4741_ = l_Lean_Expr_isOptParam(v_e_4740_);
lean_dec_ref(v_e_4740_);
v_r_4742_ = lean_box(v_res_4741_);
return v_r_4742_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAutoParam(lean_object* v_e_4743_){
_start:
{
lean_object* v___x_4744_; lean_object* v___x_4745_; uint8_t v___x_4746_; 
v___x_4744_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4745_ = lean_unsigned_to_nat(2u);
v___x_4746_ = l_Lean_Expr_isAppOfArity(v_e_4743_, v___x_4744_, v___x_4745_);
return v___x_4746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAutoParam___boxed(lean_object* v_e_4747_){
_start:
{
uint8_t v_res_4748_; lean_object* v_r_4749_; 
v_res_4748_ = l_Lean_Expr_isAutoParam(v_e_4747_);
lean_dec_ref(v_e_4747_);
v_r_4749_ = lean_box(v_res_4748_);
return v_r_4749_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isTypeAnnotation(lean_object* v_e_4750_){
_start:
{
lean_object* v___x_4751_; 
v___x_4751_ = l_Lean_Expr_getAppFn(v_e_4750_);
if (lean_obj_tag(v___x_4751_) == 4)
{
lean_object* v_declName_4752_; lean_object* v___x_4753_; uint8_t v___x_4754_; 
v_declName_4752_ = lean_ctor_get(v___x_4751_, 0);
lean_inc(v_declName_4752_);
lean_dec_ref_known(v___x_4751_, 2);
v___x_4753_ = ((lean_object*)(l_Lean_Expr_isOutParam___closed__1));
v___x_4754_ = lean_name_eq(v_declName_4752_, v___x_4753_);
if (v___x_4754_ == 0)
{
lean_object* v___x_4755_; uint8_t v___x_4756_; 
v___x_4755_ = ((lean_object*)(l_Lean_Expr_isSemiOutParam___closed__1));
v___x_4756_ = lean_name_eq(v_declName_4752_, v___x_4755_);
if (v___x_4756_ == 0)
{
lean_object* v___x_4757_; uint8_t v___x_4758_; 
v___x_4757_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4758_ = lean_name_eq(v_declName_4752_, v___x_4757_);
if (v___x_4758_ == 0)
{
lean_object* v___x_4759_; uint8_t v___x_4760_; 
v___x_4759_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4760_ = lean_name_eq(v_declName_4752_, v___x_4759_);
lean_dec(v_declName_4752_);
return v___x_4760_;
}
else
{
lean_dec(v_declName_4752_);
return v___x_4758_;
}
}
else
{
lean_dec(v_declName_4752_);
return v___x_4756_;
}
}
else
{
lean_dec(v_declName_4752_);
return v___x_4754_;
}
}
else
{
uint8_t v___x_4761_; 
lean_dec_ref(v___x_4751_);
v___x_4761_ = 0;
return v___x_4761_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isTypeAnnotation___boxed(lean_object* v_e_4762_){
_start:
{
uint8_t v_res_4763_; lean_object* v_r_4764_; 
v_res_4763_ = l_Lean_Expr_isTypeAnnotation(v_e_4762_);
lean_dec_ref(v_e_4762_);
v_r_4764_ = lean_box(v_res_4763_);
return v_r_4764_;
}
}
LEAN_EXPORT lean_object* lean_expr_consume_type_annotations(lean_object* v_e_4765_){
_start:
{
if (lean_obj_tag(v_e_4765_) == 5)
{
lean_object* v_fn_4766_; 
v_fn_4766_ = lean_ctor_get(v_e_4765_, 0);
switch(lean_obj_tag(v_fn_4766_))
{
case 4:
{
lean_object* v_arg_4767_; lean_object* v_declName_4768_; lean_object* v___x_4769_; uint8_t v___x_4770_; 
v_arg_4767_ = lean_ctor_get(v_e_4765_, 1);
v_declName_4768_ = lean_ctor_get(v_fn_4766_, 0);
v___x_4769_ = ((lean_object*)(l_Lean_Expr_isOutParam___closed__1));
v___x_4770_ = lean_name_eq(v_declName_4768_, v___x_4769_);
if (v___x_4770_ == 0)
{
lean_object* v___x_4771_; uint8_t v___x_4772_; 
v___x_4771_ = ((lean_object*)(l_Lean_Expr_isSemiOutParam___closed__1));
v___x_4772_ = lean_name_eq(v_declName_4768_, v___x_4771_);
if (v___x_4772_ == 0)
{
return v_e_4765_;
}
else
{
lean_inc_ref(v_arg_4767_);
lean_dec_ref_known(v_e_4765_, 2);
v_e_4765_ = v_arg_4767_;
goto _start;
}
}
else
{
lean_inc_ref(v_arg_4767_);
lean_dec_ref_known(v_e_4765_, 2);
v_e_4765_ = v_arg_4767_;
goto _start;
}
}
case 5:
{
lean_object* v_fn_4775_; 
v_fn_4775_ = lean_ctor_get(v_fn_4766_, 0);
if (lean_obj_tag(v_fn_4775_) == 4)
{
lean_object* v_arg_4776_; lean_object* v_declName_4777_; lean_object* v___x_4778_; uint8_t v___x_4779_; 
v_arg_4776_ = lean_ctor_get(v_fn_4766_, 1);
v_declName_4777_ = lean_ctor_get(v_fn_4775_, 0);
v___x_4778_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4779_ = lean_name_eq(v_declName_4777_, v___x_4778_);
if (v___x_4779_ == 0)
{
lean_object* v___x_4780_; uint8_t v___x_4781_; 
v___x_4780_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4781_ = lean_name_eq(v_declName_4777_, v___x_4780_);
if (v___x_4781_ == 0)
{
return v_e_4765_;
}
else
{
lean_inc_ref(v_arg_4776_);
lean_dec_ref_known(v_e_4765_, 2);
v_e_4765_ = v_arg_4776_;
goto _start;
}
}
else
{
lean_inc_ref(v_arg_4776_);
lean_dec_ref_known(v_e_4765_, 2);
v_e_4765_ = v_arg_4776_;
goto _start;
}
}
else
{
return v_e_4765_;
}
}
default: 
{
return v_e_4765_;
}
}
}
else
{
return v_e_4765_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_cleanupAnnotations(lean_object* v_e_4784_){
_start:
{
switch(lean_obj_tag(v_e_4784_))
{
case 5:
{
lean_object* v_fn_4785_; 
v_fn_4785_ = lean_ctor_get(v_e_4784_, 0);
switch(lean_obj_tag(v_fn_4785_))
{
case 4:
{
lean_object* v_arg_4786_; lean_object* v_declName_4787_; lean_object* v___x_4788_; uint8_t v___x_4789_; 
v_arg_4786_ = lean_ctor_get(v_e_4784_, 1);
v_declName_4787_ = lean_ctor_get(v_fn_4785_, 0);
v___x_4788_ = ((lean_object*)(l_Lean_Expr_isOutParam___closed__1));
v___x_4789_ = lean_name_eq(v_declName_4787_, v___x_4788_);
if (v___x_4789_ == 0)
{
lean_object* v___x_4790_; uint8_t v___x_4791_; 
v___x_4790_ = ((lean_object*)(l_Lean_Expr_isSemiOutParam___closed__1));
v___x_4791_ = lean_name_eq(v_declName_4787_, v___x_4790_);
if (v___x_4791_ == 0)
{
lean_inc_ref(v_e_4784_);
return v_e_4784_;
}
else
{
v_e_4784_ = v_arg_4786_;
goto _start;
}
}
else
{
v_e_4784_ = v_arg_4786_;
goto _start;
}
}
case 5:
{
lean_object* v_fn_4794_; 
v_fn_4794_ = lean_ctor_get(v_fn_4785_, 0);
if (lean_obj_tag(v_fn_4794_) == 4)
{
lean_object* v_arg_4795_; lean_object* v_declName_4796_; lean_object* v___x_4797_; uint8_t v___x_4798_; 
v_arg_4795_ = lean_ctor_get(v_fn_4785_, 1);
v_declName_4796_ = lean_ctor_get(v_fn_4794_, 0);
v___x_4797_ = ((lean_object*)(l_Lean_Expr_getOptParamDefault_x3f___closed__1));
v___x_4798_ = lean_name_eq(v_declName_4796_, v___x_4797_);
if (v___x_4798_ == 0)
{
lean_object* v___x_4799_; uint8_t v___x_4800_; 
v___x_4799_ = ((lean_object*)(l_Lean_Expr_getAutoParamTactic_x3f___closed__1));
v___x_4800_ = lean_name_eq(v_declName_4796_, v___x_4799_);
if (v___x_4800_ == 0)
{
lean_inc_ref(v_e_4784_);
return v_e_4784_;
}
else
{
v_e_4784_ = v_arg_4795_;
goto _start;
}
}
else
{
v_e_4784_ = v_arg_4795_;
goto _start;
}
}
else
{
lean_inc_ref(v_e_4784_);
return v_e_4784_;
}
}
default: 
{
lean_inc_ref(v_e_4784_);
return v_e_4784_;
}
}
}
case 10:
{
lean_object* v_expr_4803_; 
v_expr_4803_ = lean_ctor_get(v_e_4784_, 1);
v_e_4784_ = v_expr_4803_;
goto _start;
}
default: 
{
lean_inc_ref(v_e_4784_);
return v_e_4784_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_cleanupAnnotations___boxed(lean_object* v_e_4805_){
_start:
{
lean_object* v_res_4806_; 
v_res_4806_ = l_Lean_Expr_cleanupAnnotations(v_e_4805_);
lean_dec_ref(v_e_4805_);
return v_res_4806_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object* v_e_4807_){
_start:
{
lean_object* v_fn_4808_; lean_object* v___x_4809_; 
v_fn_4808_ = lean_ctor_get(v_e_4807_, 0);
v___x_4809_ = l_Lean_Expr_cleanupAnnotations(v_fn_4808_);
return v___x_4809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup___redArg___boxed(lean_object* v_e_4810_){
_start:
{
lean_object* v_res_4811_; 
v_res_4811_ = l_Lean_Expr_appFnCleanup___redArg(v_e_4810_);
lean_dec_ref(v_e_4810_);
return v_res_4811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup(lean_object* v_e_4812_, lean_object* v_h_4813_){
_start:
{
lean_object* v___x_4814_; 
v___x_4814_ = l_Lean_Expr_appFnCleanup___redArg(v_e_4812_);
return v___x_4814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_appFnCleanup___boxed(lean_object* v_e_4815_, lean_object* v_h_4816_){
_start:
{
lean_object* v_res_4817_; 
v_res_4817_ = l_Lean_Expr_appFnCleanup(v_e_4815_, v_h_4816_);
lean_dec_ref(v_e_4815_);
return v_res_4817_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isFalse(lean_object* v_e_4821_){
_start:
{
lean_object* v___x_4822_; lean_object* v___x_4823_; uint8_t v___x_4824_; 
v___x_4822_ = l_Lean_Expr_cleanupAnnotations(v_e_4821_);
v___x_4823_ = ((lean_object*)(l_Lean_Expr_isFalse___closed__1));
v___x_4824_ = l_Lean_Expr_isConstOf(v___x_4822_, v___x_4823_);
lean_dec_ref(v___x_4822_);
return v___x_4824_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isFalse___boxed(lean_object* v_e_4825_){
_start:
{
uint8_t v_res_4826_; lean_object* v_r_4827_; 
v_res_4826_ = l_Lean_Expr_isFalse(v_e_4825_);
lean_dec_ref(v_e_4825_);
v_r_4827_ = lean_box(v_res_4826_);
return v_r_4827_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isTrue(lean_object* v_e_4831_){
_start:
{
lean_object* v___x_4832_; lean_object* v___x_4833_; uint8_t v___x_4834_; 
v___x_4832_ = l_Lean_Expr_cleanupAnnotations(v_e_4831_);
v___x_4833_ = ((lean_object*)(l_Lean_Expr_isTrue___closed__1));
v___x_4834_ = l_Lean_Expr_isConstOf(v___x_4832_, v___x_4833_);
lean_dec_ref(v___x_4832_);
return v___x_4834_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isTrue___boxed(lean_object* v_e_4835_){
_start:
{
uint8_t v_res_4836_; lean_object* v_r_4837_; 
v_res_4836_ = l_Lean_Expr_isTrue(v_e_4835_);
lean_dec_ref(v_e_4835_);
v_r_4837_ = lean_box(v_res_4836_);
return v_r_4837_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isBoolFalse(lean_object* v_e_4843_){
_start:
{
lean_object* v___x_4844_; lean_object* v___x_4845_; uint8_t v___x_4846_; 
v___x_4844_ = l_Lean_Expr_cleanupAnnotations(v_e_4843_);
v___x_4845_ = ((lean_object*)(l_Lean_Expr_isBoolFalse___closed__2));
v___x_4846_ = l_Lean_Expr_isConstOf(v___x_4844_, v___x_4845_);
lean_dec_ref(v___x_4844_);
return v___x_4846_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isBoolFalse___boxed(lean_object* v_e_4847_){
_start:
{
uint8_t v_res_4848_; lean_object* v_r_4849_; 
v_res_4848_ = l_Lean_Expr_isBoolFalse(v_e_4847_);
lean_dec_ref(v_e_4847_);
v_r_4849_ = lean_box(v_res_4848_);
return v_r_4849_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isBoolTrue(lean_object* v_e_4853_){
_start:
{
lean_object* v___x_4854_; lean_object* v___x_4855_; uint8_t v___x_4856_; 
v___x_4854_ = l_Lean_Expr_cleanupAnnotations(v_e_4853_);
v___x_4855_ = ((lean_object*)(l_Lean_Expr_isBoolTrue___closed__0));
v___x_4856_ = l_Lean_Expr_isConstOf(v___x_4854_, v___x_4855_);
lean_dec_ref(v___x_4854_);
return v___x_4856_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isBoolTrue___boxed(lean_object* v_e_4857_){
_start:
{
uint8_t v_res_4858_; lean_object* v_r_4859_; 
v_res_4858_ = l_Lean_Expr_isBoolTrue(v_e_4857_);
lean_dec_ref(v_e_4857_);
v_r_4859_ = lean_box(v_res_4858_);
return v_r_4859_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getForallArity(lean_object* v_x_4860_){
_start:
{
switch(lean_obj_tag(v_x_4860_))
{
case 7:
{
lean_object* v_body_4861_; lean_object* v___x_4862_; lean_object* v___x_4863_; lean_object* v___x_4864_; 
v_body_4861_ = lean_ctor_get(v_x_4860_, 2);
lean_inc_ref(v_body_4861_);
lean_dec_ref_known(v_x_4860_, 3);
v___x_4862_ = l_Lean_Expr_getForallArity(v_body_4861_);
v___x_4863_ = lean_unsigned_to_nat(1u);
v___x_4864_ = lean_nat_add(v___x_4862_, v___x_4863_);
lean_dec(v___x_4862_);
return v___x_4864_;
}
case 10:
{
lean_object* v_expr_4865_; 
v_expr_4865_ = lean_ctor_get(v_x_4860_, 1);
lean_inc_ref(v_expr_4865_);
lean_dec_ref_known(v_x_4860_, 2);
v_x_4860_ = v_expr_4865_;
goto _start;
}
default: 
{
uint8_t v___x_4867_; uint8_t v___x_4868_; 
v___x_4867_ = 0;
v___x_4868_ = l_Lean_Expr_isHeadBetaTarget(v_x_4860_, v___x_4867_);
if (v___x_4868_ == 0)
{
lean_object* v_e_x27_4869_; uint8_t v___x_4870_; 
v_e_x27_4869_ = l_Lean_Expr_cleanupAnnotations(v_x_4860_);
v___x_4870_ = lean_expr_eqv(v_x_4860_, v_e_x27_4869_);
lean_dec_ref(v_x_4860_);
if (v___x_4870_ == 0)
{
v_x_4860_ = v_e_x27_4869_;
goto _start;
}
else
{
lean_object* v___x_4872_; 
lean_dec_ref(v_e_x27_4869_);
v___x_4872_ = lean_unsigned_to_nat(0u);
return v___x_4872_;
}
}
else
{
lean_object* v___x_4873_; 
v___x_4873_ = l_Lean_Expr_headBeta(v_x_4860_);
v_x_4860_ = v___x_4873_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_nat_x3f(lean_object* v_e_4875_){
_start:
{
lean_object* v___x_4876_; uint8_t v___x_4877_; 
v___x_4876_ = l_Lean_Expr_cleanupAnnotations(v_e_4875_);
v___x_4877_ = l_Lean_Expr_isApp(v___x_4876_);
if (v___x_4877_ == 0)
{
lean_object* v___x_4878_; 
lean_dec_ref(v___x_4876_);
v___x_4878_ = lean_box(0);
return v___x_4878_;
}
else
{
lean_object* v___x_4879_; uint8_t v___x_4880_; 
v___x_4879_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4876_);
lean_dec_ref(v___x_4876_);
v___x_4880_ = l_Lean_Expr_isApp(v___x_4879_);
if (v___x_4880_ == 0)
{
lean_object* v___x_4881_; 
lean_dec_ref(v___x_4879_);
v___x_4881_ = lean_box(0);
return v___x_4881_;
}
else
{
lean_object* v_arg_4882_; lean_object* v___x_4883_; uint8_t v___x_4884_; 
v_arg_4882_ = lean_ctor_get(v___x_4879_, 1);
lean_inc_ref(v_arg_4882_);
v___x_4883_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4879_);
lean_dec_ref(v___x_4879_);
v___x_4884_ = l_Lean_Expr_isApp(v___x_4883_);
if (v___x_4884_ == 0)
{
lean_object* v___x_4885_; 
lean_dec_ref(v___x_4883_);
lean_dec_ref(v_arg_4882_);
v___x_4885_ = lean_box(0);
return v___x_4885_;
}
else
{
lean_object* v___x_4886_; lean_object* v___x_4887_; uint8_t v___x_4888_; 
v___x_4886_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4883_);
lean_dec_ref(v___x_4883_);
v___x_4887_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__2));
v___x_4888_ = l_Lean_Expr_isConstOf(v___x_4886_, v___x_4887_);
lean_dec_ref(v___x_4886_);
if (v___x_4888_ == 0)
{
lean_object* v___x_4889_; 
lean_dec_ref(v_arg_4882_);
v___x_4889_ = lean_box(0);
return v___x_4889_;
}
else
{
if (lean_obj_tag(v_arg_4882_) == 9)
{
lean_object* v_a_4890_; 
v_a_4890_ = lean_ctor_get(v_arg_4882_, 0);
lean_inc_ref(v_a_4890_);
lean_dec_ref_known(v_arg_4882_, 1);
if (lean_obj_tag(v_a_4890_) == 0)
{
lean_object* v_val_4891_; lean_object* v___x_4893_; uint8_t v_isShared_4894_; uint8_t v_isSharedCheck_4898_; 
v_val_4891_ = lean_ctor_get(v_a_4890_, 0);
v_isSharedCheck_4898_ = !lean_is_exclusive(v_a_4890_);
if (v_isSharedCheck_4898_ == 0)
{
v___x_4893_ = v_a_4890_;
v_isShared_4894_ = v_isSharedCheck_4898_;
goto v_resetjp_4892_;
}
else
{
lean_inc(v_val_4891_);
lean_dec(v_a_4890_);
v___x_4893_ = lean_box(0);
v_isShared_4894_ = v_isSharedCheck_4898_;
goto v_resetjp_4892_;
}
v_resetjp_4892_:
{
lean_object* v___x_4896_; 
if (v_isShared_4894_ == 0)
{
lean_ctor_set_tag(v___x_4893_, 1);
v___x_4896_ = v___x_4893_;
goto v_reusejp_4895_;
}
else
{
lean_object* v_reuseFailAlloc_4897_; 
v_reuseFailAlloc_4897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4897_, 0, v_val_4891_);
v___x_4896_ = v_reuseFailAlloc_4897_;
goto v_reusejp_4895_;
}
v_reusejp_4895_:
{
return v___x_4896_;
}
}
}
else
{
lean_object* v___x_4899_; 
lean_dec_ref(v_a_4890_);
v___x_4899_ = lean_box(0);
return v___x_4899_;
}
}
else
{
lean_object* v___x_4900_; 
lean_dec_ref(v_arg_4882_);
v___x_4900_ = lean_box(0);
return v___x_4900_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_nat_x3f___boxed(lean_object* v_e_4901_){
_start:
{
lean_object* v_res_4902_; 
v_res_4902_ = l_Lean_Expr_nat_x3f(v_e_4901_);
lean_dec_ref(v_e_4901_);
return v_res_4902_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_int_x3f(lean_object* v_e_4908_){
_start:
{
lean_object* v___x_4921_; uint8_t v___x_4922_; 
v___x_4921_ = l_Lean_Expr_cleanupAnnotations(v_e_4908_);
v___x_4922_ = l_Lean_Expr_isApp(v___x_4921_);
if (v___x_4922_ == 0)
{
lean_dec_ref(v___x_4921_);
goto v___jp_4909_;
}
else
{
lean_object* v_arg_4923_; lean_object* v___x_4924_; uint8_t v___x_4925_; 
v_arg_4923_ = lean_ctor_get(v___x_4921_, 1);
lean_inc_ref(v_arg_4923_);
v___x_4924_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4921_);
lean_dec_ref(v___x_4921_);
v___x_4925_ = l_Lean_Expr_isApp(v___x_4924_);
if (v___x_4925_ == 0)
{
lean_dec_ref(v___x_4924_);
lean_dec_ref(v_arg_4923_);
goto v___jp_4909_;
}
else
{
lean_object* v___x_4926_; uint8_t v___x_4927_; 
v___x_4926_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4924_);
lean_dec_ref(v___x_4924_);
v___x_4927_ = l_Lean_Expr_isApp(v___x_4926_);
if (v___x_4927_ == 0)
{
lean_dec_ref(v___x_4926_);
lean_dec_ref(v_arg_4923_);
goto v___jp_4909_;
}
else
{
lean_object* v___x_4928_; lean_object* v___x_4929_; uint8_t v___x_4930_; 
v___x_4928_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4926_);
lean_dec_ref(v___x_4926_);
v___x_4929_ = ((lean_object*)(l_Lean_Expr_int_x3f___closed__2));
v___x_4930_ = l_Lean_Expr_isConstOf(v___x_4928_, v___x_4929_);
lean_dec_ref(v___x_4928_);
if (v___x_4930_ == 0)
{
lean_dec_ref(v_arg_4923_);
goto v___jp_4909_;
}
else
{
lean_object* v___x_4931_; 
v___x_4931_ = l_Lean_Expr_nat_x3f(v_arg_4923_);
lean_dec_ref(v_arg_4923_);
if (lean_obj_tag(v___x_4931_) == 0)
{
lean_object* v___x_4932_; 
v___x_4932_ = lean_box(0);
return v___x_4932_;
}
else
{
lean_object* v_val_4933_; lean_object* v___x_4935_; uint8_t v_isShared_4936_; uint8_t v_isSharedCheck_4945_; 
v_val_4933_ = lean_ctor_get(v___x_4931_, 0);
v_isSharedCheck_4945_ = !lean_is_exclusive(v___x_4931_);
if (v_isSharedCheck_4945_ == 0)
{
v___x_4935_ = v___x_4931_;
v_isShared_4936_ = v_isSharedCheck_4945_;
goto v_resetjp_4934_;
}
else
{
lean_inc(v_val_4933_);
lean_dec(v___x_4931_);
v___x_4935_ = lean_box(0);
v_isShared_4936_ = v_isSharedCheck_4945_;
goto v_resetjp_4934_;
}
v_resetjp_4934_:
{
lean_object* v___x_4937_; uint8_t v___x_4938_; 
v___x_4937_ = lean_unsigned_to_nat(0u);
v___x_4938_ = lean_nat_dec_eq(v_val_4933_, v___x_4937_);
if (v___x_4938_ == 0)
{
lean_object* v___x_4939_; lean_object* v___x_4940_; lean_object* v___x_4942_; 
v___x_4939_ = lean_nat_to_int(v_val_4933_);
v___x_4940_ = lean_int_neg(v___x_4939_);
lean_dec(v___x_4939_);
if (v_isShared_4936_ == 0)
{
lean_ctor_set(v___x_4935_, 0, v___x_4940_);
v___x_4942_ = v___x_4935_;
goto v_reusejp_4941_;
}
else
{
lean_object* v_reuseFailAlloc_4943_; 
v_reuseFailAlloc_4943_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4943_, 0, v___x_4940_);
v___x_4942_ = v_reuseFailAlloc_4943_;
goto v_reusejp_4941_;
}
v_reusejp_4941_:
{
return v___x_4942_;
}
}
else
{
lean_object* v___x_4944_; 
lean_del_object(v___x_4935_);
lean_dec(v_val_4933_);
v___x_4944_ = lean_box(0);
return v___x_4944_;
}
}
}
}
}
}
}
v___jp_4909_:
{
lean_object* v___x_4910_; 
v___x_4910_ = l_Lean_Expr_nat_x3f(v_e_4908_);
if (lean_obj_tag(v___x_4910_) == 0)
{
lean_object* v___x_4911_; 
v___x_4911_ = lean_box(0);
return v___x_4911_;
}
else
{
lean_object* v_val_4912_; lean_object* v___x_4914_; uint8_t v_isShared_4915_; uint8_t v_isSharedCheck_4920_; 
v_val_4912_ = lean_ctor_get(v___x_4910_, 0);
v_isSharedCheck_4920_ = !lean_is_exclusive(v___x_4910_);
if (v_isSharedCheck_4920_ == 0)
{
v___x_4914_ = v___x_4910_;
v_isShared_4915_ = v_isSharedCheck_4920_;
goto v_resetjp_4913_;
}
else
{
lean_inc(v_val_4912_);
lean_dec(v___x_4910_);
v___x_4914_ = lean_box(0);
v_isShared_4915_ = v_isSharedCheck_4920_;
goto v_resetjp_4913_;
}
v_resetjp_4913_:
{
lean_object* v___x_4916_; lean_object* v___x_4918_; 
v___x_4916_ = lean_nat_to_int(v_val_4912_);
if (v_isShared_4915_ == 0)
{
lean_ctor_set(v___x_4914_, 0, v___x_4916_);
v___x_4918_ = v___x_4914_;
goto v_reusejp_4917_;
}
else
{
lean_object* v_reuseFailAlloc_4919_; 
v_reuseFailAlloc_4919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4919_, 0, v___x_4916_);
v___x_4918_ = v_reuseFailAlloc_4919_;
goto v_reusejp_4917_;
}
v_reusejp_4917_:
{
return v___x_4918_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_int_x3f___boxed(lean_object* v_e_4946_){
_start:
{
lean_object* v_res_4947_; 
v_res_4947_ = l_Lean_Expr_int_x3f(v_e_4946_);
lean_dec_ref(v_e_4946_);
return v_res_4947_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit(lean_object* v_p_4948_, lean_object* v_e_4949_){
_start:
{
uint8_t v___x_4950_; lean_object* v_d_4952_; lean_object* v_b_4953_; 
v___x_4950_ = l_Lean_Expr_hasFVar(v_e_4949_);
if (v___x_4950_ == 0)
{
lean_dec_ref(v_e_4949_);
lean_dec_ref(v_p_4948_);
return v___x_4950_;
}
else
{
switch(lean_obj_tag(v_e_4949_))
{
case 1:
{
lean_object* v_fvarId_4956_; lean_object* v___x_4957_; uint8_t v___x_4958_; 
v_fvarId_4956_ = lean_ctor_get(v_e_4949_, 0);
lean_inc(v_fvarId_4956_);
lean_dec_ref_known(v_e_4949_, 1);
v___x_4957_ = lean_apply_1(v_p_4948_, v_fvarId_4956_);
v___x_4958_ = lean_unbox(v___x_4957_);
return v___x_4958_;
}
case 5:
{
lean_object* v_fn_4959_; lean_object* v_arg_4960_; uint8_t v___x_4961_; 
v_fn_4959_ = lean_ctor_get(v_e_4949_, 0);
lean_inc_ref(v_fn_4959_);
v_arg_4960_ = lean_ctor_get(v_e_4949_, 1);
lean_inc_ref(v_arg_4960_);
lean_dec_ref_known(v_e_4949_, 2);
lean_inc_ref(v_p_4948_);
v___x_4961_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit(v_p_4948_, v_fn_4959_);
if (v___x_4961_ == 0)
{
v_e_4949_ = v_arg_4960_;
goto _start;
}
else
{
lean_dec_ref(v_arg_4960_);
lean_dec_ref(v_p_4948_);
return v___x_4950_;
}
}
case 6:
{
lean_object* v_binderType_4963_; lean_object* v_body_4964_; 
v_binderType_4963_ = lean_ctor_get(v_e_4949_, 1);
lean_inc_ref(v_binderType_4963_);
v_body_4964_ = lean_ctor_get(v_e_4949_, 2);
lean_inc_ref(v_body_4964_);
lean_dec_ref_known(v_e_4949_, 3);
v_d_4952_ = v_binderType_4963_;
v_b_4953_ = v_body_4964_;
goto v___jp_4951_;
}
case 7:
{
lean_object* v_binderType_4965_; lean_object* v_body_4966_; 
v_binderType_4965_ = lean_ctor_get(v_e_4949_, 1);
lean_inc_ref(v_binderType_4965_);
v_body_4966_ = lean_ctor_get(v_e_4949_, 2);
lean_inc_ref(v_body_4966_);
lean_dec_ref_known(v_e_4949_, 3);
v_d_4952_ = v_binderType_4965_;
v_b_4953_ = v_body_4966_;
goto v___jp_4951_;
}
case 8:
{
lean_object* v_type_4967_; lean_object* v_value_4968_; lean_object* v_body_4969_; uint8_t v___x_4970_; 
v_type_4967_ = lean_ctor_get(v_e_4949_, 1);
lean_inc_ref(v_type_4967_);
v_value_4968_ = lean_ctor_get(v_e_4949_, 2);
lean_inc_ref(v_value_4968_);
v_body_4969_ = lean_ctor_get(v_e_4949_, 3);
lean_inc_ref(v_body_4969_);
lean_dec_ref_known(v_e_4949_, 4);
lean_inc_ref(v_p_4948_);
v___x_4970_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit(v_p_4948_, v_type_4967_);
if (v___x_4970_ == 0)
{
uint8_t v___x_4971_; 
lean_inc_ref(v_p_4948_);
v___x_4971_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit(v_p_4948_, v_value_4968_);
if (v___x_4971_ == 0)
{
v_e_4949_ = v_body_4969_;
goto _start;
}
else
{
lean_dec_ref(v_body_4969_);
lean_dec_ref(v_p_4948_);
return v___x_4950_;
}
}
else
{
lean_dec_ref(v_body_4969_);
lean_dec_ref(v_value_4968_);
lean_dec_ref(v_p_4948_);
return v___x_4950_;
}
}
case 10:
{
lean_object* v_expr_4973_; 
v_expr_4973_ = lean_ctor_get(v_e_4949_, 1);
lean_inc_ref(v_expr_4973_);
lean_dec_ref_known(v_e_4949_, 2);
v_e_4949_ = v_expr_4973_;
goto _start;
}
case 11:
{
lean_object* v_struct_4975_; 
v_struct_4975_ = lean_ctor_get(v_e_4949_, 2);
lean_inc_ref(v_struct_4975_);
lean_dec_ref_known(v_e_4949_, 3);
v_e_4949_ = v_struct_4975_;
goto _start;
}
default: 
{
uint8_t v___x_4977_; 
lean_dec_ref(v_e_4949_);
lean_dec_ref(v_p_4948_);
v___x_4977_ = 0;
return v___x_4977_;
}
}
}
v___jp_4951_:
{
uint8_t v___x_4954_; 
lean_inc_ref(v_p_4948_);
v___x_4954_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit(v_p_4948_, v_d_4952_);
if (v___x_4954_ == 0)
{
v_e_4949_ = v_b_4953_;
goto _start;
}
else
{
lean_dec_ref(v_b_4953_);
lean_dec_ref(v_p_4948_);
return v___x_4950_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___boxed(lean_object* v_p_4978_, lean_object* v_e_4979_){
_start:
{
uint8_t v_res_4980_; lean_object* v_r_4981_; 
v_res_4980_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit(v_p_4978_, v_e_4979_);
v_r_4981_ = lean_box(v_res_4980_);
return v_r_4981_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyFVar(lean_object* v_e_4982_, lean_object* v_p_4983_){
_start:
{
uint8_t v___x_4984_; 
v___x_4984_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit(v_p_4983_, v_e_4982_);
return v___x_4984_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyFVar___boxed(lean_object* v_e_4985_, lean_object* v_p_4986_){
_start:
{
uint8_t v_res_4987_; lean_object* v_r_4988_; 
v_res_4987_ = l_Lean_Expr_hasAnyFVar(v_e_4985_, v_p_4986_);
v_r_4988_ = lean_box(v_res_4987_);
return v_r_4988_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0(lean_object* v_fvarId_4989_, lean_object* v_e_4990_){
_start:
{
uint8_t v___x_4991_; lean_object* v_d_4993_; lean_object* v_b_4994_; 
v___x_4991_ = l_Lean_Expr_hasFVar(v_e_4990_);
if (v___x_4991_ == 0)
{
return v___x_4991_;
}
else
{
switch(lean_obj_tag(v_e_4990_))
{
case 1:
{
lean_object* v_fvarId_4997_; uint8_t v___x_4998_; 
v_fvarId_4997_ = lean_ctor_get(v_e_4990_, 0);
v___x_4998_ = lean_name_eq(v_fvarId_4997_, v_fvarId_4989_);
return v___x_4998_;
}
case 5:
{
lean_object* v_fn_4999_; lean_object* v_arg_5000_; uint8_t v___x_5001_; 
v_fn_4999_ = lean_ctor_get(v_e_4990_, 0);
v_arg_5000_ = lean_ctor_get(v_e_4990_, 1);
v___x_5001_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_4989_, v_fn_4999_);
if (v___x_5001_ == 0)
{
v_e_4990_ = v_arg_5000_;
goto _start;
}
else
{
return v___x_4991_;
}
}
case 6:
{
lean_object* v_binderType_5003_; lean_object* v_body_5004_; 
v_binderType_5003_ = lean_ctor_get(v_e_4990_, 1);
v_body_5004_ = lean_ctor_get(v_e_4990_, 2);
v_d_4993_ = v_binderType_5003_;
v_b_4994_ = v_body_5004_;
goto v___jp_4992_;
}
case 7:
{
lean_object* v_binderType_5005_; lean_object* v_body_5006_; 
v_binderType_5005_ = lean_ctor_get(v_e_4990_, 1);
v_body_5006_ = lean_ctor_get(v_e_4990_, 2);
v_d_4993_ = v_binderType_5005_;
v_b_4994_ = v_body_5006_;
goto v___jp_4992_;
}
case 8:
{
lean_object* v_type_5007_; lean_object* v_value_5008_; lean_object* v_body_5009_; uint8_t v___x_5010_; 
v_type_5007_ = lean_ctor_get(v_e_4990_, 1);
v_value_5008_ = lean_ctor_get(v_e_4990_, 2);
v_body_5009_ = lean_ctor_get(v_e_4990_, 3);
v___x_5010_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_4989_, v_type_5007_);
if (v___x_5010_ == 0)
{
uint8_t v___x_5011_; 
v___x_5011_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_4989_, v_value_5008_);
if (v___x_5011_ == 0)
{
v_e_4990_ = v_body_5009_;
goto _start;
}
else
{
return v___x_4991_;
}
}
else
{
return v___x_4991_;
}
}
case 10:
{
lean_object* v_expr_5013_; 
v_expr_5013_ = lean_ctor_get(v_e_4990_, 1);
v_e_4990_ = v_expr_5013_;
goto _start;
}
case 11:
{
lean_object* v_struct_5015_; 
v_struct_5015_ = lean_ctor_get(v_e_4990_, 2);
v_e_4990_ = v_struct_5015_;
goto _start;
}
default: 
{
uint8_t v___x_5017_; 
v___x_5017_ = 0;
return v___x_5017_;
}
}
}
v___jp_4992_:
{
uint8_t v___x_4995_; 
v___x_4995_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_4989_, v_d_4993_);
if (v___x_4995_ == 0)
{
v_e_4990_ = v_b_4994_;
goto _start;
}
else
{
return v___x_4991_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0___boxed(lean_object* v_fvarId_5018_, lean_object* v_e_5019_){
_start:
{
uint8_t v_res_5020_; lean_object* v_r_5021_; 
v_res_5020_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5018_, v_e_5019_);
lean_dec_ref(v_e_5019_);
lean_dec(v_fvarId_5018_);
v_r_5021_ = lean_box(v_res_5020_);
return v_r_5021_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_containsFVar(lean_object* v_e_5022_, lean_object* v_fvarId_5023_){
_start:
{
uint8_t v___x_5024_; 
v___x_5024_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Expr_containsFVar_spec__0(v_fvarId_5023_, v_e_5022_);
return v___x_5024_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_containsFVar___boxed(lean_object* v_e_5025_, lean_object* v_fvarId_5026_){
_start:
{
uint8_t v_res_5027_; lean_object* v_r_5028_; 
v_res_5027_ = l_Lean_Expr_containsFVar(v_e_5025_, v_fvarId_5026_);
lean_dec(v_fvarId_5026_);
lean_dec_ref(v_e_5025_);
v_r_5028_ = lean_box(v_res_5027_);
return v_r_5028_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit(lean_object* v_p_5029_, lean_object* v_e_5030_){
_start:
{
uint8_t v___x_5031_; lean_object* v_d_5033_; lean_object* v_b_5034_; 
v___x_5031_ = l_Lean_Expr_hasExprMVar(v_e_5030_);
if (v___x_5031_ == 0)
{
lean_dec_ref(v_e_5030_);
lean_dec_ref(v_p_5029_);
return v___x_5031_;
}
else
{
switch(lean_obj_tag(v_e_5030_))
{
case 2:
{
lean_object* v_mvarId_5037_; lean_object* v___x_5038_; uint8_t v___x_5039_; 
v_mvarId_5037_ = lean_ctor_get(v_e_5030_, 0);
lean_inc(v_mvarId_5037_);
lean_dec_ref_known(v_e_5030_, 1);
v___x_5038_ = lean_apply_1(v_p_5029_, v_mvarId_5037_);
v___x_5039_ = lean_unbox(v___x_5038_);
return v___x_5039_;
}
case 5:
{
lean_object* v_fn_5040_; lean_object* v_arg_5041_; uint8_t v___x_5042_; 
v_fn_5040_ = lean_ctor_get(v_e_5030_, 0);
lean_inc_ref(v_fn_5040_);
v_arg_5041_ = lean_ctor_get(v_e_5030_, 1);
lean_inc_ref(v_arg_5041_);
lean_dec_ref_known(v_e_5030_, 2);
lean_inc_ref(v_p_5029_);
v___x_5042_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit(v_p_5029_, v_fn_5040_);
if (v___x_5042_ == 0)
{
v_e_5030_ = v_arg_5041_;
goto _start;
}
else
{
lean_dec_ref(v_arg_5041_);
lean_dec_ref(v_p_5029_);
return v___x_5031_;
}
}
case 6:
{
lean_object* v_binderType_5044_; lean_object* v_body_5045_; 
v_binderType_5044_ = lean_ctor_get(v_e_5030_, 1);
lean_inc_ref(v_binderType_5044_);
v_body_5045_ = lean_ctor_get(v_e_5030_, 2);
lean_inc_ref(v_body_5045_);
lean_dec_ref_known(v_e_5030_, 3);
v_d_5033_ = v_binderType_5044_;
v_b_5034_ = v_body_5045_;
goto v___jp_5032_;
}
case 7:
{
lean_object* v_binderType_5046_; lean_object* v_body_5047_; 
v_binderType_5046_ = lean_ctor_get(v_e_5030_, 1);
lean_inc_ref(v_binderType_5046_);
v_body_5047_ = lean_ctor_get(v_e_5030_, 2);
lean_inc_ref(v_body_5047_);
lean_dec_ref_known(v_e_5030_, 3);
v_d_5033_ = v_binderType_5046_;
v_b_5034_ = v_body_5047_;
goto v___jp_5032_;
}
case 8:
{
lean_object* v_type_5048_; lean_object* v_value_5049_; lean_object* v_body_5050_; uint8_t v___x_5051_; 
v_type_5048_ = lean_ctor_get(v_e_5030_, 1);
lean_inc_ref(v_type_5048_);
v_value_5049_ = lean_ctor_get(v_e_5030_, 2);
lean_inc_ref(v_value_5049_);
v_body_5050_ = lean_ctor_get(v_e_5030_, 3);
lean_inc_ref(v_body_5050_);
lean_dec_ref_known(v_e_5030_, 4);
lean_inc_ref(v_p_5029_);
v___x_5051_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit(v_p_5029_, v_type_5048_);
if (v___x_5051_ == 0)
{
uint8_t v___x_5052_; 
lean_inc_ref(v_p_5029_);
v___x_5052_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit(v_p_5029_, v_value_5049_);
if (v___x_5052_ == 0)
{
v_e_5030_ = v_body_5050_;
goto _start;
}
else
{
lean_dec_ref(v_body_5050_);
lean_dec_ref(v_p_5029_);
return v___x_5031_;
}
}
else
{
lean_dec_ref(v_body_5050_);
lean_dec_ref(v_value_5049_);
lean_dec_ref(v_p_5029_);
return v___x_5031_;
}
}
case 10:
{
lean_object* v_expr_5054_; 
v_expr_5054_ = lean_ctor_get(v_e_5030_, 1);
lean_inc_ref(v_expr_5054_);
lean_dec_ref_known(v_e_5030_, 2);
v_e_5030_ = v_expr_5054_;
goto _start;
}
case 11:
{
lean_object* v_struct_5056_; 
v_struct_5056_ = lean_ctor_get(v_e_5030_, 2);
lean_inc_ref(v_struct_5056_);
lean_dec_ref_known(v_e_5030_, 3);
v_e_5030_ = v_struct_5056_;
goto _start;
}
default: 
{
uint8_t v___x_5058_; 
lean_dec_ref(v_e_5030_);
lean_dec_ref(v_p_5029_);
v___x_5058_ = 0;
return v___x_5058_;
}
}
}
v___jp_5032_:
{
uint8_t v___x_5035_; 
lean_inc_ref(v_p_5029_);
v___x_5035_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit(v_p_5029_, v_d_5033_);
if (v___x_5035_ == 0)
{
v_e_5030_ = v_b_5034_;
goto _start;
}
else
{
lean_dec_ref(v_b_5034_);
lean_dec_ref(v_p_5029_);
return v___x_5031_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___boxed(lean_object* v_p_5059_, lean_object* v_e_5060_){
_start:
{
uint8_t v_res_5061_; lean_object* v_r_5062_; 
v_res_5061_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit(v_p_5059_, v_e_5060_);
v_r_5062_ = lean_box(v_res_5061_);
return v_r_5062_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasAnyMVar(lean_object* v_e_5063_, lean_object* v_p_5064_){
_start:
{
uint8_t v___x_5065_; 
v___x_5065_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit(v_p_5064_, v_e_5063_);
return v___x_5065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasAnyMVar___boxed(lean_object* v_e_5066_, lean_object* v_p_5067_){
_start:
{
uint8_t v_res_5068_; lean_object* v_r_5069_; 
v_res_5068_ = l_Lean_Expr_hasAnyMVar(v_e_5066_, v_p_5067_);
v_r_5069_ = lean_box(v_res_5068_);
return v_r_5069_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0(lean_object* v_mvarId_5070_, lean_object* v_e_5071_){
_start:
{
uint8_t v___x_5072_; lean_object* v_d_5074_; lean_object* v_b_5075_; 
v___x_5072_ = l_Lean_Expr_hasExprMVar(v_e_5071_);
if (v___x_5072_ == 0)
{
return v___x_5072_;
}
else
{
switch(lean_obj_tag(v_e_5071_))
{
case 2:
{
lean_object* v_mvarId_5078_; uint8_t v___x_5079_; 
v_mvarId_5078_ = lean_ctor_get(v_e_5071_, 0);
v___x_5079_ = lean_name_eq(v_mvarId_5078_, v_mvarId_5070_);
return v___x_5079_;
}
case 5:
{
lean_object* v_fn_5080_; lean_object* v_arg_5081_; uint8_t v___x_5082_; 
v_fn_5080_ = lean_ctor_get(v_e_5071_, 0);
v_arg_5081_ = lean_ctor_get(v_e_5071_, 1);
v___x_5082_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5070_, v_fn_5080_);
if (v___x_5082_ == 0)
{
v_e_5071_ = v_arg_5081_;
goto _start;
}
else
{
return v___x_5072_;
}
}
case 6:
{
lean_object* v_binderType_5084_; lean_object* v_body_5085_; 
v_binderType_5084_ = lean_ctor_get(v_e_5071_, 1);
v_body_5085_ = lean_ctor_get(v_e_5071_, 2);
v_d_5074_ = v_binderType_5084_;
v_b_5075_ = v_body_5085_;
goto v___jp_5073_;
}
case 7:
{
lean_object* v_binderType_5086_; lean_object* v_body_5087_; 
v_binderType_5086_ = lean_ctor_get(v_e_5071_, 1);
v_body_5087_ = lean_ctor_get(v_e_5071_, 2);
v_d_5074_ = v_binderType_5086_;
v_b_5075_ = v_body_5087_;
goto v___jp_5073_;
}
case 8:
{
lean_object* v_type_5088_; lean_object* v_value_5089_; lean_object* v_body_5090_; uint8_t v___x_5091_; 
v_type_5088_ = lean_ctor_get(v_e_5071_, 1);
v_value_5089_ = lean_ctor_get(v_e_5071_, 2);
v_body_5090_ = lean_ctor_get(v_e_5071_, 3);
v___x_5091_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5070_, v_type_5088_);
if (v___x_5091_ == 0)
{
uint8_t v___x_5092_; 
v___x_5092_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5070_, v_value_5089_);
if (v___x_5092_ == 0)
{
v_e_5071_ = v_body_5090_;
goto _start;
}
else
{
return v___x_5072_;
}
}
else
{
return v___x_5072_;
}
}
case 10:
{
lean_object* v_expr_5094_; 
v_expr_5094_ = lean_ctor_get(v_e_5071_, 1);
v_e_5071_ = v_expr_5094_;
goto _start;
}
case 11:
{
lean_object* v_struct_5096_; 
v_struct_5096_ = lean_ctor_get(v_e_5071_, 2);
v_e_5071_ = v_struct_5096_;
goto _start;
}
default: 
{
uint8_t v___x_5098_; 
v___x_5098_ = 0;
return v___x_5098_;
}
}
}
v___jp_5073_:
{
uint8_t v___x_5076_; 
v___x_5076_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5070_, v_d_5074_);
if (v___x_5076_ == 0)
{
v_e_5071_ = v_b_5075_;
goto _start;
}
else
{
return v___x_5072_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0___boxed(lean_object* v_mvarId_5099_, lean_object* v_e_5100_){
_start:
{
uint8_t v_res_5101_; lean_object* v_r_5102_; 
v_res_5101_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5099_, v_e_5100_);
lean_dec_ref(v_e_5100_);
lean_dec(v_mvarId_5099_);
v_r_5102_ = lean_box(v_res_5101_);
return v_r_5102_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_containsMVar(lean_object* v_e_5103_, lean_object* v_mvarId_5104_){
_start:
{
uint8_t v___x_5105_; 
v___x_5105_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyMVar_visit___at___00Lean_Expr_containsMVar_spec__0(v_mvarId_5104_, v_e_5103_);
return v___x_5105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_containsMVar___boxed(lean_object* v_e_5106_, lean_object* v_mvarId_5107_){
_start:
{
uint8_t v_res_5108_; lean_object* v_r_5109_; 
v_res_5108_ = l_Lean_Expr_containsMVar(v_e_5106_, v_mvarId_5107_);
lean_dec(v_mvarId_5107_);
lean_dec_ref(v_e_5106_);
v_r_5109_ = lean_box(v_res_5108_);
return v_r_5109_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1(void){
_start:
{
lean_object* v___x_5111_; lean_object* v___x_5112_; lean_object* v___x_5113_; lean_object* v___x_5114_; lean_object* v___x_5115_; lean_object* v___x_5116_; 
v___x_5111_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__2));
v___x_5112_ = lean_unsigned_to_nat(18u);
v___x_5113_ = lean_unsigned_to_nat(1937u);
v___x_5114_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__0));
v___x_5115_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5116_ = l_mkPanicMessageWithDecl(v___x_5115_, v___x_5114_, v___x_5113_, v___x_5112_, v___x_5111_);
return v___x_5116_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl(lean_object* v_e_5117_, lean_object* v_newFn_5118_, lean_object* v_newArg_5119_){
_start:
{
if (lean_obj_tag(v_e_5117_) == 5)
{
lean_object* v_fn_5120_; lean_object* v_arg_5121_; size_t v___x_5122_; size_t v___x_5123_; uint8_t v___x_5124_; 
v_fn_5120_ = lean_ctor_get(v_e_5117_, 0);
v_arg_5121_ = lean_ctor_get(v_e_5117_, 1);
v___x_5122_ = lean_ptr_addr(v_fn_5120_);
v___x_5123_ = lean_ptr_addr(v_newFn_5118_);
v___x_5124_ = lean_usize_dec_eq(v___x_5122_, v___x_5123_);
if (v___x_5124_ == 0)
{
lean_object* v___x_5125_; 
v___x_5125_ = l_Lean_Expr_app___override(v_newFn_5118_, v_newArg_5119_);
return v___x_5125_;
}
else
{
size_t v___x_5126_; size_t v___x_5127_; uint8_t v___x_5128_; 
v___x_5126_ = lean_ptr_addr(v_arg_5121_);
v___x_5127_ = lean_ptr_addr(v_newArg_5119_);
v___x_5128_ = lean_usize_dec_eq(v___x_5126_, v___x_5127_);
if (v___x_5128_ == 0)
{
lean_object* v___x_5129_; 
v___x_5129_ = l_Lean_Expr_app___override(v_newFn_5118_, v_newArg_5119_);
return v___x_5129_;
}
else
{
lean_dec_ref(v_newArg_5119_);
lean_dec_ref(v_newFn_5118_);
lean_inc_ref(v_e_5117_);
return v_e_5117_;
}
}
}
else
{
lean_object* v___x_5130_; lean_object* v___x_5131_; lean_object* v___x_5132_; 
lean_dec_ref(v_newArg_5119_);
lean_dec_ref(v_newFn_5118_);
v___x_5130_ = l_Lean_instInhabitedExpr;
v___x_5131_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1, &l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___closed__1);
v___x_5132_ = l_panic___redArg(v___x_5130_, v___x_5131_);
return v___x_5132_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___boxed(lean_object* v_e_5133_, lean_object* v_newFn_5134_, lean_object* v_newArg_5135_){
_start:
{
lean_object* v_res_5136_; 
v_res_5136_ = l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl(v_e_5133_, v_newFn_5134_, v_newArg_5135_);
lean_dec_ref(v_e_5133_);
return v_res_5136_;
}
}
static lean_object* _init_l_Lean_Expr_updateFVar_x21___closed__1(void){
_start:
{
lean_object* v___x_5138_; lean_object* v___x_5139_; lean_object* v___x_5140_; lean_object* v___x_5141_; lean_object* v___x_5142_; lean_object* v___x_5143_; 
v___x_5138_ = ((lean_object*)(l_Lean_Expr_fvarId_x21___closed__1));
v___x_5139_ = lean_unsigned_to_nat(20u);
v___x_5140_ = lean_unsigned_to_nat(1948u);
v___x_5141_ = ((lean_object*)(l_Lean_Expr_updateFVar_x21___closed__0));
v___x_5142_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5143_ = l_mkPanicMessageWithDecl(v___x_5142_, v___x_5141_, v___x_5140_, v___x_5139_, v___x_5138_);
return v___x_5143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateFVar_x21(lean_object* v_e_5144_, lean_object* v_fvarIdNew_5145_){
_start:
{
if (lean_obj_tag(v_e_5144_) == 1)
{
lean_object* v_fvarId_5146_; uint8_t v___x_5147_; 
v_fvarId_5146_ = lean_ctor_get(v_e_5144_, 0);
v___x_5147_ = lean_name_eq(v_fvarId_5146_, v_fvarIdNew_5145_);
if (v___x_5147_ == 0)
{
lean_object* v___x_5148_; 
v___x_5148_ = l_Lean_Expr_fvar___override(v_fvarIdNew_5145_);
return v___x_5148_;
}
else
{
lean_dec(v_fvarIdNew_5145_);
lean_inc_ref(v_e_5144_);
return v_e_5144_;
}
}
else
{
lean_object* v___x_5149_; lean_object* v___x_5150_; lean_object* v___x_5151_; 
lean_dec(v_fvarIdNew_5145_);
v___x_5149_ = l_Lean_instInhabitedExpr;
v___x_5150_ = lean_obj_once(&l_Lean_Expr_updateFVar_x21___closed__1, &l_Lean_Expr_updateFVar_x21___closed__1_once, _init_l_Lean_Expr_updateFVar_x21___closed__1);
v___x_5151_ = l_panic___redArg(v___x_5149_, v___x_5150_);
return v___x_5151_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateFVar_x21___boxed(lean_object* v_e_5152_, lean_object* v_fvarIdNew_5153_){
_start:
{
lean_object* v_res_5154_; 
v_res_5154_ = l_Lean_Expr_updateFVar_x21(v_e_5152_, v_fvarIdNew_5153_);
lean_dec_ref(v_e_5152_);
return v_res_5154_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1(void){
_start:
{
lean_object* v___x_5156_; lean_object* v___x_5157_; lean_object* v___x_5158_; lean_object* v___x_5159_; lean_object* v___x_5160_; lean_object* v___x_5161_; 
v___x_5156_ = ((lean_object*)(l_Lean_Expr_constName_x21___closed__1));
v___x_5157_ = lean_unsigned_to_nat(18u);
v___x_5158_ = lean_unsigned_to_nat(1953u);
v___x_5159_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__0));
v___x_5160_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5161_ = l_mkPanicMessageWithDecl(v___x_5160_, v___x_5159_, v___x_5158_, v___x_5157_, v___x_5156_);
return v___x_5161_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl(lean_object* v_e_5162_, lean_object* v_newLevels_5163_){
_start:
{
if (lean_obj_tag(v_e_5162_) == 4)
{
lean_object* v_declName_5164_; lean_object* v_us_5165_; uint8_t v___x_5166_; 
v_declName_5164_ = lean_ctor_get(v_e_5162_, 0);
v_us_5165_ = lean_ctor_get(v_e_5162_, 1);
v___x_5166_ = l_ptrEqList___redArg(v_us_5165_, v_newLevels_5163_);
if (v___x_5166_ == 0)
{
lean_object* v___x_5167_; 
lean_inc(v_declName_5164_);
lean_dec_ref_known(v_e_5162_, 2);
v___x_5167_ = l_Lean_Expr_const___override(v_declName_5164_, v_newLevels_5163_);
return v___x_5167_;
}
else
{
lean_dec(v_newLevels_5163_);
return v_e_5162_;
}
}
else
{
lean_object* v___x_5168_; lean_object* v___x_5169_; lean_object* v___x_5170_; 
lean_dec(v_newLevels_5163_);
lean_dec_ref(v_e_5162_);
v___x_5168_ = l_Lean_instInhabitedExpr;
v___x_5169_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1, &l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateConst_x21Impl___closed__1);
v___x_5170_ = l_panic___redArg(v___x_5168_, v___x_5169_);
return v___x_5170_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5173_; lean_object* v___x_5174_; lean_object* v___x_5175_; lean_object* v___x_5176_; lean_object* v___x_5177_; lean_object* v___x_5178_; 
v___x_5173_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__1));
v___x_5174_ = lean_unsigned_to_nat(14u);
v___x_5175_ = lean_unsigned_to_nat(1964u);
v___x_5176_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__0));
v___x_5177_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5178_ = l_mkPanicMessageWithDecl(v___x_5177_, v___x_5176_, v___x_5175_, v___x_5174_, v___x_5173_);
return v___x_5178_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl(lean_object* v_e_5179_, lean_object* v_u_x27_5180_){
_start:
{
if (lean_obj_tag(v_e_5179_) == 3)
{
lean_object* v_u_5181_; size_t v___x_5182_; size_t v___x_5183_; uint8_t v___x_5184_; 
v_u_5181_ = lean_ctor_get(v_e_5179_, 0);
v___x_5182_ = lean_ptr_addr(v_u_5181_);
v___x_5183_ = lean_ptr_addr(v_u_x27_5180_);
v___x_5184_ = lean_usize_dec_eq(v___x_5182_, v___x_5183_);
if (v___x_5184_ == 0)
{
lean_object* v___x_5185_; 
v___x_5185_ = l_Lean_Expr_sort___override(v_u_x27_5180_);
return v___x_5185_;
}
else
{
lean_dec(v_u_x27_5180_);
lean_inc_ref(v_e_5179_);
return v_e_5179_;
}
}
else
{
lean_object* v___x_5186_; lean_object* v___x_5187_; lean_object* v___x_5188_; 
lean_dec(v_u_x27_5180_);
v___x_5186_ = l_Lean_instInhabitedExpr;
v___x_5187_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___closed__2);
v___x_5188_ = l_panic___redArg(v___x_5186_, v___x_5187_);
return v___x_5188_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl___boxed(lean_object* v_e_5189_, lean_object* v_u_x27_5190_){
_start:
{
lean_object* v_res_5191_; 
v_res_5191_ = l___private_Lean_Expr_0__Lean_Expr_updateSort_x21Impl(v_e_5189_, v_u_x27_5190_);
lean_dec_ref(v_e_5189_);
return v_res_5191_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5194_; lean_object* v___x_5195_; lean_object* v___x_5196_; lean_object* v___x_5197_; lean_object* v___x_5198_; lean_object* v___x_5199_; 
v___x_5194_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__1));
v___x_5195_ = lean_unsigned_to_nat(17u);
v___x_5196_ = lean_unsigned_to_nat(1975u);
v___x_5197_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__0));
v___x_5198_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5199_ = l_mkPanicMessageWithDecl(v___x_5198_, v___x_5197_, v___x_5196_, v___x_5195_, v___x_5194_);
return v___x_5199_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl(lean_object* v_e_5200_, lean_object* v_newExpr_5201_){
_start:
{
if (lean_obj_tag(v_e_5200_) == 10)
{
lean_object* v_data_5202_; lean_object* v_expr_5203_; size_t v___x_5204_; size_t v___x_5205_; uint8_t v___x_5206_; 
v_data_5202_ = lean_ctor_get(v_e_5200_, 0);
v_expr_5203_ = lean_ctor_get(v_e_5200_, 1);
v___x_5204_ = lean_ptr_addr(v_expr_5203_);
v___x_5205_ = lean_ptr_addr(v_newExpr_5201_);
v___x_5206_ = lean_usize_dec_eq(v___x_5204_, v___x_5205_);
if (v___x_5206_ == 0)
{
lean_object* v___x_5207_; 
lean_inc(v_data_5202_);
lean_dec_ref_known(v_e_5200_, 2);
v___x_5207_ = l_Lean_Expr_mdata___override(v_data_5202_, v_newExpr_5201_);
return v___x_5207_;
}
else
{
lean_dec_ref(v_newExpr_5201_);
return v_e_5200_;
}
}
else
{
lean_object* v___x_5208_; lean_object* v___x_5209_; lean_object* v___x_5210_; 
lean_dec_ref(v_newExpr_5201_);
lean_dec_ref(v_e_5200_);
v___x_5208_ = l_Lean_instInhabitedExpr;
v___x_5209_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl___closed__2);
v___x_5210_ = l_panic___redArg(v___x_5208_, v___x_5209_);
return v___x_5210_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5213_; lean_object* v___x_5214_; lean_object* v___x_5215_; lean_object* v___x_5216_; lean_object* v___x_5217_; lean_object* v___x_5218_; 
v___x_5213_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__1));
v___x_5214_ = lean_unsigned_to_nat(18u);
v___x_5215_ = lean_unsigned_to_nat(1986u);
v___x_5216_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__0));
v___x_5217_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5218_ = l_mkPanicMessageWithDecl(v___x_5217_, v___x_5216_, v___x_5215_, v___x_5214_, v___x_5213_);
return v___x_5218_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl(lean_object* v_e_5219_, lean_object* v_newExpr_5220_){
_start:
{
if (lean_obj_tag(v_e_5219_) == 11)
{
lean_object* v_typeName_5221_; lean_object* v_idx_5222_; lean_object* v_struct_5223_; size_t v___x_5224_; size_t v___x_5225_; uint8_t v___x_5226_; 
v_typeName_5221_ = lean_ctor_get(v_e_5219_, 0);
v_idx_5222_ = lean_ctor_get(v_e_5219_, 1);
v_struct_5223_ = lean_ctor_get(v_e_5219_, 2);
v___x_5224_ = lean_ptr_addr(v_struct_5223_);
v___x_5225_ = lean_ptr_addr(v_newExpr_5220_);
v___x_5226_ = lean_usize_dec_eq(v___x_5224_, v___x_5225_);
if (v___x_5226_ == 0)
{
lean_object* v___x_5227_; 
lean_inc(v_idx_5222_);
lean_inc(v_typeName_5221_);
lean_dec_ref_known(v_e_5219_, 3);
v___x_5227_ = l_Lean_Expr_proj___override(v_typeName_5221_, v_idx_5222_, v_newExpr_5220_);
return v___x_5227_;
}
else
{
lean_dec_ref(v_newExpr_5220_);
return v_e_5219_;
}
}
else
{
lean_object* v___x_5228_; lean_object* v___x_5229_; lean_object* v___x_5230_; 
lean_dec_ref(v_newExpr_5220_);
lean_dec_ref(v_e_5219_);
v___x_5228_ = l_Lean_instInhabitedExpr;
v___x_5229_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl___closed__2);
v___x_5230_ = l_panic___redArg(v___x_5228_, v___x_5229_);
return v___x_5230_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5233_; lean_object* v___x_5234_; lean_object* v___x_5235_; lean_object* v___x_5236_; lean_object* v___x_5237_; lean_object* v___x_5238_; 
v___x_5233_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__1));
v___x_5234_ = lean_unsigned_to_nat(23u);
v___x_5235_ = lean_unsigned_to_nat(2001u);
v___x_5236_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__0));
v___x_5237_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5238_ = l_mkPanicMessageWithDecl(v___x_5237_, v___x_5236_, v___x_5235_, v___x_5234_, v___x_5233_);
return v___x_5238_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl(lean_object* v_e_5239_, uint8_t v_newBinfo_5240_, lean_object* v_newDomain_5241_, lean_object* v_newBody_5242_){
_start:
{
if (lean_obj_tag(v_e_5239_) == 7)
{
lean_object* v_binderName_5243_; lean_object* v_binderType_5244_; lean_object* v_body_5245_; uint8_t v_binderInfo_5246_; size_t v___x_5247_; size_t v___x_5248_; uint8_t v___x_5249_; 
v_binderName_5243_ = lean_ctor_get(v_e_5239_, 0);
v_binderType_5244_ = lean_ctor_get(v_e_5239_, 1);
v_body_5245_ = lean_ctor_get(v_e_5239_, 2);
v_binderInfo_5246_ = lean_ctor_get_uint8(v_e_5239_, sizeof(void*)*3 + 8);
v___x_5247_ = lean_ptr_addr(v_binderType_5244_);
v___x_5248_ = lean_ptr_addr(v_newDomain_5241_);
v___x_5249_ = lean_usize_dec_eq(v___x_5247_, v___x_5248_);
if (v___x_5249_ == 0)
{
lean_object* v___x_5250_; 
lean_inc(v_binderName_5243_);
lean_dec_ref_known(v_e_5239_, 3);
v___x_5250_ = l_Lean_Expr_forallE___override(v_binderName_5243_, v_newDomain_5241_, v_newBody_5242_, v_newBinfo_5240_);
return v___x_5250_;
}
else
{
size_t v___x_5251_; size_t v___x_5252_; uint8_t v___x_5253_; 
v___x_5251_ = lean_ptr_addr(v_body_5245_);
v___x_5252_ = lean_ptr_addr(v_newBody_5242_);
v___x_5253_ = lean_usize_dec_eq(v___x_5251_, v___x_5252_);
if (v___x_5253_ == 0)
{
lean_object* v___x_5254_; 
lean_inc(v_binderName_5243_);
lean_dec_ref_known(v_e_5239_, 3);
v___x_5254_ = l_Lean_Expr_forallE___override(v_binderName_5243_, v_newDomain_5241_, v_newBody_5242_, v_newBinfo_5240_);
return v___x_5254_;
}
else
{
uint8_t v___x_5255_; 
v___x_5255_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5246_, v_newBinfo_5240_);
if (v___x_5255_ == 0)
{
lean_object* v___x_5256_; 
lean_inc(v_binderName_5243_);
lean_dec_ref_known(v_e_5239_, 3);
v___x_5256_ = l_Lean_Expr_forallE___override(v_binderName_5243_, v_newDomain_5241_, v_newBody_5242_, v_newBinfo_5240_);
return v___x_5256_;
}
else
{
lean_dec_ref(v_newBody_5242_);
lean_dec_ref(v_newDomain_5241_);
return v_e_5239_;
}
}
}
}
else
{
lean_object* v___x_5257_; lean_object* v___x_5258_; lean_object* v___x_5259_; 
lean_dec_ref(v_newBody_5242_);
lean_dec_ref(v_newDomain_5241_);
lean_dec_ref(v_e_5239_);
v___x_5257_ = l_Lean_instInhabitedExpr;
v___x_5258_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__2);
v___x_5259_ = l_panic___redArg(v___x_5257_, v___x_5258_);
return v___x_5259_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___boxed(lean_object* v_e_5260_, lean_object* v_newBinfo_5261_, lean_object* v_newDomain_5262_, lean_object* v_newBody_5263_){
_start:
{
uint8_t v_newBinfo_boxed_5264_; lean_object* v_res_5265_; 
v_newBinfo_boxed_5264_ = lean_unbox(v_newBinfo_5261_);
v_res_5265_ = l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl(v_e_5260_, v_newBinfo_boxed_5264_, v_newDomain_5262_, v_newBody_5263_);
return v_res_5265_;
}
}
static lean_object* _init_l_Lean_Expr_updateForallE_x21___closed__1(void){
_start:
{
lean_object* v___x_5267_; lean_object* v___x_5268_; lean_object* v___x_5269_; lean_object* v___x_5270_; lean_object* v___x_5271_; lean_object* v___x_5272_; 
v___x_5267_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateForall_x21Impl___closed__1));
v___x_5268_ = lean_unsigned_to_nat(24u);
v___x_5269_ = lean_unsigned_to_nat(2012u);
v___x_5270_ = ((lean_object*)(l_Lean_Expr_updateForallE_x21___closed__0));
v___x_5271_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5272_ = l_mkPanicMessageWithDecl(v___x_5271_, v___x_5270_, v___x_5269_, v___x_5268_, v___x_5267_);
return v___x_5272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallE_x21(lean_object* v_e_5273_, lean_object* v_newDomain_5274_, lean_object* v_newBody_5275_){
_start:
{
if (lean_obj_tag(v_e_5273_) == 7)
{
lean_object* v_binderName_5276_; lean_object* v_binderType_5277_; lean_object* v_body_5278_; uint8_t v_binderInfo_5279_; size_t v___x_5280_; size_t v___x_5281_; uint8_t v___x_5282_; 
v_binderName_5276_ = lean_ctor_get(v_e_5273_, 0);
v_binderType_5277_ = lean_ctor_get(v_e_5273_, 1);
v_body_5278_ = lean_ctor_get(v_e_5273_, 2);
v_binderInfo_5279_ = lean_ctor_get_uint8(v_e_5273_, sizeof(void*)*3 + 8);
v___x_5280_ = lean_ptr_addr(v_binderType_5277_);
v___x_5281_ = lean_ptr_addr(v_newDomain_5274_);
v___x_5282_ = lean_usize_dec_eq(v___x_5280_, v___x_5281_);
if (v___x_5282_ == 0)
{
lean_object* v___x_5283_; 
lean_inc(v_binderName_5276_);
lean_dec_ref_known(v_e_5273_, 3);
v___x_5283_ = l_Lean_Expr_forallE___override(v_binderName_5276_, v_newDomain_5274_, v_newBody_5275_, v_binderInfo_5279_);
return v___x_5283_;
}
else
{
size_t v___x_5284_; size_t v___x_5285_; uint8_t v___x_5286_; 
v___x_5284_ = lean_ptr_addr(v_body_5278_);
v___x_5285_ = lean_ptr_addr(v_newBody_5275_);
v___x_5286_ = lean_usize_dec_eq(v___x_5284_, v___x_5285_);
if (v___x_5286_ == 0)
{
lean_object* v___x_5287_; 
lean_inc(v_binderName_5276_);
lean_dec_ref_known(v_e_5273_, 3);
v___x_5287_ = l_Lean_Expr_forallE___override(v_binderName_5276_, v_newDomain_5274_, v_newBody_5275_, v_binderInfo_5279_);
return v___x_5287_;
}
else
{
uint8_t v___x_5288_; 
v___x_5288_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5279_, v_binderInfo_5279_);
if (v___x_5288_ == 0)
{
lean_object* v___x_5289_; 
lean_inc(v_binderName_5276_);
lean_dec_ref_known(v_e_5273_, 3);
v___x_5289_ = l_Lean_Expr_forallE___override(v_binderName_5276_, v_newDomain_5274_, v_newBody_5275_, v_binderInfo_5279_);
return v___x_5289_;
}
else
{
lean_dec_ref(v_newBody_5275_);
lean_dec_ref(v_newDomain_5274_);
return v_e_5273_;
}
}
}
}
else
{
lean_object* v___x_5290_; lean_object* v___x_5291_; lean_object* v___x_5292_; 
lean_dec_ref(v_newBody_5275_);
lean_dec_ref(v_newDomain_5274_);
lean_dec_ref(v_e_5273_);
v___x_5290_ = l_Lean_instInhabitedExpr;
v___x_5291_ = lean_obj_once(&l_Lean_Expr_updateForallE_x21___closed__1, &l_Lean_Expr_updateForallE_x21___closed__1_once, _init_l_Lean_Expr_updateForallE_x21___closed__1);
v___x_5292_ = l_panic___redArg(v___x_5290_, v___x_5291_);
return v___x_5292_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_5295_; lean_object* v___x_5296_; lean_object* v___x_5297_; lean_object* v___x_5298_; lean_object* v___x_5299_; lean_object* v___x_5300_; 
v___x_5295_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__1));
v___x_5296_ = lean_unsigned_to_nat(19u);
v___x_5297_ = lean_unsigned_to_nat(2021u);
v___x_5298_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__0));
v___x_5299_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5300_ = l_mkPanicMessageWithDecl(v___x_5299_, v___x_5298_, v___x_5297_, v___x_5296_, v___x_5295_);
return v___x_5300_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl(lean_object* v_e_5301_, uint8_t v_newBinfo_5302_, lean_object* v_newDomain_5303_, lean_object* v_newBody_5304_){
_start:
{
if (lean_obj_tag(v_e_5301_) == 6)
{
lean_object* v_binderName_5305_; lean_object* v_binderType_5306_; lean_object* v_body_5307_; uint8_t v_binderInfo_5308_; size_t v___x_5309_; size_t v___x_5310_; uint8_t v___x_5311_; 
v_binderName_5305_ = lean_ctor_get(v_e_5301_, 0);
v_binderType_5306_ = lean_ctor_get(v_e_5301_, 1);
v_body_5307_ = lean_ctor_get(v_e_5301_, 2);
v_binderInfo_5308_ = lean_ctor_get_uint8(v_e_5301_, sizeof(void*)*3 + 8);
v___x_5309_ = lean_ptr_addr(v_binderType_5306_);
v___x_5310_ = lean_ptr_addr(v_newDomain_5303_);
v___x_5311_ = lean_usize_dec_eq(v___x_5309_, v___x_5310_);
if (v___x_5311_ == 0)
{
lean_object* v___x_5312_; 
lean_inc(v_binderName_5305_);
lean_dec_ref_known(v_e_5301_, 3);
v___x_5312_ = l_Lean_Expr_lam___override(v_binderName_5305_, v_newDomain_5303_, v_newBody_5304_, v_newBinfo_5302_);
return v___x_5312_;
}
else
{
size_t v___x_5313_; size_t v___x_5314_; uint8_t v___x_5315_; 
v___x_5313_ = lean_ptr_addr(v_body_5307_);
v___x_5314_ = lean_ptr_addr(v_newBody_5304_);
v___x_5315_ = lean_usize_dec_eq(v___x_5313_, v___x_5314_);
if (v___x_5315_ == 0)
{
lean_object* v___x_5316_; 
lean_inc(v_binderName_5305_);
lean_dec_ref_known(v_e_5301_, 3);
v___x_5316_ = l_Lean_Expr_lam___override(v_binderName_5305_, v_newDomain_5303_, v_newBody_5304_, v_newBinfo_5302_);
return v___x_5316_;
}
else
{
uint8_t v___x_5317_; 
v___x_5317_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5308_, v_newBinfo_5302_);
if (v___x_5317_ == 0)
{
lean_object* v___x_5318_; 
lean_inc(v_binderName_5305_);
lean_dec_ref_known(v_e_5301_, 3);
v___x_5318_ = l_Lean_Expr_lam___override(v_binderName_5305_, v_newDomain_5303_, v_newBody_5304_, v_newBinfo_5302_);
return v___x_5318_;
}
else
{
lean_dec_ref(v_newBody_5304_);
lean_dec_ref(v_newDomain_5303_);
return v_e_5301_;
}
}
}
}
else
{
lean_object* v___x_5319_; lean_object* v___x_5320_; lean_object* v___x_5321_; 
lean_dec_ref(v_newBody_5304_);
lean_dec_ref(v_newDomain_5303_);
lean_dec_ref(v_e_5301_);
v___x_5319_ = l_Lean_instInhabitedExpr;
v___x_5320_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2, &l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__2);
v___x_5321_ = l_panic___redArg(v___x_5319_, v___x_5320_);
return v___x_5321_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___boxed(lean_object* v_e_5322_, lean_object* v_newBinfo_5323_, lean_object* v_newDomain_5324_, lean_object* v_newBody_5325_){
_start:
{
uint8_t v_newBinfo_boxed_5326_; lean_object* v_res_5327_; 
v_newBinfo_boxed_5326_ = lean_unbox(v_newBinfo_5323_);
v_res_5327_ = l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl(v_e_5322_, v_newBinfo_boxed_5326_, v_newDomain_5324_, v_newBody_5325_);
return v_res_5327_;
}
}
static lean_object* _init_l_Lean_Expr_updateLambdaE_x21___closed__1(void){
_start:
{
lean_object* v___x_5329_; lean_object* v___x_5330_; lean_object* v___x_5331_; lean_object* v___x_5332_; lean_object* v___x_5333_; lean_object* v___x_5334_; 
v___x_5329_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateLambda_x21Impl___closed__1));
v___x_5330_ = lean_unsigned_to_nat(20u);
v___x_5331_ = lean_unsigned_to_nat(2032u);
v___x_5332_ = ((lean_object*)(l_Lean_Expr_updateLambdaE_x21___closed__0));
v___x_5333_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5334_ = l_mkPanicMessageWithDecl(v___x_5333_, v___x_5332_, v___x_5331_, v___x_5330_, v___x_5329_);
return v___x_5334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateLambdaE_x21(lean_object* v_e_5335_, lean_object* v_newDomain_5336_, lean_object* v_newBody_5337_){
_start:
{
if (lean_obj_tag(v_e_5335_) == 6)
{
lean_object* v_binderName_5338_; lean_object* v_binderType_5339_; lean_object* v_body_5340_; uint8_t v_binderInfo_5341_; size_t v___x_5342_; size_t v___x_5343_; uint8_t v___x_5344_; 
v_binderName_5338_ = lean_ctor_get(v_e_5335_, 0);
v_binderType_5339_ = lean_ctor_get(v_e_5335_, 1);
v_body_5340_ = lean_ctor_get(v_e_5335_, 2);
v_binderInfo_5341_ = lean_ctor_get_uint8(v_e_5335_, sizeof(void*)*3 + 8);
v___x_5342_ = lean_ptr_addr(v_binderType_5339_);
v___x_5343_ = lean_ptr_addr(v_newDomain_5336_);
v___x_5344_ = lean_usize_dec_eq(v___x_5342_, v___x_5343_);
if (v___x_5344_ == 0)
{
lean_object* v___x_5345_; 
lean_inc(v_binderName_5338_);
lean_dec_ref_known(v_e_5335_, 3);
v___x_5345_ = l_Lean_Expr_lam___override(v_binderName_5338_, v_newDomain_5336_, v_newBody_5337_, v_binderInfo_5341_);
return v___x_5345_;
}
else
{
size_t v___x_5346_; size_t v___x_5347_; uint8_t v___x_5348_; 
v___x_5346_ = lean_ptr_addr(v_body_5340_);
v___x_5347_ = lean_ptr_addr(v_newBody_5337_);
v___x_5348_ = lean_usize_dec_eq(v___x_5346_, v___x_5347_);
if (v___x_5348_ == 0)
{
lean_object* v___x_5349_; 
lean_inc(v_binderName_5338_);
lean_dec_ref_known(v_e_5335_, 3);
v___x_5349_ = l_Lean_Expr_lam___override(v_binderName_5338_, v_newDomain_5336_, v_newBody_5337_, v_binderInfo_5341_);
return v___x_5349_;
}
else
{
uint8_t v___x_5350_; 
v___x_5350_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5341_, v_binderInfo_5341_);
if (v___x_5350_ == 0)
{
lean_object* v___x_5351_; 
lean_inc(v_binderName_5338_);
lean_dec_ref_known(v_e_5335_, 3);
v___x_5351_ = l_Lean_Expr_lam___override(v_binderName_5338_, v_newDomain_5336_, v_newBody_5337_, v_binderInfo_5341_);
return v___x_5351_;
}
else
{
lean_dec_ref(v_newBody_5337_);
lean_dec_ref(v_newDomain_5336_);
return v_e_5335_;
}
}
}
}
else
{
lean_object* v___x_5352_; lean_object* v___x_5353_; lean_object* v___x_5354_; 
lean_dec_ref(v_newBody_5337_);
lean_dec_ref(v_newDomain_5336_);
lean_dec_ref(v_e_5335_);
v___x_5352_ = l_Lean_instInhabitedExpr;
v___x_5353_ = lean_obj_once(&l_Lean_Expr_updateLambdaE_x21___closed__1, &l_Lean_Expr_updateLambdaE_x21___closed__1_once, _init_l_Lean_Expr_updateLambdaE_x21___closed__1);
v___x_5354_ = l_panic___redArg(v___x_5352_, v___x_5353_);
return v___x_5354_;
}
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1(void){
_start:
{
lean_object* v___x_5356_; lean_object* v___x_5357_; lean_object* v___x_5358_; lean_object* v___x_5359_; lean_object* v___x_5360_; lean_object* v___x_5361_; 
v___x_5356_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_5357_ = lean_unsigned_to_nat(22u);
v___x_5358_ = lean_unsigned_to_nat(2041u);
v___x_5359_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__0));
v___x_5360_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5361_ = l_mkPanicMessageWithDecl(v___x_5360_, v___x_5359_, v___x_5358_, v___x_5357_, v___x_5356_);
return v___x_5361_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl(lean_object* v_e_5362_, lean_object* v_newType_5363_, lean_object* v_newVal_5364_, lean_object* v_newBody_5365_, uint8_t v_newNondep_5366_){
_start:
{
if (lean_obj_tag(v_e_5362_) == 8)
{
lean_object* v_declName_5367_; lean_object* v_type_5368_; lean_object* v_value_5369_; lean_object* v_body_5370_; uint8_t v_nondep_5371_; size_t v___x_5372_; size_t v___x_5373_; uint8_t v___x_5374_; 
v_declName_5367_ = lean_ctor_get(v_e_5362_, 0);
v_type_5368_ = lean_ctor_get(v_e_5362_, 1);
v_value_5369_ = lean_ctor_get(v_e_5362_, 2);
v_body_5370_ = lean_ctor_get(v_e_5362_, 3);
v_nondep_5371_ = lean_ctor_get_uint8(v_e_5362_, sizeof(void*)*4 + 8);
v___x_5372_ = lean_ptr_addr(v_type_5368_);
v___x_5373_ = lean_ptr_addr(v_newType_5363_);
v___x_5374_ = lean_usize_dec_eq(v___x_5372_, v___x_5373_);
if (v___x_5374_ == 0)
{
lean_object* v___x_5375_; 
lean_inc(v_declName_5367_);
lean_dec_ref_known(v_e_5362_, 4);
v___x_5375_ = l_Lean_Expr_letE___override(v_declName_5367_, v_newType_5363_, v_newVal_5364_, v_newBody_5365_, v_newNondep_5366_);
return v___x_5375_;
}
else
{
size_t v___x_5376_; size_t v___x_5377_; uint8_t v___x_5378_; 
v___x_5376_ = lean_ptr_addr(v_value_5369_);
v___x_5377_ = lean_ptr_addr(v_newVal_5364_);
v___x_5378_ = lean_usize_dec_eq(v___x_5376_, v___x_5377_);
if (v___x_5378_ == 0)
{
lean_object* v___x_5379_; 
lean_inc(v_declName_5367_);
lean_dec_ref_known(v_e_5362_, 4);
v___x_5379_ = l_Lean_Expr_letE___override(v_declName_5367_, v_newType_5363_, v_newVal_5364_, v_newBody_5365_, v_newNondep_5366_);
return v___x_5379_;
}
else
{
size_t v___x_5380_; size_t v___x_5381_; uint8_t v___x_5382_; 
v___x_5380_ = lean_ptr_addr(v_body_5370_);
v___x_5381_ = lean_ptr_addr(v_newBody_5365_);
v___x_5382_ = lean_usize_dec_eq(v___x_5380_, v___x_5381_);
if (v___x_5382_ == 0)
{
lean_object* v___x_5383_; 
lean_inc(v_declName_5367_);
lean_dec_ref_known(v_e_5362_, 4);
v___x_5383_ = l_Lean_Expr_letE___override(v_declName_5367_, v_newType_5363_, v_newVal_5364_, v_newBody_5365_, v_newNondep_5366_);
return v___x_5383_;
}
else
{
if (v_newNondep_5366_ == 0)
{
if (v_nondep_5371_ == 0)
{
lean_dec_ref(v_newBody_5365_);
lean_dec_ref(v_newVal_5364_);
lean_dec_ref(v_newType_5363_);
return v_e_5362_;
}
else
{
lean_object* v___x_5384_; 
lean_inc(v_declName_5367_);
lean_dec_ref_known(v_e_5362_, 4);
v___x_5384_ = l_Lean_Expr_letE___override(v_declName_5367_, v_newType_5363_, v_newVal_5364_, v_newBody_5365_, v_newNondep_5366_);
return v___x_5384_;
}
}
else
{
if (v_nondep_5371_ == 0)
{
lean_object* v___x_5385_; 
lean_inc(v_declName_5367_);
lean_dec_ref_known(v_e_5362_, 4);
v___x_5385_ = l_Lean_Expr_letE___override(v_declName_5367_, v_newType_5363_, v_newVal_5364_, v_newBody_5365_, v_newNondep_5366_);
return v___x_5385_;
}
else
{
lean_dec_ref(v_newBody_5365_);
lean_dec_ref(v_newVal_5364_);
lean_dec_ref(v_newType_5363_);
return v_e_5362_;
}
}
}
}
}
}
else
{
lean_object* v___x_5386_; lean_object* v___x_5387_; lean_object* v___x_5388_; 
lean_dec_ref(v_newBody_5365_);
lean_dec_ref(v_newVal_5364_);
lean_dec_ref(v_newType_5363_);
lean_dec_ref(v_e_5362_);
v___x_5386_ = l_Lean_instInhabitedExpr;
v___x_5387_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1, &l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1_once, _init_l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___closed__1);
v___x_5388_ = l_panic___redArg(v___x_5386_, v___x_5387_);
return v___x_5388_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl___boxed(lean_object* v_e_5389_, lean_object* v_newType_5390_, lean_object* v_newVal_5391_, lean_object* v_newBody_5392_, lean_object* v_newNondep_5393_){
_start:
{
uint8_t v_newNondep_boxed_5394_; lean_object* v_res_5395_; 
v_newNondep_boxed_5394_ = lean_unbox(v_newNondep_5393_);
v_res_5395_ = l___private_Lean_Expr_0__Lean_Expr_updateLet_x21Impl(v_e_5389_, v_newType_5390_, v_newVal_5391_, v_newBody_5392_, v_newNondep_boxed_5394_);
return v_res_5395_;
}
}
static lean_object* _init_l_Lean_Expr_updateLetE_x21___closed__1(void){
_start:
{
lean_object* v___x_5397_; lean_object* v___x_5398_; lean_object* v___x_5399_; lean_object* v___x_5400_; lean_object* v___x_5401_; lean_object* v___x_5402_; 
v___x_5397_ = ((lean_object*)(l_Lean_Expr_letName_x21___closed__1));
v___x_5398_ = lean_unsigned_to_nat(27u);
v___x_5399_ = lean_unsigned_to_nat(2054u);
v___x_5400_ = ((lean_object*)(l_Lean_Expr_updateLetE_x21___closed__0));
v___x_5401_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_5402_ = l_mkPanicMessageWithDecl(v___x_5401_, v___x_5400_, v___x_5399_, v___x_5398_, v___x_5397_);
return v___x_5402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateLetE_x21(lean_object* v_e_5403_, lean_object* v_newType_5404_, lean_object* v_newVal_5405_, lean_object* v_newBody_5406_){
_start:
{
if (lean_obj_tag(v_e_5403_) == 8)
{
lean_object* v_declName_5407_; lean_object* v_type_5408_; lean_object* v_value_5409_; lean_object* v_body_5410_; uint8_t v_nondep_5411_; size_t v___x_5412_; size_t v___x_5413_; uint8_t v___x_5414_; 
v_declName_5407_ = lean_ctor_get(v_e_5403_, 0);
v_type_5408_ = lean_ctor_get(v_e_5403_, 1);
v_value_5409_ = lean_ctor_get(v_e_5403_, 2);
v_body_5410_ = lean_ctor_get(v_e_5403_, 3);
v_nondep_5411_ = lean_ctor_get_uint8(v_e_5403_, sizeof(void*)*4 + 8);
v___x_5412_ = lean_ptr_addr(v_type_5408_);
v___x_5413_ = lean_ptr_addr(v_newType_5404_);
v___x_5414_ = lean_usize_dec_eq(v___x_5412_, v___x_5413_);
if (v___x_5414_ == 0)
{
lean_object* v___x_5415_; 
lean_inc(v_declName_5407_);
lean_dec_ref_known(v_e_5403_, 4);
v___x_5415_ = l_Lean_Expr_letE___override(v_declName_5407_, v_newType_5404_, v_newVal_5405_, v_newBody_5406_, v_nondep_5411_);
return v___x_5415_;
}
else
{
size_t v___x_5416_; size_t v___x_5417_; uint8_t v___x_5418_; 
v___x_5416_ = lean_ptr_addr(v_value_5409_);
v___x_5417_ = lean_ptr_addr(v_newVal_5405_);
v___x_5418_ = lean_usize_dec_eq(v___x_5416_, v___x_5417_);
if (v___x_5418_ == 0)
{
lean_object* v___x_5419_; 
lean_inc(v_declName_5407_);
lean_dec_ref_known(v_e_5403_, 4);
v___x_5419_ = l_Lean_Expr_letE___override(v_declName_5407_, v_newType_5404_, v_newVal_5405_, v_newBody_5406_, v_nondep_5411_);
return v___x_5419_;
}
else
{
size_t v___x_5420_; size_t v___x_5421_; uint8_t v___x_5422_; 
v___x_5420_ = lean_ptr_addr(v_body_5410_);
v___x_5421_ = lean_ptr_addr(v_newBody_5406_);
v___x_5422_ = lean_usize_dec_eq(v___x_5420_, v___x_5421_);
if (v___x_5422_ == 0)
{
lean_object* v___x_5423_; 
lean_inc(v_declName_5407_);
lean_dec_ref_known(v_e_5403_, 4);
v___x_5423_ = l_Lean_Expr_letE___override(v_declName_5407_, v_newType_5404_, v_newVal_5405_, v_newBody_5406_, v_nondep_5411_);
return v___x_5423_;
}
else
{
lean_dec_ref(v_newBody_5406_);
lean_dec_ref(v_newVal_5405_);
lean_dec_ref(v_newType_5404_);
return v_e_5403_;
}
}
}
}
else
{
lean_object* v___x_5424_; lean_object* v___x_5425_; lean_object* v___x_5426_; 
lean_dec_ref(v_newBody_5406_);
lean_dec_ref(v_newVal_5405_);
lean_dec_ref(v_newType_5404_);
lean_dec_ref(v_e_5403_);
v___x_5424_ = l_Lean_instInhabitedExpr;
v___x_5425_ = lean_obj_once(&l_Lean_Expr_updateLetE_x21___closed__1, &l_Lean_Expr_updateLetE_x21___closed__1_once, _init_l_Lean_Expr_updateLetE_x21___closed__1);
v___x_5426_ = l_panic___redArg(v___x_5424_, v___x_5425_);
return v___x_5426_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateFn(lean_object* v_x_5427_, lean_object* v_x_5428_){
_start:
{
if (lean_obj_tag(v_x_5427_) == 5)
{
lean_object* v_fn_5429_; lean_object* v_arg_5430_; lean_object* v___x_5431_; size_t v___x_5432_; size_t v___x_5433_; uint8_t v___x_5434_; 
v_fn_5429_ = lean_ctor_get(v_x_5427_, 0);
v_arg_5430_ = lean_ctor_get(v_x_5427_, 1);
lean_inc_ref(v_fn_5429_);
v___x_5431_ = l_Lean_Expr_updateFn(v_fn_5429_, v_x_5428_);
v___x_5432_ = lean_ptr_addr(v_fn_5429_);
v___x_5433_ = lean_ptr_addr(v___x_5431_);
v___x_5434_ = lean_usize_dec_eq(v___x_5432_, v___x_5433_);
if (v___x_5434_ == 0)
{
lean_object* v___x_5435_; 
lean_inc_ref(v_arg_5430_);
lean_dec_ref_known(v_x_5427_, 2);
v___x_5435_ = l_Lean_Expr_app___override(v___x_5431_, v_arg_5430_);
return v___x_5435_;
}
else
{
size_t v___x_5436_; size_t v___x_5437_; uint8_t v___x_5438_; 
v___x_5436_ = lean_ptr_addr(v_arg_5430_);
v___x_5437_ = lean_ptr_addr(v_arg_5430_);
v___x_5438_ = lean_usize_dec_eq(v___x_5436_, v___x_5437_);
if (v___x_5438_ == 0)
{
lean_object* v___x_5439_; 
lean_inc_ref(v_arg_5430_);
lean_dec_ref_known(v_x_5427_, 2);
v___x_5439_ = l_Lean_Expr_app___override(v___x_5431_, v_arg_5430_);
return v___x_5439_;
}
else
{
lean_dec_ref(v___x_5431_);
return v_x_5427_;
}
}
}
else
{
lean_dec_ref(v_x_5427_);
lean_inc_ref(v_x_5428_);
return v_x_5428_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateFn___boxed(lean_object* v_x_5440_, lean_object* v_x_5441_){
_start:
{
lean_object* v_res_5442_; 
v_res_5442_ = l_Lean_Expr_updateFn(v_x_5440_, v_x_5441_);
lean_dec_ref(v_x_5441_);
return v_res_5442_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateAppN_go(lean_object* v_newFn_5443_, lean_object* v_newArgs_5444_, lean_object* v_a_5445_, lean_object* v_a_5446_){
_start:
{
lean_object* v_i_5448_; 
if (lean_obj_tag(v_a_5445_) == 5)
{
lean_object* v_fn_5451_; lean_object* v_arg_5452_; lean_object* v_zero_5453_; uint8_t v_isZero_5454_; 
v_fn_5451_ = lean_ctor_get(v_a_5445_, 0);
v_arg_5452_ = lean_ctor_get(v_a_5445_, 1);
v_zero_5453_ = lean_unsigned_to_nat(0u);
v_isZero_5454_ = lean_nat_dec_eq(v_a_5446_, v_zero_5453_);
if (v_isZero_5454_ == 1)
{
v_i_5448_ = v_a_5446_;
goto v___jp_5447_;
}
else
{
lean_object* v___x_5455_; lean_object* v_one_5456_; lean_object* v_n_5457_; lean_object* v___x_5458_; lean_object* v___x_5459_; size_t v___x_5460_; size_t v___x_5461_; uint8_t v___x_5462_; 
v___x_5455_ = l_Lean_instInhabitedExpr;
v_one_5456_ = lean_unsigned_to_nat(1u);
v_n_5457_ = lean_nat_sub(v_a_5446_, v_one_5456_);
v___x_5458_ = l___private_Lean_Expr_0__Lean_Expr_updateAppN_go(v_newFn_5443_, v_newArgs_5444_, v_fn_5451_, v_n_5457_);
v___x_5459_ = lean_array_get_borrowed(v___x_5455_, v_newArgs_5444_, v_n_5457_);
lean_dec(v_n_5457_);
v___x_5460_ = lean_ptr_addr(v_fn_5451_);
v___x_5461_ = lean_ptr_addr(v___x_5458_);
v___x_5462_ = lean_usize_dec_eq(v___x_5460_, v___x_5461_);
if (v___x_5462_ == 0)
{
lean_object* v___x_5463_; 
lean_inc(v___x_5459_);
v___x_5463_ = l_Lean_Expr_app___override(v___x_5458_, v___x_5459_);
return v___x_5463_;
}
else
{
size_t v___x_5464_; size_t v___x_5465_; uint8_t v___x_5466_; 
v___x_5464_ = lean_ptr_addr(v_arg_5452_);
v___x_5465_ = lean_ptr_addr(v___x_5459_);
v___x_5466_ = lean_usize_dec_eq(v___x_5464_, v___x_5465_);
if (v___x_5466_ == 0)
{
lean_object* v___x_5467_; 
lean_inc(v___x_5459_);
v___x_5467_ = l_Lean_Expr_app___override(v___x_5458_, v___x_5459_);
return v___x_5467_;
}
else
{
lean_dec_ref(v___x_5458_);
lean_inc_ref(v_a_5445_);
return v_a_5445_;
}
}
}
}
else
{
v_i_5448_ = v_a_5446_;
goto v___jp_5447_;
}
v___jp_5447_:
{
lean_object* v___x_5449_; lean_object* v___x_5450_; 
v___x_5449_ = lean_unsigned_to_nat(0u);
v___x_5450_ = l___private_Lean_Expr_0__Lean_mkAppRangeAux(v_i_5448_, v_newArgs_5444_, v___x_5449_, v_newFn_5443_);
return v___x_5450_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_updateAppN_go___boxed(lean_object* v_newFn_5468_, lean_object* v_newArgs_5469_, lean_object* v_a_5470_, lean_object* v_a_5471_){
_start:
{
lean_object* v_res_5472_; 
v_res_5472_ = l___private_Lean_Expr_0__Lean_Expr_updateAppN_go(v_newFn_5468_, v_newArgs_5469_, v_a_5470_, v_a_5471_);
lean_dec(v_a_5471_);
lean_dec_ref(v_a_5470_);
lean_dec_ref(v_newArgs_5469_);
return v_res_5472_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateAppN(lean_object* v_e_5473_, lean_object* v_newFn_5474_, lean_object* v_newArgs_5475_){
_start:
{
lean_object* v___x_5476_; lean_object* v___x_5477_; 
v___x_5476_ = lean_array_get_size(v_newArgs_5475_);
v___x_5477_ = l___private_Lean_Expr_0__Lean_Expr_updateAppN_go(v_newFn_5474_, v_newArgs_5475_, v_e_5473_, v___x_5476_);
return v___x_5477_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateAppN___boxed(lean_object* v_e_5478_, lean_object* v_newFn_5479_, lean_object* v_newArgs_5480_){
_start:
{
lean_object* v_res_5481_; 
v_res_5481_ = l_Lean_Expr_updateAppN(v_e_5478_, v_newFn_5479_, v_newArgs_5480_);
lean_dec_ref(v_newArgs_5480_);
lean_dec_ref(v_e_5478_);
return v_res_5481_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg___lam__0(lean_object* v_e_5482_, lean_object* v_toPure_5483_, lean_object* v_____x_5484_){
_start:
{
lean_object* v_fst_5485_; lean_object* v_snd_5486_; lean_object* v___x_5487_; lean_object* v___x_5488_; 
v_fst_5485_ = lean_ctor_get(v_____x_5484_, 0);
lean_inc(v_fst_5485_);
v_snd_5486_ = lean_ctor_get(v_____x_5484_, 1);
lean_inc(v_snd_5486_);
lean_dec_ref(v_____x_5484_);
v___x_5487_ = l_Lean_Expr_updateAppN(v_e_5482_, v_fst_5485_, v_snd_5486_);
lean_dec(v_snd_5486_);
v___x_5488_ = lean_apply_2(v_toPure_5483_, lean_box(0), v___x_5487_);
return v___x_5488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg___lam__0___boxed(lean_object* v_e_5489_, lean_object* v_toPure_5490_, lean_object* v_____x_5491_){
_start:
{
lean_object* v_res_5492_; 
v_res_5492_ = l_Lean_Expr_mapAppN___redArg___lam__0(v_e_5489_, v_toPure_5490_, v_____x_5491_);
lean_dec_ref(v_e_5489_);
return v_res_5492_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg___lam__1(lean_object* v_k_5493_, lean_object* v_toBind_5494_, lean_object* v___f_5495_, lean_object* v_f_5496_, lean_object* v_args_5497_){
_start:
{
lean_object* v___x_5498_; lean_object* v___x_5499_; 
v___x_5498_ = lean_apply_2(v_k_5493_, v_f_5496_, v_args_5497_);
v___x_5499_ = lean_apply_4(v_toBind_5494_, lean_box(0), lean_box(0), v___x_5498_, v___f_5495_);
return v___x_5499_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN___redArg(lean_object* v_inst_5500_, lean_object* v_e_5501_, lean_object* v_k_5502_){
_start:
{
lean_object* v_toApplicative_5503_; lean_object* v_toBind_5504_; lean_object* v_toPure_5505_; lean_object* v___f_5506_; lean_object* v___f_5507_; lean_object* v_dummy_5508_; lean_object* v_nargs_5509_; lean_object* v___x_5510_; lean_object* v___x_5511_; lean_object* v___x_5512_; lean_object* v___x_5513_; 
v_toApplicative_5503_ = lean_ctor_get(v_inst_5500_, 0);
lean_inc_ref(v_toApplicative_5503_);
v_toBind_5504_ = lean_ctor_get(v_inst_5500_, 1);
lean_inc(v_toBind_5504_);
lean_dec_ref(v_inst_5500_);
v_toPure_5505_ = lean_ctor_get(v_toApplicative_5503_, 1);
lean_inc(v_toPure_5505_);
lean_dec_ref(v_toApplicative_5503_);
lean_inc_ref(v_e_5501_);
v___f_5506_ = lean_alloc_closure((void*)(l_Lean_Expr_mapAppN___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_5506_, 0, v_e_5501_);
lean_closure_set(v___f_5506_, 1, v_toPure_5505_);
v___f_5507_ = lean_alloc_closure((void*)(l_Lean_Expr_mapAppN___redArg___lam__1), 5, 3);
lean_closure_set(v___f_5507_, 0, v_k_5502_);
lean_closure_set(v___f_5507_, 1, v_toBind_5504_);
lean_closure_set(v___f_5507_, 2, v___f_5506_);
v_dummy_5508_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v_nargs_5509_ = l_Lean_Expr_getAppNumArgs(v_e_5501_);
lean_inc(v_nargs_5509_);
v___x_5510_ = lean_mk_array(v_nargs_5509_, v_dummy_5508_);
v___x_5511_ = lean_unsigned_to_nat(1u);
v___x_5512_ = lean_nat_sub(v_nargs_5509_, v___x_5511_);
lean_dec(v_nargs_5509_);
v___x_5513_ = l_Lean_Expr_withAppAux___redArg(v___f_5507_, v_e_5501_, v___x_5510_, v___x_5512_);
return v___x_5513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_mapAppN(lean_object* v_m_5514_, lean_object* v_inst_5515_, lean_object* v_e_5516_, lean_object* v_k_5517_){
_start:
{
lean_object* v_toApplicative_5518_; lean_object* v_toBind_5519_; lean_object* v_toPure_5520_; lean_object* v___f_5521_; lean_object* v___f_5522_; lean_object* v_dummy_5523_; lean_object* v_nargs_5524_; lean_object* v___x_5525_; lean_object* v___x_5526_; lean_object* v___x_5527_; lean_object* v___x_5528_; 
v_toApplicative_5518_ = lean_ctor_get(v_inst_5515_, 0);
lean_inc_ref(v_toApplicative_5518_);
v_toBind_5519_ = lean_ctor_get(v_inst_5515_, 1);
lean_inc(v_toBind_5519_);
lean_dec_ref(v_inst_5515_);
v_toPure_5520_ = lean_ctor_get(v_toApplicative_5518_, 1);
lean_inc(v_toPure_5520_);
lean_dec_ref(v_toApplicative_5518_);
lean_inc_ref(v_e_5516_);
v___f_5521_ = lean_alloc_closure((void*)(l_Lean_Expr_mapAppN___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_5521_, 0, v_e_5516_);
lean_closure_set(v___f_5521_, 1, v_toPure_5520_);
v___f_5522_ = lean_alloc_closure((void*)(l_Lean_Expr_mapAppN___redArg___lam__1), 5, 3);
lean_closure_set(v___f_5522_, 0, v_k_5517_);
lean_closure_set(v___f_5522_, 1, v_toBind_5519_);
lean_closure_set(v___f_5522_, 2, v___f_5521_);
v_dummy_5523_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v_nargs_5524_ = l_Lean_Expr_getAppNumArgs(v_e_5516_);
lean_inc(v_nargs_5524_);
v___x_5525_ = lean_mk_array(v_nargs_5524_, v_dummy_5523_);
v___x_5526_ = lean_unsigned_to_nat(1u);
v___x_5527_ = lean_nat_sub(v_nargs_5524_, v___x_5526_);
lean_dec(v_nargs_5524_);
v___x_5528_ = l_Lean_Expr_withAppAux___redArg(v___f_5522_, v_e_5516_, v___x_5525_, v___x_5527_);
return v___x_5528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_eta(lean_object* v_e_5529_){
_start:
{
if (lean_obj_tag(v_e_5529_) == 6)
{
lean_object* v_binderName_5530_; lean_object* v_binderType_5531_; lean_object* v_body_5532_; uint8_t v_binderInfo_5533_; lean_object* v_b_x27_5534_; 
v_binderName_5530_ = lean_ctor_get(v_e_5529_, 0);
v_binderType_5531_ = lean_ctor_get(v_e_5529_, 1);
v_body_5532_ = lean_ctor_get(v_e_5529_, 2);
v_binderInfo_5533_ = lean_ctor_get_uint8(v_e_5529_, sizeof(void*)*3 + 8);
lean_inc_ref(v_body_5532_);
v_b_x27_5534_ = l_Lean_Expr_eta(v_body_5532_);
if (lean_obj_tag(v_b_x27_5534_) == 5)
{
lean_object* v_arg_5546_; 
v_arg_5546_ = lean_ctor_get(v_b_x27_5534_, 1);
if (lean_obj_tag(v_arg_5546_) == 0)
{
lean_object* v_fn_5547_; lean_object* v_deBruijnIndex_5548_; lean_object* v___x_5549_; uint8_t v___x_5550_; 
v_fn_5547_ = lean_ctor_get(v_b_x27_5534_, 0);
v_deBruijnIndex_5548_ = lean_ctor_get(v_arg_5546_, 0);
v___x_5549_ = lean_unsigned_to_nat(0u);
v___x_5550_ = lean_nat_dec_eq(v_deBruijnIndex_5548_, v___x_5549_);
if (v___x_5550_ == 0)
{
goto v___jp_5535_;
}
else
{
uint8_t v___x_5551_; 
v___x_5551_ = lean_expr_has_loose_bvar(v_fn_5547_, v___x_5549_);
if (v___x_5551_ == 0)
{
lean_object* v___x_5552_; lean_object* v___x_5553_; 
lean_inc_ref(v_fn_5547_);
lean_dec_ref_known(v_b_x27_5534_, 2);
lean_dec_ref_known(v_e_5529_, 3);
v___x_5552_ = lean_unsigned_to_nat(1u);
v___x_5553_ = lean_expr_lower_loose_bvars(v_fn_5547_, v___x_5552_, v___x_5552_);
lean_dec_ref(v_fn_5547_);
return v___x_5553_;
}
else
{
size_t v___x_5554_; size_t v___x_5555_; uint8_t v___x_5556_; 
v___x_5554_ = lean_ptr_addr(v_binderType_5531_);
v___x_5555_ = lean_ptr_addr(v_binderType_5531_);
v___x_5556_ = lean_usize_dec_eq(v___x_5554_, v___x_5555_);
if (v___x_5556_ == 0)
{
lean_object* v___x_5557_; 
lean_inc_ref(v_binderType_5531_);
lean_inc(v_binderName_5530_);
lean_dec_ref_known(v_e_5529_, 3);
v___x_5557_ = l_Lean_Expr_lam___override(v_binderName_5530_, v_binderType_5531_, v_b_x27_5534_, v_binderInfo_5533_);
return v___x_5557_;
}
else
{
size_t v___x_5558_; size_t v___x_5559_; uint8_t v___x_5560_; 
v___x_5558_ = lean_ptr_addr(v_body_5532_);
v___x_5559_ = lean_ptr_addr(v_b_x27_5534_);
v___x_5560_ = lean_usize_dec_eq(v___x_5558_, v___x_5559_);
if (v___x_5560_ == 0)
{
lean_object* v___x_5561_; 
lean_inc_ref(v_binderType_5531_);
lean_inc(v_binderName_5530_);
lean_dec_ref_known(v_e_5529_, 3);
v___x_5561_ = l_Lean_Expr_lam___override(v_binderName_5530_, v_binderType_5531_, v_b_x27_5534_, v_binderInfo_5533_);
return v___x_5561_;
}
else
{
uint8_t v___x_5562_; 
v___x_5562_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5533_, v_binderInfo_5533_);
if (v___x_5562_ == 0)
{
lean_object* v___x_5563_; 
lean_inc_ref(v_binderType_5531_);
lean_inc(v_binderName_5530_);
lean_dec_ref_known(v_e_5529_, 3);
v___x_5563_ = l_Lean_Expr_lam___override(v_binderName_5530_, v_binderType_5531_, v_b_x27_5534_, v_binderInfo_5533_);
return v___x_5563_;
}
else
{
lean_dec_ref_known(v_b_x27_5534_, 2);
return v_e_5529_;
}
}
}
}
}
}
else
{
goto v___jp_5535_;
}
}
else
{
goto v___jp_5535_;
}
v___jp_5535_:
{
size_t v___x_5536_; size_t v___x_5537_; uint8_t v___x_5538_; 
v___x_5536_ = lean_ptr_addr(v_binderType_5531_);
v___x_5537_ = lean_ptr_addr(v_binderType_5531_);
v___x_5538_ = lean_usize_dec_eq(v___x_5536_, v___x_5537_);
if (v___x_5538_ == 0)
{
lean_object* v___x_5539_; 
lean_inc_ref(v_binderType_5531_);
lean_inc(v_binderName_5530_);
lean_dec_ref_known(v_e_5529_, 3);
v___x_5539_ = l_Lean_Expr_lam___override(v_binderName_5530_, v_binderType_5531_, v_b_x27_5534_, v_binderInfo_5533_);
return v___x_5539_;
}
else
{
size_t v___x_5540_; size_t v___x_5541_; uint8_t v___x_5542_; 
v___x_5540_ = lean_ptr_addr(v_body_5532_);
v___x_5541_ = lean_ptr_addr(v_b_x27_5534_);
v___x_5542_ = lean_usize_dec_eq(v___x_5540_, v___x_5541_);
if (v___x_5542_ == 0)
{
lean_object* v___x_5543_; 
lean_inc_ref(v_binderType_5531_);
lean_inc(v_binderName_5530_);
lean_dec_ref_known(v_e_5529_, 3);
v___x_5543_ = l_Lean_Expr_lam___override(v_binderName_5530_, v_binderType_5531_, v_b_x27_5534_, v_binderInfo_5533_);
return v___x_5543_;
}
else
{
uint8_t v___x_5544_; 
v___x_5544_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_5533_, v_binderInfo_5533_);
if (v___x_5544_ == 0)
{
lean_object* v___x_5545_; 
lean_inc_ref(v_binderType_5531_);
lean_inc(v_binderName_5530_);
lean_dec_ref_known(v_e_5529_, 3);
v___x_5545_ = l_Lean_Expr_lam___override(v_binderName_5530_, v_binderType_5531_, v_b_x27_5534_, v_binderInfo_5533_);
return v___x_5545_;
}
else
{
lean_dec_ref(v_b_x27_5534_);
return v_e_5529_;
}
}
}
}
}
else
{
return v_e_5529_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setOption___redArg(lean_object* v_e_5564_, lean_object* v_optionName_5565_, lean_object* v_inst_5566_, lean_object* v_val_5567_){
_start:
{
lean_object* v_toDataValue_5568_; lean_object* v___x_5569_; lean_object* v___x_5570_; lean_object* v___x_5571_; lean_object* v___x_5572_; 
v_toDataValue_5568_ = lean_ctor_get(v_inst_5566_, 0);
lean_inc_ref(v_toDataValue_5568_);
lean_dec_ref(v_inst_5566_);
v___x_5569_ = lean_box(0);
v___x_5570_ = lean_apply_1(v_toDataValue_5568_, v_val_5567_);
v___x_5571_ = l_Lean_KVMap_insert(v___x_5569_, v_optionName_5565_, v___x_5570_);
v___x_5572_ = l_Lean_Expr_mdata___override(v___x_5571_, v_e_5564_);
return v___x_5572_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setOption(lean_object* v_00_u03b1_5573_, lean_object* v_e_5574_, lean_object* v_optionName_5575_, lean_object* v_inst_5576_, lean_object* v_val_5577_){
_start:
{
lean_object* v___x_5578_; 
v___x_5578_ = l_Lean_Expr_setOption___redArg(v_e_5574_, v_optionName_5575_, v_inst_5576_, v_val_5577_);
return v___x_5578_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(lean_object* v_e_5579_, lean_object* v_optionName_5580_, uint8_t v_val_5581_){
_start:
{
lean_object* v___x_5582_; lean_object* v___x_5583_; lean_object* v___x_5584_; lean_object* v___x_5585_; 
v___x_5582_ = lean_box(0);
v___x_5583_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_5583_, 0, v_val_5581_);
v___x_5584_ = l_Lean_KVMap_insert(v___x_5582_, v_optionName_5580_, v___x_5583_);
v___x_5585_ = l_Lean_Expr_mdata___override(v___x_5584_, v_e_5579_);
return v___x_5585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0___boxed(lean_object* v_e_5586_, lean_object* v_optionName_5587_, lean_object* v_val_5588_){
_start:
{
uint8_t v_val_boxed_5589_; lean_object* v_res_5590_; 
v_val_boxed_5589_ = lean_unbox(v_val_5588_);
v_res_5590_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5586_, v_optionName_5587_, v_val_boxed_5589_);
return v_res_5590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPExplicit(lean_object* v_e_5596_, uint8_t v_flag_5597_){
_start:
{
lean_object* v___x_5598_; lean_object* v___x_5599_; 
v___x_5598_ = ((lean_object*)(l_Lean_Expr_setPPExplicit___closed__2));
v___x_5599_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5596_, v___x_5598_, v_flag_5597_);
return v___x_5599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPExplicit___boxed(lean_object* v_e_5600_, lean_object* v_flag_5601_){
_start:
{
uint8_t v_flag_boxed_5602_; lean_object* v_res_5603_; 
v_flag_boxed_5602_ = lean_unbox(v_flag_5601_);
v_res_5603_ = l_Lean_Expr_setPPExplicit(v_e_5600_, v_flag_boxed_5602_);
return v_res_5603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPUniverses(lean_object* v_e_5608_, uint8_t v_flag_5609_){
_start:
{
lean_object* v___x_5610_; lean_object* v___x_5611_; 
v___x_5610_ = ((lean_object*)(l_Lean_Expr_setPPUniverses___closed__1));
v___x_5611_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5608_, v___x_5610_, v_flag_5609_);
return v___x_5611_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPUniverses___boxed(lean_object* v_e_5612_, lean_object* v_flag_5613_){
_start:
{
uint8_t v_flag_boxed_5614_; lean_object* v_res_5615_; 
v_flag_boxed_5614_ = lean_unbox(v_flag_5613_);
v_res_5615_ = l_Lean_Expr_setPPUniverses(v_e_5612_, v_flag_boxed_5614_);
return v_res_5615_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPPiBinderTypes(lean_object* v_e_5620_, uint8_t v_flag_5621_){
_start:
{
lean_object* v___x_5622_; lean_object* v___x_5623_; 
v___x_5622_ = ((lean_object*)(l_Lean_Expr_setPPPiBinderTypes___closed__1));
v___x_5623_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5620_, v___x_5622_, v_flag_5621_);
return v___x_5623_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPPiBinderTypes___boxed(lean_object* v_e_5624_, lean_object* v_flag_5625_){
_start:
{
uint8_t v_flag_boxed_5626_; lean_object* v_res_5627_; 
v_flag_boxed_5626_ = lean_unbox(v_flag_5625_);
v_res_5627_ = l_Lean_Expr_setPPPiBinderTypes(v_e_5624_, v_flag_boxed_5626_);
return v_res_5627_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPFunBinderTypes(lean_object* v_e_5632_, uint8_t v_flag_5633_){
_start:
{
lean_object* v___x_5634_; lean_object* v___x_5635_; 
v___x_5634_ = ((lean_object*)(l_Lean_Expr_setPPFunBinderTypes___closed__1));
v___x_5635_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5632_, v___x_5634_, v_flag_5633_);
return v___x_5635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPFunBinderTypes___boxed(lean_object* v_e_5636_, lean_object* v_flag_5637_){
_start:
{
uint8_t v_flag_boxed_5638_; lean_object* v_res_5639_; 
v_flag_boxed_5638_ = lean_unbox(v_flag_5637_);
v_res_5639_ = l_Lean_Expr_setPPFunBinderTypes(v_e_5636_, v_flag_boxed_5638_);
return v_res_5639_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPNumericTypes(lean_object* v_e_5644_, uint8_t v_flag_5645_){
_start:
{
lean_object* v___x_5646_; lean_object* v___x_5647_; 
v___x_5646_ = ((lean_object*)(l_Lean_Expr_setPPNumericTypes___closed__1));
v___x_5647_ = l_Lean_Expr_setOption___at___00Lean_Expr_setPPExplicit_spec__0(v_e_5644_, v___x_5646_, v_flag_5645_);
return v___x_5647_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setPPNumericTypes___boxed(lean_object* v_e_5648_, lean_object* v_flag_5649_){
_start:
{
uint8_t v_flag_boxed_5650_; lean_object* v_res_5651_; 
v_flag_boxed_5650_ = lean_unbox(v_flag_5649_);
v_res_5651_ = l_Lean_Expr_setPPNumericTypes(v_e_5648_, v_flag_boxed_5650_);
return v_res_5651_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0(size_t v_sz_5652_, size_t v_i_5653_, lean_object* v_bs_5654_){
_start:
{
uint8_t v___x_5655_; 
v___x_5655_ = lean_usize_dec_lt(v_i_5653_, v_sz_5652_);
if (v___x_5655_ == 0)
{
return v_bs_5654_;
}
else
{
uint8_t v___x_5656_; lean_object* v_v_5657_; lean_object* v___x_5658_; lean_object* v_bs_x27_5659_; lean_object* v___x_5660_; size_t v___x_5661_; size_t v___x_5662_; lean_object* v___x_5663_; 
v___x_5656_ = 0;
v_v_5657_ = lean_array_uget(v_bs_5654_, v_i_5653_);
v___x_5658_ = lean_unsigned_to_nat(0u);
v_bs_x27_5659_ = lean_array_uset(v_bs_5654_, v_i_5653_, v___x_5658_);
v___x_5660_ = l_Lean_Expr_setPPExplicit(v_v_5657_, v___x_5656_);
v___x_5661_ = ((size_t)1ULL);
v___x_5662_ = lean_usize_add(v_i_5653_, v___x_5661_);
v___x_5663_ = lean_array_uset(v_bs_x27_5659_, v_i_5653_, v___x_5660_);
v_i_5653_ = v___x_5662_;
v_bs_5654_ = v___x_5663_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0___boxed(lean_object* v_sz_5665_, lean_object* v_i_5666_, lean_object* v_bs_5667_){
_start:
{
size_t v_sz_boxed_5668_; size_t v_i_boxed_5669_; lean_object* v_res_5670_; 
v_sz_boxed_5668_ = lean_unbox_usize(v_sz_5665_);
lean_dec(v_sz_5665_);
v_i_boxed_5669_ = lean_unbox_usize(v_i_5666_);
lean_dec(v_i_5666_);
v_res_5670_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0(v_sz_boxed_5668_, v_i_boxed_5669_, v_bs_5667_);
return v_res_5670_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicit(lean_object* v_e_5671_){
_start:
{
if (lean_obj_tag(v_e_5671_) == 5)
{
lean_object* v___x_5672_; uint8_t v___x_5673_; lean_object* v_f_5674_; lean_object* v_dummy_5675_; lean_object* v_nargs_5676_; lean_object* v___x_5677_; lean_object* v___x_5678_; lean_object* v___x_5679_; lean_object* v___x_5680_; size_t v_sz_5681_; size_t v___x_5682_; lean_object* v_args_5683_; lean_object* v___x_5684_; uint8_t v___x_5685_; lean_object* v___x_5686_; 
v___x_5672_ = l_Lean_Expr_getAppFn(v_e_5671_);
v___x_5673_ = 0;
v_f_5674_ = l_Lean_Expr_setPPExplicit(v___x_5672_, v___x_5673_);
v_dummy_5675_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v_nargs_5676_ = l_Lean_Expr_getAppNumArgs(v_e_5671_);
lean_inc(v_nargs_5676_);
v___x_5677_ = lean_mk_array(v_nargs_5676_, v_dummy_5675_);
v___x_5678_ = lean_unsigned_to_nat(1u);
v___x_5679_ = lean_nat_sub(v_nargs_5676_, v___x_5678_);
lean_dec(v_nargs_5676_);
v___x_5680_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_e_5671_, v___x_5677_, v___x_5679_);
v_sz_5681_ = lean_array_size(v___x_5680_);
v___x_5682_ = ((size_t)0ULL);
v_args_5683_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicit_spec__0(v_sz_5681_, v___x_5682_, v___x_5680_);
v___x_5684_ = l_Lean_mkAppN(v_f_5674_, v_args_5683_);
lean_dec_ref(v_args_5683_);
v___x_5685_ = 1;
v___x_5686_ = l_Lean_Expr_setPPExplicit(v___x_5684_, v___x_5685_);
return v___x_5686_;
}
else
{
return v_e_5671_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0(size_t v_sz_5687_, size_t v_i_5688_, lean_object* v_bs_5689_){
_start:
{
uint8_t v___x_5690_; 
v___x_5690_ = lean_usize_dec_lt(v_i_5688_, v_sz_5687_);
if (v___x_5690_ == 0)
{
return v_bs_5689_;
}
else
{
lean_object* v_v_5691_; lean_object* v___x_5692_; lean_object* v_bs_x27_5693_; lean_object* v___y_5695_; uint8_t v___x_5700_; 
v_v_5691_ = lean_array_uget(v_bs_5689_, v_i_5688_);
v___x_5692_ = lean_unsigned_to_nat(0u);
v_bs_x27_5693_ = lean_array_uset(v_bs_5689_, v_i_5688_, v___x_5692_);
v___x_5700_ = l_Lean_Expr_hasMVar(v_v_5691_);
if (v___x_5700_ == 0)
{
lean_object* v___x_5701_; 
v___x_5701_ = l_Lean_Expr_setPPExplicit(v_v_5691_, v___x_5700_);
v___y_5695_ = v___x_5701_;
goto v___jp_5694_;
}
else
{
v___y_5695_ = v_v_5691_;
goto v___jp_5694_;
}
v___jp_5694_:
{
size_t v___x_5696_; size_t v___x_5697_; lean_object* v___x_5698_; 
v___x_5696_ = ((size_t)1ULL);
v___x_5697_ = lean_usize_add(v_i_5688_, v___x_5696_);
v___x_5698_ = lean_array_uset(v_bs_x27_5693_, v_i_5688_, v___y_5695_);
v_i_5688_ = v___x_5697_;
v_bs_5689_ = v___x_5698_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0___boxed(lean_object* v_sz_5702_, lean_object* v_i_5703_, lean_object* v_bs_5704_){
_start:
{
size_t v_sz_boxed_5705_; size_t v_i_boxed_5706_; lean_object* v_res_5707_; 
v_sz_boxed_5705_ = lean_unbox_usize(v_sz_5702_);
lean_dec(v_sz_5702_);
v_i_boxed_5706_ = lean_unbox_usize(v_i_5703_);
lean_dec(v_i_5703_);
v_res_5707_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0(v_sz_boxed_5705_, v_i_boxed_5706_, v_bs_5704_);
return v_res_5707_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_setAppPPExplicitForExposingMVars(lean_object* v_e_5708_){
_start:
{
if (lean_obj_tag(v_e_5708_) == 5)
{
lean_object* v___x_5709_; uint8_t v___x_5710_; lean_object* v_f_5711_; lean_object* v_dummy_5712_; lean_object* v_nargs_5713_; lean_object* v___x_5714_; lean_object* v___x_5715_; lean_object* v___x_5716_; lean_object* v___x_5717_; size_t v_sz_5718_; size_t v___x_5719_; lean_object* v_args_5720_; lean_object* v___x_5721_; uint8_t v___x_5722_; lean_object* v___x_5723_; 
v___x_5709_ = l_Lean_Expr_getAppFn(v_e_5708_);
v___x_5710_ = 0;
v_f_5711_ = l_Lean_Expr_setPPExplicit(v___x_5709_, v___x_5710_);
v_dummy_5712_ = lean_obj_once(&l_Lean_Expr_getAppArgs___closed__0, &l_Lean_Expr_getAppArgs___closed__0_once, _init_l_Lean_Expr_getAppArgs___closed__0);
v_nargs_5713_ = l_Lean_Expr_getAppNumArgs(v_e_5708_);
lean_inc(v_nargs_5713_);
v___x_5714_ = lean_mk_array(v_nargs_5713_, v_dummy_5712_);
v___x_5715_ = lean_unsigned_to_nat(1u);
v___x_5716_ = lean_nat_sub(v_nargs_5713_, v___x_5715_);
lean_dec(v_nargs_5713_);
v___x_5717_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_e_5708_, v___x_5714_, v___x_5716_);
v_sz_5718_ = lean_array_size(v___x_5717_);
v___x_5719_ = ((size_t)0ULL);
v_args_5720_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Expr_setAppPPExplicitForExposingMVars_spec__0(v_sz_5718_, v___x_5719_, v___x_5717_);
v___x_5721_ = l_Lean_mkAppN(v_f_5711_, v_args_5720_);
lean_dec_ref(v_args_5720_);
v___x_5722_ = 1;
v___x_5723_ = l_Lean_Expr_setPPExplicit(v___x_5721_, v___x_5722_);
return v___x_5723_;
}
else
{
return v_e_5708_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__0(lean_object* v_f_5724_, lean_object* v_arg_5725_, lean_object* v_x_5726_){
_start:
{
lean_object* v___x_5727_; 
v___x_5727_ = lean_apply_1(v_f_5724_, v_arg_5725_);
return v___x_5727_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__1(lean_object* v_f_5728_, lean_object* v_fn_5729_, lean_object* v_x_5730_){
_start:
{
lean_object* v___x_5731_; 
v___x_5731_ = lean_apply_1(v_f_5728_, v_fn_5729_);
return v___x_5731_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__2(lean_object* v_f_5732_, lean_object* v_body_5733_, lean_object* v_x_5734_){
_start:
{
lean_object* v___x_5735_; 
v___x_5735_ = lean_apply_1(v_f_5732_, v_body_5733_);
return v___x_5735_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__3(lean_object* v_f_5736_, lean_object* v_binderType_5737_, lean_object* v_x_5738_){
_start:
{
lean_object* v___x_5739_; 
v___x_5739_ = lean_apply_1(v_f_5736_, v_binderType_5737_);
return v___x_5739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__7(lean_object* v_f_5740_, lean_object* v_value_5741_, lean_object* v_x_5742_){
_start:
{
lean_object* v___x_5743_; 
v___x_5743_ = lean_apply_1(v_f_5740_, v_value_5741_);
return v___x_5743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg___lam__4(lean_object* v_f_5744_, lean_object* v_type_5745_, lean_object* v_x_5746_){
_start:
{
lean_object* v___x_5747_; 
v___x_5747_ = lean_apply_1(v_f_5744_, v_type_5745_);
return v___x_5747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___redArg(lean_object* v_inst_5748_, lean_object* v_f_5749_, lean_object* v_x_5750_){
_start:
{
switch(lean_obj_tag(v_x_5750_))
{
case 5:
{
lean_object* v_toPure_5751_; lean_object* v_toSeq_5752_; lean_object* v_fn_5753_; lean_object* v_arg_5754_; lean_object* v___f_5755_; lean_object* v___f_5756_; lean_object* v___x_5757_; lean_object* v___x_5758_; lean_object* v___x_5759_; lean_object* v___x_5760_; 
v_toPure_5751_ = lean_ctor_get(v_inst_5748_, 1);
lean_inc(v_toPure_5751_);
v_toSeq_5752_ = lean_ctor_get(v_inst_5748_, 2);
lean_inc_n(v_toSeq_5752_, 2);
lean_dec_ref(v_inst_5748_);
v_fn_5753_ = lean_ctor_get(v_x_5750_, 0);
v_arg_5754_ = lean_ctor_get(v_x_5750_, 1);
lean_inc_ref(v_arg_5754_);
lean_inc(v_f_5749_);
v___f_5755_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__0), 3, 2);
lean_closure_set(v___f_5755_, 0, v_f_5749_);
lean_closure_set(v___f_5755_, 1, v_arg_5754_);
lean_inc_ref(v_fn_5753_);
v___f_5756_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__1), 3, 2);
lean_closure_set(v___f_5756_, 0, v_f_5749_);
lean_closure_set(v___f_5756_, 1, v_fn_5753_);
v___x_5757_ = lean_alloc_closure((void*)(l___private_Lean_Expr_0__Lean_Expr_updateApp_x21Impl___boxed), 3, 1);
lean_closure_set(v___x_5757_, 0, v_x_5750_);
v___x_5758_ = lean_apply_2(v_toPure_5751_, lean_box(0), v___x_5757_);
v___x_5759_ = lean_apply_4(v_toSeq_5752_, lean_box(0), lean_box(0), v___x_5758_, v___f_5756_);
v___x_5760_ = lean_apply_4(v_toSeq_5752_, lean_box(0), lean_box(0), v___x_5759_, v___f_5755_);
return v___x_5760_;
}
case 6:
{
lean_object* v_toPure_5761_; lean_object* v_toSeq_5762_; lean_object* v_binderType_5763_; lean_object* v_body_5764_; lean_object* v___f_5765_; lean_object* v___f_5766_; lean_object* v___x_5767_; lean_object* v___x_5768_; lean_object* v___x_5769_; lean_object* v___x_5770_; 
v_toPure_5761_ = lean_ctor_get(v_inst_5748_, 1);
lean_inc(v_toPure_5761_);
v_toSeq_5762_ = lean_ctor_get(v_inst_5748_, 2);
lean_inc_n(v_toSeq_5762_, 2);
lean_dec_ref(v_inst_5748_);
v_binderType_5763_ = lean_ctor_get(v_x_5750_, 1);
v_body_5764_ = lean_ctor_get(v_x_5750_, 2);
lean_inc_ref(v_body_5764_);
lean_inc(v_f_5749_);
v___f_5765_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__2), 3, 2);
lean_closure_set(v___f_5765_, 0, v_f_5749_);
lean_closure_set(v___f_5765_, 1, v_body_5764_);
lean_inc_ref(v_binderType_5763_);
v___f_5766_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__3), 3, 2);
lean_closure_set(v___f_5766_, 0, v_f_5749_);
lean_closure_set(v___f_5766_, 1, v_binderType_5763_);
v___x_5767_ = lean_alloc_closure((void*)(l_Lean_Expr_updateLambdaE_x21), 3, 1);
lean_closure_set(v___x_5767_, 0, v_x_5750_);
v___x_5768_ = lean_apply_2(v_toPure_5761_, lean_box(0), v___x_5767_);
v___x_5769_ = lean_apply_4(v_toSeq_5762_, lean_box(0), lean_box(0), v___x_5768_, v___f_5766_);
v___x_5770_ = lean_apply_4(v_toSeq_5762_, lean_box(0), lean_box(0), v___x_5769_, v___f_5765_);
return v___x_5770_;
}
case 7:
{
lean_object* v_toPure_5771_; lean_object* v_toSeq_5772_; lean_object* v_binderType_5773_; lean_object* v_body_5774_; lean_object* v___f_5775_; lean_object* v___f_5776_; lean_object* v___x_5777_; lean_object* v___x_5778_; lean_object* v___x_5779_; lean_object* v___x_5780_; 
v_toPure_5771_ = lean_ctor_get(v_inst_5748_, 1);
lean_inc(v_toPure_5771_);
v_toSeq_5772_ = lean_ctor_get(v_inst_5748_, 2);
lean_inc_n(v_toSeq_5772_, 2);
lean_dec_ref(v_inst_5748_);
v_binderType_5773_ = lean_ctor_get(v_x_5750_, 1);
v_body_5774_ = lean_ctor_get(v_x_5750_, 2);
lean_inc_ref(v_body_5774_);
lean_inc(v_f_5749_);
v___f_5775_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__2), 3, 2);
lean_closure_set(v___f_5775_, 0, v_f_5749_);
lean_closure_set(v___f_5775_, 1, v_body_5774_);
lean_inc_ref(v_binderType_5773_);
v___f_5776_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__3), 3, 2);
lean_closure_set(v___f_5776_, 0, v_f_5749_);
lean_closure_set(v___f_5776_, 1, v_binderType_5773_);
v___x_5777_ = lean_alloc_closure((void*)(l_Lean_Expr_updateForallE_x21), 3, 1);
lean_closure_set(v___x_5777_, 0, v_x_5750_);
v___x_5778_ = lean_apply_2(v_toPure_5771_, lean_box(0), v___x_5777_);
v___x_5779_ = lean_apply_4(v_toSeq_5772_, lean_box(0), lean_box(0), v___x_5778_, v___f_5776_);
v___x_5780_ = lean_apply_4(v_toSeq_5772_, lean_box(0), lean_box(0), v___x_5779_, v___f_5775_);
return v___x_5780_;
}
case 8:
{
lean_object* v_toPure_5781_; lean_object* v_toSeq_5782_; lean_object* v_type_5783_; lean_object* v_value_5784_; lean_object* v_body_5785_; lean_object* v___f_5786_; lean_object* v___f_5787_; lean_object* v___f_5788_; lean_object* v___x_5789_; lean_object* v___x_5790_; lean_object* v___x_5791_; lean_object* v___x_5792_; lean_object* v___x_5793_; 
v_toPure_5781_ = lean_ctor_get(v_inst_5748_, 1);
lean_inc(v_toPure_5781_);
v_toSeq_5782_ = lean_ctor_get(v_inst_5748_, 2);
lean_inc_n(v_toSeq_5782_, 3);
lean_dec_ref(v_inst_5748_);
v_type_5783_ = lean_ctor_get(v_x_5750_, 1);
v_value_5784_ = lean_ctor_get(v_x_5750_, 2);
v_body_5785_ = lean_ctor_get(v_x_5750_, 3);
lean_inc_ref(v_body_5785_);
lean_inc_n(v_f_5749_, 2);
v___f_5786_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__2), 3, 2);
lean_closure_set(v___f_5786_, 0, v_f_5749_);
lean_closure_set(v___f_5786_, 1, v_body_5785_);
lean_inc_ref(v_value_5784_);
v___f_5787_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__7), 3, 2);
lean_closure_set(v___f_5787_, 0, v_f_5749_);
lean_closure_set(v___f_5787_, 1, v_value_5784_);
lean_inc_ref(v_type_5783_);
v___f_5788_ = lean_alloc_closure((void*)(l_Lean_Expr_traverseChildren___redArg___lam__4), 3, 2);
lean_closure_set(v___f_5788_, 0, v_f_5749_);
lean_closure_set(v___f_5788_, 1, v_type_5783_);
v___x_5789_ = lean_alloc_closure((void*)(l_Lean_Expr_updateLetE_x21), 4, 1);
lean_closure_set(v___x_5789_, 0, v_x_5750_);
v___x_5790_ = lean_apply_2(v_toPure_5781_, lean_box(0), v___x_5789_);
v___x_5791_ = lean_apply_4(v_toSeq_5782_, lean_box(0), lean_box(0), v___x_5790_, v___f_5788_);
v___x_5792_ = lean_apply_4(v_toSeq_5782_, lean_box(0), lean_box(0), v___x_5791_, v___f_5787_);
v___x_5793_ = lean_apply_4(v_toSeq_5782_, lean_box(0), lean_box(0), v___x_5792_, v___f_5786_);
return v___x_5793_;
}
case 10:
{
lean_object* v_toFunctor_5794_; lean_object* v_expr_5795_; lean_object* v_map_5796_; lean_object* v___x_5797_; lean_object* v___x_5798_; lean_object* v___x_5799_; 
v_toFunctor_5794_ = lean_ctor_get(v_inst_5748_, 0);
lean_inc_ref(v_toFunctor_5794_);
lean_dec_ref(v_inst_5748_);
v_expr_5795_ = lean_ctor_get(v_x_5750_, 1);
lean_inc_ref(v_expr_5795_);
v_map_5796_ = lean_ctor_get(v_toFunctor_5794_, 0);
lean_inc(v_map_5796_);
lean_dec_ref(v_toFunctor_5794_);
v___x_5797_ = lean_alloc_closure((void*)(l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl), 2, 1);
lean_closure_set(v___x_5797_, 0, v_x_5750_);
v___x_5798_ = lean_apply_1(v_f_5749_, v_expr_5795_);
v___x_5799_ = lean_apply_4(v_map_5796_, lean_box(0), lean_box(0), v___x_5797_, v___x_5798_);
return v___x_5799_;
}
case 11:
{
lean_object* v_toFunctor_5800_; lean_object* v_struct_5801_; lean_object* v_map_5802_; lean_object* v___x_5803_; lean_object* v___x_5804_; lean_object* v___x_5805_; 
v_toFunctor_5800_ = lean_ctor_get(v_inst_5748_, 0);
lean_inc_ref(v_toFunctor_5800_);
lean_dec_ref(v_inst_5748_);
v_struct_5801_ = lean_ctor_get(v_x_5750_, 2);
lean_inc_ref(v_struct_5801_);
v_map_5802_ = lean_ctor_get(v_toFunctor_5800_, 0);
lean_inc(v_map_5802_);
lean_dec_ref(v_toFunctor_5800_);
v___x_5803_ = lean_alloc_closure((void*)(l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl), 2, 1);
lean_closure_set(v___x_5803_, 0, v_x_5750_);
v___x_5804_ = lean_apply_1(v_f_5749_, v_struct_5801_);
v___x_5805_ = lean_apply_4(v_map_5802_, lean_box(0), lean_box(0), v___x_5803_, v___x_5804_);
return v___x_5805_;
}
default: 
{
lean_object* v_toPure_5806_; lean_object* v___x_5807_; 
lean_dec(v_f_5749_);
v_toPure_5806_ = lean_ctor_get(v_inst_5748_, 1);
lean_inc(v_toPure_5806_);
lean_dec_ref(v_inst_5748_);
v___x_5807_ = lean_apply_2(v_toPure_5806_, lean_box(0), v_x_5750_);
return v___x_5807_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren(lean_object* v_M_5808_, lean_object* v_inst_5809_, lean_object* v_f_5810_, lean_object* v_x_5811_){
_start:
{
lean_object* v___x_5812_; 
v___x_5812_ = l_Lean_Expr_traverseChildren___redArg(v_inst_5809_, v_f_5810_, v_x_5811_);
return v___x_5812_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__0(lean_object* v_self_5813_){
_start:
{
lean_object* v_snd_5814_; 
v_snd_5814_ = lean_ctor_get(v_self_5813_, 1);
lean_inc(v_snd_5814_);
return v_snd_5814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__0___boxed(lean_object* v_self_5815_){
_start:
{
lean_object* v_res_5816_; 
v_res_5816_ = l_Lean_Expr_foldlM___redArg___lam__0(v_self_5815_);
lean_dec_ref(v_self_5815_);
return v_res_5816_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__1(lean_object* v_e_x27_5817_, lean_object* v_snd_5818_){
_start:
{
lean_object* v___x_5819_; 
v___x_5819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5819_, 0, v_e_x27_5817_);
lean_ctor_set(v___x_5819_, 1, v_snd_5818_);
return v___x_5819_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg___lam__2(lean_object* v_f_5820_, lean_object* v_map_5821_, lean_object* v_e_x27_5822_, lean_object* v_a_5823_){
_start:
{
lean_object* v___f_5824_; lean_object* v___x_5825_; lean_object* v___x_5826_; 
lean_inc_ref(v_e_x27_5822_);
v___f_5824_ = lean_alloc_closure((void*)(l_Lean_Expr_foldlM___redArg___lam__1), 2, 1);
lean_closure_set(v___f_5824_, 0, v_e_x27_5822_);
v___x_5825_ = lean_apply_2(v_f_5820_, v_a_5823_, v_e_x27_5822_);
v___x_5826_ = lean_apply_4(v_map_5821_, lean_box(0), lean_box(0), v___f_5824_, v___x_5825_);
return v___x_5826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___redArg(lean_object* v_inst_5828_, lean_object* v_f_5829_, lean_object* v_init_5830_, lean_object* v_e_5831_){
_start:
{
lean_object* v_toApplicative_5832_; lean_object* v_toFunctor_5833_; lean_object* v___x_5835_; uint8_t v_isShared_5836_; uint8_t v_isSharedCheck_5860_; 
v_toApplicative_5832_ = lean_ctor_get(v_inst_5828_, 0);
lean_inc_ref(v_toApplicative_5832_);
v_toFunctor_5833_ = lean_ctor_get(v_toApplicative_5832_, 0);
v_isSharedCheck_5860_ = !lean_is_exclusive(v_toApplicative_5832_);
if (v_isSharedCheck_5860_ == 0)
{
lean_object* v_unused_5861_; lean_object* v_unused_5862_; lean_object* v_unused_5863_; lean_object* v_unused_5864_; 
v_unused_5861_ = lean_ctor_get(v_toApplicative_5832_, 4);
lean_dec(v_unused_5861_);
v_unused_5862_ = lean_ctor_get(v_toApplicative_5832_, 3);
lean_dec(v_unused_5862_);
v_unused_5863_ = lean_ctor_get(v_toApplicative_5832_, 2);
lean_dec(v_unused_5863_);
v_unused_5864_ = lean_ctor_get(v_toApplicative_5832_, 1);
lean_dec(v_unused_5864_);
v___x_5835_ = v_toApplicative_5832_;
v_isShared_5836_ = v_isSharedCheck_5860_;
goto v_resetjp_5834_;
}
else
{
lean_inc(v_toFunctor_5833_);
lean_dec(v_toApplicative_5832_);
v___x_5835_ = lean_box(0);
v_isShared_5836_ = v_isSharedCheck_5860_;
goto v_resetjp_5834_;
}
v_resetjp_5834_:
{
lean_object* v_map_5837_; lean_object* v___x_5839_; uint8_t v_isShared_5840_; uint8_t v_isSharedCheck_5858_; 
v_map_5837_ = lean_ctor_get(v_toFunctor_5833_, 0);
v_isSharedCheck_5858_ = !lean_is_exclusive(v_toFunctor_5833_);
if (v_isSharedCheck_5858_ == 0)
{
lean_object* v_unused_5859_; 
v_unused_5859_ = lean_ctor_get(v_toFunctor_5833_, 1);
lean_dec(v_unused_5859_);
v___x_5839_ = v_toFunctor_5833_;
v_isShared_5840_ = v_isSharedCheck_5858_;
goto v_resetjp_5838_;
}
else
{
lean_inc(v_map_5837_);
lean_dec(v_toFunctor_5833_);
v___x_5839_ = lean_box(0);
v_isShared_5840_ = v_isSharedCheck_5858_;
goto v_resetjp_5838_;
}
v_resetjp_5838_:
{
lean_object* v___f_5841_; lean_object* v___f_5842_; lean_object* v___f_5843_; lean_object* v___f_5844_; lean_object* v___f_5845_; lean_object* v___f_5846_; lean_object* v___x_5847_; lean_object* v___x_5849_; 
v___f_5841_ = ((lean_object*)(l_Lean_Expr_foldlM___redArg___closed__0));
lean_inc(v_map_5837_);
v___f_5842_ = lean_alloc_closure((void*)(l_Lean_Expr_foldlM___redArg___lam__2), 4, 2);
lean_closure_set(v___f_5842_, 0, v_f_5829_);
lean_closure_set(v___f_5842_, 1, v_map_5837_);
lean_inc_ref_n(v_inst_5828_, 5);
v___f_5843_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5843_, 0, v_inst_5828_);
v___f_5844_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5844_, 0, v_inst_5828_);
v___f_5845_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_5845_, 0, v_inst_5828_);
v___f_5846_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_5846_, 0, v_inst_5828_);
v___x_5847_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_5847_, 0, lean_box(0));
lean_closure_set(v___x_5847_, 1, lean_box(0));
lean_closure_set(v___x_5847_, 2, v_inst_5828_);
if (v_isShared_5840_ == 0)
{
lean_ctor_set(v___x_5839_, 1, v___f_5843_);
lean_ctor_set(v___x_5839_, 0, v___x_5847_);
v___x_5849_ = v___x_5839_;
goto v_reusejp_5848_;
}
else
{
lean_object* v_reuseFailAlloc_5857_; 
v_reuseFailAlloc_5857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5857_, 0, v___x_5847_);
lean_ctor_set(v_reuseFailAlloc_5857_, 1, v___f_5843_);
v___x_5849_ = v_reuseFailAlloc_5857_;
goto v_reusejp_5848_;
}
v_reusejp_5848_:
{
lean_object* v___x_5850_; lean_object* v___x_5852_; 
v___x_5850_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_5850_, 0, lean_box(0));
lean_closure_set(v___x_5850_, 1, lean_box(0));
lean_closure_set(v___x_5850_, 2, v_inst_5828_);
if (v_isShared_5836_ == 0)
{
lean_ctor_set(v___x_5835_, 4, v___f_5846_);
lean_ctor_set(v___x_5835_, 3, v___f_5845_);
lean_ctor_set(v___x_5835_, 2, v___f_5844_);
lean_ctor_set(v___x_5835_, 1, v___x_5850_);
lean_ctor_set(v___x_5835_, 0, v___x_5849_);
v___x_5852_ = v___x_5835_;
goto v_reusejp_5851_;
}
else
{
lean_object* v_reuseFailAlloc_5856_; 
v_reuseFailAlloc_5856_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5856_, 0, v___x_5849_);
lean_ctor_set(v_reuseFailAlloc_5856_, 1, v___x_5850_);
lean_ctor_set(v_reuseFailAlloc_5856_, 2, v___f_5844_);
lean_ctor_set(v_reuseFailAlloc_5856_, 3, v___f_5845_);
lean_ctor_set(v_reuseFailAlloc_5856_, 4, v___f_5846_);
v___x_5852_ = v_reuseFailAlloc_5856_;
goto v_reusejp_5851_;
}
v_reusejp_5851_:
{
lean_object* v___x_30__overap_5853_; lean_object* v___x_5854_; lean_object* v___x_5855_; 
v___x_30__overap_5853_ = l_Lean_Expr_traverseChildren___redArg(v___x_5852_, v___f_5842_, v_e_5831_);
v___x_5854_ = lean_apply_1(v___x_30__overap_5853_, v_init_5830_);
v___x_5855_ = lean_apply_4(v_map_5837_, lean_box(0), lean_box(0), v___f_5841_, v___x_5854_);
return v___x_5855_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM(lean_object* v_00_u03b1_5865_, lean_object* v_m_5866_, lean_object* v_inst_5867_, lean_object* v_f_5868_, lean_object* v_init_5869_, lean_object* v_e_5870_){
_start:
{
lean_object* v___x_5871_; 
v___x_5871_ = l_Lean_Expr_foldlM___redArg(v_inst_5867_, v_f_5868_, v_init_5869_, v_e_5870_);
return v___x_5871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sizeWithoutSharing(lean_object* v_x_5872_){
_start:
{
lean_object* v_d_5874_; lean_object* v_b_5875_; 
switch(lean_obj_tag(v_x_5872_))
{
case 5:
{
lean_object* v_fn_5881_; lean_object* v_arg_5882_; lean_object* v___x_5883_; lean_object* v___x_5884_; lean_object* v___x_5885_; lean_object* v___x_5886_; lean_object* v___x_5887_; 
v_fn_5881_ = lean_ctor_get(v_x_5872_, 0);
v_arg_5882_ = lean_ctor_get(v_x_5872_, 1);
v___x_5883_ = lean_unsigned_to_nat(1u);
v___x_5884_ = l_Lean_Expr_sizeWithoutSharing(v_fn_5881_);
v___x_5885_ = lean_nat_add(v___x_5883_, v___x_5884_);
lean_dec(v___x_5884_);
v___x_5886_ = l_Lean_Expr_sizeWithoutSharing(v_arg_5882_);
v___x_5887_ = lean_nat_add(v___x_5885_, v___x_5886_);
lean_dec(v___x_5886_);
lean_dec(v___x_5885_);
return v___x_5887_;
}
case 6:
{
lean_object* v_binderType_5888_; lean_object* v_body_5889_; 
v_binderType_5888_ = lean_ctor_get(v_x_5872_, 1);
v_body_5889_ = lean_ctor_get(v_x_5872_, 2);
v_d_5874_ = v_binderType_5888_;
v_b_5875_ = v_body_5889_;
goto v___jp_5873_;
}
case 7:
{
lean_object* v_binderType_5890_; lean_object* v_body_5891_; 
v_binderType_5890_ = lean_ctor_get(v_x_5872_, 1);
v_body_5891_ = lean_ctor_get(v_x_5872_, 2);
v_d_5874_ = v_binderType_5890_;
v_b_5875_ = v_body_5891_;
goto v___jp_5873_;
}
case 8:
{
lean_object* v_type_5892_; lean_object* v_value_5893_; lean_object* v_body_5894_; lean_object* v___x_5895_; lean_object* v___x_5896_; lean_object* v___x_5897_; lean_object* v___x_5898_; lean_object* v___x_5899_; lean_object* v___x_5900_; lean_object* v___x_5901_; 
v_type_5892_ = lean_ctor_get(v_x_5872_, 1);
v_value_5893_ = lean_ctor_get(v_x_5872_, 2);
v_body_5894_ = lean_ctor_get(v_x_5872_, 3);
v___x_5895_ = lean_unsigned_to_nat(1u);
v___x_5896_ = l_Lean_Expr_sizeWithoutSharing(v_type_5892_);
v___x_5897_ = lean_nat_add(v___x_5895_, v___x_5896_);
lean_dec(v___x_5896_);
v___x_5898_ = l_Lean_Expr_sizeWithoutSharing(v_value_5893_);
v___x_5899_ = lean_nat_add(v___x_5897_, v___x_5898_);
lean_dec(v___x_5898_);
lean_dec(v___x_5897_);
v___x_5900_ = l_Lean_Expr_sizeWithoutSharing(v_body_5894_);
v___x_5901_ = lean_nat_add(v___x_5899_, v___x_5900_);
lean_dec(v___x_5900_);
lean_dec(v___x_5899_);
return v___x_5901_;
}
case 10:
{
lean_object* v_expr_5902_; lean_object* v___x_5903_; lean_object* v___x_5904_; lean_object* v___x_5905_; 
v_expr_5902_ = lean_ctor_get(v_x_5872_, 1);
v___x_5903_ = lean_unsigned_to_nat(1u);
v___x_5904_ = l_Lean_Expr_sizeWithoutSharing(v_expr_5902_);
v___x_5905_ = lean_nat_add(v___x_5903_, v___x_5904_);
lean_dec(v___x_5904_);
return v___x_5905_;
}
case 11:
{
lean_object* v_struct_5906_; lean_object* v___x_5907_; lean_object* v___x_5908_; lean_object* v___x_5909_; 
v_struct_5906_ = lean_ctor_get(v_x_5872_, 2);
v___x_5907_ = lean_unsigned_to_nat(1u);
v___x_5908_ = l_Lean_Expr_sizeWithoutSharing(v_struct_5906_);
v___x_5909_ = lean_nat_add(v___x_5907_, v___x_5908_);
lean_dec(v___x_5908_);
return v___x_5909_;
}
default: 
{
lean_object* v___x_5910_; 
v___x_5910_ = lean_unsigned_to_nat(1u);
return v___x_5910_;
}
}
v___jp_5873_:
{
lean_object* v___x_5876_; lean_object* v___x_5877_; lean_object* v___x_5878_; lean_object* v___x_5879_; lean_object* v___x_5880_; 
v___x_5876_ = lean_unsigned_to_nat(1u);
v___x_5877_ = l_Lean_Expr_sizeWithoutSharing(v_d_5874_);
v___x_5878_ = lean_nat_add(v___x_5876_, v___x_5877_);
lean_dec(v___x_5877_);
v___x_5879_ = l_Lean_Expr_sizeWithoutSharing(v_b_5875_);
v___x_5880_ = lean_nat_add(v___x_5878_, v___x_5879_);
lean_dec(v___x_5879_);
lean_dec(v___x_5878_);
return v___x_5880_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_sizeWithoutSharing___boxed(lean_object* v_x_5911_){
_start:
{
lean_object* v_res_5912_; 
v_res_5912_ = l_Lean_Expr_sizeWithoutSharing(v_x_5911_);
lean_dec_ref(v_x_5911_);
return v_res_5912_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAnnotation(lean_object* v_kind_5915_, lean_object* v_e_5916_){
_start:
{
lean_object* v___x_5917_; lean_object* v___x_5918_; lean_object* v___x_5919_; lean_object* v___x_5920_; 
v___x_5917_ = l_Lean_KVMap_empty;
v___x_5918_ = ((lean_object*)(l_Lean_mkAnnotation___closed__0));
v___x_5919_ = l_Lean_KVMap_insert(v___x_5917_, v_kind_5915_, v___x_5918_);
v___x_5920_ = l_Lean_Expr_mdata___override(v___x_5919_, v_e_5916_);
return v___x_5920_;
}
}
LEAN_EXPORT lean_object* l_Lean_annotation_x3f(lean_object* v_kind_5921_, lean_object* v_e_5922_){
_start:
{
if (lean_obj_tag(v_e_5922_) == 10)
{
lean_object* v_data_5923_; lean_object* v_expr_5924_; lean_object* v___x_5925_; lean_object* v___x_5926_; uint8_t v___x_5927_; 
v_data_5923_ = lean_ctor_get(v_e_5922_, 0);
v_expr_5924_ = lean_ctor_get(v_e_5922_, 1);
v___x_5925_ = l_Lean_KVMap_size(v_data_5923_);
v___x_5926_ = lean_unsigned_to_nat(1u);
v___x_5927_ = lean_nat_dec_eq(v___x_5925_, v___x_5926_);
lean_dec(v___x_5925_);
if (v___x_5927_ == 0)
{
lean_object* v___x_5928_; 
v___x_5928_ = lean_box(0);
return v___x_5928_;
}
else
{
uint8_t v___x_5929_; uint8_t v___x_5930_; 
v___x_5929_ = 0;
v___x_5930_ = l_Lean_KVMap_getBool(v_data_5923_, v_kind_5921_, v___x_5929_);
if (v___x_5930_ == 0)
{
lean_object* v___x_5931_; 
v___x_5931_ = lean_box(0);
return v___x_5931_;
}
else
{
lean_object* v___x_5932_; 
lean_inc_ref(v_expr_5924_);
v___x_5932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5932_, 0, v_expr_5924_);
return v___x_5932_;
}
}
}
else
{
lean_object* v___x_5933_; 
v___x_5933_ = lean_box(0);
return v___x_5933_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_annotation_x3f___boxed(lean_object* v_kind_5934_, lean_object* v_e_5935_){
_start:
{
lean_object* v_res_5936_; 
v_res_5936_ = l_Lean_annotation_x3f(v_kind_5934_, v_e_5935_);
lean_dec_ref(v_e_5935_);
lean_dec(v_kind_5934_);
return v_res_5936_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkInaccessible(lean_object* v_e_5940_){
_start:
{
lean_object* v___x_5941_; lean_object* v___x_5942_; 
v___x_5941_ = ((lean_object*)(l_Lean_mkInaccessible___closed__1));
v___x_5942_ = l_Lean_mkAnnotation(v___x_5941_, v_e_5940_);
return v___x_5942_;
}
}
LEAN_EXPORT lean_object* l_Lean_inaccessible_x3f(lean_object* v_e_5943_){
_start:
{
lean_object* v___x_5944_; lean_object* v___x_5945_; 
v___x_5944_ = ((lean_object*)(l_Lean_mkInaccessible___closed__1));
v___x_5945_ = l_Lean_annotation_x3f(v___x_5944_, v_e_5943_);
return v___x_5945_;
}
}
LEAN_EXPORT lean_object* l_Lean_inaccessible_x3f___boxed(lean_object* v_e_5946_){
_start:
{
lean_object* v_res_5947_; 
v_res_5947_ = l_Lean_inaccessible_x3f(v_e_5946_);
lean_dec_ref(v_e_5946_);
return v_res_5947_;
}
}
LEAN_EXPORT lean_object* l_Lean_patternWithRef_x3f(lean_object* v_p_5952_){
_start:
{
if (lean_obj_tag(v_p_5952_) == 10)
{
lean_object* v_data_5953_; lean_object* v___x_5954_; lean_object* v___x_5955_; 
v_data_5953_ = lean_ctor_get(v_p_5952_, 0);
v___x_5954_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_patternRefAnnotationKey));
v___x_5955_ = l_Lean_KVMap_find(v_data_5953_, v___x_5954_);
if (lean_obj_tag(v___x_5955_) == 0)
{
lean_object* v___x_5956_; 
v___x_5956_ = lean_box(0);
return v___x_5956_;
}
else
{
lean_object* v_val_5957_; lean_object* v___x_5959_; uint8_t v_isShared_5960_; uint8_t v_isSharedCheck_5968_; 
v_val_5957_ = lean_ctor_get(v___x_5955_, 0);
v_isSharedCheck_5968_ = !lean_is_exclusive(v___x_5955_);
if (v_isSharedCheck_5968_ == 0)
{
v___x_5959_ = v___x_5955_;
v_isShared_5960_ = v_isSharedCheck_5968_;
goto v_resetjp_5958_;
}
else
{
lean_inc(v_val_5957_);
lean_dec(v___x_5955_);
v___x_5959_ = lean_box(0);
v_isShared_5960_ = v_isSharedCheck_5968_;
goto v_resetjp_5958_;
}
v_resetjp_5958_:
{
if (lean_obj_tag(v_val_5957_) == 5)
{
lean_object* v_v_5961_; lean_object* v___x_5962_; lean_object* v___x_5963_; lean_object* v___x_5965_; 
v_v_5961_ = lean_ctor_get(v_val_5957_, 0);
lean_inc(v_v_5961_);
lean_dec_ref_known(v_val_5957_, 1);
v___x_5962_ = l_Lean_Expr_mdataExpr_x21(v_p_5952_);
v___x_5963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5963_, 0, v_v_5961_);
lean_ctor_set(v___x_5963_, 1, v___x_5962_);
if (v_isShared_5960_ == 0)
{
lean_ctor_set(v___x_5959_, 0, v___x_5963_);
v___x_5965_ = v___x_5959_;
goto v_reusejp_5964_;
}
else
{
lean_object* v_reuseFailAlloc_5966_; 
v_reuseFailAlloc_5966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5966_, 0, v___x_5963_);
v___x_5965_ = v_reuseFailAlloc_5966_;
goto v_reusejp_5964_;
}
v_reusejp_5964_:
{
return v___x_5965_;
}
}
else
{
lean_object* v___x_5967_; 
lean_del_object(v___x_5959_);
lean_dec(v_val_5957_);
v___x_5967_ = lean_box(0);
return v___x_5967_;
}
}
}
}
else
{
lean_object* v___x_5969_; 
v___x_5969_ = lean_box(0);
return v___x_5969_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_patternWithRef_x3f___boxed(lean_object* v_p_5970_){
_start:
{
lean_object* v_res_5971_; 
v_res_5971_ = l_Lean_patternWithRef_x3f(v_p_5970_);
lean_dec_ref(v_p_5970_);
return v_res_5971_;
}
}
LEAN_EXPORT uint8_t l_Lean_isPatternWithRef(lean_object* v_p_5972_){
_start:
{
lean_object* v___x_5973_; 
v___x_5973_ = l_Lean_patternWithRef_x3f(v_p_5972_);
if (lean_obj_tag(v___x_5973_) == 0)
{
uint8_t v___x_5974_; 
v___x_5974_ = 0;
return v___x_5974_;
}
else
{
uint8_t v___x_5975_; 
lean_dec_ref_known(v___x_5973_, 1);
v___x_5975_ = 1;
return v___x_5975_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isPatternWithRef___boxed(lean_object* v_p_5976_){
_start:
{
uint8_t v_res_5977_; lean_object* v_r_5978_; 
v_res_5977_ = l_Lean_isPatternWithRef(v_p_5976_);
lean_dec_ref(v_p_5976_);
v_r_5978_ = lean_box(v_res_5977_);
return v_r_5978_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPatternWithRef(lean_object* v_p_5979_, lean_object* v_stx_5980_){
_start:
{
lean_object* v___x_5981_; 
v___x_5981_ = l_Lean_patternWithRef_x3f(v_p_5979_);
if (lean_obj_tag(v___x_5981_) == 0)
{
lean_object* v___x_5982_; lean_object* v___x_5983_; lean_object* v___x_5984_; lean_object* v___x_5985_; lean_object* v___x_5986_; 
v___x_5982_ = l_Lean_KVMap_empty;
v___x_5983_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_patternRefAnnotationKey));
v___x_5984_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_5984_, 0, v_stx_5980_);
v___x_5985_ = l_Lean_KVMap_insert(v___x_5982_, v___x_5983_, v___x_5984_);
v___x_5986_ = l_Lean_Expr_mdata___override(v___x_5985_, v_p_5979_);
return v___x_5986_;
}
else
{
lean_dec_ref_known(v___x_5981_, 1);
lean_dec(v_stx_5980_);
return v_p_5979_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_patternAnnotation_x3f(lean_object* v_e_5987_){
_start:
{
lean_object* v___x_5988_; 
v___x_5988_ = l_Lean_inaccessible_x3f(v_e_5987_);
if (lean_obj_tag(v___x_5988_) == 0)
{
lean_object* v___x_5989_; 
v___x_5989_ = l_Lean_patternWithRef_x3f(v_e_5987_);
if (lean_obj_tag(v___x_5989_) == 0)
{
return v___x_5988_;
}
else
{
lean_object* v_val_5990_; lean_object* v___x_5992_; uint8_t v_isShared_5993_; uint8_t v_isSharedCheck_5998_; 
v_val_5990_ = lean_ctor_get(v___x_5989_, 0);
v_isSharedCheck_5998_ = !lean_is_exclusive(v___x_5989_);
if (v_isSharedCheck_5998_ == 0)
{
v___x_5992_ = v___x_5989_;
v_isShared_5993_ = v_isSharedCheck_5998_;
goto v_resetjp_5991_;
}
else
{
lean_inc(v_val_5990_);
lean_dec(v___x_5989_);
v___x_5992_ = lean_box(0);
v_isShared_5993_ = v_isSharedCheck_5998_;
goto v_resetjp_5991_;
}
v_resetjp_5991_:
{
lean_object* v_snd_5994_; lean_object* v___x_5996_; 
v_snd_5994_ = lean_ctor_get(v_val_5990_, 1);
lean_inc(v_snd_5994_);
lean_dec(v_val_5990_);
if (v_isShared_5993_ == 0)
{
lean_ctor_set(v___x_5992_, 0, v_snd_5994_);
v___x_5996_ = v___x_5992_;
goto v_reusejp_5995_;
}
else
{
lean_object* v_reuseFailAlloc_5997_; 
v_reuseFailAlloc_5997_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5997_, 0, v_snd_5994_);
v___x_5996_ = v_reuseFailAlloc_5997_;
goto v_reusejp_5995_;
}
v_reusejp_5995_:
{
return v___x_5996_;
}
}
}
}
else
{
return v___x_5988_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_patternAnnotation_x3f___boxed(lean_object* v_e_5999_){
_start:
{
lean_object* v_res_6000_; 
v_res_6000_ = l_Lean_patternAnnotation_x3f(v_e_5999_);
lean_dec_ref(v_e_5999_);
return v_res_6000_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLHSGoalRaw(lean_object* v_e_6004_){
_start:
{
lean_object* v___x_6005_; lean_object* v___x_6006_; 
v___x_6005_ = ((lean_object*)(l_Lean_mkLHSGoalRaw___closed__1));
v___x_6006_ = l_Lean_mkAnnotation(v___x_6005_, v_e_6004_);
return v___x_6006_;
}
}
LEAN_EXPORT lean_object* l_Lean_isLHSGoal_x3f(lean_object* v_e_6010_){
_start:
{
lean_object* v___x_6011_; lean_object* v___x_6012_; 
v___x_6011_ = ((lean_object*)(l_Lean_mkLHSGoalRaw___closed__1));
v___x_6012_ = l_Lean_annotation_x3f(v___x_6011_, v_e_6010_);
if (lean_obj_tag(v___x_6012_) == 0)
{
return v___x_6012_;
}
else
{
lean_object* v_val_6013_; lean_object* v___x_6015_; uint8_t v_isShared_6016_; uint8_t v_isSharedCheck_6026_; 
v_val_6013_ = lean_ctor_get(v___x_6012_, 0);
v_isSharedCheck_6026_ = !lean_is_exclusive(v___x_6012_);
if (v_isSharedCheck_6026_ == 0)
{
v___x_6015_ = v___x_6012_;
v_isShared_6016_ = v_isSharedCheck_6026_;
goto v_resetjp_6014_;
}
else
{
lean_inc(v_val_6013_);
lean_dec(v___x_6012_);
v___x_6015_ = lean_box(0);
v_isShared_6016_ = v_isSharedCheck_6026_;
goto v_resetjp_6014_;
}
v_resetjp_6014_:
{
lean_object* v___x_6017_; lean_object* v___x_6018_; uint8_t v___x_6019_; 
v___x_6017_ = ((lean_object*)(l_Lean_isLHSGoal_x3f___closed__1));
v___x_6018_ = lean_unsigned_to_nat(3u);
v___x_6019_ = l_Lean_Expr_isAppOfArity(v_val_6013_, v___x_6017_, v___x_6018_);
if (v___x_6019_ == 0)
{
lean_object* v___x_6020_; 
lean_del_object(v___x_6015_);
lean_dec(v_val_6013_);
v___x_6020_ = lean_box(0);
return v___x_6020_;
}
else
{
lean_object* v___x_6021_; lean_object* v___x_6022_; lean_object* v___x_6024_; 
v___x_6021_ = l_Lean_Expr_appFn_x21(v_val_6013_);
lean_dec(v_val_6013_);
v___x_6022_ = l_Lean_Expr_appArg_x21(v___x_6021_);
lean_dec_ref(v___x_6021_);
if (v_isShared_6016_ == 0)
{
lean_ctor_set(v___x_6015_, 0, v___x_6022_);
v___x_6024_ = v___x_6015_;
goto v_reusejp_6023_;
}
else
{
lean_object* v_reuseFailAlloc_6025_; 
v_reuseFailAlloc_6025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6025_, 0, v___x_6022_);
v___x_6024_ = v_reuseFailAlloc_6025_;
goto v_reusejp_6023_;
}
v_reusejp_6023_:
{
return v___x_6024_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLHSGoal_x3f___boxed(lean_object* v_e_6027_){
_start:
{
lean_object* v_res_6028_; 
v_res_6028_ = l_Lean_isLHSGoal_x3f(v_e_6027_);
lean_dec_ref(v_e_6027_);
return v_res_6028_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___redArg___lam__0(lean_object* v_toPure_6029_, lean_object* v_____do__lift_6030_){
_start:
{
lean_object* v___x_6031_; 
v___x_6031_ = lean_apply_2(v_toPure_6029_, lean_box(0), v_____do__lift_6030_);
return v___x_6031_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___redArg(lean_object* v_inst_6032_, lean_object* v_inst_6033_){
_start:
{
lean_object* v_toApplicative_6034_; lean_object* v_toBind_6035_; lean_object* v_toPure_6036_; lean_object* v___x_6037_; lean_object* v___f_6038_; lean_object* v___x_6039_; 
v_toApplicative_6034_ = lean_ctor_get(v_inst_6032_, 0);
v_toBind_6035_ = lean_ctor_get(v_inst_6032_, 1);
lean_inc(v_toBind_6035_);
v_toPure_6036_ = lean_ctor_get(v_toApplicative_6034_, 1);
lean_inc(v_toPure_6036_);
v___x_6037_ = l_Lean_mkFreshId___redArg(v_inst_6032_, v_inst_6033_);
v___f_6038_ = lean_alloc_closure((void*)(l_Lean_mkFreshFVarId___redArg___lam__0), 2, 1);
lean_closure_set(v___f_6038_, 0, v_toPure_6036_);
v___x_6039_ = lean_apply_4(v_toBind_6035_, lean_box(0), lean_box(0), v___x_6037_, v___f_6038_);
return v___x_6039_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId(lean_object* v_m_6040_, lean_object* v_inst_6041_, lean_object* v_inst_6042_){
_start:
{
lean_object* v___x_6043_; 
v___x_6043_ = l_Lean_mkFreshFVarId___redArg(v_inst_6041_, v_inst_6042_);
return v___x_6043_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshMVarId___redArg(lean_object* v_inst_6044_, lean_object* v_inst_6045_){
_start:
{
lean_object* v_toApplicative_6046_; lean_object* v_toBind_6047_; lean_object* v_toPure_6048_; lean_object* v___x_6049_; lean_object* v___f_6050_; lean_object* v___x_6051_; 
v_toApplicative_6046_ = lean_ctor_get(v_inst_6044_, 0);
v_toBind_6047_ = lean_ctor_get(v_inst_6044_, 1);
lean_inc(v_toBind_6047_);
v_toPure_6048_ = lean_ctor_get(v_toApplicative_6046_, 1);
lean_inc(v_toPure_6048_);
v___x_6049_ = l_Lean_mkFreshId___redArg(v_inst_6044_, v_inst_6045_);
v___f_6050_ = lean_alloc_closure((void*)(l_Lean_mkFreshFVarId___redArg___lam__0), 2, 1);
lean_closure_set(v___f_6050_, 0, v_toPure_6048_);
v___x_6051_ = lean_apply_4(v_toBind_6047_, lean_box(0), lean_box(0), v___x_6049_, v___f_6050_);
return v___x_6051_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshMVarId(lean_object* v_m_6052_, lean_object* v_inst_6053_, lean_object* v_inst_6054_){
_start:
{
lean_object* v___x_6055_; 
v___x_6055_ = l_Lean_mkFreshMVarId___redArg(v_inst_6053_, v_inst_6054_);
return v___x_6055_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshLMVarId___redArg(lean_object* v_inst_6056_, lean_object* v_inst_6057_){
_start:
{
lean_object* v_toApplicative_6058_; lean_object* v_toBind_6059_; lean_object* v_toPure_6060_; lean_object* v___x_6061_; lean_object* v___f_6062_; lean_object* v___x_6063_; 
v_toApplicative_6058_ = lean_ctor_get(v_inst_6056_, 0);
v_toBind_6059_ = lean_ctor_get(v_inst_6056_, 1);
lean_inc(v_toBind_6059_);
v_toPure_6060_ = lean_ctor_get(v_toApplicative_6058_, 1);
lean_inc(v_toPure_6060_);
v___x_6061_ = l_Lean_mkFreshId___redArg(v_inst_6056_, v_inst_6057_);
v___f_6062_ = lean_alloc_closure((void*)(l_Lean_mkFreshFVarId___redArg___lam__0), 2, 1);
lean_closure_set(v___f_6062_, 0, v_toPure_6060_);
v___x_6063_ = lean_apply_4(v_toBind_6059_, lean_box(0), lean_box(0), v___x_6061_, v___f_6062_);
return v___x_6063_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshLMVarId(lean_object* v_m_6064_, lean_object* v_inst_6065_, lean_object* v_inst_6066_){
_start:
{
lean_object* v___x_6067_; 
v___x_6067_ = l_Lean_mkFreshLMVarId___redArg(v_inst_6065_, v_inst_6066_);
return v___x_6067_;
}
}
static lean_object* _init_l_Lean_mkNot___closed__2(void){
_start:
{
lean_object* v___x_6071_; lean_object* v___x_6072_; lean_object* v___x_6073_; 
v___x_6071_ = lean_box(0);
v___x_6072_ = ((lean_object*)(l_Lean_mkNot___closed__1));
v___x_6073_ = l_Lean_Expr_const___override(v___x_6072_, v___x_6071_);
return v___x_6073_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNot(lean_object* v_p_6074_){
_start:
{
lean_object* v___x_6075_; lean_object* v___x_6076_; 
v___x_6075_ = lean_obj_once(&l_Lean_mkNot___closed__2, &l_Lean_mkNot___closed__2_once, _init_l_Lean_mkNot___closed__2);
v___x_6076_ = l_Lean_Expr_app___override(v___x_6075_, v_p_6074_);
return v___x_6076_;
}
}
static lean_object* _init_l_Lean_mkOr___closed__2(void){
_start:
{
lean_object* v___x_6080_; lean_object* v___x_6081_; lean_object* v___x_6082_; 
v___x_6080_ = lean_box(0);
v___x_6081_ = ((lean_object*)(l_Lean_mkOr___closed__1));
v___x_6082_ = l_Lean_Expr_const___override(v___x_6081_, v___x_6080_);
return v___x_6082_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkOr(lean_object* v_p_6083_, lean_object* v_q_6084_){
_start:
{
lean_object* v___x_6085_; lean_object* v___x_6086_; 
v___x_6085_ = lean_obj_once(&l_Lean_mkOr___closed__2, &l_Lean_mkOr___closed__2_once, _init_l_Lean_mkOr___closed__2);
v___x_6086_ = l_Lean_mkAppB(v___x_6085_, v_p_6083_, v_q_6084_);
return v___x_6086_;
}
}
static lean_object* _init_l_Lean_mkAnd___closed__2(void){
_start:
{
lean_object* v___x_6090_; lean_object* v___x_6091_; lean_object* v___x_6092_; 
v___x_6090_ = lean_box(0);
v___x_6091_ = ((lean_object*)(l_Lean_mkAnd___closed__1));
v___x_6092_ = l_Lean_Expr_const___override(v___x_6091_, v___x_6090_);
return v___x_6092_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAnd(lean_object* v_p_6093_, lean_object* v_q_6094_){
_start:
{
lean_object* v___x_6095_; lean_object* v___x_6096_; 
v___x_6095_ = lean_obj_once(&l_Lean_mkAnd___closed__2, &l_Lean_mkAnd___closed__2_once, _init_l_Lean_mkAnd___closed__2);
v___x_6096_ = l_Lean_mkAppB(v___x_6095_, v_p_6093_, v_q_6094_);
return v___x_6096_;
}
}
static lean_object* _init_l_Lean_mkAndN___closed__0(void){
_start:
{
lean_object* v___x_6097_; lean_object* v___x_6098_; lean_object* v___x_6099_; 
v___x_6097_ = lean_box(0);
v___x_6098_ = ((lean_object*)(l_Lean_Expr_isTrue___closed__1));
v___x_6099_ = l_Lean_Expr_const___override(v___x_6098_, v___x_6097_);
return v___x_6099_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAndN(lean_object* v_x_6100_){
_start:
{
if (lean_obj_tag(v_x_6100_) == 0)
{
lean_object* v___x_6101_; 
v___x_6101_ = lean_obj_once(&l_Lean_mkAndN___closed__0, &l_Lean_mkAndN___closed__0_once, _init_l_Lean_mkAndN___closed__0);
return v___x_6101_;
}
else
{
lean_object* v_tail_6102_; 
v_tail_6102_ = lean_ctor_get(v_x_6100_, 1);
if (lean_obj_tag(v_tail_6102_) == 0)
{
lean_object* v_head_6103_; 
v_head_6103_ = lean_ctor_get(v_x_6100_, 0);
lean_inc(v_head_6103_);
lean_dec_ref_known(v_x_6100_, 2);
return v_head_6103_;
}
else
{
lean_object* v_head_6104_; lean_object* v___x_6105_; lean_object* v___x_6106_; 
lean_inc_ref(v_tail_6102_);
v_head_6104_ = lean_ctor_get(v_x_6100_, 0);
lean_inc(v_head_6104_);
lean_dec_ref_known(v_x_6100_, 2);
v___x_6105_ = l_Lean_mkAndN(v_tail_6102_);
v___x_6106_ = l_Lean_mkAnd(v_head_6104_, v___x_6105_);
return v___x_6106_;
}
}
}
}
static lean_object* _init_l_Lean_mkEM___closed__3(void){
_start:
{
lean_object* v___x_6112_; lean_object* v___x_6113_; lean_object* v___x_6114_; 
v___x_6112_ = lean_box(0);
v___x_6113_ = ((lean_object*)(l_Lean_mkEM___closed__2));
v___x_6114_ = l_Lean_Expr_const___override(v___x_6113_, v___x_6112_);
return v___x_6114_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkEM(lean_object* v_p_6115_){
_start:
{
lean_object* v___x_6116_; lean_object* v___x_6117_; 
v___x_6116_ = lean_obj_once(&l_Lean_mkEM___closed__3, &l_Lean_mkEM___closed__3_once, _init_l_Lean_mkEM___closed__3);
v___x_6117_ = l_Lean_Expr_app___override(v___x_6116_, v_p_6115_);
return v___x_6117_;
}
}
static lean_object* _init_l_Lean_mkIff___closed__2(void){
_start:
{
lean_object* v___x_6121_; lean_object* v___x_6122_; lean_object* v___x_6123_; 
v___x_6121_ = lean_box(0);
v___x_6122_ = ((lean_object*)(l_Lean_mkIff___closed__1));
v___x_6123_ = l_Lean_Expr_const___override(v___x_6122_, v___x_6121_);
return v___x_6123_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIff(lean_object* v_p_6124_, lean_object* v_q_6125_){
_start:
{
lean_object* v___x_6126_; lean_object* v___x_6127_; 
v___x_6126_ = lean_obj_once(&l_Lean_mkIff___closed__2, &l_Lean_mkIff___closed__2_once, _init_l_Lean_mkIff___closed__2);
v___x_6127_ = l_Lean_mkAppB(v___x_6126_, v_p_6124_, v_q_6125_);
return v___x_6127_;
}
}
static lean_object* _init_l_Lean_Nat_mkType(void){
_start:
{
lean_object* v___x_6128_; 
v___x_6128_ = lean_obj_once(&l_Lean_Literal_type___closed__2, &l_Lean_Literal_type___closed__2_once, _init_l_Lean_Literal_type___closed__2);
return v___x_6128_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstAdd___closed__2(void){
_start:
{
lean_object* v___x_6132_; lean_object* v___x_6133_; lean_object* v___x_6134_; 
v___x_6132_ = lean_box(0);
v___x_6133_ = ((lean_object*)(l_Lean_Nat_mkInstAdd___closed__1));
v___x_6134_ = l_Lean_Expr_const___override(v___x_6133_, v___x_6132_);
return v___x_6134_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstAdd(void){
_start:
{
lean_object* v___x_6135_; 
v___x_6135_ = lean_obj_once(&l_Lean_Nat_mkInstAdd___closed__2, &l_Lean_Nat_mkInstAdd___closed__2_once, _init_l_Lean_Nat_mkInstAdd___closed__2);
return v___x_6135_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHAdd___closed__2(void){
_start:
{
lean_object* v___x_6139_; lean_object* v___x_6140_; lean_object* v___x_6141_; 
v___x_6139_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6140_ = ((lean_object*)(l_Lean_Nat_mkInstHAdd___closed__1));
v___x_6141_ = l_Lean_Expr_const___override(v___x_6140_, v___x_6139_);
return v___x_6141_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHAdd___closed__3(void){
_start:
{
lean_object* v___x_6142_; lean_object* v___x_6143_; lean_object* v___x_6144_; lean_object* v___x_6145_; 
v___x_6142_ = l_Lean_Nat_mkInstAdd;
v___x_6143_ = l_Lean_Nat_mkType;
v___x_6144_ = lean_obj_once(&l_Lean_Nat_mkInstHAdd___closed__2, &l_Lean_Nat_mkInstHAdd___closed__2_once, _init_l_Lean_Nat_mkInstHAdd___closed__2);
v___x_6145_ = l_Lean_mkAppB(v___x_6144_, v___x_6143_, v___x_6142_);
return v___x_6145_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHAdd(void){
_start:
{
lean_object* v___x_6146_; 
v___x_6146_ = lean_obj_once(&l_Lean_Nat_mkInstHAdd___closed__3, &l_Lean_Nat_mkInstHAdd___closed__3_once, _init_l_Lean_Nat_mkInstHAdd___closed__3);
return v___x_6146_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstSub___closed__2(void){
_start:
{
lean_object* v___x_6150_; lean_object* v___x_6151_; lean_object* v___x_6152_; 
v___x_6150_ = lean_box(0);
v___x_6151_ = ((lean_object*)(l_Lean_Nat_mkInstSub___closed__1));
v___x_6152_ = l_Lean_Expr_const___override(v___x_6151_, v___x_6150_);
return v___x_6152_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstSub(void){
_start:
{
lean_object* v___x_6153_; 
v___x_6153_ = lean_obj_once(&l_Lean_Nat_mkInstSub___closed__2, &l_Lean_Nat_mkInstSub___closed__2_once, _init_l_Lean_Nat_mkInstSub___closed__2);
return v___x_6153_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHSub___closed__2(void){
_start:
{
lean_object* v___x_6157_; lean_object* v___x_6158_; lean_object* v___x_6159_; 
v___x_6157_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6158_ = ((lean_object*)(l_Lean_Nat_mkInstHSub___closed__1));
v___x_6159_ = l_Lean_Expr_const___override(v___x_6158_, v___x_6157_);
return v___x_6159_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHSub___closed__3(void){
_start:
{
lean_object* v___x_6160_; lean_object* v___x_6161_; lean_object* v___x_6162_; lean_object* v___x_6163_; 
v___x_6160_ = l_Lean_Nat_mkInstSub;
v___x_6161_ = l_Lean_Nat_mkType;
v___x_6162_ = lean_obj_once(&l_Lean_Nat_mkInstHSub___closed__2, &l_Lean_Nat_mkInstHSub___closed__2_once, _init_l_Lean_Nat_mkInstHSub___closed__2);
v___x_6163_ = l_Lean_mkAppB(v___x_6162_, v___x_6161_, v___x_6160_);
return v___x_6163_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHSub(void){
_start:
{
lean_object* v___x_6164_; 
v___x_6164_ = lean_obj_once(&l_Lean_Nat_mkInstHSub___closed__3, &l_Lean_Nat_mkInstHSub___closed__3_once, _init_l_Lean_Nat_mkInstHSub___closed__3);
return v___x_6164_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstMul___closed__2(void){
_start:
{
lean_object* v___x_6168_; lean_object* v___x_6169_; lean_object* v___x_6170_; 
v___x_6168_ = lean_box(0);
v___x_6169_ = ((lean_object*)(l_Lean_Nat_mkInstMul___closed__1));
v___x_6170_ = l_Lean_Expr_const___override(v___x_6169_, v___x_6168_);
return v___x_6170_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstMul(void){
_start:
{
lean_object* v___x_6171_; 
v___x_6171_ = lean_obj_once(&l_Lean_Nat_mkInstMul___closed__2, &l_Lean_Nat_mkInstMul___closed__2_once, _init_l_Lean_Nat_mkInstMul___closed__2);
return v___x_6171_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMul___closed__2(void){
_start:
{
lean_object* v___x_6175_; lean_object* v___x_6176_; lean_object* v___x_6177_; 
v___x_6175_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6176_ = ((lean_object*)(l_Lean_Nat_mkInstHMul___closed__1));
v___x_6177_ = l_Lean_Expr_const___override(v___x_6176_, v___x_6175_);
return v___x_6177_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMul___closed__3(void){
_start:
{
lean_object* v___x_6178_; lean_object* v___x_6179_; lean_object* v___x_6180_; lean_object* v___x_6181_; 
v___x_6178_ = l_Lean_Nat_mkInstMul;
v___x_6179_ = l_Lean_Nat_mkType;
v___x_6180_ = lean_obj_once(&l_Lean_Nat_mkInstHMul___closed__2, &l_Lean_Nat_mkInstHMul___closed__2_once, _init_l_Lean_Nat_mkInstHMul___closed__2);
v___x_6181_ = l_Lean_mkAppB(v___x_6180_, v___x_6179_, v___x_6178_);
return v___x_6181_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMul(void){
_start:
{
lean_object* v___x_6182_; 
v___x_6182_ = lean_obj_once(&l_Lean_Nat_mkInstHMul___closed__3, &l_Lean_Nat_mkInstHMul___closed__3_once, _init_l_Lean_Nat_mkInstHMul___closed__3);
return v___x_6182_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstDiv___closed__2(void){
_start:
{
lean_object* v___x_6187_; lean_object* v___x_6188_; lean_object* v___x_6189_; 
v___x_6187_ = lean_box(0);
v___x_6188_ = ((lean_object*)(l_Lean_Nat_mkInstDiv___closed__1));
v___x_6189_ = l_Lean_Expr_const___override(v___x_6188_, v___x_6187_);
return v___x_6189_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstDiv(void){
_start:
{
lean_object* v___x_6190_; 
v___x_6190_ = lean_obj_once(&l_Lean_Nat_mkInstDiv___closed__2, &l_Lean_Nat_mkInstDiv___closed__2_once, _init_l_Lean_Nat_mkInstDiv___closed__2);
return v___x_6190_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHDiv___closed__2(void){
_start:
{
lean_object* v___x_6194_; lean_object* v___x_6195_; lean_object* v___x_6196_; 
v___x_6194_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6195_ = ((lean_object*)(l_Lean_Nat_mkInstHDiv___closed__1));
v___x_6196_ = l_Lean_Expr_const___override(v___x_6195_, v___x_6194_);
return v___x_6196_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHDiv___closed__3(void){
_start:
{
lean_object* v___x_6197_; lean_object* v___x_6198_; lean_object* v___x_6199_; lean_object* v___x_6200_; 
v___x_6197_ = l_Lean_Nat_mkInstDiv;
v___x_6198_ = l_Lean_Nat_mkType;
v___x_6199_ = lean_obj_once(&l_Lean_Nat_mkInstHDiv___closed__2, &l_Lean_Nat_mkInstHDiv___closed__2_once, _init_l_Lean_Nat_mkInstHDiv___closed__2);
v___x_6200_ = l_Lean_mkAppB(v___x_6199_, v___x_6198_, v___x_6197_);
return v___x_6200_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHDiv(void){
_start:
{
lean_object* v___x_6201_; 
v___x_6201_ = lean_obj_once(&l_Lean_Nat_mkInstHDiv___closed__3, &l_Lean_Nat_mkInstHDiv___closed__3_once, _init_l_Lean_Nat_mkInstHDiv___closed__3);
return v___x_6201_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstMod___closed__2(void){
_start:
{
lean_object* v___x_6206_; lean_object* v___x_6207_; lean_object* v___x_6208_; 
v___x_6206_ = lean_box(0);
v___x_6207_ = ((lean_object*)(l_Lean_Nat_mkInstMod___closed__1));
v___x_6208_ = l_Lean_Expr_const___override(v___x_6207_, v___x_6206_);
return v___x_6208_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstMod(void){
_start:
{
lean_object* v___x_6209_; 
v___x_6209_ = lean_obj_once(&l_Lean_Nat_mkInstMod___closed__2, &l_Lean_Nat_mkInstMod___closed__2_once, _init_l_Lean_Nat_mkInstMod___closed__2);
return v___x_6209_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMod___closed__2(void){
_start:
{
lean_object* v___x_6213_; lean_object* v___x_6214_; lean_object* v___x_6215_; 
v___x_6213_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6214_ = ((lean_object*)(l_Lean_Nat_mkInstHMod___closed__1));
v___x_6215_ = l_Lean_Expr_const___override(v___x_6214_, v___x_6213_);
return v___x_6215_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMod___closed__3(void){
_start:
{
lean_object* v___x_6216_; lean_object* v___x_6217_; lean_object* v___x_6218_; lean_object* v___x_6219_; 
v___x_6216_ = l_Lean_Nat_mkInstMod;
v___x_6217_ = l_Lean_Nat_mkType;
v___x_6218_ = lean_obj_once(&l_Lean_Nat_mkInstHMod___closed__2, &l_Lean_Nat_mkInstHMod___closed__2_once, _init_l_Lean_Nat_mkInstHMod___closed__2);
v___x_6219_ = l_Lean_mkAppB(v___x_6218_, v___x_6217_, v___x_6216_);
return v___x_6219_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHMod(void){
_start:
{
lean_object* v___x_6220_; 
v___x_6220_ = lean_obj_once(&l_Lean_Nat_mkInstHMod___closed__3, &l_Lean_Nat_mkInstHMod___closed__3_once, _init_l_Lean_Nat_mkInstHMod___closed__3);
return v___x_6220_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstNatPow___closed__2(void){
_start:
{
lean_object* v___x_6224_; lean_object* v___x_6225_; lean_object* v___x_6226_; 
v___x_6224_ = lean_box(0);
v___x_6225_ = ((lean_object*)(l_Lean_Nat_mkInstNatPow___closed__1));
v___x_6226_ = l_Lean_Expr_const___override(v___x_6225_, v___x_6224_);
return v___x_6226_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstNatPow(void){
_start:
{
lean_object* v___x_6227_; 
v___x_6227_ = lean_obj_once(&l_Lean_Nat_mkInstNatPow___closed__2, &l_Lean_Nat_mkInstNatPow___closed__2_once, _init_l_Lean_Nat_mkInstNatPow___closed__2);
return v___x_6227_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstPow___closed__2(void){
_start:
{
lean_object* v___x_6231_; lean_object* v___x_6232_; lean_object* v___x_6233_; 
v___x_6231_ = ((lean_object*)(l_Lean_mkNatLitCore___closed__3));
v___x_6232_ = ((lean_object*)(l_Lean_Nat_mkInstPow___closed__1));
v___x_6233_ = l_Lean_Expr_const___override(v___x_6232_, v___x_6231_);
return v___x_6233_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstPow___closed__3(void){
_start:
{
lean_object* v___x_6234_; lean_object* v___x_6235_; lean_object* v___x_6236_; lean_object* v___x_6237_; 
v___x_6234_ = l_Lean_Nat_mkInstNatPow;
v___x_6235_ = l_Lean_Nat_mkType;
v___x_6236_ = lean_obj_once(&l_Lean_Nat_mkInstPow___closed__2, &l_Lean_Nat_mkInstPow___closed__2_once, _init_l_Lean_Nat_mkInstPow___closed__2);
v___x_6237_ = l_Lean_mkAppB(v___x_6236_, v___x_6235_, v___x_6234_);
return v___x_6237_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstPow(void){
_start:
{
lean_object* v___x_6238_; 
v___x_6238_ = lean_obj_once(&l_Lean_Nat_mkInstPow___closed__3, &l_Lean_Nat_mkInstPow___closed__3_once, _init_l_Lean_Nat_mkInstPow___closed__3);
return v___x_6238_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHPow___closed__3(void){
_start:
{
lean_object* v___x_6245_; lean_object* v___x_6246_; lean_object* v___x_6247_; 
v___x_6245_ = ((lean_object*)(l_Lean_Nat_mkInstHPow___closed__2));
v___x_6246_ = ((lean_object*)(l_Lean_Nat_mkInstHPow___closed__1));
v___x_6247_ = l_Lean_Expr_const___override(v___x_6246_, v___x_6245_);
return v___x_6247_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHPow___closed__4(void){
_start:
{
lean_object* v___x_6248_; lean_object* v___x_6249_; lean_object* v___x_6250_; lean_object* v___x_6251_; 
v___x_6248_ = l_Lean_Nat_mkInstPow;
v___x_6249_ = l_Lean_Nat_mkType;
v___x_6250_ = lean_obj_once(&l_Lean_Nat_mkInstHPow___closed__3, &l_Lean_Nat_mkInstHPow___closed__3_once, _init_l_Lean_Nat_mkInstHPow___closed__3);
v___x_6251_ = l_Lean_mkApp3(v___x_6250_, v___x_6249_, v___x_6249_, v___x_6248_);
return v___x_6251_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstHPow(void){
_start:
{
lean_object* v___x_6252_; 
v___x_6252_ = lean_obj_once(&l_Lean_Nat_mkInstHPow___closed__4, &l_Lean_Nat_mkInstHPow___closed__4_once, _init_l_Lean_Nat_mkInstHPow___closed__4);
return v___x_6252_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstLT___closed__2(void){
_start:
{
lean_object* v___x_6256_; lean_object* v___x_6257_; lean_object* v___x_6258_; 
v___x_6256_ = lean_box(0);
v___x_6257_ = ((lean_object*)(l_Lean_Nat_mkInstLT___closed__1));
v___x_6258_ = l_Lean_Expr_const___override(v___x_6257_, v___x_6256_);
return v___x_6258_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstLT(void){
_start:
{
lean_object* v___x_6259_; 
v___x_6259_ = lean_obj_once(&l_Lean_Nat_mkInstLT___closed__2, &l_Lean_Nat_mkInstLT___closed__2_once, _init_l_Lean_Nat_mkInstLT___closed__2);
return v___x_6259_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstLE___closed__2(void){
_start:
{
lean_object* v___x_6263_; lean_object* v___x_6264_; lean_object* v___x_6265_; 
v___x_6263_ = lean_box(0);
v___x_6264_ = ((lean_object*)(l_Lean_Nat_mkInstLE___closed__1));
v___x_6265_ = l_Lean_Expr_const___override(v___x_6264_, v___x_6263_);
return v___x_6265_;
}
}
static lean_object* _init_l_Lean_Nat_mkInstLE(void){
_start:
{
lean_object* v___x_6266_; 
v___x_6266_ = lean_obj_once(&l_Lean_Nat_mkInstLE___closed__2, &l_Lean_Nat_mkInstLE___closed__2_once, _init_l_Lean_Nat_mkInstLE___closed__2);
return v___x_6266_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3(void){
_start:
{
lean_object* v___x_6272_; lean_object* v___x_6273_; 
v___x_6272_ = lean_unsigned_to_nat(0u);
v___x_6273_ = l_Lean_Level_ofNat(v___x_6272_);
return v___x_6273_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4(void){
_start:
{
lean_object* v___x_6274_; lean_object* v___x_6275_; lean_object* v___x_6276_; 
v___x_6274_ = lean_box(0);
v___x_6275_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__3, &l___private_Lean_Expr_0__Lean_natAddFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3);
v___x_6276_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6276_, 0, v___x_6275_);
lean_ctor_set(v___x_6276_, 1, v___x_6274_);
return v___x_6276_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__5(void){
_start:
{
lean_object* v___x_6277_; lean_object* v___x_6278_; lean_object* v___x_6279_; 
v___x_6277_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6278_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__3, &l___private_Lean_Expr_0__Lean_natAddFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3);
v___x_6279_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6279_, 0, v___x_6278_);
lean_ctor_set(v___x_6279_, 1, v___x_6277_);
return v___x_6279_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6(void){
_start:
{
lean_object* v___x_6280_; lean_object* v___x_6281_; lean_object* v___x_6282_; 
v___x_6280_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__5, &l___private_Lean_Expr_0__Lean_natAddFn___closed__5_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__5);
v___x_6281_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__3, &l___private_Lean_Expr_0__Lean_natAddFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3);
v___x_6282_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6282_, 0, v___x_6281_);
lean_ctor_set(v___x_6282_, 1, v___x_6280_);
return v___x_6282_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__7(void){
_start:
{
lean_object* v___x_6283_; lean_object* v___x_6284_; lean_object* v___x_6285_; 
v___x_6283_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6284_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natAddFn___closed__2));
v___x_6285_ = l_Lean_Expr_const___override(v___x_6284_, v___x_6283_);
return v___x_6285_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__8(void){
_start:
{
lean_object* v___x_6286_; lean_object* v___x_6287_; lean_object* v___x_6288_; lean_object* v___x_6289_; 
v___x_6286_ = l_Lean_Nat_mkInstHAdd;
v___x_6287_ = l_Lean_Nat_mkType;
v___x_6288_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__7, &l___private_Lean_Expr_0__Lean_natAddFn___closed__7_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__7);
v___x_6289_ = l_Lean_mkApp4(v___x_6288_, v___x_6287_, v___x_6287_, v___x_6287_, v___x_6286_);
return v___x_6289_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natAddFn(void){
_start:
{
lean_object* v___x_6290_; 
v___x_6290_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__8, &l___private_Lean_Expr_0__Lean_natAddFn___closed__8_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__8);
return v___x_6290_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__3(void){
_start:
{
lean_object* v___x_6296_; lean_object* v___x_6297_; lean_object* v___x_6298_; 
v___x_6296_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6297_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natSubFn___closed__2));
v___x_6298_ = l_Lean_Expr_const___override(v___x_6297_, v___x_6296_);
return v___x_6298_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__4(void){
_start:
{
lean_object* v___x_6299_; lean_object* v___x_6300_; lean_object* v___x_6301_; lean_object* v___x_6302_; 
v___x_6299_ = l_Lean_Nat_mkInstHSub;
v___x_6300_ = l_Lean_Nat_mkType;
v___x_6301_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natSubFn___closed__3, &l___private_Lean_Expr_0__Lean_natSubFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__3);
v___x_6302_ = l_Lean_mkApp4(v___x_6301_, v___x_6300_, v___x_6300_, v___x_6300_, v___x_6299_);
return v___x_6302_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natSubFn(void){
_start:
{
lean_object* v___x_6303_; 
v___x_6303_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natSubFn___closed__4, &l___private_Lean_Expr_0__Lean_natSubFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__4);
return v___x_6303_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__3(void){
_start:
{
lean_object* v___x_6309_; lean_object* v___x_6310_; lean_object* v___x_6311_; 
v___x_6309_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6310_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natMulFn___closed__2));
v___x_6311_ = l_Lean_Expr_const___override(v___x_6310_, v___x_6309_);
return v___x_6311_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__4(void){
_start:
{
lean_object* v___x_6312_; lean_object* v___x_6313_; lean_object* v___x_6314_; lean_object* v___x_6315_; 
v___x_6312_ = l_Lean_Nat_mkInstHMul;
v___x_6313_ = l_Lean_Nat_mkType;
v___x_6314_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natMulFn___closed__3, &l___private_Lean_Expr_0__Lean_natMulFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__3);
v___x_6315_ = l_Lean_mkApp4(v___x_6314_, v___x_6313_, v___x_6313_, v___x_6313_, v___x_6312_);
return v___x_6315_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natMulFn(void){
_start:
{
lean_object* v___x_6316_; 
v___x_6316_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natMulFn___closed__4, &l___private_Lean_Expr_0__Lean_natMulFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__4);
return v___x_6316_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__3(void){
_start:
{
lean_object* v___x_6322_; lean_object* v___x_6323_; lean_object* v___x_6324_; 
v___x_6322_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6323_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natPowFn___closed__2));
v___x_6324_ = l_Lean_Expr_const___override(v___x_6323_, v___x_6322_);
return v___x_6324_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__4(void){
_start:
{
lean_object* v___x_6325_; lean_object* v___x_6326_; lean_object* v___x_6327_; lean_object* v___x_6328_; 
v___x_6325_ = l_Lean_Nat_mkInstHPow;
v___x_6326_ = l_Lean_Nat_mkType;
v___x_6327_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natPowFn___closed__3, &l___private_Lean_Expr_0__Lean_natPowFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__3);
v___x_6328_ = l_Lean_mkApp4(v___x_6327_, v___x_6326_, v___x_6326_, v___x_6326_, v___x_6325_);
return v___x_6328_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natPowFn(void){
_start:
{
lean_object* v___x_6329_; 
v___x_6329_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natPowFn___closed__4, &l___private_Lean_Expr_0__Lean_natPowFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__4);
return v___x_6329_;
}
}
static lean_object* _init_l_Lean_mkNatSucc___closed__2(void){
_start:
{
lean_object* v___x_6334_; lean_object* v___x_6335_; lean_object* v___x_6336_; 
v___x_6334_ = lean_box(0);
v___x_6335_ = ((lean_object*)(l_Lean_mkNatSucc___closed__1));
v___x_6336_ = l_Lean_Expr_const___override(v___x_6335_, v___x_6334_);
return v___x_6336_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatSucc(lean_object* v_a_6337_){
_start:
{
lean_object* v___x_6338_; lean_object* v___x_6339_; 
v___x_6338_ = lean_obj_once(&l_Lean_mkNatSucc___closed__2, &l_Lean_mkNatSucc___closed__2_once, _init_l_Lean_mkNatSucc___closed__2);
v___x_6339_ = l_Lean_Expr_app___override(v___x_6338_, v_a_6337_);
return v___x_6339_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatAdd(lean_object* v_a_6340_, lean_object* v_b_6341_){
_start:
{
lean_object* v___x_6342_; lean_object* v___x_6343_; 
v___x_6342_ = l___private_Lean_Expr_0__Lean_natAddFn;
v___x_6343_ = l_Lean_mkAppB(v___x_6342_, v_a_6340_, v_b_6341_);
return v___x_6343_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatSub(lean_object* v_a_6344_, lean_object* v_b_6345_){
_start:
{
lean_object* v___x_6346_; lean_object* v___x_6347_; 
v___x_6346_ = l___private_Lean_Expr_0__Lean_natSubFn;
v___x_6347_ = l_Lean_mkAppB(v___x_6346_, v_a_6344_, v_b_6345_);
return v___x_6347_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatMul(lean_object* v_a_6348_, lean_object* v_b_6349_){
_start:
{
lean_object* v___x_6350_; lean_object* v___x_6351_; 
v___x_6350_ = l___private_Lean_Expr_0__Lean_natMulFn;
v___x_6351_ = l_Lean_mkAppB(v___x_6350_, v_a_6348_, v_b_6349_);
return v___x_6351_;
}
}
static lean_object* _init_l_Lean_mkNatDiv___closed__3(void){
_start:
{
lean_object* v___x_6357_; lean_object* v___x_6358_; lean_object* v___x_6359_; 
v___x_6357_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6358_ = ((lean_object*)(l_Lean_mkNatDiv___closed__2));
v___x_6359_ = l_Lean_Expr_const___override(v___x_6358_, v___x_6357_);
return v___x_6359_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatDiv(lean_object* v_a_6360_, lean_object* v_b_6361_){
_start:
{
lean_object* v___x_6362_; lean_object* v___x_6363_; lean_object* v___x_6364_; lean_object* v___x_6365_; 
v___x_6362_ = lean_obj_once(&l_Lean_mkNatDiv___closed__3, &l_Lean_mkNatDiv___closed__3_once, _init_l_Lean_mkNatDiv___closed__3);
v___x_6363_ = l_Lean_Nat_mkType;
v___x_6364_ = l_Lean_Nat_mkInstHDiv;
v___x_6365_ = l_Lean_mkApp6(v___x_6362_, v___x_6363_, v___x_6363_, v___x_6363_, v___x_6364_, v_a_6360_, v_b_6361_);
return v___x_6365_;
}
}
static lean_object* _init_l_Lean_mkNatMod___closed__3(void){
_start:
{
lean_object* v___x_6371_; lean_object* v___x_6372_; lean_object* v___x_6373_; 
v___x_6371_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__6, &l___private_Lean_Expr_0__Lean_natAddFn___closed__6_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__6);
v___x_6372_ = ((lean_object*)(l_Lean_mkNatMod___closed__2));
v___x_6373_ = l_Lean_Expr_const___override(v___x_6372_, v___x_6371_);
return v___x_6373_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatMod(lean_object* v_a_6374_, lean_object* v_b_6375_){
_start:
{
lean_object* v___x_6376_; lean_object* v___x_6377_; lean_object* v___x_6378_; lean_object* v___x_6379_; 
v___x_6376_ = lean_obj_once(&l_Lean_mkNatMod___closed__3, &l_Lean_mkNatMod___closed__3_once, _init_l_Lean_mkNatMod___closed__3);
v___x_6377_ = l_Lean_Nat_mkType;
v___x_6378_ = l_Lean_Nat_mkInstHMod;
v___x_6379_ = l_Lean_mkApp6(v___x_6376_, v___x_6377_, v___x_6377_, v___x_6377_, v___x_6378_, v_a_6374_, v_b_6375_);
return v___x_6379_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatPow(lean_object* v_a_6380_, lean_object* v_b_6381_){
_start:
{
lean_object* v___x_6382_; lean_object* v___x_6383_; 
v___x_6382_ = l___private_Lean_Expr_0__Lean_natPowFn;
v___x_6383_ = l_Lean_mkAppB(v___x_6382_, v_a_6380_, v_b_6381_);
return v___x_6383_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__3(void){
_start:
{
lean_object* v___x_6389_; lean_object* v___x_6390_; lean_object* v___x_6391_; 
v___x_6389_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6390_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_natLEPred___closed__2));
v___x_6391_ = l_Lean_Expr_const___override(v___x_6390_, v___x_6389_);
return v___x_6391_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__4(void){
_start:
{
lean_object* v___x_6392_; lean_object* v___x_6393_; lean_object* v___x_6394_; lean_object* v___x_6395_; 
v___x_6392_ = l_Lean_Nat_mkInstLE;
v___x_6393_ = l_Lean_Nat_mkType;
v___x_6394_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natLEPred___closed__3, &l___private_Lean_Expr_0__Lean_natLEPred___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__3);
v___x_6395_ = l_Lean_mkAppB(v___x_6394_, v___x_6393_, v___x_6392_);
return v___x_6395_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natLEPred(void){
_start:
{
lean_object* v___x_6396_; 
v___x_6396_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natLEPred___closed__4, &l___private_Lean_Expr_0__Lean_natLEPred___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__4);
return v___x_6396_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatLE(lean_object* v_a_6397_, lean_object* v_b_6398_){
_start:
{
lean_object* v___x_6399_; lean_object* v___x_6400_; 
v___x_6399_ = l___private_Lean_Expr_0__Lean_natLEPred;
v___x_6400_ = l_Lean_mkAppB(v___x_6399_, v_a_6397_, v_b_6398_);
return v___x_6400_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__0(void){
_start:
{
lean_object* v___x_6401_; lean_object* v___x_6402_; 
v___x_6401_ = lean_unsigned_to_nat(1u);
v___x_6402_ = l_Lean_Level_ofNat(v___x_6401_);
return v___x_6402_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__1(void){
_start:
{
lean_object* v___x_6403_; lean_object* v___x_6404_; lean_object* v___x_6405_; 
v___x_6403_ = lean_box(0);
v___x_6404_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__0, &l___private_Lean_Expr_0__Lean_natEqPred___closed__0_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__0);
v___x_6405_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6405_, 0, v___x_6404_);
lean_ctor_set(v___x_6405_, 1, v___x_6403_);
return v___x_6405_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2(void){
_start:
{
lean_object* v___x_6406_; lean_object* v___x_6407_; lean_object* v___x_6408_; 
v___x_6406_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__1, &l___private_Lean_Expr_0__Lean_natEqPred___closed__1_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__1);
v___x_6407_ = ((lean_object*)(l_Lean_isLHSGoal_x3f___closed__1));
v___x_6408_ = l_Lean_Expr_const___override(v___x_6407_, v___x_6406_);
return v___x_6408_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__3(void){
_start:
{
lean_object* v___x_6409_; lean_object* v___x_6410_; lean_object* v___x_6411_; 
v___x_6409_ = l_Lean_Nat_mkType;
v___x_6410_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_6411_ = l_Lean_Expr_app___override(v___x_6410_, v___x_6409_);
return v___x_6411_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_natEqPred(void){
_start:
{
lean_object* v___x_6412_; 
v___x_6412_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__3, &l___private_Lean_Expr_0__Lean_natEqPred___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__3);
return v___x_6412_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNatEq(lean_object* v_a_6413_, lean_object* v_b_6414_){
_start:
{
lean_object* v___x_6415_; lean_object* v___x_6416_; 
v___x_6415_ = l___private_Lean_Expr_0__Lean_natEqPred;
v___x_6416_ = l_Lean_mkAppB(v___x_6415_, v_a_6413_, v_b_6414_);
return v___x_6416_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_propEq___closed__0(void){
_start:
{
lean_object* v___x_6417_; lean_object* v___x_6418_; 
v___x_6417_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__3, &l___private_Lean_Expr_0__Lean_natAddFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__3);
v___x_6418_ = l_Lean_Expr_sort___override(v___x_6417_);
return v___x_6418_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_propEq___closed__1(void){
_start:
{
lean_object* v___x_6419_; lean_object* v___x_6420_; lean_object* v___x_6421_; 
v___x_6419_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_propEq___closed__0, &l___private_Lean_Expr_0__Lean_propEq___closed__0_once, _init_l___private_Lean_Expr_0__Lean_propEq___closed__0);
v___x_6420_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_6421_ = l_Lean_Expr_app___override(v___x_6420_, v___x_6419_);
return v___x_6421_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_propEq(void){
_start:
{
lean_object* v___x_6422_; 
v___x_6422_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_propEq___closed__1, &l___private_Lean_Expr_0__Lean_propEq___closed__1_once, _init_l___private_Lean_Expr_0__Lean_propEq___closed__1);
return v___x_6422_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPropEq(lean_object* v_a_6423_, lean_object* v_b_6424_){
_start:
{
lean_object* v___x_6425_; lean_object* v___x_6426_; 
v___x_6425_ = l___private_Lean_Expr_0__Lean_propEq;
v___x_6426_ = l_Lean_mkAppB(v___x_6425_, v_a_6423_, v_b_6424_);
return v___x_6426_;
}
}
static lean_object* _init_l_Lean_Int_mkType___closed__2(void){
_start:
{
lean_object* v___x_6430_; lean_object* v___x_6431_; lean_object* v___x_6432_; 
v___x_6430_ = lean_box(0);
v___x_6431_ = ((lean_object*)(l_Lean_Int_mkType___closed__1));
v___x_6432_ = l_Lean_Expr_const___override(v___x_6431_, v___x_6430_);
return v___x_6432_;
}
}
static lean_object* _init_l_Lean_Int_mkType(void){
_start:
{
lean_object* v___x_6433_; 
v___x_6433_ = lean_obj_once(&l_Lean_Int_mkType___closed__2, &l_Lean_Int_mkType___closed__2_once, _init_l_Lean_Int_mkType___closed__2);
return v___x_6433_;
}
}
static lean_object* _init_l_Lean_Int_mkInstNeg___closed__2(void){
_start:
{
lean_object* v___x_6438_; lean_object* v___x_6439_; lean_object* v___x_6440_; 
v___x_6438_ = lean_box(0);
v___x_6439_ = ((lean_object*)(l_Lean_Int_mkInstNeg___closed__1));
v___x_6440_ = l_Lean_Expr_const___override(v___x_6439_, v___x_6438_);
return v___x_6440_;
}
}
static lean_object* _init_l_Lean_Int_mkInstNeg(void){
_start:
{
lean_object* v___x_6441_; 
v___x_6441_ = lean_obj_once(&l_Lean_Int_mkInstNeg___closed__2, &l_Lean_Int_mkInstNeg___closed__2_once, _init_l_Lean_Int_mkInstNeg___closed__2);
return v___x_6441_;
}
}
static lean_object* _init_l_Lean_Int_mkInstAdd___closed__2(void){
_start:
{
lean_object* v___x_6446_; lean_object* v___x_6447_; lean_object* v___x_6448_; 
v___x_6446_ = lean_box(0);
v___x_6447_ = ((lean_object*)(l_Lean_Int_mkInstAdd___closed__1));
v___x_6448_ = l_Lean_Expr_const___override(v___x_6447_, v___x_6446_);
return v___x_6448_;
}
}
static lean_object* _init_l_Lean_Int_mkInstAdd(void){
_start:
{
lean_object* v___x_6449_; 
v___x_6449_ = lean_obj_once(&l_Lean_Int_mkInstAdd___closed__2, &l_Lean_Int_mkInstAdd___closed__2_once, _init_l_Lean_Int_mkInstAdd___closed__2);
return v___x_6449_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHAdd___closed__0(void){
_start:
{
lean_object* v___x_6450_; lean_object* v___x_6451_; lean_object* v___x_6452_; lean_object* v___x_6453_; 
v___x_6450_ = l_Lean_Int_mkInstAdd;
v___x_6451_ = l_Lean_Int_mkType;
v___x_6452_ = lean_obj_once(&l_Lean_Nat_mkInstHAdd___closed__2, &l_Lean_Nat_mkInstHAdd___closed__2_once, _init_l_Lean_Nat_mkInstHAdd___closed__2);
v___x_6453_ = l_Lean_mkAppB(v___x_6452_, v___x_6451_, v___x_6450_);
return v___x_6453_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHAdd(void){
_start:
{
lean_object* v___x_6454_; 
v___x_6454_ = lean_obj_once(&l_Lean_Int_mkInstHAdd___closed__0, &l_Lean_Int_mkInstHAdd___closed__0_once, _init_l_Lean_Int_mkInstHAdd___closed__0);
return v___x_6454_;
}
}
static lean_object* _init_l_Lean_Int_mkInstSub___closed__2(void){
_start:
{
lean_object* v___x_6459_; lean_object* v___x_6460_; lean_object* v___x_6461_; 
v___x_6459_ = lean_box(0);
v___x_6460_ = ((lean_object*)(l_Lean_Int_mkInstSub___closed__1));
v___x_6461_ = l_Lean_Expr_const___override(v___x_6460_, v___x_6459_);
return v___x_6461_;
}
}
static lean_object* _init_l_Lean_Int_mkInstSub(void){
_start:
{
lean_object* v___x_6462_; 
v___x_6462_ = lean_obj_once(&l_Lean_Int_mkInstSub___closed__2, &l_Lean_Int_mkInstSub___closed__2_once, _init_l_Lean_Int_mkInstSub___closed__2);
return v___x_6462_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHSub___closed__0(void){
_start:
{
lean_object* v___x_6463_; lean_object* v___x_6464_; lean_object* v___x_6465_; lean_object* v___x_6466_; 
v___x_6463_ = l_Lean_Int_mkInstSub;
v___x_6464_ = l_Lean_Int_mkType;
v___x_6465_ = lean_obj_once(&l_Lean_Nat_mkInstHSub___closed__2, &l_Lean_Nat_mkInstHSub___closed__2_once, _init_l_Lean_Nat_mkInstHSub___closed__2);
v___x_6466_ = l_Lean_mkAppB(v___x_6465_, v___x_6464_, v___x_6463_);
return v___x_6466_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHSub(void){
_start:
{
lean_object* v___x_6467_; 
v___x_6467_ = lean_obj_once(&l_Lean_Int_mkInstHSub___closed__0, &l_Lean_Int_mkInstHSub___closed__0_once, _init_l_Lean_Int_mkInstHSub___closed__0);
return v___x_6467_;
}
}
static lean_object* _init_l_Lean_Int_mkInstMul___closed__2(void){
_start:
{
lean_object* v___x_6472_; lean_object* v___x_6473_; lean_object* v___x_6474_; 
v___x_6472_ = lean_box(0);
v___x_6473_ = ((lean_object*)(l_Lean_Int_mkInstMul___closed__1));
v___x_6474_ = l_Lean_Expr_const___override(v___x_6473_, v___x_6472_);
return v___x_6474_;
}
}
static lean_object* _init_l_Lean_Int_mkInstMul(void){
_start:
{
lean_object* v___x_6475_; 
v___x_6475_ = lean_obj_once(&l_Lean_Int_mkInstMul___closed__2, &l_Lean_Int_mkInstMul___closed__2_once, _init_l_Lean_Int_mkInstMul___closed__2);
return v___x_6475_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHMul___closed__0(void){
_start:
{
lean_object* v___x_6476_; lean_object* v___x_6477_; lean_object* v___x_6478_; lean_object* v___x_6479_; 
v___x_6476_ = l_Lean_Int_mkInstMul;
v___x_6477_ = l_Lean_Int_mkType;
v___x_6478_ = lean_obj_once(&l_Lean_Nat_mkInstHMul___closed__2, &l_Lean_Nat_mkInstHMul___closed__2_once, _init_l_Lean_Nat_mkInstHMul___closed__2);
v___x_6479_ = l_Lean_mkAppB(v___x_6478_, v___x_6477_, v___x_6476_);
return v___x_6479_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHMul(void){
_start:
{
lean_object* v___x_6480_; 
v___x_6480_ = lean_obj_once(&l_Lean_Int_mkInstHMul___closed__0, &l_Lean_Int_mkInstHMul___closed__0_once, _init_l_Lean_Int_mkInstHMul___closed__0);
return v___x_6480_;
}
}
static lean_object* _init_l_Lean_Int_mkInstDiv___closed__1(void){
_start:
{
lean_object* v___x_6484_; lean_object* v___x_6485_; lean_object* v___x_6486_; 
v___x_6484_ = lean_box(0);
v___x_6485_ = ((lean_object*)(l_Lean_Int_mkInstDiv___closed__0));
v___x_6486_ = l_Lean_Expr_const___override(v___x_6485_, v___x_6484_);
return v___x_6486_;
}
}
static lean_object* _init_l_Lean_Int_mkInstDiv(void){
_start:
{
lean_object* v___x_6487_; 
v___x_6487_ = lean_obj_once(&l_Lean_Int_mkInstDiv___closed__1, &l_Lean_Int_mkInstDiv___closed__1_once, _init_l_Lean_Int_mkInstDiv___closed__1);
return v___x_6487_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHDiv___closed__0(void){
_start:
{
lean_object* v___x_6488_; lean_object* v___x_6489_; lean_object* v___x_6490_; lean_object* v___x_6491_; 
v___x_6488_ = l_Lean_Int_mkInstDiv;
v___x_6489_ = l_Lean_Int_mkType;
v___x_6490_ = lean_obj_once(&l_Lean_Nat_mkInstHDiv___closed__2, &l_Lean_Nat_mkInstHDiv___closed__2_once, _init_l_Lean_Nat_mkInstHDiv___closed__2);
v___x_6491_ = l_Lean_mkAppB(v___x_6490_, v___x_6489_, v___x_6488_);
return v___x_6491_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHDiv(void){
_start:
{
lean_object* v___x_6492_; 
v___x_6492_ = lean_obj_once(&l_Lean_Int_mkInstHDiv___closed__0, &l_Lean_Int_mkInstHDiv___closed__0_once, _init_l_Lean_Int_mkInstHDiv___closed__0);
return v___x_6492_;
}
}
static lean_object* _init_l_Lean_Int_mkInstMod___closed__1(void){
_start:
{
lean_object* v___x_6496_; lean_object* v___x_6497_; lean_object* v___x_6498_; 
v___x_6496_ = lean_box(0);
v___x_6497_ = ((lean_object*)(l_Lean_Int_mkInstMod___closed__0));
v___x_6498_ = l_Lean_Expr_const___override(v___x_6497_, v___x_6496_);
return v___x_6498_;
}
}
static lean_object* _init_l_Lean_Int_mkInstMod(void){
_start:
{
lean_object* v___x_6499_; 
v___x_6499_ = lean_obj_once(&l_Lean_Int_mkInstMod___closed__1, &l_Lean_Int_mkInstMod___closed__1_once, _init_l_Lean_Int_mkInstMod___closed__1);
return v___x_6499_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHMod___closed__0(void){
_start:
{
lean_object* v___x_6500_; lean_object* v___x_6501_; lean_object* v___x_6502_; lean_object* v___x_6503_; 
v___x_6500_ = l_Lean_Int_mkInstMod;
v___x_6501_ = l_Lean_Int_mkType;
v___x_6502_ = lean_obj_once(&l_Lean_Nat_mkInstHMod___closed__2, &l_Lean_Nat_mkInstHMod___closed__2_once, _init_l_Lean_Nat_mkInstHMod___closed__2);
v___x_6503_ = l_Lean_mkAppB(v___x_6502_, v___x_6501_, v___x_6500_);
return v___x_6503_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHMod(void){
_start:
{
lean_object* v___x_6504_; 
v___x_6504_ = lean_obj_once(&l_Lean_Int_mkInstHMod___closed__0, &l_Lean_Int_mkInstHMod___closed__0_once, _init_l_Lean_Int_mkInstHMod___closed__0);
return v___x_6504_;
}
}
static lean_object* _init_l_Lean_Int_mkInstPow___closed__2(void){
_start:
{
lean_object* v___x_6509_; lean_object* v___x_6510_; lean_object* v___x_6511_; 
v___x_6509_ = lean_box(0);
v___x_6510_ = ((lean_object*)(l_Lean_Int_mkInstPow___closed__1));
v___x_6511_ = l_Lean_Expr_const___override(v___x_6510_, v___x_6509_);
return v___x_6511_;
}
}
static lean_object* _init_l_Lean_Int_mkInstPow(void){
_start:
{
lean_object* v___x_6512_; 
v___x_6512_ = lean_obj_once(&l_Lean_Int_mkInstPow___closed__2, &l_Lean_Int_mkInstPow___closed__2_once, _init_l_Lean_Int_mkInstPow___closed__2);
return v___x_6512_;
}
}
static lean_object* _init_l_Lean_Int_mkInstPowNat___closed__0(void){
_start:
{
lean_object* v___x_6513_; lean_object* v___x_6514_; lean_object* v___x_6515_; lean_object* v___x_6516_; 
v___x_6513_ = l_Lean_Int_mkInstPow;
v___x_6514_ = l_Lean_Int_mkType;
v___x_6515_ = lean_obj_once(&l_Lean_Nat_mkInstPow___closed__2, &l_Lean_Nat_mkInstPow___closed__2_once, _init_l_Lean_Nat_mkInstPow___closed__2);
v___x_6516_ = l_Lean_mkAppB(v___x_6515_, v___x_6514_, v___x_6513_);
return v___x_6516_;
}
}
static lean_object* _init_l_Lean_Int_mkInstPowNat(void){
_start:
{
lean_object* v___x_6517_; 
v___x_6517_ = lean_obj_once(&l_Lean_Int_mkInstPowNat___closed__0, &l_Lean_Int_mkInstPowNat___closed__0_once, _init_l_Lean_Int_mkInstPowNat___closed__0);
return v___x_6517_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHPow___closed__0(void){
_start:
{
lean_object* v___x_6518_; lean_object* v___x_6519_; lean_object* v___x_6520_; lean_object* v___x_6521_; lean_object* v___x_6522_; 
v___x_6518_ = l_Lean_Int_mkInstPowNat;
v___x_6519_ = l_Lean_Nat_mkType;
v___x_6520_ = l_Lean_Int_mkType;
v___x_6521_ = lean_obj_once(&l_Lean_Nat_mkInstHPow___closed__3, &l_Lean_Nat_mkInstHPow___closed__3_once, _init_l_Lean_Nat_mkInstHPow___closed__3);
v___x_6522_ = l_Lean_mkApp3(v___x_6521_, v___x_6520_, v___x_6519_, v___x_6518_);
return v___x_6522_;
}
}
static lean_object* _init_l_Lean_Int_mkInstHPow(void){
_start:
{
lean_object* v___x_6523_; 
v___x_6523_ = lean_obj_once(&l_Lean_Int_mkInstHPow___closed__0, &l_Lean_Int_mkInstHPow___closed__0_once, _init_l_Lean_Int_mkInstHPow___closed__0);
return v___x_6523_;
}
}
static lean_object* _init_l_Lean_Int_mkInstLT___closed__2(void){
_start:
{
lean_object* v___x_6528_; lean_object* v___x_6529_; lean_object* v___x_6530_; 
v___x_6528_ = lean_box(0);
v___x_6529_ = ((lean_object*)(l_Lean_Int_mkInstLT___closed__1));
v___x_6530_ = l_Lean_Expr_const___override(v___x_6529_, v___x_6528_);
return v___x_6530_;
}
}
static lean_object* _init_l_Lean_Int_mkInstLT(void){
_start:
{
lean_object* v___x_6531_; 
v___x_6531_ = lean_obj_once(&l_Lean_Int_mkInstLT___closed__2, &l_Lean_Int_mkInstLT___closed__2_once, _init_l_Lean_Int_mkInstLT___closed__2);
return v___x_6531_;
}
}
static lean_object* _init_l_Lean_Int_mkInstLE___closed__2(void){
_start:
{
lean_object* v___x_6536_; lean_object* v___x_6537_; lean_object* v___x_6538_; 
v___x_6536_ = lean_box(0);
v___x_6537_ = ((lean_object*)(l_Lean_Int_mkInstLE___closed__1));
v___x_6538_ = l_Lean_Expr_const___override(v___x_6537_, v___x_6536_);
return v___x_6538_;
}
}
static lean_object* _init_l_Lean_Int_mkInstLE(void){
_start:
{
lean_object* v___x_6539_; 
v___x_6539_ = lean_obj_once(&l_Lean_Int_mkInstLE___closed__2, &l_Lean_Int_mkInstLE___closed__2_once, _init_l_Lean_Int_mkInstLE___closed__2);
return v___x_6539_;
}
}
static lean_object* _init_l_Lean_Int_mkInstNatCast___closed__2(void){
_start:
{
lean_object* v___x_6543_; lean_object* v___x_6544_; lean_object* v___x_6545_; 
v___x_6543_ = lean_box(0);
v___x_6544_ = ((lean_object*)(l_Lean_Int_mkInstNatCast___closed__1));
v___x_6545_ = l_Lean_Expr_const___override(v___x_6544_, v___x_6543_);
return v___x_6545_;
}
}
static lean_object* _init_l_Lean_Int_mkInstNatCast(void){
_start:
{
lean_object* v___x_6546_; 
v___x_6546_ = lean_obj_once(&l_Lean_Int_mkInstNatCast___closed__2, &l_Lean_Int_mkInstNatCast___closed__2_once, _init_l_Lean_Int_mkInstNatCast___closed__2);
return v___x_6546_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNegFn___closed__0(void){
_start:
{
lean_object* v___x_6547_; lean_object* v___x_6548_; lean_object* v___x_6549_; 
v___x_6547_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6548_ = ((lean_object*)(l_Lean_Expr_int_x3f___closed__2));
v___x_6549_ = l_Lean_Expr_const___override(v___x_6548_, v___x_6547_);
return v___x_6549_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNegFn___closed__1(void){
_start:
{
lean_object* v___x_6550_; lean_object* v___x_6551_; lean_object* v___x_6552_; lean_object* v___x_6553_; 
v___x_6550_ = l_Lean_Int_mkInstNeg;
v___x_6551_ = l_Lean_Int_mkType;
v___x_6552_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intNegFn___closed__0, &l___private_Lean_Expr_0__Lean_intNegFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intNegFn___closed__0);
v___x_6553_ = l_Lean_mkAppB(v___x_6552_, v___x_6551_, v___x_6550_);
return v___x_6553_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNegFn(void){
_start:
{
lean_object* v___x_6554_; 
v___x_6554_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intNegFn___closed__1, &l___private_Lean_Expr_0__Lean_intNegFn___closed__1_once, _init_l___private_Lean_Expr_0__Lean_intNegFn___closed__1);
return v___x_6554_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intAddFn___closed__0(void){
_start:
{
lean_object* v___x_6555_; lean_object* v___x_6556_; lean_object* v___x_6557_; lean_object* v___x_6558_; 
v___x_6555_ = l_Lean_Int_mkInstHAdd;
v___x_6556_ = l_Lean_Int_mkType;
v___x_6557_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__7, &l___private_Lean_Expr_0__Lean_natAddFn___closed__7_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__7);
v___x_6558_ = l_Lean_mkApp4(v___x_6557_, v___x_6556_, v___x_6556_, v___x_6556_, v___x_6555_);
return v___x_6558_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intAddFn(void){
_start:
{
lean_object* v___x_6559_; 
v___x_6559_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intAddFn___closed__0, &l___private_Lean_Expr_0__Lean_intAddFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intAddFn___closed__0);
return v___x_6559_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intSubFn___closed__0(void){
_start:
{
lean_object* v___x_6560_; lean_object* v___x_6561_; lean_object* v___x_6562_; lean_object* v___x_6563_; 
v___x_6560_ = l_Lean_Int_mkInstHSub;
v___x_6561_ = l_Lean_Int_mkType;
v___x_6562_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natSubFn___closed__3, &l___private_Lean_Expr_0__Lean_natSubFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natSubFn___closed__3);
v___x_6563_ = l_Lean_mkApp4(v___x_6562_, v___x_6561_, v___x_6561_, v___x_6561_, v___x_6560_);
return v___x_6563_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intSubFn(void){
_start:
{
lean_object* v___x_6564_; 
v___x_6564_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intSubFn___closed__0, &l___private_Lean_Expr_0__Lean_intSubFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intSubFn___closed__0);
return v___x_6564_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intMulFn___closed__0(void){
_start:
{
lean_object* v___x_6565_; lean_object* v___x_6566_; lean_object* v___x_6567_; lean_object* v___x_6568_; 
v___x_6565_ = l_Lean_Int_mkInstHMul;
v___x_6566_ = l_Lean_Int_mkType;
v___x_6567_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natMulFn___closed__3, &l___private_Lean_Expr_0__Lean_natMulFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natMulFn___closed__3);
v___x_6568_ = l_Lean_mkApp4(v___x_6567_, v___x_6566_, v___x_6566_, v___x_6566_, v___x_6565_);
return v___x_6568_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intMulFn(void){
_start:
{
lean_object* v___x_6569_; 
v___x_6569_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intMulFn___closed__0, &l___private_Lean_Expr_0__Lean_intMulFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intMulFn___closed__0);
return v___x_6569_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intDivFn___closed__0(void){
_start:
{
lean_object* v___x_6570_; lean_object* v___x_6571_; lean_object* v___x_6572_; lean_object* v___x_6573_; 
v___x_6570_ = l_Lean_Int_mkInstHDiv;
v___x_6571_ = l_Lean_Int_mkType;
v___x_6572_ = lean_obj_once(&l_Lean_mkNatDiv___closed__3, &l_Lean_mkNatDiv___closed__3_once, _init_l_Lean_mkNatDiv___closed__3);
v___x_6573_ = l_Lean_mkApp4(v___x_6572_, v___x_6571_, v___x_6571_, v___x_6571_, v___x_6570_);
return v___x_6573_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intDivFn(void){
_start:
{
lean_object* v___x_6574_; 
v___x_6574_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intDivFn___closed__0, &l___private_Lean_Expr_0__Lean_intDivFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intDivFn___closed__0);
return v___x_6574_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intModFn___closed__0(void){
_start:
{
lean_object* v___x_6575_; lean_object* v___x_6576_; lean_object* v___x_6577_; lean_object* v___x_6578_; 
v___x_6575_ = l_Lean_Int_mkInstHMod;
v___x_6576_ = l_Lean_Int_mkType;
v___x_6577_ = lean_obj_once(&l_Lean_mkNatMod___closed__3, &l_Lean_mkNatMod___closed__3_once, _init_l_Lean_mkNatMod___closed__3);
v___x_6578_ = l_Lean_mkApp4(v___x_6577_, v___x_6576_, v___x_6576_, v___x_6576_, v___x_6575_);
return v___x_6578_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intModFn(void){
_start:
{
lean_object* v___x_6579_; 
v___x_6579_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intModFn___closed__0, &l___private_Lean_Expr_0__Lean_intModFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intModFn___closed__0);
return v___x_6579_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0(void){
_start:
{
lean_object* v___x_6580_; lean_object* v___x_6581_; lean_object* v___x_6582_; lean_object* v___x_6583_; lean_object* v___x_6584_; 
v___x_6580_ = l_Lean_Int_mkInstHPow;
v___x_6581_ = l_Lean_Nat_mkType;
v___x_6582_ = l_Lean_Int_mkType;
v___x_6583_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natPowFn___closed__3, &l___private_Lean_Expr_0__Lean_natPowFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natPowFn___closed__3);
v___x_6584_ = l_Lean_mkApp4(v___x_6583_, v___x_6582_, v___x_6581_, v___x_6582_, v___x_6580_);
return v___x_6584_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intPowNatFn(void){
_start:
{
lean_object* v___x_6585_; 
v___x_6585_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0, &l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intPowNatFn___closed__0);
return v___x_6585_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3(void){
_start:
{
lean_object* v___x_6591_; lean_object* v___x_6592_; lean_object* v___x_6593_; 
v___x_6591_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6592_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_intNatCastFn___closed__2));
v___x_6593_ = l_Lean_Expr_const___override(v___x_6592_, v___x_6591_);
return v___x_6593_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4(void){
_start:
{
lean_object* v___x_6594_; lean_object* v___x_6595_; lean_object* v___x_6596_; lean_object* v___x_6597_; 
v___x_6594_ = l_Lean_Int_mkInstNatCast;
v___x_6595_ = l_Lean_Int_mkType;
v___x_6596_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3, &l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3_once, _init_l___private_Lean_Expr_0__Lean_intNatCastFn___closed__3);
v___x_6597_ = l_Lean_mkAppB(v___x_6596_, v___x_6595_, v___x_6594_);
return v___x_6597_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intNatCastFn(void){
_start:
{
lean_object* v___x_6598_; 
v___x_6598_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4, &l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_intNatCastFn___closed__4);
return v___x_6598_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntNeg(lean_object* v_a_6599_){
_start:
{
lean_object* v___x_6600_; lean_object* v___x_6601_; 
v___x_6600_ = l___private_Lean_Expr_0__Lean_intNegFn;
v___x_6601_ = l_Lean_Expr_app___override(v___x_6600_, v_a_6599_);
return v___x_6601_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntAdd(lean_object* v_a_6602_, lean_object* v_b_6603_){
_start:
{
lean_object* v___x_6604_; lean_object* v___x_6605_; 
v___x_6604_ = l___private_Lean_Expr_0__Lean_intAddFn;
v___x_6605_ = l_Lean_mkAppB(v___x_6604_, v_a_6602_, v_b_6603_);
return v___x_6605_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntSub(lean_object* v_a_6606_, lean_object* v_b_6607_){
_start:
{
lean_object* v___x_6608_; lean_object* v___x_6609_; 
v___x_6608_ = l___private_Lean_Expr_0__Lean_intSubFn;
v___x_6609_ = l_Lean_mkAppB(v___x_6608_, v_a_6606_, v_b_6607_);
return v___x_6609_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntMul(lean_object* v_a_6610_, lean_object* v_b_6611_){
_start:
{
lean_object* v___x_6612_; lean_object* v___x_6613_; 
v___x_6612_ = l___private_Lean_Expr_0__Lean_intMulFn;
v___x_6613_ = l_Lean_mkAppB(v___x_6612_, v_a_6610_, v_b_6611_);
return v___x_6613_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntDiv(lean_object* v_a_6614_, lean_object* v_b_6615_){
_start:
{
lean_object* v___x_6616_; lean_object* v___x_6617_; 
v___x_6616_ = l___private_Lean_Expr_0__Lean_intDivFn;
v___x_6617_ = l_Lean_mkAppB(v___x_6616_, v_a_6614_, v_b_6615_);
return v___x_6617_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntMod(lean_object* v_a_6618_, lean_object* v_b_6619_){
_start:
{
lean_object* v___x_6620_; lean_object* v___x_6621_; 
v___x_6620_ = l___private_Lean_Expr_0__Lean_intModFn;
v___x_6621_ = l_Lean_mkAppB(v___x_6620_, v_a_6618_, v_b_6619_);
return v___x_6621_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntNatCast(lean_object* v_a_6622_){
_start:
{
lean_object* v___x_6623_; lean_object* v___x_6624_; 
v___x_6623_ = l___private_Lean_Expr_0__Lean_intNatCastFn;
v___x_6624_ = l_Lean_Expr_app___override(v___x_6623_, v_a_6622_);
return v___x_6624_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntPowNat(lean_object* v_a_6625_, lean_object* v_b_6626_){
_start:
{
lean_object* v___x_6627_; lean_object* v___x_6628_; 
v___x_6627_ = l___private_Lean_Expr_0__Lean_intPowNatFn;
v___x_6628_ = l_Lean_mkAppB(v___x_6627_, v_a_6625_, v_b_6626_);
return v___x_6628_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLEPred___closed__0(void){
_start:
{
lean_object* v___x_6629_; lean_object* v___x_6630_; lean_object* v___x_6631_; lean_object* v___x_6632_; 
v___x_6629_ = l_Lean_Int_mkInstLE;
v___x_6630_ = l_Lean_Int_mkType;
v___x_6631_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natLEPred___closed__3, &l___private_Lean_Expr_0__Lean_natLEPred___closed__3_once, _init_l___private_Lean_Expr_0__Lean_natLEPred___closed__3);
v___x_6632_ = l_Lean_mkAppB(v___x_6631_, v___x_6630_, v___x_6629_);
return v___x_6632_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLEPred(void){
_start:
{
lean_object* v___x_6633_; 
v___x_6633_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intLEPred___closed__0, &l___private_Lean_Expr_0__Lean_intLEPred___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intLEPred___closed__0);
return v___x_6633_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntLE(lean_object* v_a_6634_, lean_object* v_b_6635_){
_start:
{
lean_object* v___x_6636_; lean_object* v___x_6637_; 
v___x_6636_ = l___private_Lean_Expr_0__Lean_intLEPred;
v___x_6637_ = l_Lean_mkAppB(v___x_6636_, v_a_6634_, v_b_6635_);
return v___x_6637_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLTPred___closed__3(void){
_start:
{
lean_object* v___x_6643_; lean_object* v___x_6644_; lean_object* v___x_6645_; 
v___x_6643_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6644_ = ((lean_object*)(l___private_Lean_Expr_0__Lean_intLTPred___closed__2));
v___x_6645_ = l_Lean_Expr_const___override(v___x_6644_, v___x_6643_);
return v___x_6645_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLTPred___closed__4(void){
_start:
{
lean_object* v___x_6646_; lean_object* v___x_6647_; lean_object* v___x_6648_; lean_object* v___x_6649_; 
v___x_6646_ = l_Lean_Int_mkInstLT;
v___x_6647_ = l_Lean_Int_mkType;
v___x_6648_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intLTPred___closed__3, &l___private_Lean_Expr_0__Lean_intLTPred___closed__3_once, _init_l___private_Lean_Expr_0__Lean_intLTPred___closed__3);
v___x_6649_ = l_Lean_mkAppB(v___x_6648_, v___x_6647_, v___x_6646_);
return v___x_6649_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intLTPred(void){
_start:
{
lean_object* v___x_6650_; 
v___x_6650_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intLTPred___closed__4, &l___private_Lean_Expr_0__Lean_intLTPred___closed__4_once, _init_l___private_Lean_Expr_0__Lean_intLTPred___closed__4);
return v___x_6650_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntLT(lean_object* v_a_6651_, lean_object* v_b_6652_){
_start:
{
lean_object* v___x_6653_; lean_object* v___x_6654_; 
v___x_6653_ = l___private_Lean_Expr_0__Lean_intLTPred;
v___x_6654_ = l_Lean_mkAppB(v___x_6653_, v_a_6651_, v_b_6652_);
return v___x_6654_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intEqPred___closed__0(void){
_start:
{
lean_object* v___x_6655_; lean_object* v___x_6656_; lean_object* v___x_6657_; 
v___x_6655_ = l_Lean_Int_mkType;
v___x_6656_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_6657_ = l_Lean_Expr_app___override(v___x_6656_, v___x_6655_);
return v___x_6657_;
}
}
static lean_object* _init_l___private_Lean_Expr_0__Lean_intEqPred(void){
_start:
{
lean_object* v___x_6658_; 
v___x_6658_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_intEqPred___closed__0, &l___private_Lean_Expr_0__Lean_intEqPred___closed__0_once, _init_l___private_Lean_Expr_0__Lean_intEqPred___closed__0);
return v___x_6658_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntEq(lean_object* v_a_6659_, lean_object* v_b_6660_){
_start:
{
lean_object* v___x_6661_; lean_object* v___x_6662_; 
v___x_6661_ = l___private_Lean_Expr_0__Lean_intEqPred;
v___x_6662_ = l_Lean_mkAppB(v___x_6661_, v_a_6659_, v_b_6660_);
return v___x_6662_;
}
}
static lean_object* _init_l_Lean_mkIntDvd___closed__3(void){
_start:
{
lean_object* v___x_6668_; lean_object* v___x_6669_; lean_object* v___x_6670_; 
v___x_6668_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6669_ = ((lean_object*)(l_Lean_mkIntDvd___closed__2));
v___x_6670_ = l_Lean_Expr_const___override(v___x_6669_, v___x_6668_);
return v___x_6670_;
}
}
static lean_object* _init_l_Lean_mkIntDvd___closed__6(void){
_start:
{
lean_object* v___x_6675_; lean_object* v___x_6676_; lean_object* v___x_6677_; 
v___x_6675_ = lean_box(0);
v___x_6676_ = ((lean_object*)(l_Lean_mkIntDvd___closed__5));
v___x_6677_ = l_Lean_Expr_const___override(v___x_6676_, v___x_6675_);
return v___x_6677_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntDvd(lean_object* v_a_6678_, lean_object* v_b_6679_){
_start:
{
lean_object* v___x_6680_; lean_object* v___x_6681_; lean_object* v___x_6682_; lean_object* v___x_6683_; 
v___x_6680_ = lean_obj_once(&l_Lean_mkIntDvd___closed__3, &l_Lean_mkIntDvd___closed__3_once, _init_l_Lean_mkIntDvd___closed__3);
v___x_6681_ = l_Lean_Int_mkType;
v___x_6682_ = lean_obj_once(&l_Lean_mkIntDvd___closed__6, &l_Lean_mkIntDvd___closed__6_once, _init_l_Lean_mkIntDvd___closed__6);
v___x_6683_ = l_Lean_mkApp4(v___x_6680_, v___x_6681_, v___x_6682_, v_a_6678_, v_b_6679_);
return v___x_6683_;
}
}
static lean_object* _init_l_Lean_mkIntLit___closed__2(void){
_start:
{
lean_object* v___x_6687_; lean_object* v___x_6688_; lean_object* v___x_6689_; 
v___x_6687_ = lean_box(0);
v___x_6688_ = ((lean_object*)(l_Lean_mkIntLit___closed__1));
v___x_6689_ = l_Lean_Expr_const___override(v___x_6688_, v___x_6687_);
return v___x_6689_;
}
}
static lean_object* _init_l_Lean_mkIntLit___closed__3(void){
_start:
{
lean_object* v___x_6690_; lean_object* v___x_6691_; 
v___x_6690_ = lean_unsigned_to_nat(0u);
v___x_6691_ = lean_nat_to_int(v___x_6690_);
return v___x_6691_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntLit(lean_object* v_n_6692_){
_start:
{
lean_object* v___x_6693_; lean_object* v_r_6694_; lean_object* v___x_6695_; lean_object* v___x_6696_; lean_object* v___x_6697_; lean_object* v___x_6698_; lean_object* v_r_6699_; lean_object* v___x_6700_; uint8_t v___x_6701_; 
v___x_6693_ = lean_nat_abs(v_n_6692_);
v_r_6694_ = l_Lean_mkRawNatLit(v___x_6693_);
v___x_6695_ = lean_obj_once(&l_Lean_mkNatLitCore___closed__4, &l_Lean_mkNatLitCore___closed__4_once, _init_l_Lean_mkNatLitCore___closed__4);
v___x_6696_ = l_Lean_Int_mkType;
v___x_6697_ = lean_obj_once(&l_Lean_mkIntLit___closed__2, &l_Lean_mkIntLit___closed__2_once, _init_l_Lean_mkIntLit___closed__2);
lean_inc_ref(v_r_6694_);
v___x_6698_ = l_Lean_Expr_app___override(v___x_6697_, v_r_6694_);
v_r_6699_ = l_Lean_mkApp3(v___x_6695_, v___x_6696_, v_r_6694_, v___x_6698_);
v___x_6700_ = lean_obj_once(&l_Lean_mkIntLit___closed__3, &l_Lean_mkIntLit___closed__3_once, _init_l_Lean_mkIntLit___closed__3);
v___x_6701_ = lean_int_dec_lt(v_n_6692_, v___x_6700_);
if (v___x_6701_ == 0)
{
return v_r_6699_;
}
else
{
lean_object* v___x_6702_; 
v___x_6702_ = l_Lean_mkIntNeg(v_r_6699_);
return v___x_6702_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkIntLit___boxed(lean_object* v_n_6703_){
_start:
{
lean_object* v_res_6704_; 
v_res_6704_ = l_Lean_mkIntLit(v_n_6703_);
lean_dec(v_n_6703_);
return v_res_6704_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__2(void){
_start:
{
lean_object* v___x_6709_; lean_object* v___x_6710_; 
v___x_6709_ = lean_box(0);
v___x_6710_ = l_Lean_Level_succ___override(v___x_6709_);
return v___x_6710_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__3(void){
_start:
{
lean_object* v___x_6711_; lean_object* v___x_6712_; lean_object* v___x_6713_; 
v___x_6711_ = lean_box(0);
v___x_6712_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__2, &l_Lean_reflBoolTrue___closed__2_once, _init_l_Lean_reflBoolTrue___closed__2);
v___x_6713_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6713_, 0, v___x_6712_);
lean_ctor_set(v___x_6713_, 1, v___x_6711_);
return v___x_6713_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__4(void){
_start:
{
lean_object* v___x_6714_; lean_object* v___x_6715_; lean_object* v___x_6716_; 
v___x_6714_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__3, &l_Lean_reflBoolTrue___closed__3_once, _init_l_Lean_reflBoolTrue___closed__3);
v___x_6715_ = ((lean_object*)(l_Lean_reflBoolTrue___closed__1));
v___x_6716_ = l_Lean_Expr_const___override(v___x_6715_, v___x_6714_);
return v___x_6716_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__6(void){
_start:
{
lean_object* v___x_6719_; lean_object* v___x_6720_; lean_object* v___x_6721_; 
v___x_6719_ = lean_box(0);
v___x_6720_ = ((lean_object*)(l_Lean_reflBoolTrue___closed__5));
v___x_6721_ = l_Lean_Expr_const___override(v___x_6720_, v___x_6719_);
return v___x_6721_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__7(void){
_start:
{
lean_object* v___x_6722_; lean_object* v___x_6723_; lean_object* v___x_6724_; 
v___x_6722_ = lean_box(0);
v___x_6723_ = ((lean_object*)(l_Lean_Expr_isBoolTrue___closed__0));
v___x_6724_ = l_Lean_Expr_const___override(v___x_6723_, v___x_6722_);
return v___x_6724_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue___closed__8(void){
_start:
{
lean_object* v___x_6725_; lean_object* v___x_6726_; lean_object* v___x_6727_; lean_object* v___x_6728_; 
v___x_6725_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__7, &l_Lean_reflBoolTrue___closed__7_once, _init_l_Lean_reflBoolTrue___closed__7);
v___x_6726_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__6, &l_Lean_reflBoolTrue___closed__6_once, _init_l_Lean_reflBoolTrue___closed__6);
v___x_6727_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__4, &l_Lean_reflBoolTrue___closed__4_once, _init_l_Lean_reflBoolTrue___closed__4);
v___x_6728_ = l_Lean_mkAppB(v___x_6727_, v___x_6726_, v___x_6725_);
return v___x_6728_;
}
}
static lean_object* _init_l_Lean_reflBoolTrue(void){
_start:
{
lean_object* v___x_6729_; 
v___x_6729_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__8, &l_Lean_reflBoolTrue___closed__8_once, _init_l_Lean_reflBoolTrue___closed__8);
return v___x_6729_;
}
}
static lean_object* _init_l_Lean_reflBoolFalse___closed__0(void){
_start:
{
lean_object* v___x_6730_; lean_object* v___x_6731_; lean_object* v___x_6732_; 
v___x_6730_ = lean_box(0);
v___x_6731_ = ((lean_object*)(l_Lean_Expr_isBoolFalse___closed__2));
v___x_6732_ = l_Lean_Expr_const___override(v___x_6731_, v___x_6730_);
return v___x_6732_;
}
}
static lean_object* _init_l_Lean_reflBoolFalse___closed__1(void){
_start:
{
lean_object* v___x_6733_; lean_object* v___x_6734_; lean_object* v___x_6735_; lean_object* v___x_6736_; 
v___x_6733_ = lean_obj_once(&l_Lean_reflBoolFalse___closed__0, &l_Lean_reflBoolFalse___closed__0_once, _init_l_Lean_reflBoolFalse___closed__0);
v___x_6734_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__6, &l_Lean_reflBoolTrue___closed__6_once, _init_l_Lean_reflBoolTrue___closed__6);
v___x_6735_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__4, &l_Lean_reflBoolTrue___closed__4_once, _init_l_Lean_reflBoolTrue___closed__4);
v___x_6736_ = l_Lean_mkAppB(v___x_6735_, v___x_6734_, v___x_6733_);
return v___x_6736_;
}
}
static lean_object* _init_l_Lean_reflBoolFalse(void){
_start:
{
lean_object* v___x_6737_; 
v___x_6737_ = lean_obj_once(&l_Lean_reflBoolFalse___closed__1, &l_Lean_reflBoolFalse___closed__1_once, _init_l_Lean_reflBoolFalse___closed__1);
return v___x_6737_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolTrue___closed__2(void){
_start:
{
lean_object* v___x_6741_; lean_object* v___x_6742_; lean_object* v___x_6743_; 
v___x_6741_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natAddFn___closed__4, &l___private_Lean_Expr_0__Lean_natAddFn___closed__4_once, _init_l___private_Lean_Expr_0__Lean_natAddFn___closed__4);
v___x_6742_ = ((lean_object*)(l_Lean_eagerReflBoolTrue___closed__1));
v___x_6743_ = l_Lean_Expr_const___override(v___x_6742_, v___x_6741_);
return v___x_6743_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolTrue___closed__3(void){
_start:
{
lean_object* v___x_6744_; lean_object* v___x_6745_; lean_object* v___x_6746_; lean_object* v___x_6747_; 
v___x_6744_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__7, &l_Lean_reflBoolTrue___closed__7_once, _init_l_Lean_reflBoolTrue___closed__7);
v___x_6745_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__6, &l_Lean_reflBoolTrue___closed__6_once, _init_l_Lean_reflBoolTrue___closed__6);
v___x_6746_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_6747_ = l_Lean_mkApp3(v___x_6746_, v___x_6745_, v___x_6744_, v___x_6744_);
return v___x_6747_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolTrue___closed__4(void){
_start:
{
lean_object* v___x_6748_; lean_object* v___x_6749_; lean_object* v___x_6750_; lean_object* v___x_6751_; 
v___x_6748_ = l_Lean_reflBoolTrue;
v___x_6749_ = lean_obj_once(&l_Lean_eagerReflBoolTrue___closed__3, &l_Lean_eagerReflBoolTrue___closed__3_once, _init_l_Lean_eagerReflBoolTrue___closed__3);
v___x_6750_ = lean_obj_once(&l_Lean_eagerReflBoolTrue___closed__2, &l_Lean_eagerReflBoolTrue___closed__2_once, _init_l_Lean_eagerReflBoolTrue___closed__2);
v___x_6751_ = l_Lean_mkAppB(v___x_6750_, v___x_6749_, v___x_6748_);
return v___x_6751_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolTrue(void){
_start:
{
lean_object* v___x_6752_; 
v___x_6752_ = lean_obj_once(&l_Lean_eagerReflBoolTrue___closed__4, &l_Lean_eagerReflBoolTrue___closed__4_once, _init_l_Lean_eagerReflBoolTrue___closed__4);
return v___x_6752_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolFalse___closed__0(void){
_start:
{
lean_object* v___x_6753_; lean_object* v___x_6754_; lean_object* v___x_6755_; lean_object* v___x_6756_; 
v___x_6753_ = lean_obj_once(&l_Lean_reflBoolFalse___closed__0, &l_Lean_reflBoolFalse___closed__0_once, _init_l_Lean_reflBoolFalse___closed__0);
v___x_6754_ = lean_obj_once(&l_Lean_reflBoolTrue___closed__6, &l_Lean_reflBoolTrue___closed__6_once, _init_l_Lean_reflBoolTrue___closed__6);
v___x_6755_ = lean_obj_once(&l___private_Lean_Expr_0__Lean_natEqPred___closed__2, &l___private_Lean_Expr_0__Lean_natEqPred___closed__2_once, _init_l___private_Lean_Expr_0__Lean_natEqPred___closed__2);
v___x_6756_ = l_Lean_mkApp3(v___x_6755_, v___x_6754_, v___x_6753_, v___x_6753_);
return v___x_6756_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolFalse___closed__1(void){
_start:
{
lean_object* v___x_6757_; lean_object* v___x_6758_; lean_object* v___x_6759_; lean_object* v___x_6760_; 
v___x_6757_ = l_Lean_reflBoolFalse;
v___x_6758_ = lean_obj_once(&l_Lean_eagerReflBoolFalse___closed__0, &l_Lean_eagerReflBoolFalse___closed__0_once, _init_l_Lean_eagerReflBoolFalse___closed__0);
v___x_6759_ = lean_obj_once(&l_Lean_eagerReflBoolTrue___closed__2, &l_Lean_eagerReflBoolTrue___closed__2_once, _init_l_Lean_eagerReflBoolTrue___closed__2);
v___x_6760_ = l_Lean_mkAppB(v___x_6759_, v___x_6758_, v___x_6757_);
return v___x_6760_;
}
}
static lean_object* _init_l_Lean_eagerReflBoolFalse(void){
_start:
{
lean_object* v___x_6761_; 
v___x_6761_ = lean_obj_once(&l_Lean_eagerReflBoolFalse___closed__1, &l_Lean_eagerReflBoolFalse___closed__1_once, _init_l_Lean_eagerReflBoolFalse___closed__1);
return v___x_6761_;
}
}
static lean_object* _init_l_Lean_Expr_replaceFn___closed__2(void){
_start:
{
lean_object* v___x_6764_; lean_object* v___x_6765_; lean_object* v___x_6766_; lean_object* v___x_6767_; lean_object* v___x_6768_; lean_object* v___x_6769_; 
v___x_6764_ = ((lean_object*)(l_Lean_Expr_replaceFn___closed__1));
v___x_6765_ = lean_unsigned_to_nat(9u);
v___x_6766_ = lean_unsigned_to_nat(2561u);
v___x_6767_ = ((lean_object*)(l_Lean_Expr_replaceFn___closed__0));
v___x_6768_ = ((lean_object*)(l_Lean_Expr_appFn_x21___closed__0));
v___x_6769_ = l_mkPanicMessageWithDecl(v___x_6768_, v___x_6767_, v___x_6766_, v___x_6765_, v___x_6764_);
return v___x_6769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceFn(lean_object* v_e_6770_, lean_object* v_declName_6771_){
_start:
{
switch(lean_obj_tag(v_e_6770_))
{
case 4:
{
lean_object* v_us_6772_; lean_object* v___x_6773_; 
v_us_6772_ = lean_ctor_get(v_e_6770_, 1);
lean_inc(v_us_6772_);
lean_dec_ref_known(v_e_6770_, 2);
v___x_6773_ = l_Lean_Expr_const___override(v_declName_6771_, v_us_6772_);
return v___x_6773_;
}
case 5:
{
lean_object* v_fn_6774_; lean_object* v_arg_6775_; lean_object* v___x_6776_; lean_object* v___x_6777_; 
v_fn_6774_ = lean_ctor_get(v_e_6770_, 0);
lean_inc_ref(v_fn_6774_);
v_arg_6775_ = lean_ctor_get(v_e_6770_, 1);
lean_inc_ref(v_arg_6775_);
lean_dec_ref_known(v_e_6770_, 2);
v___x_6776_ = l_Lean_Expr_replaceFn(v_fn_6774_, v_declName_6771_);
v___x_6777_ = l_Lean_Expr_app___override(v___x_6776_, v_arg_6775_);
return v___x_6777_;
}
default: 
{
lean_object* v___x_6778_; lean_object* v___x_6779_; 
lean_dec(v_declName_6771_);
lean_dec_ref(v_e_6770_);
v___x_6778_ = lean_obj_once(&l_Lean_Expr_replaceFn___closed__2, &l_Lean_Expr_replaceFn___closed__2_once, _init_l_Lean_Expr_replaceFn___closed__2);
v___x_6779_ = l_panic___at___00Lean_Expr_appFn_x21_spec__0(v___x_6778_);
return v___x_6779_;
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
