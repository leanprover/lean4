// Lean compiler output
// Module: Lean.Compiler.IR.Basic
// Imports: public import Lean.Compiler.ExternAttr import Init.Data.Range.Polymorphic.Iterators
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_length(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t lean_sarray_dec_eq(lean_object*, lean_object*);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_reprPrec(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Std_Format_fill(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Bool_repr___redArg(uint8_t);
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instInhabitedVarId_default;
LEAN_EXPORT lean_object* l_Lean_IR_instInhabitedVarId;
LEAN_EXPORT uint8_t l_Lean_IR_instBEqVarId_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instBEqVarId_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_instBEqVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instBEqVarId_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instBEqVarId___closed__0 = (const lean_object*)&l_Lean_IR_instBEqVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instBEqVarId = (const lean_object*)&l_Lean_IR_instBEqVarId___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_IR_instHashableVarId_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instHashableVarId_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_IR_instHashableVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instHashableVarId_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instHashableVarId___closed__0 = (const lean_object*)&l_Lean_IR_instHashableVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instHashableVarId = (const lean_object*)&l_Lean_IR_instHashableVarId___closed__0_value;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_IR_instReprVarId_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_IR_instReprVarId_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_IR_instReprVarId_repr___redArg___closed__0 = (const lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__0_value;
static const lean_string_object l_Lean_IR_instReprVarId_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "idx"};
static const lean_object* l_Lean_IR_instReprVarId_repr___redArg___closed__1 = (const lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_IR_instReprVarId_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_IR_instReprVarId_repr___redArg___closed__2 = (const lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_IR_instReprVarId_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__2_value)}};
static const lean_object* l_Lean_IR_instReprVarId_repr___redArg___closed__3 = (const lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_IR_instReprVarId_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_IR_instReprVarId_repr___redArg___closed__4 = (const lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_IR_instReprVarId_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_IR_instReprVarId_repr___redArg___closed__5 = (const lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_IR_instReprVarId_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__3_value),((lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_IR_instReprVarId_repr___redArg___closed__6 = (const lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_IR_instReprVarId_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_instReprVarId_repr___redArg___closed__7;
static const lean_string_object l_Lean_IR_instReprVarId_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_IR_instReprVarId_repr___redArg___closed__8 = (const lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__8_value;
static lean_once_cell_t l_Lean_IR_instReprVarId_repr___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_instReprVarId_repr___redArg___closed__9;
static lean_once_cell_t l_Lean_IR_instReprVarId_repr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_instReprVarId_repr___redArg___closed__10;
static const lean_ctor_object l_Lean_IR_instReprVarId_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_IR_instReprVarId_repr___redArg___closed__11 = (const lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__11_value;
static const lean_ctor_object l_Lean_IR_instReprVarId_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_IR_instReprVarId_repr___redArg___closed__12 = (const lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__12_value;
LEAN_EXPORT lean_object* l_Lean_IR_instReprVarId_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instReprVarId_repr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instReprVarId_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instReprVarId_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_instReprVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instReprVarId_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instReprVarId___closed__0 = (const lean_object*)&l_Lean_IR_instReprVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instReprVarId = (const lean_object*)&l_Lean_IR_instReprVarId___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_instInhabitedJoinPointId_default;
LEAN_EXPORT lean_object* l_Lean_IR_instInhabitedJoinPointId;
LEAN_EXPORT uint8_t l_Lean_IR_instBEqJoinPointId_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instBEqJoinPointId_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_instBEqJoinPointId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instBEqJoinPointId_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instBEqJoinPointId___closed__0 = (const lean_object*)&l_Lean_IR_instBEqJoinPointId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instBEqJoinPointId = (const lean_object*)&l_Lean_IR_instBEqJoinPointId___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_IR_instHashableJoinPointId_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instHashableJoinPointId_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_IR_instHashableJoinPointId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instHashableJoinPointId_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instHashableJoinPointId___closed__0 = (const lean_object*)&l_Lean_IR_instHashableJoinPointId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instHashableJoinPointId = (const lean_object*)&l_Lean_IR_instHashableJoinPointId___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_instReprJoinPointId_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instReprJoinPointId_repr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instReprJoinPointId_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instReprJoinPointId_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_instReprJoinPointId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instReprJoinPointId_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instReprJoinPointId___closed__0 = (const lean_object*)&l_Lean_IR_instReprJoinPointId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instReprJoinPointId = (const lean_object*)&l_Lean_IR_instReprJoinPointId___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_IR_Index_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Index_lt___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_instToStringVarId___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "x_"};
static const lean_object* l_Lean_IR_instToStringVarId___lam__0___closed__0 = (const lean_object*)&l_Lean_IR_instToStringVarId___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_instToStringVarId___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instToStringVarId___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_IR_instToStringVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instToStringVarId___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instToStringVarId___closed__0 = (const lean_object*)&l_Lean_IR_instToStringVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instToStringVarId = (const lean_object*)&l_Lean_IR_instToStringVarId___closed__0_value;
static const lean_string_object l_Lean_IR_instToStringJoinPointId___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "block_"};
static const lean_object* l_Lean_IR_instToStringJoinPointId___lam__0___closed__0 = (const lean_object*)&l_Lean_IR_instToStringJoinPointId___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_instToStringJoinPointId___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instToStringJoinPointId___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_IR_instToStringJoinPointId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instToStringJoinPointId___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instToStringJoinPointId___closed__0 = (const lean_object*)&l_Lean_IR_instToStringJoinPointId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instToStringJoinPointId = (const lean_object*)&l_Lean_IR_instToStringJoinPointId___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_IRType_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_float_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_float_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint8_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint8_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint16_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint16_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint32_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint32_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint64_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint64_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_usize_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_usize_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_erased_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_erased_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_object_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_object_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_tobject_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_tobject_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_float32_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_float32_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_struct_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_struct_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_union_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_union_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_tagged_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_tagged_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_void_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_void_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instInhabitedIRType_default;
LEAN_EXPORT lean_object* l_Lean_IR_instInhabitedIRType;
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_IR_instBEqIRType_beq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_IR_instBEqIRType_beq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_instBEqIRType_beq(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instBEqIRType_beq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_instBEqIRType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instBEqIRType_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instBEqIRType___closed__0 = (const lean_object*)&l_Lean_IR_instBEqIRType___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instBEqIRType = (const lean_object*)&l_Lean_IR_instBEqIRType___closed__0_value;
static const lean_string_object l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__0 = (const lean_object*)&l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__0_value;
static const lean_ctor_object l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__0_value)}};
static const lean_object* l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__1 = (const lean_object*)&l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__1_value;
static const lean_string_object l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "some "};
static const lean_object* l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__2 = (const lean_object*)&l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__2_value;
static const lean_ctor_object l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__2_value)}};
static const lean_object* l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__3 = (const lean_object*)&l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_instReprIRType_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.IR.IRType.float"};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__0 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__0_value;
static const lean_ctor_object l_Lean_IR_instReprIRType_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprIRType_repr___closed__0_value)}};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__1 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__1_value;
static const lean_string_object l_Lean_IR_instReprIRType_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.IR.IRType.uint8"};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__2 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__2_value;
static const lean_ctor_object l_Lean_IR_instReprIRType_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprIRType_repr___closed__2_value)}};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__3 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__3_value;
static const lean_string_object l_Lean_IR_instReprIRType_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.IR.IRType.uint16"};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__4 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__4_value;
static const lean_ctor_object l_Lean_IR_instReprIRType_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprIRType_repr___closed__4_value)}};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__5 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__5_value;
static const lean_string_object l_Lean_IR_instReprIRType_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.IR.IRType.uint32"};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__6 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__6_value;
static const lean_ctor_object l_Lean_IR_instReprIRType_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprIRType_repr___closed__6_value)}};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__7 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__7_value;
static const lean_string_object l_Lean_IR_instReprIRType_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.IR.IRType.uint64"};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__8 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__8_value;
static const lean_ctor_object l_Lean_IR_instReprIRType_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprIRType_repr___closed__8_value)}};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__9 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__9_value;
static const lean_string_object l_Lean_IR_instReprIRType_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.IR.IRType.usize"};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__10 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__10_value;
static const lean_ctor_object l_Lean_IR_instReprIRType_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprIRType_repr___closed__10_value)}};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__11 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__11_value;
static const lean_string_object l_Lean_IR_instReprIRType_repr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.IR.IRType.erased"};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__12 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__12_value;
static const lean_ctor_object l_Lean_IR_instReprIRType_repr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprIRType_repr___closed__12_value)}};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__13 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__13_value;
static const lean_string_object l_Lean_IR_instReprIRType_repr___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.IR.IRType.object"};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__14 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__14_value;
static const lean_ctor_object l_Lean_IR_instReprIRType_repr___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprIRType_repr___closed__14_value)}};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__15 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__15_value;
static const lean_string_object l_Lean_IR_instReprIRType_repr___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.IR.IRType.tobject"};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__16 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__16_value;
static const lean_ctor_object l_Lean_IR_instReprIRType_repr___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprIRType_repr___closed__16_value)}};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__17 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__17_value;
static const lean_string_object l_Lean_IR_instReprIRType_repr___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.IR.IRType.float32"};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__18 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__18_value;
static const lean_ctor_object l_Lean_IR_instReprIRType_repr___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprIRType_repr___closed__18_value)}};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__19 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__19_value;
static const lean_string_object l_Lean_IR_instReprIRType_repr___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.IR.IRType.tagged"};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__20 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__20_value;
static const lean_ctor_object l_Lean_IR_instReprIRType_repr___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprIRType_repr___closed__20_value)}};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__21 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__21_value;
static const lean_string_object l_Lean_IR_instReprIRType_repr___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.IR.IRType.void"};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__22 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__22_value;
static const lean_ctor_object l_Lean_IR_instReprIRType_repr___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprIRType_repr___closed__22_value)}};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__23 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__23_value;
static lean_once_cell_t l_Lean_IR_instReprIRType_repr___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_instReprIRType_repr___closed__24;
static lean_once_cell_t l_Lean_IR_instReprIRType_repr___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_instReprIRType_repr___closed__25;
static const lean_string_object l_Lean_IR_instReprIRType_repr___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.IR.IRType.struct"};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__26 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__26_value;
static const lean_ctor_object l_Lean_IR_instReprIRType_repr___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprIRType_repr___closed__26_value)}};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__27 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__27_value;
static const lean_ctor_object l_Lean_IR_instReprIRType_repr___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_IR_instReprIRType_repr___closed__27_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__28 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__28_value;
static const lean_string_object l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__1 = (const lean_object*)&l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__1_value;
static const lean_ctor_object l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__1_value)}};
static const lean_object* l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__2 = (const lean_object*)&l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__2_value;
static const lean_ctor_object l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__2_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__3 = (const lean_object*)&l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1(lean_object*, lean_object*);
static const lean_string_object l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "#["};
static const lean_object* l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__0 = (const lean_object*)&l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__0_value;
static lean_once_cell_t l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__5;
static lean_once_cell_t l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__6;
static const lean_ctor_object l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__0_value)}};
static const lean_object* l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__7 = (const lean_object*)&l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__7_value;
static const lean_string_object l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__4 = (const lean_object*)&l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__4_value;
static const lean_ctor_object l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__4_value)}};
static const lean_object* l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__8 = (const lean_object*)&l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__8_value;
static const lean_string_object l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "#[]"};
static const lean_object* l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__9 = (const lean_object*)&l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__9_value;
static const lean_ctor_object l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__9_value)}};
static const lean_object* l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__10 = (const lean_object*)&l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__10_value;
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1(lean_object*);
static const lean_string_object l_Lean_IR_instReprIRType_repr___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.IR.IRType.union"};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__29 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__29_value;
static const lean_ctor_object l_Lean_IR_instReprIRType_repr___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprIRType_repr___closed__29_value)}};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__30 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__30_value;
static const lean_ctor_object l_Lean_IR_instReprIRType_repr___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_IR_instReprIRType_repr___closed__30_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_IR_instReprIRType_repr___closed__31 = (const lean_object*)&l_Lean_IR_instReprIRType_repr___closed__31_value;
LEAN_EXPORT lean_object* l_Lean_IR_instReprIRType_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instReprIRType_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_instReprIRType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instReprIRType_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instReprIRType___closed__0 = (const lean_object*)&l_Lean_IR_instReprIRType___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instReprIRType = (const lean_object*)&l_Lean_IR_instReprIRType___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_IR_IRType_isScalar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_isScalar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_IRType_isObj(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_isObj___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_IRType_isPossibleRef(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_isPossibleRef___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_IRType_isDefiniteRef(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_isDefiniteRef___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_IRType_isErased(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_isErased___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_IRType_isVoid(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_isVoid___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_IRType_boxed___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Arg_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Arg_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Arg_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Arg_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Arg_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Arg_var_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Arg_var_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Arg_erased_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Arg_erased_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_IR_instInhabitedArg_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_IR_instInhabitedArg_default___closed__0 = (const lean_object*)&l_Lean_IR_instInhabitedArg_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instInhabitedArg_default = (const lean_object*)&l_Lean_IR_instInhabitedArg_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instInhabitedArg = (const lean_object*)&l_Lean_IR_instInhabitedArg_default___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_IR_instBEqArg_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instBEqArg_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_instBEqArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instBEqArg_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instBEqArg___closed__0 = (const lean_object*)&l_Lean_IR_instBEqArg___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instBEqArg = (const lean_object*)&l_Lean_IR_instBEqArg___closed__0_value;
static const lean_string_object l_Lean_IR_instReprArg_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.IR.Arg.erased"};
static const lean_object* l_Lean_IR_instReprArg_repr___closed__0 = (const lean_object*)&l_Lean_IR_instReprArg_repr___closed__0_value;
static const lean_ctor_object l_Lean_IR_instReprArg_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprArg_repr___closed__0_value)}};
static const lean_object* l_Lean_IR_instReprArg_repr___closed__1 = (const lean_object*)&l_Lean_IR_instReprArg_repr___closed__1_value;
static const lean_string_object l_Lean_IR_instReprArg_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Lean.IR.Arg.var"};
static const lean_object* l_Lean_IR_instReprArg_repr___closed__2 = (const lean_object*)&l_Lean_IR_instReprArg_repr___closed__2_value;
static const lean_ctor_object l_Lean_IR_instReprArg_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprArg_repr___closed__2_value)}};
static const lean_object* l_Lean_IR_instReprArg_repr___closed__3 = (const lean_object*)&l_Lean_IR_instReprArg_repr___closed__3_value;
static const lean_ctor_object l_Lean_IR_instReprArg_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_IR_instReprArg_repr___closed__3_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_IR_instReprArg_repr___closed__4 = (const lean_object*)&l_Lean_IR_instReprArg_repr___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_IR_instReprArg_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instReprArg_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_instReprArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instReprArg_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instReprArg___closed__0 = (const lean_object*)&l_Lean_IR_instReprArg___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instReprArg = (const lean_object*)&l_Lean_IR_instReprArg___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_IR_Arg_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Arg_beq___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_num_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_num_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_str_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_str_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_byteArray_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_byteArray_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_float_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_float_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_float32_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_float32_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_IR_instInhabitedLitVal_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_IR_instInhabitedLitVal_default___closed__0 = (const lean_object*)&l_Lean_IR_instInhabitedLitVal_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instInhabitedLitVal_default = (const lean_object*)&l_Lean_IR_instInhabitedLitVal_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instInhabitedLitVal = (const lean_object*)&l_Lean_IR_instInhabitedLitVal_default___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_IR_instBEqLitVal_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instBEqLitVal_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_instBEqLitVal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instBEqLitVal_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instBEqLitVal___closed__0 = (const lean_object*)&l_Lean_IR_instBEqLitVal___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instBEqLitVal = (const lean_object*)&l_Lean_IR_instBEqLitVal___closed__0_value;
static const lean_ctor_object l_Lean_IR_instInhabitedCtorInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_IR_instInhabitedCtorInfo_default___closed__0 = (const lean_object*)&l_Lean_IR_instInhabitedCtorInfo_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instInhabitedCtorInfo_default = (const lean_object*)&l_Lean_IR_instInhabitedCtorInfo_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instInhabitedCtorInfo = (const lean_object*)&l_Lean_IR_instInhabitedCtorInfo_default___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_IR_instBEqCtorInfo_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instBEqCtorInfo_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_instBEqCtorInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instBEqCtorInfo_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instBEqCtorInfo___closed__0 = (const lean_object*)&l_Lean_IR_instBEqCtorInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instBEqCtorInfo = (const lean_object*)&l_Lean_IR_instBEqCtorInfo___closed__0_value;
static const lean_string_object l_Lean_IR_instReprCtorInfo_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg___closed__0 = (const lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_IR_instReprCtorInfo_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg___closed__1 = (const lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_IR_instReprCtorInfo_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg___closed__2 = (const lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_IR_instReprCtorInfo_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__2_value),((lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg___closed__3 = (const lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__3_value;
static lean_once_cell_t l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4;
static const lean_string_object l_Lean_IR_instReprCtorInfo_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cidx"};
static const lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg___closed__5 = (const lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_IR_instReprCtorInfo_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg___closed__6 = (const lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__6_value;
static const lean_string_object l_Lean_IR_instReprCtorInfo_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "size"};
static const lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg___closed__7 = (const lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__7_value;
static const lean_ctor_object l_Lean_IR_instReprCtorInfo_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__7_value)}};
static const lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg___closed__8 = (const lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__8_value;
static const lean_string_object l_Lean_IR_instReprCtorInfo_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "usize"};
static const lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg___closed__9 = (const lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__9_value;
static const lean_ctor_object l_Lean_IR_instReprCtorInfo_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__9_value)}};
static const lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg___closed__10 = (const lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__10_value;
static lean_once_cell_t l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11;
static const lean_string_object l_Lean_IR_instReprCtorInfo_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ssize"};
static const lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg___closed__12 = (const lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__12_value;
static const lean_ctor_object l_Lean_IR_instReprCtorInfo_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__12_value)}};
static const lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg___closed__13 = (const lean_object*)&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__13_value;
LEAN_EXPORT lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instReprCtorInfo_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instReprCtorInfo_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_instReprCtorInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instReprCtorInfo_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instReprCtorInfo___closed__0 = (const lean_object*)&l_Lean_IR_instReprCtorInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instReprCtorInfo = (const lean_object*)&l_Lean_IR_instReprCtorInfo___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_IR_CtorInfo_isRef(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_isRef___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_CtorInfo_isScalar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_isScalar___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_type(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_type___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctor_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctor_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reset_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reset_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reuse_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reuse_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_proj_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_proj_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_uproj_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_uproj_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_sproj_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_sproj_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_fap_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_fap_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_pap_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_pap_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ap_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ap_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_box_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_box_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_unbox_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_unbox_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_lit_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_lit_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_isShared_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_isShared_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_IR_instInhabitedExpr_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_IR_instInhabitedExpr_default___closed__0 = (const lean_object*)&l_Lean_IR_instInhabitedExpr_default___closed__0_value;
static const lean_ctor_object l_Lean_IR_instInhabitedExpr_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_IR_instInhabitedCtorInfo_default___closed__0_value),((lean_object*)&l_Lean_IR_instInhabitedExpr_default___closed__0_value)}};
static const lean_object* l_Lean_IR_instInhabitedExpr_default___closed__1 = (const lean_object*)&l_Lean_IR_instInhabitedExpr_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instInhabitedExpr_default = (const lean_object*)&l_Lean_IR_instInhabitedExpr_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instInhabitedExpr = (const lean_object*)&l_Lean_IR_instInhabitedExpr_default___closed__1_value;
static const lean_ctor_object l_Lean_IR_instInhabitedParam_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_IR_instInhabitedParam_default___closed__0 = (const lean_object*)&l_Lean_IR_instInhabitedParam_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instInhabitedParam_default = (const lean_object*)&l_Lean_IR_instInhabitedParam_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instInhabitedParam = (const lean_object*)&l_Lean_IR_instInhabitedParam_default___closed__0_value;
static const lean_string_object l_Lean_IR_instReprParam_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Lean_IR_instReprParam_repr___redArg___closed__0 = (const lean_object*)&l_Lean_IR_instReprParam_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_IR_instReprParam_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprParam_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_IR_instReprParam_repr___redArg___closed__1 = (const lean_object*)&l_Lean_IR_instReprParam_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_IR_instReprParam_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_IR_instReprParam_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_IR_instReprParam_repr___redArg___closed__2 = (const lean_object*)&l_Lean_IR_instReprParam_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_IR_instReprParam_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_IR_instReprParam_repr___redArg___closed__2_value),((lean_object*)&l_Lean_IR_instReprVarId_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_IR_instReprParam_repr___redArg___closed__3 = (const lean_object*)&l_Lean_IR_instReprParam_repr___redArg___closed__3_value;
static lean_once_cell_t l_Lean_IR_instReprParam_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_instReprParam_repr___redArg___closed__4;
static const lean_string_object l_Lean_IR_instReprParam_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "borrow"};
static const lean_object* l_Lean_IR_instReprParam_repr___redArg___closed__5 = (const lean_object*)&l_Lean_IR_instReprParam_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_IR_instReprParam_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprParam_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_IR_instReprParam_repr___redArg___closed__6 = (const lean_object*)&l_Lean_IR_instReprParam_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_IR_instReprParam_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_instReprParam_repr___redArg___closed__7;
static const lean_string_object l_Lean_IR_instReprParam_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ty"};
static const lean_object* l_Lean_IR_instReprParam_repr___redArg___closed__8 = (const lean_object*)&l_Lean_IR_instReprParam_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lean_IR_instReprParam_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_instReprParam_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_IR_instReprParam_repr___redArg___closed__9 = (const lean_object*)&l_Lean_IR_instReprParam_repr___redArg___closed__9_value;
static lean_once_cell_t l_Lean_IR_instReprParam_repr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_instReprParam_repr___redArg___closed__10;
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_instReprParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_instReprParam_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instReprParam___closed__0 = (const lean_object*)&l_Lean_IR_instReprParam___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instReprParam = (const lean_object*)&l_Lean_IR_instReprParam___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctor_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctor_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Alt_default_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Alt_default_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_vdecl_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_vdecl_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jdecl_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jdecl_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_set_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_set_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setTag_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setTag_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_uset_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_uset_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_sset_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_sset_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_inc_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_inc_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_dec_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_dec_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_del_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_del_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_case_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_case_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ret_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ret_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jmp_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jmp_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_unreachable_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_unreachable_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_IR_instInhabitedFnBody_default__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_IR_instInhabitedFnBody_default__1___closed__0 = (const lean_object*)&l_Lean_IR_instInhabitedFnBody_default__1___closed__0_value;
static const lean_ctor_object l_Lean_IR_instInhabitedFnBody_default__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 9}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_IR_instInhabitedFnBody_default__1___closed__0_value)}};
static const lean_object* l_Lean_IR_instInhabitedFnBody_default__1___closed__1 = (const lean_object*)&l_Lean_IR_instInhabitedFnBody_default__1___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instInhabitedFnBody_default__1 = (const lean_object*)&l_Lean_IR_instInhabitedFnBody_default__1___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instInhabitedFnBody = (const lean_object*)&l_Lean_IR_instInhabitedFnBody_default__1___closed__1_value;
static const lean_ctor_object l_Lean_IR_instInhabitedAlt_default__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_IR_instInhabitedCtorInfo_default___closed__0_value),((lean_object*)&l_Lean_IR_instInhabitedFnBody_default__1___closed__1_value)}};
static const lean_object* l_Lean_IR_instInhabitedAlt_default__1___closed__0 = (const lean_object*)&l_Lean_IR_instInhabitedAlt_default__1___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instInhabitedAlt_default__1 = (const lean_object*)&l_Lean_IR_instInhabitedAlt_default__1___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instInhabitedAlt = (const lean_object*)&l_Lean_IR_instInhabitedAlt_default__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_nil;
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_isTerminal(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_isTerminal___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_body(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_body___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setBody(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_resetBody(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_split(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Alt_body(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Alt_body___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Alt_setBody(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBody(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg___lam__1(lean_object*);
static const lean_closure_object l_Lean_IR_Alt_modifyBodyM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_Alt_modifyBodyM___redArg___lam__1, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_Alt_modifyBodyM___redArg___closed__0 = (const lean_object*)&l_Lean_IR_Alt_modifyBodyM___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_Alt_isDefault(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Alt_isDefault___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_push(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_flattenAux(lean_object*, lean_object*);
static const lean_array_object l_Lean_IR_FnBody_flatten___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_IR_FnBody_flatten___closed__0 = (const lean_object*)&l_Lean_IR_FnBody_flatten___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_flatten(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_reshapeAux_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_reshapeAux_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_reshapeAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Init.Data.Array.Basic"};
static const lean_object* l_Lean_IR_reshapeAux___closed__0 = (const lean_object*)&l_Lean_IR_reshapeAux___closed__0_value;
static const lean_string_object l_Lean_IR_reshapeAux___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Array.swapAt!"};
static const lean_object* l_Lean_IR_reshapeAux___closed__1 = (const lean_object*)&l_Lean_IR_reshapeAux___closed__1_value;
static const lean_string_object l_Lean_IR_reshapeAux___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "index "};
static const lean_object* l_Lean_IR_reshapeAux___closed__2 = (const lean_object*)&l_Lean_IR_reshapeAux___closed__2_value;
static const lean_string_object l_Lean_IR_reshapeAux___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = " out of bounds"};
static const lean_object* l_Lean_IR_reshapeAux___closed__3 = (const lean_object*)&l_Lean_IR_reshapeAux___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_IR_reshapeAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_reshape(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPs___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_modifyJPs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_modifyJPs___closed__0 = (const lean_object*)&l_Lean_IR_modifyJPs___closed__0_value;
static const lean_closure_object l_Lean_IR_modifyJPs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_modifyJPs___closed__1 = (const lean_object*)&l_Lean_IR_modifyJPs___closed__1_value;
static const lean_closure_object l_Lean_IR_modifyJPs___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_modifyJPs___closed__2 = (const lean_object*)&l_Lean_IR_modifyJPs___closed__2_value;
static const lean_closure_object l_Lean_IR_modifyJPs___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_modifyJPs___closed__3 = (const lean_object*)&l_Lean_IR_modifyJPs___closed__3_value;
static const lean_closure_object l_Lean_IR_modifyJPs___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_modifyJPs___closed__4 = (const lean_object*)&l_Lean_IR_modifyJPs___closed__4_value;
static const lean_closure_object l_Lean_IR_modifyJPs___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_modifyJPs___closed__5 = (const lean_object*)&l_Lean_IR_modifyJPs___closed__5_value;
static const lean_closure_object l_Lean_IR_modifyJPs___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_modifyJPs___closed__6 = (const lean_object*)&l_Lean_IR_modifyJPs___closed__6_value;
static const lean_ctor_object l_Lean_IR_modifyJPs___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_IR_modifyJPs___closed__0_value),((lean_object*)&l_Lean_IR_modifyJPs___closed__1_value)}};
static const lean_object* l_Lean_IR_modifyJPs___closed__7 = (const lean_object*)&l_Lean_IR_modifyJPs___closed__7_value;
static const lean_ctor_object l_Lean_IR_modifyJPs___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_IR_modifyJPs___closed__7_value),((lean_object*)&l_Lean_IR_modifyJPs___closed__2_value),((lean_object*)&l_Lean_IR_modifyJPs___closed__3_value),((lean_object*)&l_Lean_IR_modifyJPs___closed__4_value),((lean_object*)&l_Lean_IR_modifyJPs___closed__5_value)}};
static const lean_object* l_Lean_IR_modifyJPs___closed__8 = (const lean_object*)&l_Lean_IR_modifyJPs___closed__8_value;
static const lean_ctor_object l_Lean_IR_modifyJPs___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_IR_modifyJPs___closed__8_value),((lean_object*)&l_Lean_IR_modifyJPs___closed__6_value)}};
static const lean_object* l_Lean_IR_modifyJPs___closed__9 = (const lean_object*)&l_Lean_IR_modifyJPs___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Decl_fdecl_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Decl_fdecl_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Decl_extern_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Decl_extern_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_IR_instInhabitedDecl_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_IR_instInhabitedDecl_default___closed__0 = (const lean_object*)&l_Lean_IR_instInhabitedDecl_default___closed__0_value;
static const lean_ctor_object l_Lean_IR_instInhabitedDecl_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_IR_instInhabitedDecl_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_IR_instInhabitedDecl_default___closed__1 = (const lean_object*)&l_Lean_IR_instInhabitedDecl_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instInhabitedDecl_default = (const lean_object*)&l_Lean_IR_instInhabitedDecl_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instInhabitedDecl = (const lean_object*)&l_Lean_IR_instInhabitedDecl_default___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_IR_Decl_name(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Decl_name___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Decl_params(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Decl_params___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Decl_resultType(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Decl_resultType___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_Decl_isExtern(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Decl_isExtern___boxed(lean_object*);
static const lean_ctor_object l_Lean_IR_Decl_getInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_IR_Decl_getInfo___closed__0 = (const lean_object*)&l_Lean_IR_Decl_getInfo___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_Decl_getInfo(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Decl_getInfo___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_Decl_updateBody_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_IR_Decl_updateBody_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Compiler.IR.Basic"};
static const lean_object* l_Lean_IR_Decl_updateBody_x21___closed__0 = (const lean_object*)&l_Lean_IR_Decl_updateBody_x21___closed__0_value;
static const lean_string_object l_Lean_IR_Decl_updateBody_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.IR.Decl.updateBody!"};
static const lean_object* l_Lean_IR_Decl_updateBody_x21___closed__1 = (const lean_object*)&l_Lean_IR_Decl_updateBody_x21___closed__1_value;
static const lean_string_object l_Lean_IR_Decl_updateBody_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "expected definition"};
static const lean_object* l_Lean_IR_Decl_updateBody_x21___closed__2 = (const lean_object*)&l_Lean_IR_Decl_updateBody_x21___closed__2_value;
static lean_once_cell_t l_Lean_IR_Decl_updateBody_x21___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_Decl_updateBody_x21___closed__3;
LEAN_EXPORT lean_object* l_Lean_IR_Decl_updateBody_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_mkDummyExternDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_mkIndexSet(lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_param_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_param_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_localVar_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_localVar_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addLocal(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addJP(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParam(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParams(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParams___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isJP(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isJP___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPBody(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPBody___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPParams(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPParams___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isParam(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isParam___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isLocalVar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isLocalVar___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_eraseJoinPointDecl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_eraseJoinPointDecl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getType(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getType___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getValue(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getValue___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_VarId_alphaEqv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_VarId_alphaEqv___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_instAlphaEqvVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_VarId_alphaEqv___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instAlphaEqvVarId___closed__0 = (const lean_object*)&l_Lean_IR_instAlphaEqvVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instAlphaEqvVarId = (const lean_object*)&l_Lean_IR_instAlphaEqvVarId___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_IR_Arg_alphaEqv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Arg_alphaEqv___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_instAlphaEqvArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_Arg_alphaEqv___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instAlphaEqvArg___closed__0 = (const lean_object*)&l_Lean_IR_instAlphaEqvArg___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instAlphaEqvArg = (const lean_object*)&l_Lean_IR_instAlphaEqvArg___closed__0_value;
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_args_alphaEqv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_args_alphaEqv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_instAlphaEqvArrayArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_args_alphaEqv___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instAlphaEqvArrayArg___closed__0 = (const lean_object*)&l_Lean_IR_instAlphaEqvArrayArg___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instAlphaEqvArrayArg = (const lean_object*)&l_Lean_IR_instAlphaEqvArrayArg___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_IR_Expr_alphaEqv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Expr_alphaEqv___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_instAlphaEqvExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_Expr_alphaEqv___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instAlphaEqvExpr___closed__0 = (const lean_object*)&l_Lean_IR_instAlphaEqvExpr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instAlphaEqvExpr = (const lean_object*)&l_Lean_IR_instAlphaEqvExpr___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_addVarRename(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_addParamRename(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_addParamsRename(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_addParamsRename___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_alphaEqv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_alphaEqv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_instBEqFnBody___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_FnBody_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_instBEqFnBody___closed__0 = (const lean_object*)&l_Lean_IR_instBEqFnBody___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_instBEqFnBody = (const lean_object*)&l_Lean_IR_instBEqFnBody___closed__0_value;
static const lean_string_object l_Lean_IR_mkIf___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_IR_mkIf___closed__0 = (const lean_object*)&l_Lean_IR_mkIf___closed__0_value;
static const lean_ctor_object l_Lean_IR_mkIf___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_IR_mkIf___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l_Lean_IR_mkIf___closed__1 = (const lean_object*)&l_Lean_IR_mkIf___closed__1_value;
static const lean_string_object l_Lean_IR_mkIf___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_IR_mkIf___closed__2 = (const lean_object*)&l_Lean_IR_mkIf___closed__2_value;
static const lean_ctor_object l_Lean_IR_mkIf___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_IR_mkIf___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_IR_mkIf___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_IR_mkIf___closed__3_value_aux_0),((lean_object*)&l_Lean_IR_mkIf___closed__2_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l_Lean_IR_mkIf___closed__3 = (const lean_object*)&l_Lean_IR_mkIf___closed__3_value;
static const lean_ctor_object l_Lean_IR_mkIf___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_IR_mkIf___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_IR_mkIf___closed__4 = (const lean_object*)&l_Lean_IR_mkIf___closed__4_value;
static const lean_string_object l_Lean_IR_mkIf___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_IR_mkIf___closed__5 = (const lean_object*)&l_Lean_IR_mkIf___closed__5_value;
static const lean_ctor_object l_Lean_IR_mkIf___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_IR_mkIf___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_IR_mkIf___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_IR_mkIf___closed__6_value_aux_0),((lean_object*)&l_Lean_IR_mkIf___closed__5_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_Lean_IR_mkIf___closed__6 = (const lean_object*)&l_Lean_IR_mkIf___closed__6_value;
static const lean_ctor_object l_Lean_IR_mkIf___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_IR_mkIf___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_IR_mkIf___closed__7 = (const lean_object*)&l_Lean_IR_mkIf___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_IR_mkIf(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_getUnboxOpName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "lean_unbox_usize"};
static const lean_object* l_Lean_IR_getUnboxOpName___closed__0 = (const lean_object*)&l_Lean_IR_getUnboxOpName___closed__0_value;
static const lean_string_object l_Lean_IR_getUnboxOpName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "lean_unbox_uint32"};
static const lean_object* l_Lean_IR_getUnboxOpName___closed__1 = (const lean_object*)&l_Lean_IR_getUnboxOpName___closed__1_value;
static const lean_string_object l_Lean_IR_getUnboxOpName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "lean_unbox_uint64"};
static const lean_object* l_Lean_IR_getUnboxOpName___closed__2 = (const lean_object*)&l_Lean_IR_getUnboxOpName___closed__2_value;
static const lean_string_object l_Lean_IR_getUnboxOpName___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "lean_unbox_float"};
static const lean_object* l_Lean_IR_getUnboxOpName___closed__3 = (const lean_object*)&l_Lean_IR_getUnboxOpName___closed__3_value;
static const lean_string_object l_Lean_IR_getUnboxOpName___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "lean_unbox_float32"};
static const lean_object* l_Lean_IR_getUnboxOpName___closed__4 = (const lean_object*)&l_Lean_IR_getUnboxOpName___closed__4_value;
static const lean_string_object l_Lean_IR_getUnboxOpName___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "lean_unbox"};
static const lean_object* l_Lean_IR_getUnboxOpName___closed__5 = (const lean_object*)&l_Lean_IR_getUnboxOpName___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_IR_getUnboxOpName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_getUnboxOpName___boxed(lean_object*);
static lean_object* _init_l_Lean_IR_instInhabitedVarId_default(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = lean_unsigned_to_nat(0u);
return v___x_1_;
}
}
static lean_object* _init_l_Lean_IR_instInhabitedVarId(void){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_unsigned_to_nat(0u);
return v___x_2_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_instBEqVarId_beq(lean_object* v_x_3_, lean_object* v_x_4_){
_start:
{
uint8_t v___x_5_; 
v___x_5_ = lean_nat_dec_eq(v_x_3_, v_x_4_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instBEqVarId_beq___boxed(lean_object* v_x_6_, lean_object* v_x_7_){
_start:
{
uint8_t v_res_8_; lean_object* v_r_9_; 
v_res_8_ = l_Lean_IR_instBEqVarId_beq(v_x_6_, v_x_7_);
lean_dec(v_x_7_);
lean_dec(v_x_6_);
v_r_9_ = lean_box(v_res_8_);
return v_r_9_;
}
}
LEAN_EXPORT uint64_t l_Lean_IR_instHashableVarId_hash(lean_object* v_t_12_){
_start:
{
uint64_t v___x_13_; 
v___x_13_ = lean_uint64_of_nat(v_t_12_);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instHashableVarId_hash___boxed(lean_object* v_t_14_){
_start:
{
uint64_t v_res_15_; lean_object* v_r_16_; 
v_res_15_ = l_Lean_IR_instHashableVarId_hash(v_t_14_);
lean_dec(v_t_14_);
v_r_16_ = lean_box_uint64(v_res_15_);
return v_r_16_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_IR_instReprVarId_repr_spec__0(lean_object* v_a_19_){
_start:
{
lean_object* v___x_20_; 
v___x_20_ = lean_nat_to_int(v_a_19_);
return v___x_20_;
}
}
static lean_object* _init_l_Lean_IR_instReprVarId_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; 
v___x_34_ = lean_unsigned_to_nat(7u);
v___x_35_ = lean_nat_to_int(v___x_34_);
return v___x_35_;
}
}
static lean_object* _init_l_Lean_IR_instReprVarId_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_37_; lean_object* v___x_38_; 
v___x_37_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__0));
v___x_38_ = lean_string_length(v___x_37_);
return v___x_38_;
}
}
static lean_object* _init_l_Lean_IR_instReprVarId_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_39_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__9, &l_Lean_IR_instReprVarId_repr___redArg___closed__9_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__9);
v___x_40_ = lean_nat_to_int(v___x_39_);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprVarId_repr___redArg(lean_object* v_x_45_){
_start:
{
lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; uint8_t v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_46_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__6));
v___x_47_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__7, &l_Lean_IR_instReprVarId_repr___redArg___closed__7_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__7);
v___x_48_ = l_Nat_reprFast(v_x_45_);
v___x_49_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_49_, 0, v___x_48_);
v___x_50_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_50_, 0, v___x_47_);
lean_ctor_set(v___x_50_, 1, v___x_49_);
v___x_51_ = 0;
v___x_52_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_52_, 0, v___x_50_);
lean_ctor_set_uint8(v___x_52_, sizeof(void*)*1, v___x_51_);
v___x_53_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_53_, 0, v___x_46_);
lean_ctor_set(v___x_53_, 1, v___x_52_);
v___x_54_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__10, &l_Lean_IR_instReprVarId_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__10);
v___x_55_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__11));
v___x_56_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_56_, 0, v___x_55_);
lean_ctor_set(v___x_56_, 1, v___x_53_);
v___x_57_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__12));
v___x_58_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_58_, 0, v___x_56_);
lean_ctor_set(v___x_58_, 1, v___x_57_);
v___x_59_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_59_, 0, v___x_54_);
lean_ctor_set(v___x_59_, 1, v___x_58_);
v___x_60_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_60_, 0, v___x_59_);
lean_ctor_set_uint8(v___x_60_, sizeof(void*)*1, v___x_51_);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprVarId_repr___redArg___boxed(lean_object* v_x_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l_Lean_IR_instReprVarId_repr___redArg(v_x_61_);
lean_dec(v_x_61_);
return v_res_62_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprVarId_repr(lean_object* v_x_63_, lean_object* v_prec_64_){
_start:
{
lean_object* v___x_65_; 
v___x_65_ = l_Lean_IR_instReprVarId_repr___redArg(v_x_63_);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprVarId_repr___boxed(lean_object* v_x_66_, lean_object* v_prec_67_){
_start:
{
lean_object* v_res_68_; 
v_res_68_ = l_Lean_IR_instReprVarId_repr(v_x_66_, v_prec_67_);
lean_dec(v_prec_67_);
lean_dec(v_x_66_);
return v_res_68_;
}
}
static lean_object* _init_l_Lean_IR_instInhabitedJoinPointId_default(void){
_start:
{
lean_object* v___x_71_; 
v___x_71_ = lean_unsigned_to_nat(0u);
return v___x_71_;
}
}
static lean_object* _init_l_Lean_IR_instInhabitedJoinPointId(void){
_start:
{
lean_object* v___x_72_; 
v___x_72_ = lean_unsigned_to_nat(0u);
return v___x_72_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_instBEqJoinPointId_beq(lean_object* v_x_73_, lean_object* v_x_74_){
_start:
{
uint8_t v___x_75_; 
v___x_75_ = lean_nat_dec_eq(v_x_73_, v_x_74_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instBEqJoinPointId_beq___boxed(lean_object* v_x_76_, lean_object* v_x_77_){
_start:
{
uint8_t v_res_78_; lean_object* v_r_79_; 
v_res_78_ = l_Lean_IR_instBEqJoinPointId_beq(v_x_76_, v_x_77_);
lean_dec(v_x_77_);
lean_dec(v_x_76_);
v_r_79_ = lean_box(v_res_78_);
return v_r_79_;
}
}
LEAN_EXPORT uint64_t l_Lean_IR_instHashableJoinPointId_hash(lean_object* v_t_82_){
_start:
{
uint64_t v___x_83_; 
v___x_83_ = lean_uint64_of_nat(v_t_82_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instHashableJoinPointId_hash___boxed(lean_object* v_t_84_){
_start:
{
uint64_t v_res_85_; lean_object* v_r_86_; 
v_res_85_ = l_Lean_IR_instHashableJoinPointId_hash(v_t_84_);
lean_dec(v_t_84_);
v_r_86_ = lean_box_uint64(v_res_85_);
return v_r_86_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprJoinPointId_repr___redArg(lean_object* v_x_89_){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; uint8_t v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_90_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__6));
v___x_91_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__7, &l_Lean_IR_instReprVarId_repr___redArg___closed__7_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__7);
v___x_92_ = l_Nat_reprFast(v_x_89_);
v___x_93_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_93_, 0, v___x_92_);
v___x_94_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_94_, 0, v___x_91_);
lean_ctor_set(v___x_94_, 1, v___x_93_);
v___x_95_ = 0;
v___x_96_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_96_, 0, v___x_94_);
lean_ctor_set_uint8(v___x_96_, sizeof(void*)*1, v___x_95_);
v___x_97_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_97_, 0, v___x_90_);
lean_ctor_set(v___x_97_, 1, v___x_96_);
v___x_98_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__10, &l_Lean_IR_instReprVarId_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__10);
v___x_99_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__11));
v___x_100_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_100_, 0, v___x_99_);
lean_ctor_set(v___x_100_, 1, v___x_97_);
v___x_101_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__12));
v___x_102_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_102_, 0, v___x_100_);
lean_ctor_set(v___x_102_, 1, v___x_101_);
v___x_103_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_103_, 0, v___x_98_);
lean_ctor_set(v___x_103_, 1, v___x_102_);
v___x_104_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_104_, 0, v___x_103_);
lean_ctor_set_uint8(v___x_104_, sizeof(void*)*1, v___x_95_);
return v___x_104_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprJoinPointId_repr___redArg___boxed(lean_object* v_x_105_){
_start:
{
lean_object* v_res_106_; 
v_res_106_ = l_Lean_IR_instReprJoinPointId_repr___redArg(v_x_105_);
lean_dec(v_x_105_);
return v_res_106_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprJoinPointId_repr(lean_object* v_x_107_, lean_object* v_prec_108_){
_start:
{
lean_object* v___x_109_; 
v___x_109_ = l_Lean_IR_instReprJoinPointId_repr___redArg(v_x_107_);
return v___x_109_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprJoinPointId_repr___boxed(lean_object* v_x_110_, lean_object* v_prec_111_){
_start:
{
lean_object* v_res_112_; 
v_res_112_ = l_Lean_IR_instReprJoinPointId_repr(v_x_110_, v_prec_111_);
lean_dec(v_prec_111_);
lean_dec(v_x_110_);
return v_res_112_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Index_lt(lean_object* v_a_115_, lean_object* v_b_116_){
_start:
{
uint8_t v___x_117_; 
v___x_117_ = lean_nat_dec_lt(v_a_115_, v_b_116_);
return v___x_117_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Index_lt___boxed(lean_object* v_a_118_, lean_object* v_b_119_){
_start:
{
uint8_t v_res_120_; lean_object* v_r_121_; 
v_res_120_ = l_Lean_IR_Index_lt(v_a_118_, v_b_119_);
lean_dec(v_b_119_);
lean_dec(v_a_118_);
v_r_121_ = lean_box(v_res_120_);
return v_r_121_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instToStringVarId___lam__0(lean_object* v_a_123_){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_124_ = ((lean_object*)(l_Lean_IR_instToStringVarId___lam__0___closed__0));
v___x_125_ = l_Nat_reprFast(v_a_123_);
v___x_126_ = lean_string_append(v___x_124_, v___x_125_);
lean_dec_ref(v___x_125_);
return v___x_126_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instToStringVarId___lam__0___boxed(lean_object* v_a_127_){
_start:
{
lean_object* v_res_128_; 
v_res_128_ = l_Lean_IR_instToStringVarId___lam__0(v_a_127_);
lean_dec(v_a_127_);
return v_res_128_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instToStringJoinPointId___lam__0(lean_object* v_a_132_){
_start:
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_133_ = ((lean_object*)(l_Lean_IR_instToStringJoinPointId___lam__0___closed__0));
v___x_134_ = l_Nat_reprFast(v_a_132_);
v___x_135_ = lean_string_append(v___x_133_, v___x_134_);
lean_dec_ref(v___x_134_);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instToStringJoinPointId___lam__0___boxed(lean_object* v_a_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l_Lean_IR_instToStringJoinPointId___lam__0(v_a_136_);
lean_dec(v_a_136_);
return v_res_137_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_ctorIdx___impl(lean_object* v_x_140_){
_start:
{
lean_object* v___x_141_; 
v___x_141_ = lean_obj_tag_nat(v_x_140_);
return v___x_141_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_ctorIdx___impl___boxed(lean_object* v_x_142_){
_start:
{
lean_object* v_res_143_; 
v_res_143_ = l_Lean_IR_IRType_ctorIdx___impl(v_x_142_);
lean_dec(v_x_142_);
return v_res_143_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_ctorElim___redArg(lean_object* v_t_144_, lean_object* v_k_145_){
_start:
{
switch(lean_obj_tag(v_t_144_))
{
case 10:
{
lean_object* v_leanTypeName_146_; lean_object* v_types_147_; lean_object* v___x_148_; 
v_leanTypeName_146_ = lean_ctor_get(v_t_144_, 0);
lean_inc(v_leanTypeName_146_);
v_types_147_ = lean_ctor_get(v_t_144_, 1);
lean_inc_ref(v_types_147_);
lean_dec_ref_known(v_t_144_, 2);
v___x_148_ = lean_apply_2(v_k_145_, v_leanTypeName_146_, v_types_147_);
return v___x_148_;
}
case 11:
{
lean_object* v_leanTypeName_149_; lean_object* v_types_150_; lean_object* v___x_151_; 
v_leanTypeName_149_ = lean_ctor_get(v_t_144_, 0);
lean_inc(v_leanTypeName_149_);
v_types_150_ = lean_ctor_get(v_t_144_, 1);
lean_inc_ref(v_types_150_);
lean_dec_ref_known(v_t_144_, 2);
v___x_151_ = lean_apply_2(v_k_145_, v_leanTypeName_149_, v_types_150_);
return v___x_151_;
}
default: 
{
lean_dec(v_t_144_);
return v_k_145_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_ctorElim(lean_object* v_motive__1_152_, lean_object* v_ctorIdx_153_, lean_object* v_t_154_, lean_object* v_h_155_, lean_object* v_k_156_){
_start:
{
lean_object* v___x_157_; 
v___x_157_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_154_, v_k_156_);
return v___x_157_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_ctorElim___boxed(lean_object* v_motive__1_158_, lean_object* v_ctorIdx_159_, lean_object* v_t_160_, lean_object* v_h_161_, lean_object* v_k_162_){
_start:
{
lean_object* v_res_163_; 
v_res_163_ = l_Lean_IR_IRType_ctorElim(v_motive__1_158_, v_ctorIdx_159_, v_t_160_, v_h_161_, v_k_162_);
lean_dec(v_ctorIdx_159_);
return v_res_163_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_float_elim___redArg(lean_object* v_t_164_, lean_object* v_float_165_){
_start:
{
lean_object* v___x_166_; 
v___x_166_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_164_, v_float_165_);
return v___x_166_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_float_elim(lean_object* v_motive__1_167_, lean_object* v_t_168_, lean_object* v_h_169_, lean_object* v_float_170_){
_start:
{
lean_object* v___x_171_; 
v___x_171_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_168_, v_float_170_);
return v___x_171_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint8_elim___redArg(lean_object* v_t_172_, lean_object* v_uint8_173_){
_start:
{
lean_object* v___x_174_; 
v___x_174_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_172_, v_uint8_173_);
return v___x_174_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint8_elim(lean_object* v_motive__1_175_, lean_object* v_t_176_, lean_object* v_h_177_, lean_object* v_uint8_178_){
_start:
{
lean_object* v___x_179_; 
v___x_179_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_176_, v_uint8_178_);
return v___x_179_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint16_elim___redArg(lean_object* v_t_180_, lean_object* v_uint16_181_){
_start:
{
lean_object* v___x_182_; 
v___x_182_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_180_, v_uint16_181_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint16_elim(lean_object* v_motive__1_183_, lean_object* v_t_184_, lean_object* v_h_185_, lean_object* v_uint16_186_){
_start:
{
lean_object* v___x_187_; 
v___x_187_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_184_, v_uint16_186_);
return v___x_187_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint32_elim___redArg(lean_object* v_t_188_, lean_object* v_uint32_189_){
_start:
{
lean_object* v___x_190_; 
v___x_190_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_188_, v_uint32_189_);
return v___x_190_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint32_elim(lean_object* v_motive__1_191_, lean_object* v_t_192_, lean_object* v_h_193_, lean_object* v_uint32_194_){
_start:
{
lean_object* v___x_195_; 
v___x_195_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_192_, v_uint32_194_);
return v___x_195_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint64_elim___redArg(lean_object* v_t_196_, lean_object* v_uint64_197_){
_start:
{
lean_object* v___x_198_; 
v___x_198_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_196_, v_uint64_197_);
return v___x_198_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint64_elim(lean_object* v_motive__1_199_, lean_object* v_t_200_, lean_object* v_h_201_, lean_object* v_uint64_202_){
_start:
{
lean_object* v___x_203_; 
v___x_203_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_200_, v_uint64_202_);
return v___x_203_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_usize_elim___redArg(lean_object* v_t_204_, lean_object* v_usize_205_){
_start:
{
lean_object* v___x_206_; 
v___x_206_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_204_, v_usize_205_);
return v___x_206_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_usize_elim(lean_object* v_motive__1_207_, lean_object* v_t_208_, lean_object* v_h_209_, lean_object* v_usize_210_){
_start:
{
lean_object* v___x_211_; 
v___x_211_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_208_, v_usize_210_);
return v___x_211_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_erased_elim___redArg(lean_object* v_t_212_, lean_object* v_erased_213_){
_start:
{
lean_object* v___x_214_; 
v___x_214_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_212_, v_erased_213_);
return v___x_214_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_erased_elim(lean_object* v_motive__1_215_, lean_object* v_t_216_, lean_object* v_h_217_, lean_object* v_erased_218_){
_start:
{
lean_object* v___x_219_; 
v___x_219_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_216_, v_erased_218_);
return v___x_219_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_object_elim___redArg(lean_object* v_t_220_, lean_object* v_object_221_){
_start:
{
lean_object* v___x_222_; 
v___x_222_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_220_, v_object_221_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_object_elim(lean_object* v_motive__1_223_, lean_object* v_t_224_, lean_object* v_h_225_, lean_object* v_object_226_){
_start:
{
lean_object* v___x_227_; 
v___x_227_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_224_, v_object_226_);
return v___x_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_tobject_elim___redArg(lean_object* v_t_228_, lean_object* v_tobject_229_){
_start:
{
lean_object* v___x_230_; 
v___x_230_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_228_, v_tobject_229_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_tobject_elim(lean_object* v_motive__1_231_, lean_object* v_t_232_, lean_object* v_h_233_, lean_object* v_tobject_234_){
_start:
{
lean_object* v___x_235_; 
v___x_235_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_232_, v_tobject_234_);
return v___x_235_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_float32_elim___redArg(lean_object* v_t_236_, lean_object* v_float32_237_){
_start:
{
lean_object* v___x_238_; 
v___x_238_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_236_, v_float32_237_);
return v___x_238_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_float32_elim(lean_object* v_motive__1_239_, lean_object* v_t_240_, lean_object* v_h_241_, lean_object* v_float32_242_){
_start:
{
lean_object* v___x_243_; 
v___x_243_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_240_, v_float32_242_);
return v___x_243_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_struct_elim___redArg(lean_object* v_t_244_, lean_object* v_struct_245_){
_start:
{
lean_object* v___x_246_; 
v___x_246_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_244_, v_struct_245_);
return v___x_246_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_struct_elim(lean_object* v_motive__1_247_, lean_object* v_t_248_, lean_object* v_h_249_, lean_object* v_struct_250_){
_start:
{
lean_object* v___x_251_; 
v___x_251_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_248_, v_struct_250_);
return v___x_251_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_union_elim___redArg(lean_object* v_t_252_, lean_object* v_union_253_){
_start:
{
lean_object* v___x_254_; 
v___x_254_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_252_, v_union_253_);
return v___x_254_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_union_elim(lean_object* v_motive__1_255_, lean_object* v_t_256_, lean_object* v_h_257_, lean_object* v_union_258_){
_start:
{
lean_object* v___x_259_; 
v___x_259_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_256_, v_union_258_);
return v___x_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_tagged_elim___redArg(lean_object* v_t_260_, lean_object* v_tagged_261_){
_start:
{
lean_object* v___x_262_; 
v___x_262_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_260_, v_tagged_261_);
return v___x_262_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_tagged_elim(lean_object* v_motive__1_263_, lean_object* v_t_264_, lean_object* v_h_265_, lean_object* v_tagged_266_){
_start:
{
lean_object* v___x_267_; 
v___x_267_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_264_, v_tagged_266_);
return v___x_267_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_void_elim___redArg(lean_object* v_t_268_, lean_object* v_void_269_){
_start:
{
lean_object* v___x_270_; 
v___x_270_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_268_, v_void_269_);
return v___x_270_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_void_elim(lean_object* v_motive__1_271_, lean_object* v_t_272_, lean_object* v_h_273_, lean_object* v_void_274_){
_start:
{
lean_object* v___x_275_; 
v___x_275_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_272_, v_void_274_);
return v___x_275_;
}
}
static lean_object* _init_l_Lean_IR_instInhabitedIRType_default(void){
_start:
{
lean_object* v___x_276_; 
v___x_276_ = lean_box(0);
return v___x_276_;
}
}
static lean_object* _init_l_Lean_IR_instInhabitedIRType(void){
_start:
{
lean_object* v___x_277_; 
v___x_277_ = lean_box(0);
return v___x_277_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_IR_instBEqIRType_beq_spec__0(lean_object* v_x_278_, lean_object* v_x_279_){
_start:
{
if (!lean_is_scalar(v_x_278_))
{
if (!lean_is_scalar(v_x_279_))
{
lean_object* v_val_283_; lean_object* v_val_284_; uint8_t v___x_285_; 
v_val_283_ = lean_ctor_get(v_x_278_, 0);
v_val_284_ = lean_ctor_get(v_x_279_, 0);
v___x_285_ = lean_name_eq(v_val_283_, v_val_284_);
return v___x_285_;
}
else
{
uint8_t v___x_282_; 
v___x_282_ = 0;
return v___x_282_;
}
}
else
{
if (!lean_is_scalar(v_x_279_))
{
uint8_t v___x_281_; 
v___x_281_ = 0;
return v___x_281_;
}
else
{
uint8_t v___x_280_; 
v___x_280_ = 1;
return v___x_280_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_IR_instBEqIRType_beq_spec__0___boxed(lean_object* v_x_286_, lean_object* v_x_287_){
_start:
{
uint8_t v_res_288_; lean_object* v_r_289_; 
v_res_288_ = l_instBEqOption_beq___at___00Lean_IR_instBEqIRType_beq_spec__0(v_x_286_, v_x_287_);
lean_dec(v_x_287_);
lean_dec(v_x_286_);
v_r_289_ = lean_box(v_res_288_);
return v_r_289_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_instBEqIRType_beq(lean_object* v_x_290_, lean_object* v_x_291_){
_start:
{
lean_object* v___x_292_; lean_object* v___x_293_; uint8_t v_decide_294_; 
v___x_292_ = lean_obj_tag_nat(v_x_290_);
v___x_293_ = lean_obj_tag_nat(v_x_291_);
v_decide_294_ = lean_nat_dec_eq(v___x_292_, v___x_293_);
if (v_decide_294_ == 0)
{
return v_decide_294_;
}
else
{
switch(lean_obj_tag(v_x_290_))
{
case 10:
{
lean_object* v_leanTypeName_295_; lean_object* v_types_296_; lean_object* v_leanTypeName_297_; lean_object* v_types_298_; uint8_t v___x_299_; 
v_leanTypeName_295_ = lean_ctor_get(v_x_290_, 0);
v_types_296_ = lean_ctor_get(v_x_290_, 1);
v_leanTypeName_297_ = lean_ctor_get(v_x_291_, 0);
v_types_298_ = lean_ctor_get(v_x_291_, 1);
v___x_299_ = l_instBEqOption_beq___at___00Lean_IR_instBEqIRType_beq_spec__0(v_leanTypeName_295_, v_leanTypeName_297_);
if (v___x_299_ == 0)
{
return v___x_299_;
}
else
{
lean_object* v___x_300_; lean_object* v___x_301_; uint8_t v___x_302_; 
v___x_300_ = lean_array_get_size(v_types_296_);
v___x_301_ = lean_array_get_size(v_types_298_);
v___x_302_ = lean_nat_dec_eq(v___x_300_, v___x_301_);
if (v___x_302_ == 0)
{
return v___x_302_;
}
else
{
uint8_t v___x_303_; 
v___x_303_ = l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1___redArg(v_types_296_, v_types_298_, v___x_300_);
return v___x_303_;
}
}
}
case 11:
{
lean_object* v_leanTypeName_304_; lean_object* v_types_305_; lean_object* v_leanTypeName_306_; lean_object* v_types_307_; uint8_t v___x_308_; 
v_leanTypeName_304_ = lean_ctor_get(v_x_290_, 0);
v_types_305_ = lean_ctor_get(v_x_290_, 1);
v_leanTypeName_306_ = lean_ctor_get(v_x_291_, 0);
v_types_307_ = lean_ctor_get(v_x_291_, 1);
v___x_308_ = lean_name_eq(v_leanTypeName_304_, v_leanTypeName_306_);
if (v___x_308_ == 0)
{
return v___x_308_;
}
else
{
lean_object* v___x_309_; lean_object* v___x_310_; uint8_t v___x_311_; 
v___x_309_ = lean_array_get_size(v_types_305_);
v___x_310_ = lean_array_get_size(v_types_307_);
v___x_311_ = lean_nat_dec_eq(v___x_309_, v___x_310_);
if (v___x_311_ == 0)
{
return v___x_311_;
}
else
{
uint8_t v___x_312_; 
v___x_312_ = l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1___redArg(v_types_305_, v_types_307_, v___x_309_);
return v___x_312_;
}
}
}
default: 
{
return v_decide_294_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1___redArg(lean_object* v_xs_313_, lean_object* v_ys_314_, lean_object* v_x_315_){
_start:
{
lean_object* v_zero_316_; uint8_t v_isZero_317_; 
v_zero_316_ = lean_unsigned_to_nat(0u);
v_isZero_317_ = lean_nat_dec_eq(v_x_315_, v_zero_316_);
if (v_isZero_317_ == 1)
{
lean_dec(v_x_315_);
return v_isZero_317_;
}
else
{
lean_object* v_one_318_; lean_object* v_n_319_; lean_object* v___x_320_; lean_object* v___x_321_; uint8_t v___x_322_; 
v_one_318_ = lean_unsigned_to_nat(1u);
v_n_319_ = lean_nat_sub(v_x_315_, v_one_318_);
lean_dec(v_x_315_);
v___x_320_ = lean_array_fget_borrowed(v_xs_313_, v_n_319_);
v___x_321_ = lean_array_fget_borrowed(v_ys_314_, v_n_319_);
v___x_322_ = l_Lean_IR_instBEqIRType_beq(v___x_320_, v___x_321_);
if (v___x_322_ == 0)
{
lean_dec(v_n_319_);
return v___x_322_;
}
else
{
v_x_315_ = v_n_319_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1___redArg___boxed(lean_object* v_xs_324_, lean_object* v_ys_325_, lean_object* v_x_326_){
_start:
{
uint8_t v_res_327_; lean_object* v_r_328_; 
v_res_327_ = l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1___redArg(v_xs_324_, v_ys_325_, v_x_326_);
lean_dec_ref(v_ys_325_);
lean_dec_ref(v_xs_324_);
v_r_328_ = lean_box(v_res_327_);
return v_r_328_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instBEqIRType_beq___boxed(lean_object* v_x_329_, lean_object* v_x_330_){
_start:
{
uint8_t v_res_331_; lean_object* v_r_332_; 
v_res_331_ = l_Lean_IR_instBEqIRType_beq(v_x_329_, v_x_330_);
lean_dec(v_x_330_);
lean_dec(v_x_329_);
v_r_332_ = lean_box(v_res_331_);
return v_r_332_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1(lean_object* v_xs_333_, lean_object* v_ys_334_, lean_object* v_hsz_335_, lean_object* v_x_336_, lean_object* v_x_337_){
_start:
{
uint8_t v___x_338_; 
v___x_338_ = l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1___redArg(v_xs_333_, v_ys_334_, v_x_336_);
return v___x_338_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1___boxed(lean_object* v_xs_339_, lean_object* v_ys_340_, lean_object* v_hsz_341_, lean_object* v_x_342_, lean_object* v_x_343_){
_start:
{
uint8_t v_res_344_; lean_object* v_r_345_; 
v_res_344_ = l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1(v_xs_339_, v_ys_340_, v_hsz_341_, v_x_342_, v_x_343_);
lean_dec_ref(v_ys_340_);
lean_dec_ref(v_xs_339_);
v_r_345_ = lean_box(v_res_344_);
return v_r_345_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0(lean_object* v_x_354_, lean_object* v_x_355_){
_start:
{
if (!lean_is_scalar(v_x_354_))
{
lean_object* v_val_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; 
v_val_357_ = lean_ctor_get(v_x_354_, 0);
lean_inc(v_val_357_);
lean_dec_ref_known(v_x_354_, 1);
v___x_358_ = ((lean_object*)(l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__3));
v___x_359_ = lean_unsigned_to_nat(1024u);
v___x_360_ = l_Lean_Name_reprPrec(v_val_357_, v___x_359_);
v___x_361_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_361_, 0, v___x_358_);
lean_ctor_set(v___x_361_, 1, v___x_360_);
v___x_362_ = l_Repr_addAppParen(v___x_361_, v_x_355_);
return v___x_362_;
}
else
{
lean_object* v___x_356_; 
v___x_356_ = ((lean_object*)(l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__1));
return v___x_356_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___boxed(lean_object* v_x_363_, lean_object* v_x_364_){
_start:
{
lean_object* v_res_365_; 
v_res_365_ = l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0(v_x_363_, v_x_364_);
lean_dec(v_x_364_);
return v_res_365_;
}
}
static lean_object* _init_l_Lean_IR_instReprIRType_repr___closed__24(void){
_start:
{
lean_object* v___x_402_; lean_object* v___x_403_; 
v___x_402_ = lean_unsigned_to_nat(2u);
v___x_403_ = lean_nat_to_int(v___x_402_);
return v___x_403_;
}
}
static lean_object* _init_l_Lean_IR_instReprIRType_repr___closed__25(void){
_start:
{
lean_object* v___x_404_; lean_object* v___x_405_; 
v___x_404_ = lean_unsigned_to_nat(1u);
v___x_405_ = lean_nat_to_int(v___x_404_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1_spec__2_spec__3(lean_object* v_x_418_, lean_object* v_x_419_, lean_object* v_x_420_){
_start:
{
if (!lean_is_scalar(v_x_420_))
{
lean_object* v_head_421_; lean_object* v_tail_422_; lean_object* v___x_424_; uint8_t v_isShared_425_; uint8_t v_isSharedCheck_433_; 
v_head_421_ = lean_ctor_get(v_x_420_, 0);
v_tail_422_ = lean_ctor_get(v_x_420_, 1);
v_isSharedCheck_433_ = !lean_is_exclusive(v_x_420_);
if (v_isSharedCheck_433_ == 0)
{
v___x_424_ = v_x_420_;
v_isShared_425_ = v_isSharedCheck_433_;
goto v_resetjp_423_;
}
else
{
lean_inc(v_tail_422_);
lean_inc(v_head_421_);
lean_dec(v_x_420_);
v___x_424_ = lean_box(0);
v_isShared_425_ = v_isSharedCheck_433_;
goto v_resetjp_423_;
}
v_resetjp_423_:
{
lean_object* v___x_427_; 
lean_inc(v_x_418_);
if (v_isShared_425_ == 0)
{
lean_ctor_set_tag(v___x_424_, 5);
lean_ctor_set(v___x_424_, 1, v_x_418_);
lean_ctor_set(v___x_424_, 0, v_x_419_);
v___x_427_ = v___x_424_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_432_; 
v_reuseFailAlloc_432_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_432_, 0, v_x_419_);
lean_ctor_set(v_reuseFailAlloc_432_, 1, v_x_418_);
v___x_427_ = v_reuseFailAlloc_432_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_428_ = lean_unsigned_to_nat(0u);
v___x_429_ = l_Lean_IR_instReprIRType_repr(v_head_421_, v___x_428_);
v___x_430_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_430_, 0, v___x_427_);
lean_ctor_set(v___x_430_, 1, v___x_429_);
v_x_419_ = v___x_430_;
v_x_420_ = v_tail_422_;
goto _start;
}
}
}
else
{
lean_dec(v_x_418_);
return v_x_419_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1_spec__2(lean_object* v_x_434_, lean_object* v_x_435_, lean_object* v_x_436_){
_start:
{
if (!lean_is_scalar(v_x_436_))
{
lean_object* v_head_437_; lean_object* v_tail_438_; lean_object* v___x_440_; uint8_t v_isShared_441_; uint8_t v_isSharedCheck_449_; 
v_head_437_ = lean_ctor_get(v_x_436_, 0);
v_tail_438_ = lean_ctor_get(v_x_436_, 1);
v_isSharedCheck_449_ = !lean_is_exclusive(v_x_436_);
if (v_isSharedCheck_449_ == 0)
{
v___x_440_ = v_x_436_;
v_isShared_441_ = v_isSharedCheck_449_;
goto v_resetjp_439_;
}
else
{
lean_inc(v_tail_438_);
lean_inc(v_head_437_);
lean_dec(v_x_436_);
v___x_440_ = lean_box(0);
v_isShared_441_ = v_isSharedCheck_449_;
goto v_resetjp_439_;
}
v_resetjp_439_:
{
lean_object* v___x_443_; 
lean_inc(v_x_434_);
if (v_isShared_441_ == 0)
{
lean_ctor_set_tag(v___x_440_, 5);
lean_ctor_set(v___x_440_, 1, v_x_434_);
lean_ctor_set(v___x_440_, 0, v_x_435_);
v___x_443_ = v___x_440_;
goto v_reusejp_442_;
}
else
{
lean_object* v_reuseFailAlloc_448_; 
v_reuseFailAlloc_448_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_448_, 0, v_x_435_);
lean_ctor_set(v_reuseFailAlloc_448_, 1, v_x_434_);
v___x_443_ = v_reuseFailAlloc_448_;
goto v_reusejp_442_;
}
v_reusejp_442_:
{
lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; 
v___x_444_ = lean_unsigned_to_nat(0u);
v___x_445_ = l_Lean_IR_instReprIRType_repr(v_head_437_, v___x_444_);
v___x_446_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_446_, 0, v___x_443_);
lean_ctor_set(v___x_446_, 1, v___x_445_);
v___x_447_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1_spec__2_spec__3(v_x_434_, v___x_446_, v_tail_438_);
return v___x_447_;
}
}
}
else
{
lean_dec(v_x_434_);
return v_x_435_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1(lean_object* v_x_450_, lean_object* v_x_451_){
_start:
{
if (!lean_is_scalar(v_x_450_))
{
lean_object* v_tail_453_; 
v_tail_453_ = lean_ctor_get(v_x_450_, 1);
if (!lean_is_scalar(v_tail_453_))
{
lean_object* v_head_456_; lean_object* v___x_457_; lean_object* v___x_458_; 
lean_inc_ref(v_tail_453_);
v_head_456_ = lean_ctor_get(v_x_450_, 0);
lean_inc(v_head_456_);
lean_dec_ref_known(v_x_450_, 2);
v___x_457_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1___lam__0(v_head_456_);
v___x_458_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1_spec__2(v_x_451_, v___x_457_, v_tail_453_);
return v___x_458_;
}
else
{
lean_object* v_head_454_; lean_object* v___x_455_; 
lean_dec(v_x_451_);
v_head_454_ = lean_ctor_get(v_x_450_, 0);
lean_inc(v_head_454_);
lean_dec_ref_known(v_x_450_, 2);
v___x_455_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1___lam__0(v_head_454_);
return v___x_455_;
}
}
else
{
lean_object* v___x_452_; 
lean_dec(v_x_451_);
v___x_452_ = lean_box(0);
return v___x_452_;
}
}
}
static lean_object* _init_l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__5(void){
_start:
{
lean_object* v___x_460_; lean_object* v___x_461_; 
v___x_460_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__0));
v___x_461_ = lean_string_length(v___x_460_);
return v___x_461_;
}
}
static lean_object* _init_l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__6(void){
_start:
{
lean_object* v___x_462_; lean_object* v___x_463_; 
v___x_462_ = lean_obj_once(&l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__5, &l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__5_once, _init_l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__5);
v___x_463_ = lean_nat_to_int(v___x_462_);
return v___x_463_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1(lean_object* v_xs_472_){
_start:
{
lean_object* v___x_473_; lean_object* v___x_474_; uint8_t v___x_475_; 
v___x_473_ = lean_array_get_size(v_xs_472_);
v___x_474_ = lean_unsigned_to_nat(0u);
v___x_475_ = lean_nat_dec_eq(v___x_473_, v___x_474_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_476_ = lean_array_to_list(v_xs_472_);
v___x_477_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__3));
v___x_478_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1(v___x_476_, v___x_477_);
v___x_479_ = lean_obj_once(&l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__6, &l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__6_once, _init_l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__6);
v___x_480_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__7));
v___x_481_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_481_, 0, v___x_480_);
lean_ctor_set(v___x_481_, 1, v___x_478_);
v___x_482_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__8));
v___x_483_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_483_, 0, v___x_481_);
lean_ctor_set(v___x_483_, 1, v___x_482_);
v___x_484_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_484_, 0, v___x_479_);
lean_ctor_set(v___x_484_, 1, v___x_483_);
v___x_485_ = l_Std_Format_fill(v___x_484_);
return v___x_485_;
}
else
{
lean_object* v___x_486_; 
lean_dec_ref(v_xs_472_);
v___x_486_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__10));
return v___x_486_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprIRType_repr(lean_object* v_x_493_, lean_object* v_prec_494_){
_start:
{
lean_object* v___y_496_; lean_object* v___y_503_; lean_object* v___y_510_; lean_object* v___y_517_; lean_object* v___y_524_; lean_object* v___y_531_; lean_object* v___y_538_; lean_object* v___y_545_; lean_object* v___y_552_; lean_object* v___y_559_; lean_object* v___y_566_; lean_object* v___y_573_; 
switch(lean_obj_tag(v_x_493_))
{
case 0:
{
lean_object* v___x_579_; uint8_t v___x_580_; 
v___x_579_ = lean_unsigned_to_nat(1024u);
v___x_580_ = lean_nat_dec_le(v___x_579_, v_prec_494_);
if (v___x_580_ == 0)
{
lean_object* v___x_581_; 
v___x_581_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_496_ = v___x_581_;
goto v___jp_495_;
}
else
{
lean_object* v___x_582_; 
v___x_582_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_496_ = v___x_582_;
goto v___jp_495_;
}
}
case 1:
{
lean_object* v___x_583_; uint8_t v___x_584_; 
v___x_583_ = lean_unsigned_to_nat(1024u);
v___x_584_ = lean_nat_dec_le(v___x_583_, v_prec_494_);
if (v___x_584_ == 0)
{
lean_object* v___x_585_; 
v___x_585_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_503_ = v___x_585_;
goto v___jp_502_;
}
else
{
lean_object* v___x_586_; 
v___x_586_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_503_ = v___x_586_;
goto v___jp_502_;
}
}
case 2:
{
lean_object* v___x_587_; uint8_t v___x_588_; 
v___x_587_ = lean_unsigned_to_nat(1024u);
v___x_588_ = lean_nat_dec_le(v___x_587_, v_prec_494_);
if (v___x_588_ == 0)
{
lean_object* v___x_589_; 
v___x_589_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_510_ = v___x_589_;
goto v___jp_509_;
}
else
{
lean_object* v___x_590_; 
v___x_590_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_510_ = v___x_590_;
goto v___jp_509_;
}
}
case 3:
{
lean_object* v___x_591_; uint8_t v___x_592_; 
v___x_591_ = lean_unsigned_to_nat(1024u);
v___x_592_ = lean_nat_dec_le(v___x_591_, v_prec_494_);
if (v___x_592_ == 0)
{
lean_object* v___x_593_; 
v___x_593_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_517_ = v___x_593_;
goto v___jp_516_;
}
else
{
lean_object* v___x_594_; 
v___x_594_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_517_ = v___x_594_;
goto v___jp_516_;
}
}
case 4:
{
lean_object* v___x_595_; uint8_t v___x_596_; 
v___x_595_ = lean_unsigned_to_nat(1024u);
v___x_596_ = lean_nat_dec_le(v___x_595_, v_prec_494_);
if (v___x_596_ == 0)
{
lean_object* v___x_597_; 
v___x_597_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_524_ = v___x_597_;
goto v___jp_523_;
}
else
{
lean_object* v___x_598_; 
v___x_598_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_524_ = v___x_598_;
goto v___jp_523_;
}
}
case 5:
{
lean_object* v___x_599_; uint8_t v___x_600_; 
v___x_599_ = lean_unsigned_to_nat(1024u);
v___x_600_ = lean_nat_dec_le(v___x_599_, v_prec_494_);
if (v___x_600_ == 0)
{
lean_object* v___x_601_; 
v___x_601_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_531_ = v___x_601_;
goto v___jp_530_;
}
else
{
lean_object* v___x_602_; 
v___x_602_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_531_ = v___x_602_;
goto v___jp_530_;
}
}
case 6:
{
lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_603_ = lean_unsigned_to_nat(1024u);
v___x_604_ = lean_nat_dec_le(v___x_603_, v_prec_494_);
if (v___x_604_ == 0)
{
lean_object* v___x_605_; 
v___x_605_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_538_ = v___x_605_;
goto v___jp_537_;
}
else
{
lean_object* v___x_606_; 
v___x_606_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_538_ = v___x_606_;
goto v___jp_537_;
}
}
case 7:
{
lean_object* v___x_607_; uint8_t v___x_608_; 
v___x_607_ = lean_unsigned_to_nat(1024u);
v___x_608_ = lean_nat_dec_le(v___x_607_, v_prec_494_);
if (v___x_608_ == 0)
{
lean_object* v___x_609_; 
v___x_609_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_545_ = v___x_609_;
goto v___jp_544_;
}
else
{
lean_object* v___x_610_; 
v___x_610_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_545_ = v___x_610_;
goto v___jp_544_;
}
}
case 8:
{
lean_object* v___x_611_; uint8_t v___x_612_; 
v___x_611_ = lean_unsigned_to_nat(1024u);
v___x_612_ = lean_nat_dec_le(v___x_611_, v_prec_494_);
if (v___x_612_ == 0)
{
lean_object* v___x_613_; 
v___x_613_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_552_ = v___x_613_;
goto v___jp_551_;
}
else
{
lean_object* v___x_614_; 
v___x_614_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_552_ = v___x_614_;
goto v___jp_551_;
}
}
case 9:
{
lean_object* v___x_615_; uint8_t v___x_616_; 
v___x_615_ = lean_unsigned_to_nat(1024u);
v___x_616_ = lean_nat_dec_le(v___x_615_, v_prec_494_);
if (v___x_616_ == 0)
{
lean_object* v___x_617_; 
v___x_617_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_559_ = v___x_617_;
goto v___jp_558_;
}
else
{
lean_object* v___x_618_; 
v___x_618_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_559_ = v___x_618_;
goto v___jp_558_;
}
}
case 10:
{
lean_object* v_leanTypeName_619_; lean_object* v_types_620_; lean_object* v___x_622_; uint8_t v_isShared_623_; uint8_t v_isSharedCheck_644_; 
v_leanTypeName_619_ = lean_ctor_get(v_x_493_, 0);
v_types_620_ = lean_ctor_get(v_x_493_, 1);
v_isSharedCheck_644_ = !lean_is_exclusive(v_x_493_);
if (v_isSharedCheck_644_ == 0)
{
v___x_622_ = v_x_493_;
v_isShared_623_ = v_isSharedCheck_644_;
goto v_resetjp_621_;
}
else
{
lean_inc(v_types_620_);
lean_inc(v_leanTypeName_619_);
lean_dec(v_x_493_);
v___x_622_ = lean_box(0);
v_isShared_623_ = v_isSharedCheck_644_;
goto v_resetjp_621_;
}
v_resetjp_621_:
{
lean_object* v___y_625_; lean_object* v___x_640_; uint8_t v___x_641_; 
v___x_640_ = lean_unsigned_to_nat(1024u);
v___x_641_ = lean_nat_dec_le(v___x_640_, v_prec_494_);
if (v___x_641_ == 0)
{
lean_object* v___x_642_; 
v___x_642_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_625_ = v___x_642_;
goto v___jp_624_;
}
else
{
lean_object* v___x_643_; 
v___x_643_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_625_ = v___x_643_;
goto v___jp_624_;
}
v___jp_624_:
{
lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_631_; 
v___x_626_ = lean_box(1);
v___x_627_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__28));
v___x_628_ = lean_unsigned_to_nat(1024u);
v___x_629_ = l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0(v_leanTypeName_619_, v___x_628_);
if (v_isShared_623_ == 0)
{
lean_ctor_set_tag(v___x_622_, 5);
lean_ctor_set(v___x_622_, 1, v___x_629_);
lean_ctor_set(v___x_622_, 0, v___x_627_);
v___x_631_ = v___x_622_;
goto v_reusejp_630_;
}
else
{
lean_object* v_reuseFailAlloc_639_; 
v_reuseFailAlloc_639_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_639_, 0, v___x_627_);
lean_ctor_set(v_reuseFailAlloc_639_, 1, v___x_629_);
v___x_631_ = v_reuseFailAlloc_639_;
goto v_reusejp_630_;
}
v_reusejp_630_:
{
lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; uint8_t v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; 
v___x_632_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_632_, 0, v___x_631_);
lean_ctor_set(v___x_632_, 1, v___x_626_);
v___x_633_ = l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1(v_types_620_);
v___x_634_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_634_, 0, v___x_632_);
lean_ctor_set(v___x_634_, 1, v___x_633_);
lean_inc(v___y_625_);
v___x_635_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_635_, 0, v___y_625_);
lean_ctor_set(v___x_635_, 1, v___x_634_);
v___x_636_ = 0;
v___x_637_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_637_, 0, v___x_635_);
lean_ctor_set_uint8(v___x_637_, sizeof(void*)*1, v___x_636_);
v___x_638_ = l_Repr_addAppParen(v___x_637_, v_prec_494_);
return v___x_638_;
}
}
}
}
case 11:
{
lean_object* v_leanTypeName_645_; lean_object* v_types_646_; lean_object* v___x_648_; uint8_t v_isShared_649_; uint8_t v_isSharedCheck_670_; 
v_leanTypeName_645_ = lean_ctor_get(v_x_493_, 0);
v_types_646_ = lean_ctor_get(v_x_493_, 1);
v_isSharedCheck_670_ = !lean_is_exclusive(v_x_493_);
if (v_isSharedCheck_670_ == 0)
{
v___x_648_ = v_x_493_;
v_isShared_649_ = v_isSharedCheck_670_;
goto v_resetjp_647_;
}
else
{
lean_inc(v_types_646_);
lean_inc(v_leanTypeName_645_);
lean_dec(v_x_493_);
v___x_648_ = lean_box(0);
v_isShared_649_ = v_isSharedCheck_670_;
goto v_resetjp_647_;
}
v_resetjp_647_:
{
lean_object* v___y_651_; lean_object* v___x_666_; uint8_t v___x_667_; 
v___x_666_ = lean_unsigned_to_nat(1024u);
v___x_667_ = lean_nat_dec_le(v___x_666_, v_prec_494_);
if (v___x_667_ == 0)
{
lean_object* v___x_668_; 
v___x_668_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_651_ = v___x_668_;
goto v___jp_650_;
}
else
{
lean_object* v___x_669_; 
v___x_669_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_651_ = v___x_669_;
goto v___jp_650_;
}
v___jp_650_:
{
lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_657_; 
v___x_652_ = lean_box(1);
v___x_653_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__31));
v___x_654_ = lean_unsigned_to_nat(1024u);
v___x_655_ = l_Lean_Name_reprPrec(v_leanTypeName_645_, v___x_654_);
if (v_isShared_649_ == 0)
{
lean_ctor_set_tag(v___x_648_, 5);
lean_ctor_set(v___x_648_, 1, v___x_655_);
lean_ctor_set(v___x_648_, 0, v___x_653_);
v___x_657_ = v___x_648_;
goto v_reusejp_656_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v___x_653_);
lean_ctor_set(v_reuseFailAlloc_665_, 1, v___x_655_);
v___x_657_ = v_reuseFailAlloc_665_;
goto v_reusejp_656_;
}
v_reusejp_656_:
{
lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; uint8_t v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_658_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_658_, 0, v___x_657_);
lean_ctor_set(v___x_658_, 1, v___x_652_);
v___x_659_ = l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1(v_types_646_);
v___x_660_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_660_, 0, v___x_658_);
lean_ctor_set(v___x_660_, 1, v___x_659_);
lean_inc(v___y_651_);
v___x_661_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_661_, 0, v___y_651_);
lean_ctor_set(v___x_661_, 1, v___x_660_);
v___x_662_ = 0;
v___x_663_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_663_, 0, v___x_661_);
lean_ctor_set_uint8(v___x_663_, sizeof(void*)*1, v___x_662_);
v___x_664_ = l_Repr_addAppParen(v___x_663_, v_prec_494_);
return v___x_664_;
}
}
}
}
case 12:
{
lean_object* v___x_671_; uint8_t v___x_672_; 
v___x_671_ = lean_unsigned_to_nat(1024u);
v___x_672_ = lean_nat_dec_le(v___x_671_, v_prec_494_);
if (v___x_672_ == 0)
{
lean_object* v___x_673_; 
v___x_673_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_566_ = v___x_673_;
goto v___jp_565_;
}
else
{
lean_object* v___x_674_; 
v___x_674_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_566_ = v___x_674_;
goto v___jp_565_;
}
}
case 13:
{
lean_object* v___x_675_; uint8_t v___x_676_; 
v___x_675_ = lean_unsigned_to_nat(1024u);
v___x_676_ = lean_nat_dec_le(v___x_675_, v_prec_494_);
if (v___x_676_ == 0)
{
lean_object* v___x_677_; 
v___x_677_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_573_ = v___x_677_;
goto v___jp_572_;
}
else
{
lean_object* v___x_678_; 
v___x_678_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_573_ = v___x_678_;
goto v___jp_572_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_495_:
{
lean_object* v___x_497_; lean_object* v___x_498_; uint8_t v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; 
v___x_497_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__1));
lean_inc(v___y_496_);
v___x_498_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_498_, 0, v___y_496_);
lean_ctor_set(v___x_498_, 1, v___x_497_);
v___x_499_ = 0;
v___x_500_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_500_, 0, v___x_498_);
lean_ctor_set_uint8(v___x_500_, sizeof(void*)*1, v___x_499_);
v___x_501_ = l_Repr_addAppParen(v___x_500_, v_prec_494_);
return v___x_501_;
}
v___jp_502_:
{
lean_object* v___x_504_; lean_object* v___x_505_; uint8_t v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; 
v___x_504_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__3));
lean_inc(v___y_503_);
v___x_505_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_505_, 0, v___y_503_);
lean_ctor_set(v___x_505_, 1, v___x_504_);
v___x_506_ = 0;
v___x_507_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_507_, 0, v___x_505_);
lean_ctor_set_uint8(v___x_507_, sizeof(void*)*1, v___x_506_);
v___x_508_ = l_Repr_addAppParen(v___x_507_, v_prec_494_);
return v___x_508_;
}
v___jp_509_:
{
lean_object* v___x_511_; lean_object* v___x_512_; uint8_t v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; 
v___x_511_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__5));
lean_inc(v___y_510_);
v___x_512_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_512_, 0, v___y_510_);
lean_ctor_set(v___x_512_, 1, v___x_511_);
v___x_513_ = 0;
v___x_514_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_514_, 0, v___x_512_);
lean_ctor_set_uint8(v___x_514_, sizeof(void*)*1, v___x_513_);
v___x_515_ = l_Repr_addAppParen(v___x_514_, v_prec_494_);
return v___x_515_;
}
v___jp_516_:
{
lean_object* v___x_518_; lean_object* v___x_519_; uint8_t v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; 
v___x_518_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__7));
lean_inc(v___y_517_);
v___x_519_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_519_, 0, v___y_517_);
lean_ctor_set(v___x_519_, 1, v___x_518_);
v___x_520_ = 0;
v___x_521_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_521_, 0, v___x_519_);
lean_ctor_set_uint8(v___x_521_, sizeof(void*)*1, v___x_520_);
v___x_522_ = l_Repr_addAppParen(v___x_521_, v_prec_494_);
return v___x_522_;
}
v___jp_523_:
{
lean_object* v___x_525_; lean_object* v___x_526_; uint8_t v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; 
v___x_525_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__9));
lean_inc(v___y_524_);
v___x_526_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_526_, 0, v___y_524_);
lean_ctor_set(v___x_526_, 1, v___x_525_);
v___x_527_ = 0;
v___x_528_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_528_, 0, v___x_526_);
lean_ctor_set_uint8(v___x_528_, sizeof(void*)*1, v___x_527_);
v___x_529_ = l_Repr_addAppParen(v___x_528_, v_prec_494_);
return v___x_529_;
}
v___jp_530_:
{
lean_object* v___x_532_; lean_object* v___x_533_; uint8_t v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; 
v___x_532_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__11));
lean_inc(v___y_531_);
v___x_533_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_533_, 0, v___y_531_);
lean_ctor_set(v___x_533_, 1, v___x_532_);
v___x_534_ = 0;
v___x_535_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_535_, 0, v___x_533_);
lean_ctor_set_uint8(v___x_535_, sizeof(void*)*1, v___x_534_);
v___x_536_ = l_Repr_addAppParen(v___x_535_, v_prec_494_);
return v___x_536_;
}
v___jp_537_:
{
lean_object* v___x_539_; lean_object* v___x_540_; uint8_t v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; 
v___x_539_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__13));
lean_inc(v___y_538_);
v___x_540_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_540_, 0, v___y_538_);
lean_ctor_set(v___x_540_, 1, v___x_539_);
v___x_541_ = 0;
v___x_542_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_542_, 0, v___x_540_);
lean_ctor_set_uint8(v___x_542_, sizeof(void*)*1, v___x_541_);
v___x_543_ = l_Repr_addAppParen(v___x_542_, v_prec_494_);
return v___x_543_;
}
v___jp_544_:
{
lean_object* v___x_546_; lean_object* v___x_547_; uint8_t v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; 
v___x_546_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__15));
lean_inc(v___y_545_);
v___x_547_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_547_, 0, v___y_545_);
lean_ctor_set(v___x_547_, 1, v___x_546_);
v___x_548_ = 0;
v___x_549_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_549_, 0, v___x_547_);
lean_ctor_set_uint8(v___x_549_, sizeof(void*)*1, v___x_548_);
v___x_550_ = l_Repr_addAppParen(v___x_549_, v_prec_494_);
return v___x_550_;
}
v___jp_551_:
{
lean_object* v___x_553_; lean_object* v___x_554_; uint8_t v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; 
v___x_553_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__17));
lean_inc(v___y_552_);
v___x_554_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_554_, 0, v___y_552_);
lean_ctor_set(v___x_554_, 1, v___x_553_);
v___x_555_ = 0;
v___x_556_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_556_, 0, v___x_554_);
lean_ctor_set_uint8(v___x_556_, sizeof(void*)*1, v___x_555_);
v___x_557_ = l_Repr_addAppParen(v___x_556_, v_prec_494_);
return v___x_557_;
}
v___jp_558_:
{
lean_object* v___x_560_; lean_object* v___x_561_; uint8_t v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_560_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__19));
lean_inc(v___y_559_);
v___x_561_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_561_, 0, v___y_559_);
lean_ctor_set(v___x_561_, 1, v___x_560_);
v___x_562_ = 0;
v___x_563_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_563_, 0, v___x_561_);
lean_ctor_set_uint8(v___x_563_, sizeof(void*)*1, v___x_562_);
v___x_564_ = l_Repr_addAppParen(v___x_563_, v_prec_494_);
return v___x_564_;
}
v___jp_565_:
{
lean_object* v___x_567_; lean_object* v___x_568_; uint8_t v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; 
v___x_567_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__21));
lean_inc(v___y_566_);
v___x_568_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_568_, 0, v___y_566_);
lean_ctor_set(v___x_568_, 1, v___x_567_);
v___x_569_ = 0;
v___x_570_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_570_, 0, v___x_568_);
lean_ctor_set_uint8(v___x_570_, sizeof(void*)*1, v___x_569_);
v___x_571_ = l_Repr_addAppParen(v___x_570_, v_prec_494_);
return v___x_571_;
}
v___jp_572_:
{
lean_object* v___x_574_; lean_object* v___x_575_; uint8_t v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; 
v___x_574_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__23));
lean_inc(v___y_573_);
v___x_575_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_575_, 0, v___y_573_);
lean_ctor_set(v___x_575_, 1, v___x_574_);
v___x_576_ = 0;
v___x_577_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_577_, 0, v___x_575_);
lean_ctor_set_uint8(v___x_577_, sizeof(void*)*1, v___x_576_);
v___x_578_ = l_Repr_addAppParen(v___x_577_, v_prec_494_);
return v___x_578_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1___lam__0(lean_object* v___y_679_){
_start:
{
lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_680_ = lean_unsigned_to_nat(0u);
v___x_681_ = l_Lean_IR_instReprIRType_repr(v___y_679_, v___x_680_);
return v___x_681_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprIRType_repr___boxed(lean_object* v_x_682_, lean_object* v_prec_683_){
_start:
{
lean_object* v_res_684_; 
v_res_684_ = l_Lean_IR_instReprIRType_repr(v_x_682_, v_prec_683_);
lean_dec(v_prec_683_);
return v_res_684_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_IRType_isScalar(lean_object* v_x_687_){
_start:
{
switch(lean_obj_tag(v_x_687_))
{
case 0:
{
uint8_t v___x_688_; 
v___x_688_ = 1;
return v___x_688_;
}
case 9:
{
uint8_t v___x_689_; 
v___x_689_ = 1;
return v___x_689_;
}
case 1:
{
uint8_t v___x_690_; 
v___x_690_ = 1;
return v___x_690_;
}
case 2:
{
uint8_t v___x_691_; 
v___x_691_ = 1;
return v___x_691_;
}
case 3:
{
uint8_t v___x_692_; 
v___x_692_ = 1;
return v___x_692_;
}
case 4:
{
uint8_t v___x_693_; 
v___x_693_ = 1;
return v___x_693_;
}
case 5:
{
uint8_t v___x_694_; 
v___x_694_ = 1;
return v___x_694_;
}
default: 
{
uint8_t v___x_695_; 
v___x_695_ = 0;
return v___x_695_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_isScalar___boxed(lean_object* v_x_696_){
_start:
{
uint8_t v_res_697_; lean_object* v_r_698_; 
v_res_697_ = l_Lean_IR_IRType_isScalar(v_x_696_);
lean_dec(v_x_696_);
v_r_698_ = lean_box(v_res_697_);
return v_r_698_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_IRType_isObj(lean_object* v_x_699_){
_start:
{
switch(lean_obj_tag(v_x_699_))
{
case 7:
{
uint8_t v___x_700_; 
v___x_700_ = 1;
return v___x_700_;
}
case 12:
{
uint8_t v___x_701_; 
v___x_701_ = 1;
return v___x_701_;
}
case 8:
{
uint8_t v___x_702_; 
v___x_702_ = 1;
return v___x_702_;
}
case 13:
{
uint8_t v___x_703_; 
v___x_703_ = 1;
return v___x_703_;
}
default: 
{
uint8_t v___x_704_; 
v___x_704_ = 0;
return v___x_704_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_isObj___boxed(lean_object* v_x_705_){
_start:
{
uint8_t v_res_706_; lean_object* v_r_707_; 
v_res_706_ = l_Lean_IR_IRType_isObj(v_x_705_);
lean_dec(v_x_705_);
v_r_707_ = lean_box(v_res_706_);
return v_r_707_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_IRType_isPossibleRef(lean_object* v_x_708_){
_start:
{
switch(lean_obj_tag(v_x_708_))
{
case 7:
{
uint8_t v___x_709_; 
v___x_709_ = 1;
return v___x_709_;
}
case 8:
{
uint8_t v___x_710_; 
v___x_710_ = 1;
return v___x_710_;
}
default: 
{
uint8_t v___x_711_; 
v___x_711_ = 0;
return v___x_711_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_isPossibleRef___boxed(lean_object* v_x_712_){
_start:
{
uint8_t v_res_713_; lean_object* v_r_714_; 
v_res_713_ = l_Lean_IR_IRType_isPossibleRef(v_x_712_);
lean_dec(v_x_712_);
v_r_714_ = lean_box(v_res_713_);
return v_r_714_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_IRType_isDefiniteRef(lean_object* v_x_715_){
_start:
{
if (lean_obj_tag(v_x_715_) == 7)
{
uint8_t v___x_716_; 
v___x_716_ = 1;
return v___x_716_;
}
else
{
uint8_t v___x_717_; 
v___x_717_ = 0;
return v___x_717_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_isDefiniteRef___boxed(lean_object* v_x_718_){
_start:
{
uint8_t v_res_719_; lean_object* v_r_720_; 
v_res_719_ = l_Lean_IR_IRType_isDefiniteRef(v_x_718_);
lean_dec(v_x_718_);
v_r_720_ = lean_box(v_res_719_);
return v_r_720_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_IRType_isErased(lean_object* v_x_721_){
_start:
{
if (lean_obj_tag(v_x_721_) == 6)
{
uint8_t v___x_722_; 
v___x_722_ = 1;
return v___x_722_;
}
else
{
uint8_t v___x_723_; 
v___x_723_ = 0;
return v___x_723_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_isErased___boxed(lean_object* v_x_724_){
_start:
{
uint8_t v_res_725_; lean_object* v_r_726_; 
v_res_725_ = l_Lean_IR_IRType_isErased(v_x_724_);
lean_dec(v_x_724_);
v_r_726_ = lean_box(v_res_725_);
return v_r_726_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_IRType_isVoid(lean_object* v_x_727_){
_start:
{
if (lean_obj_tag(v_x_727_) == 13)
{
uint8_t v___x_728_; 
v___x_728_ = 1;
return v___x_728_;
}
else
{
uint8_t v___x_729_; 
v___x_729_ = 0;
return v___x_729_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_isVoid___boxed(lean_object* v_x_730_){
_start:
{
uint8_t v_res_731_; lean_object* v_r_732_; 
v_res_731_ = l_Lean_IR_IRType_isVoid(v_x_730_);
lean_dec(v_x_730_);
v_r_732_ = lean_box(v_res_731_);
return v_r_732_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_boxed(lean_object* v_x_733_){
_start:
{
switch(lean_obj_tag(v_x_733_))
{
case 7:
{
return v_x_733_;
}
case 0:
{
lean_object* v___x_734_; 
v___x_734_ = lean_box(7);
return v___x_734_;
}
case 9:
{
lean_object* v___x_735_; 
v___x_735_ = lean_box(7);
return v___x_735_;
}
case 13:
{
lean_object* v___x_736_; 
v___x_736_ = lean_box(12);
return v___x_736_;
}
case 12:
{
return v_x_733_;
}
case 1:
{
lean_object* v___x_737_; 
v___x_737_ = lean_box(12);
return v___x_737_;
}
case 2:
{
lean_object* v___x_738_; 
v___x_738_ = lean_box(12);
return v___x_738_;
}
default: 
{
lean_object* v___x_739_; 
v___x_739_ = lean_box(8);
return v___x_739_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_boxed___boxed(lean_object* v_x_740_){
_start:
{
lean_object* v_res_741_; 
v_res_741_ = l_Lean_IR_IRType_boxed(v_x_740_);
lean_dec(v_x_740_);
return v_res_741_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_ctorIdx___impl(lean_object* v_x_742_){
_start:
{
lean_object* v___x_743_; 
v___x_743_ = lean_obj_tag_nat(v_x_742_);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_ctorIdx___impl___boxed(lean_object* v_x_744_){
_start:
{
lean_object* v_res_745_; 
v_res_745_ = l_Lean_IR_Arg_ctorIdx___impl(v_x_744_);
lean_dec(v_x_744_);
return v_res_745_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_ctorElim___redArg(lean_object* v_t_746_, lean_object* v_k_747_){
_start:
{
if (!lean_is_scalar(v_t_746_))
{
lean_object* v_id_748_; lean_object* v___x_749_; 
v_id_748_ = lean_ctor_get(v_t_746_, 0);
lean_inc(v_id_748_);
lean_dec_ref_known(v_t_746_, 1);
v___x_749_ = lean_apply_1(v_k_747_, v_id_748_);
return v___x_749_;
}
else
{
return v_k_747_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_ctorElim(lean_object* v_motive_750_, lean_object* v_ctorIdx_751_, lean_object* v_t_752_, lean_object* v_h_753_, lean_object* v_k_754_){
_start:
{
lean_object* v___x_755_; 
v___x_755_ = l_Lean_IR_Arg_ctorElim___redArg(v_t_752_, v_k_754_);
return v___x_755_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_ctorElim___boxed(lean_object* v_motive_756_, lean_object* v_ctorIdx_757_, lean_object* v_t_758_, lean_object* v_h_759_, lean_object* v_k_760_){
_start:
{
lean_object* v_res_761_; 
v_res_761_ = l_Lean_IR_Arg_ctorElim(v_motive_756_, v_ctorIdx_757_, v_t_758_, v_h_759_, v_k_760_);
lean_dec(v_ctorIdx_757_);
return v_res_761_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_var_elim___redArg(lean_object* v_t_762_, lean_object* v_var_763_){
_start:
{
lean_object* v___x_764_; 
v___x_764_ = l_Lean_IR_Arg_ctorElim___redArg(v_t_762_, v_var_763_);
return v___x_764_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_var_elim(lean_object* v_motive_765_, lean_object* v_t_766_, lean_object* v_h_767_, lean_object* v_var_768_){
_start:
{
lean_object* v___x_769_; 
v___x_769_ = l_Lean_IR_Arg_ctorElim___redArg(v_t_766_, v_var_768_);
return v___x_769_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_erased_elim___redArg(lean_object* v_t_770_, lean_object* v_erased_771_){
_start:
{
lean_object* v___x_772_; 
v___x_772_ = l_Lean_IR_Arg_ctorElim___redArg(v_t_770_, v_erased_771_);
return v___x_772_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_erased_elim(lean_object* v_motive_773_, lean_object* v_t_774_, lean_object* v_h_775_, lean_object* v_erased_776_){
_start:
{
lean_object* v___x_777_; 
v___x_777_ = l_Lean_IR_Arg_ctorElim___redArg(v_t_774_, v_erased_776_);
return v___x_777_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_instBEqArg_beq(lean_object* v_x_782_, lean_object* v_x_783_){
_start:
{
if (!lean_is_scalar(v_x_782_))
{
if (lean_obj_tag(v_x_783_) == 0)
{
lean_object* v_id_784_; lean_object* v_id_785_; uint8_t v___x_786_; 
v_id_784_ = lean_ctor_get(v_x_782_, 0);
v_id_785_ = lean_ctor_get(v_x_783_, 0);
v___x_786_ = lean_nat_dec_eq(v_id_784_, v_id_785_);
return v___x_786_;
}
else
{
uint8_t v___x_787_; 
v___x_787_ = 0;
return v___x_787_;
}
}
else
{
if (lean_obj_tag(v_x_783_) == 1)
{
uint8_t v___x_788_; 
v___x_788_ = 1;
return v___x_788_;
}
else
{
uint8_t v___x_789_; 
v___x_789_ = 0;
return v___x_789_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instBEqArg_beq___boxed(lean_object* v_x_790_, lean_object* v_x_791_){
_start:
{
uint8_t v_res_792_; lean_object* v_r_793_; 
v_res_792_ = l_Lean_IR_instBEqArg_beq(v_x_790_, v_x_791_);
lean_dec(v_x_791_);
lean_dec(v_x_790_);
v_r_793_ = lean_box(v_res_792_);
return v_r_793_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprArg_repr(lean_object* v_x_805_, lean_object* v_prec_806_){
_start:
{
lean_object* v___y_808_; 
if (!lean_is_scalar(v_x_805_))
{
lean_object* v_id_814_; lean_object* v___y_816_; lean_object* v___x_824_; uint8_t v___x_825_; 
v_id_814_ = lean_ctor_get(v_x_805_, 0);
v___x_824_ = lean_unsigned_to_nat(1024u);
v___x_825_ = lean_nat_dec_le(v___x_824_, v_prec_806_);
if (v___x_825_ == 0)
{
lean_object* v___x_826_; 
v___x_826_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_816_ = v___x_826_;
goto v___jp_815_;
}
else
{
lean_object* v___x_827_; 
v___x_827_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_816_ = v___x_827_;
goto v___jp_815_;
}
v___jp_815_:
{
lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; uint8_t v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; 
v___x_817_ = ((lean_object*)(l_Lean_IR_instReprArg_repr___closed__4));
v___x_818_ = l_Lean_IR_instReprVarId_repr___redArg(v_id_814_);
v___x_819_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_819_, 0, v___x_817_);
lean_ctor_set(v___x_819_, 1, v___x_818_);
lean_inc(v___y_816_);
v___x_820_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_820_, 0, v___y_816_);
lean_ctor_set(v___x_820_, 1, v___x_819_);
v___x_821_ = 0;
v___x_822_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_822_, 0, v___x_820_);
lean_ctor_set_uint8(v___x_822_, sizeof(void*)*1, v___x_821_);
v___x_823_ = l_Repr_addAppParen(v___x_822_, v_prec_806_);
return v___x_823_;
}
}
else
{
lean_object* v___x_828_; uint8_t v___x_829_; 
v___x_828_ = lean_unsigned_to_nat(1024u);
v___x_829_ = lean_nat_dec_le(v___x_828_, v_prec_806_);
if (v___x_829_ == 0)
{
lean_object* v___x_830_; 
v___x_830_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_808_ = v___x_830_;
goto v___jp_807_;
}
else
{
lean_object* v___x_831_; 
v___x_831_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_808_ = v___x_831_;
goto v___jp_807_;
}
}
v___jp_807_:
{
lean_object* v___x_809_; lean_object* v___x_810_; uint8_t v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; 
v___x_809_ = ((lean_object*)(l_Lean_IR_instReprArg_repr___closed__1));
lean_inc(v___y_808_);
v___x_810_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_810_, 0, v___y_808_);
lean_ctor_set(v___x_810_, 1, v___x_809_);
v___x_811_ = 0;
v___x_812_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_812_, 0, v___x_810_);
lean_ctor_set_uint8(v___x_812_, sizeof(void*)*1, v___x_811_);
v___x_813_ = l_Repr_addAppParen(v___x_812_, v_prec_806_);
return v___x_813_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprArg_repr___boxed(lean_object* v_x_832_, lean_object* v_prec_833_){
_start:
{
lean_object* v_res_834_; 
v_res_834_ = l_Lean_IR_instReprArg_repr(v_x_832_, v_prec_833_);
lean_dec(v_prec_833_);
lean_dec(v_x_832_);
return v_res_834_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Arg_beq(lean_object* v_x_837_, lean_object* v_x_838_){
_start:
{
if (!lean_is_scalar(v_x_837_))
{
if (lean_obj_tag(v_x_838_) == 0)
{
lean_object* v_id_839_; lean_object* v_id_840_; uint8_t v___x_841_; 
v_id_839_ = lean_ctor_get(v_x_837_, 0);
v_id_840_ = lean_ctor_get(v_x_838_, 0);
v___x_841_ = lean_nat_dec_eq(v_id_839_, v_id_840_);
return v___x_841_;
}
else
{
uint8_t v___x_842_; 
v___x_842_ = 0;
return v___x_842_;
}
}
else
{
if (lean_obj_tag(v_x_838_) == 1)
{
uint8_t v___x_843_; 
v___x_843_ = 1;
return v___x_843_;
}
else
{
uint8_t v___x_844_; 
v___x_844_ = 0;
return v___x_844_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_beq___boxed(lean_object* v_x_845_, lean_object* v_x_846_){
_start:
{
uint8_t v_res_847_; lean_object* v_r_848_; 
v_res_847_ = l_Lean_IR_Arg_beq(v_x_845_, v_x_846_);
lean_dec(v_x_846_);
lean_dec(v_x_845_);
v_r_848_ = lean_box(v_res_847_);
return v_r_848_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_ctorIdx___impl(lean_object* v_x_849_){
_start:
{
lean_object* v___x_850_; 
v___x_850_ = lean_obj_tag_nat(v_x_849_);
return v___x_850_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_ctorIdx___impl___boxed(lean_object* v_x_851_){
_start:
{
lean_object* v_res_852_; 
v_res_852_ = l_Lean_IR_LitVal_ctorIdx___impl(v_x_851_);
lean_dec_ref(v_x_851_);
return v_res_852_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_ctorElim___redArg(lean_object* v_t_853_, lean_object* v_k_854_){
_start:
{
switch(lean_ptr_tag(v_t_853_))
{
case 0:
{
lean_object* v_v_855_; lean_object* v___x_856_; 
v_v_855_ = lean_ctor_get(v_t_853_, 0);
lean_inc(v_v_855_);
lean_dec_ref_known(v_t_853_, 1);
v___x_856_ = lean_apply_1(v_k_854_, v_v_855_);
return v___x_856_;
}
case 3:
{
uint64_t v_bits_857_; lean_object* v___x_858_; lean_object* v___x_859_; 
v_bits_857_ = lean_ctor_get_uint64(v_t_853_, 0);
lean_dec_ref_known(v_t_853_, 0);
v___x_858_ = lean_box_uint64(v_bits_857_);
v___x_859_ = lean_apply_1(v_k_854_, v___x_858_);
return v___x_859_;
}
case 4:
{
uint32_t v_bits_860_; lean_object* v___x_861_; lean_object* v___x_862_; 
v_bits_860_ = lean_ctor_get_uint32(v_t_853_, 0);
lean_dec_ref_known(v_t_853_, 0);
v___x_861_ = lean_box_uint32(v_bits_860_);
v___x_862_ = lean_apply_1(v_k_854_, v___x_861_);
return v___x_862_;
}
default: 
{
lean_object* v_v_863_; lean_object* v___x_864_; 
v_v_863_ = lean_ctor_get(v_t_853_, 0);
lean_inc_ref(v_v_863_);
lean_dec_ref(v_t_853_);
v___x_864_ = lean_apply_1(v_k_854_, v_v_863_);
return v___x_864_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_ctorElim(lean_object* v_motive_865_, lean_object* v_ctorIdx_866_, lean_object* v_t_867_, lean_object* v_h_868_, lean_object* v_k_869_){
_start:
{
lean_object* v___x_870_; 
v___x_870_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_867_, v_k_869_);
return v___x_870_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_ctorElim___boxed(lean_object* v_motive_871_, lean_object* v_ctorIdx_872_, lean_object* v_t_873_, lean_object* v_h_874_, lean_object* v_k_875_){
_start:
{
lean_object* v_res_876_; 
v_res_876_ = l_Lean_IR_LitVal_ctorElim(v_motive_871_, v_ctorIdx_872_, v_t_873_, v_h_874_, v_k_875_);
lean_dec(v_ctorIdx_872_);
return v_res_876_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_num_elim___redArg(lean_object* v_t_877_, lean_object* v_num_878_){
_start:
{
lean_object* v___x_879_; 
v___x_879_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_877_, v_num_878_);
return v___x_879_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_num_elim(lean_object* v_motive_880_, lean_object* v_t_881_, lean_object* v_h_882_, lean_object* v_num_883_){
_start:
{
lean_object* v___x_884_; 
v___x_884_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_881_, v_num_883_);
return v___x_884_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_str_elim___redArg(lean_object* v_t_885_, lean_object* v_str_886_){
_start:
{
lean_object* v___x_887_; 
v___x_887_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_885_, v_str_886_);
return v___x_887_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_str_elim(lean_object* v_motive_888_, lean_object* v_t_889_, lean_object* v_h_890_, lean_object* v_str_891_){
_start:
{
lean_object* v___x_892_; 
v___x_892_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_889_, v_str_891_);
return v___x_892_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_byteArray_elim___redArg(lean_object* v_t_893_, lean_object* v_byteArray_894_){
_start:
{
lean_object* v___x_895_; 
v___x_895_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_893_, v_byteArray_894_);
return v___x_895_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_byteArray_elim(lean_object* v_motive_896_, lean_object* v_t_897_, lean_object* v_h_898_, lean_object* v_byteArray_899_){
_start:
{
lean_object* v___x_900_; 
v___x_900_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_897_, v_byteArray_899_);
return v___x_900_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_float_elim___redArg(lean_object* v_t_901_, lean_object* v_float_902_){
_start:
{
lean_object* v___x_903_; 
v___x_903_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_901_, v_float_902_);
return v___x_903_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_float_elim(lean_object* v_motive_904_, lean_object* v_t_905_, lean_object* v_h_906_, lean_object* v_float_907_){
_start:
{
lean_object* v___x_908_; 
v___x_908_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_905_, v_float_907_);
return v___x_908_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_float32_elim___redArg(lean_object* v_t_909_, lean_object* v_float32_910_){
_start:
{
lean_object* v___x_911_; 
v___x_911_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_909_, v_float32_910_);
return v___x_911_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_float32_elim(lean_object* v_motive_912_, lean_object* v_t_913_, lean_object* v_h_914_, lean_object* v_float32_915_){
_start:
{
lean_object* v___x_916_; 
v___x_916_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_913_, v_float32_915_);
return v___x_916_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_instBEqLitVal_beq(lean_object* v_x_921_, lean_object* v_x_922_){
_start:
{
switch(lean_ptr_tag(v_x_921_))
{
case 0:
{
if (lean_ptr_tag(v_x_922_) == 0)
{
lean_object* v_v_923_; lean_object* v_v_924_; uint8_t v___x_925_; 
v_v_923_ = lean_ctor_get(v_x_921_, 0);
v_v_924_ = lean_ctor_get(v_x_922_, 0);
v___x_925_ = lean_nat_dec_eq(v_v_923_, v_v_924_);
return v___x_925_;
}
else
{
uint8_t v___x_926_; 
v___x_926_ = 0;
return v___x_926_;
}
}
case 1:
{
if (lean_ptr_tag(v_x_922_) == 1)
{
lean_object* v_v_927_; lean_object* v_v_928_; uint8_t v___x_929_; 
v_v_927_ = lean_ctor_get(v_x_921_, 0);
v_v_928_ = lean_ctor_get(v_x_922_, 0);
v___x_929_ = lean_string_dec_eq(v_v_927_, v_v_928_);
return v___x_929_;
}
else
{
uint8_t v___x_930_; 
v___x_930_ = 0;
return v___x_930_;
}
}
case 2:
{
if (lean_ptr_tag(v_x_922_) == 2)
{
lean_object* v_v_931_; lean_object* v_v_932_; uint8_t v___x_933_; 
v_v_931_ = lean_ctor_get(v_x_921_, 0);
v_v_932_ = lean_ctor_get(v_x_922_, 0);
v___x_933_ = lean_sarray_dec_eq(v_v_931_, v_v_932_);
return v___x_933_;
}
else
{
uint8_t v___x_934_; 
v___x_934_ = 0;
return v___x_934_;
}
}
case 3:
{
if (lean_ptr_tag(v_x_922_) == 3)
{
uint64_t v_bits_935_; uint64_t v_bits_936_; uint8_t v___x_937_; 
v_bits_935_ = lean_ctor_get_uint64(v_x_921_, 0);
v_bits_936_ = lean_ctor_get_uint64(v_x_922_, 0);
v___x_937_ = lean_uint64_dec_eq(v_bits_935_, v_bits_936_);
return v___x_937_;
}
else
{
uint8_t v___x_938_; 
v___x_938_ = 0;
return v___x_938_;
}
}
case 4:
{
if (lean_ptr_tag(v_x_922_) == 4)
{
uint32_t v_bits_939_; uint32_t v_bits_940_; uint8_t v___x_941_; 
v_bits_939_ = lean_ctor_get_uint32(v_x_921_, 0);
v_bits_940_ = lean_ctor_get_uint32(v_x_922_, 0);
v___x_941_ = lean_uint32_dec_eq(v_bits_939_, v_bits_940_);
return v___x_941_;
}
else
{
uint8_t v___x_942_; 
v___x_942_ = 0;
return v___x_942_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instBEqLitVal_beq___boxed(lean_object* v_x_943_, lean_object* v_x_944_){
_start:
{
uint8_t v_res_945_; lean_object* v_r_946_; 
v_res_945_ = l_Lean_IR_instBEqLitVal_beq(v_x_943_, v_x_944_);
lean_dec_ref(v_x_944_);
lean_dec_ref(v_x_943_);
v_r_946_ = lean_box(v_res_945_);
return v_r_946_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_instBEqCtorInfo_beq(lean_object* v_x_954_, lean_object* v_x_955_){
_start:
{
lean_object* v_name_956_; lean_object* v_cidx_957_; lean_object* v_size_958_; lean_object* v_usize_959_; lean_object* v_ssize_960_; lean_object* v_name_961_; lean_object* v_cidx_962_; lean_object* v_size_963_; lean_object* v_usize_964_; lean_object* v_ssize_965_; uint8_t v___x_966_; 
v_name_956_ = lean_ctor_get(v_x_954_, 0);
v_cidx_957_ = lean_ctor_get(v_x_954_, 1);
v_size_958_ = lean_ctor_get(v_x_954_, 2);
v_usize_959_ = lean_ctor_get(v_x_954_, 3);
v_ssize_960_ = lean_ctor_get(v_x_954_, 4);
v_name_961_ = lean_ctor_get(v_x_955_, 0);
v_cidx_962_ = lean_ctor_get(v_x_955_, 1);
v_size_963_ = lean_ctor_get(v_x_955_, 2);
v_usize_964_ = lean_ctor_get(v_x_955_, 3);
v_ssize_965_ = lean_ctor_get(v_x_955_, 4);
v___x_966_ = lean_name_eq(v_name_956_, v_name_961_);
if (v___x_966_ == 0)
{
return v___x_966_;
}
else
{
uint8_t v___x_967_; 
v___x_967_ = lean_nat_dec_eq(v_cidx_957_, v_cidx_962_);
if (v___x_967_ == 0)
{
return v___x_967_;
}
else
{
uint8_t v___x_968_; 
v___x_968_ = lean_nat_dec_eq(v_size_958_, v_size_963_);
if (v___x_968_ == 0)
{
return v___x_968_;
}
else
{
uint8_t v___x_969_; 
v___x_969_ = lean_nat_dec_eq(v_usize_959_, v_usize_964_);
if (v___x_969_ == 0)
{
return v___x_969_;
}
else
{
uint8_t v___x_970_; 
v___x_970_ = lean_nat_dec_eq(v_ssize_960_, v_ssize_965_);
return v___x_970_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instBEqCtorInfo_beq___boxed(lean_object* v_x_971_, lean_object* v_x_972_){
_start:
{
uint8_t v_res_973_; lean_object* v_r_974_; 
v_res_973_ = l_Lean_IR_instBEqCtorInfo_beq(v_x_971_, v_x_972_);
lean_dec_ref(v_x_972_);
lean_dec_ref(v_x_971_);
v_r_974_ = lean_box(v_res_973_);
return v_r_974_;
}
}
static lean_object* _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_986_; lean_object* v___x_987_; 
v___x_986_ = lean_unsigned_to_nat(8u);
v___x_987_ = lean_nat_to_int(v___x_986_);
return v___x_987_;
}
}
static lean_object* _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11(void){
_start:
{
lean_object* v___x_997_; lean_object* v___x_998_; 
v___x_997_ = lean_unsigned_to_nat(9u);
v___x_998_ = lean_nat_to_int(v___x_997_);
return v___x_998_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg(lean_object* v_x_1002_){
_start:
{
lean_object* v_name_1003_; lean_object* v_cidx_1004_; lean_object* v_size_1005_; lean_object* v_usize_1006_; lean_object* v_ssize_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; uint8_t v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; 
v_name_1003_ = lean_ctor_get(v_x_1002_, 0);
lean_inc(v_name_1003_);
v_cidx_1004_ = lean_ctor_get(v_x_1002_, 1);
lean_inc(v_cidx_1004_);
v_size_1005_ = lean_ctor_get(v_x_1002_, 2);
lean_inc(v_size_1005_);
v_usize_1006_ = lean_ctor_get(v_x_1002_, 3);
lean_inc(v_usize_1006_);
v_ssize_1007_ = lean_ctor_get(v_x_1002_, 4);
lean_inc(v_ssize_1007_);
lean_dec_ref(v_x_1002_);
v___x_1008_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__5));
v___x_1009_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__3));
v___x_1010_ = lean_obj_once(&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4, &l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4_once, _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4);
v___x_1011_ = lean_unsigned_to_nat(0u);
v___x_1012_ = l_Lean_Name_reprPrec(v_name_1003_, v___x_1011_);
v___x_1013_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1013_, 0, v___x_1010_);
lean_ctor_set(v___x_1013_, 1, v___x_1012_);
v___x_1014_ = 0;
v___x_1015_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1015_, 0, v___x_1013_);
lean_ctor_set_uint8(v___x_1015_, sizeof(void*)*1, v___x_1014_);
v___x_1016_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1016_, 0, v___x_1009_);
lean_ctor_set(v___x_1016_, 1, v___x_1015_);
v___x_1017_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__2));
v___x_1018_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1018_, 0, v___x_1016_);
lean_ctor_set(v___x_1018_, 1, v___x_1017_);
v___x_1019_ = lean_box(1);
v___x_1020_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1020_, 0, v___x_1018_);
lean_ctor_set(v___x_1020_, 1, v___x_1019_);
v___x_1021_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__6));
v___x_1022_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1022_, 0, v___x_1020_);
lean_ctor_set(v___x_1022_, 1, v___x_1021_);
v___x_1023_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1023_, 0, v___x_1022_);
lean_ctor_set(v___x_1023_, 1, v___x_1008_);
v___x_1024_ = l_Nat_reprFast(v_cidx_1004_);
lean_dec(v_cidx_1004_);
v___x_1025_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1025_, 0, v___x_1024_);
v___x_1026_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1010_);
lean_ctor_set(v___x_1026_, 1, v___x_1025_);
v___x_1027_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1027_, 0, v___x_1026_);
lean_ctor_set_uint8(v___x_1027_, sizeof(void*)*1, v___x_1014_);
v___x_1028_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1028_, 0, v___x_1023_);
lean_ctor_set(v___x_1028_, 1, v___x_1027_);
v___x_1029_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1029_, 0, v___x_1028_);
lean_ctor_set(v___x_1029_, 1, v___x_1017_);
v___x_1030_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1030_, 0, v___x_1029_);
lean_ctor_set(v___x_1030_, 1, v___x_1019_);
v___x_1031_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__8));
v___x_1032_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1032_, 0, v___x_1030_);
lean_ctor_set(v___x_1032_, 1, v___x_1031_);
v___x_1033_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1033_, 0, v___x_1032_);
lean_ctor_set(v___x_1033_, 1, v___x_1008_);
v___x_1034_ = l_Nat_reprFast(v_size_1005_);
lean_dec(v_size_1005_);
v___x_1035_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1035_, 0, v___x_1034_);
v___x_1036_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1036_, 0, v___x_1010_);
lean_ctor_set(v___x_1036_, 1, v___x_1035_);
v___x_1037_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1037_, 0, v___x_1036_);
lean_ctor_set_uint8(v___x_1037_, sizeof(void*)*1, v___x_1014_);
v___x_1038_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1038_, 0, v___x_1033_);
lean_ctor_set(v___x_1038_, 1, v___x_1037_);
v___x_1039_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1039_, 0, v___x_1038_);
lean_ctor_set(v___x_1039_, 1, v___x_1017_);
v___x_1040_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1040_, 0, v___x_1039_);
lean_ctor_set(v___x_1040_, 1, v___x_1019_);
v___x_1041_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__10));
v___x_1042_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1042_, 0, v___x_1040_);
lean_ctor_set(v___x_1042_, 1, v___x_1041_);
v___x_1043_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1043_, 0, v___x_1042_);
lean_ctor_set(v___x_1043_, 1, v___x_1008_);
v___x_1044_ = lean_obj_once(&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11, &l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11_once, _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11);
v___x_1045_ = l_Nat_reprFast(v_usize_1006_);
lean_dec(v_usize_1006_);
v___x_1046_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1046_, 0, v___x_1045_);
v___x_1047_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1047_, 0, v___x_1044_);
lean_ctor_set(v___x_1047_, 1, v___x_1046_);
v___x_1048_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1048_, 0, v___x_1047_);
lean_ctor_set_uint8(v___x_1048_, sizeof(void*)*1, v___x_1014_);
v___x_1049_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1049_, 0, v___x_1043_);
lean_ctor_set(v___x_1049_, 1, v___x_1048_);
v___x_1050_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1050_, 0, v___x_1049_);
lean_ctor_set(v___x_1050_, 1, v___x_1017_);
v___x_1051_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1051_, 0, v___x_1050_);
lean_ctor_set(v___x_1051_, 1, v___x_1019_);
v___x_1052_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__13));
v___x_1053_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1053_, 0, v___x_1051_);
lean_ctor_set(v___x_1053_, 1, v___x_1052_);
v___x_1054_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1054_, 0, v___x_1053_);
lean_ctor_set(v___x_1054_, 1, v___x_1008_);
v___x_1055_ = l_Nat_reprFast(v_ssize_1007_);
lean_dec(v_ssize_1007_);
v___x_1056_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1056_, 0, v___x_1055_);
v___x_1057_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1057_, 0, v___x_1044_);
lean_ctor_set(v___x_1057_, 1, v___x_1056_);
v___x_1058_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1058_, 0, v___x_1057_);
lean_ctor_set_uint8(v___x_1058_, sizeof(void*)*1, v___x_1014_);
v___x_1059_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1059_, 0, v___x_1054_);
lean_ctor_set(v___x_1059_, 1, v___x_1058_);
v___x_1060_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__10, &l_Lean_IR_instReprVarId_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__10);
v___x_1061_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__11));
v___x_1062_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1062_, 0, v___x_1061_);
lean_ctor_set(v___x_1062_, 1, v___x_1059_);
v___x_1063_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__12));
v___x_1064_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1064_, 0, v___x_1062_);
lean_ctor_set(v___x_1064_, 1, v___x_1063_);
v___x_1065_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1065_, 0, v___x_1060_);
lean_ctor_set(v___x_1065_, 1, v___x_1064_);
v___x_1066_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1066_, 0, v___x_1065_);
lean_ctor_set_uint8(v___x_1066_, sizeof(void*)*1, v___x_1014_);
return v___x_1066_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprCtorInfo_repr(lean_object* v_x_1067_, lean_object* v_prec_1068_){
_start:
{
lean_object* v___x_1069_; 
v___x_1069_ = l_Lean_IR_instReprCtorInfo_repr___redArg(v_x_1067_);
return v___x_1069_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprCtorInfo_repr___boxed(lean_object* v_x_1070_, lean_object* v_prec_1071_){
_start:
{
lean_object* v_res_1072_; 
v_res_1072_ = l_Lean_IR_instReprCtorInfo_repr(v_x_1070_, v_prec_1071_);
lean_dec(v_prec_1071_);
return v_res_1072_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_CtorInfo_isRef(lean_object* v_info_1075_){
_start:
{
lean_object* v_size_1076_; lean_object* v_usize_1077_; lean_object* v_ssize_1078_; lean_object* v___x_1079_; uint8_t v___x_1080_; 
v_size_1076_ = lean_ctor_get(v_info_1075_, 2);
v_usize_1077_ = lean_ctor_get(v_info_1075_, 3);
v_ssize_1078_ = lean_ctor_get(v_info_1075_, 4);
v___x_1079_ = lean_unsigned_to_nat(0u);
v___x_1080_ = lean_nat_dec_lt(v___x_1079_, v_size_1076_);
if (v___x_1080_ == 0)
{
uint8_t v___x_1081_; 
v___x_1081_ = lean_nat_dec_lt(v___x_1079_, v_usize_1077_);
if (v___x_1081_ == 0)
{
uint8_t v___x_1082_; 
v___x_1082_ = lean_nat_dec_lt(v___x_1079_, v_ssize_1078_);
return v___x_1082_;
}
else
{
return v___x_1081_;
}
}
else
{
return v___x_1080_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_isRef___boxed(lean_object* v_info_1083_){
_start:
{
uint8_t v_res_1084_; lean_object* v_r_1085_; 
v_res_1084_ = l_Lean_IR_CtorInfo_isRef(v_info_1083_);
lean_dec_ref(v_info_1083_);
v_r_1085_ = lean_box(v_res_1084_);
return v_r_1085_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_CtorInfo_isScalar(lean_object* v_info_1086_){
_start:
{
uint8_t v___x_1087_; 
v___x_1087_ = l_Lean_IR_CtorInfo_isRef(v_info_1086_);
if (v___x_1087_ == 0)
{
uint8_t v___x_1088_; 
v___x_1088_ = 1;
return v___x_1088_;
}
else
{
uint8_t v___x_1089_; 
v___x_1089_ = 0;
return v___x_1089_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_isScalar___boxed(lean_object* v_info_1090_){
_start:
{
uint8_t v_res_1091_; lean_object* v_r_1092_; 
v_res_1091_ = l_Lean_IR_CtorInfo_isScalar(v_info_1090_);
lean_dec_ref(v_info_1090_);
v_r_1092_ = lean_box(v_res_1091_);
return v_r_1092_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_type(lean_object* v_info_1093_){
_start:
{
uint8_t v___x_1094_; 
v___x_1094_ = l_Lean_IR_CtorInfo_isRef(v_info_1093_);
if (v___x_1094_ == 0)
{
lean_object* v___x_1095_; 
v___x_1095_ = lean_box(12);
return v___x_1095_;
}
else
{
lean_object* v___x_1096_; 
v___x_1096_ = lean_box(7);
return v___x_1096_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_type___boxed(lean_object* v_info_1097_){
_start:
{
lean_object* v_res_1098_; 
v_res_1098_ = l_Lean_IR_CtorInfo_type(v_info_1097_);
lean_dec_ref(v_info_1097_);
return v_res_1098_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorIdx___impl(lean_object* v_x_1099_){
_start:
{
lean_object* v___x_1100_; 
v___x_1100_ = lean_obj_tag_nat(v_x_1099_);
return v___x_1100_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorIdx___impl___boxed(lean_object* v_x_1101_){
_start:
{
lean_object* v_res_1102_; 
v_res_1102_ = l_Lean_IR_Expr_ctorIdx___impl(v_x_1101_);
lean_dec_ref(v_x_1101_);
return v_res_1102_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim___redArg(lean_object* v_t_1103_, lean_object* v_k_1104_){
_start:
{
switch(lean_ptr_tag(v_t_1103_))
{
case 0:
{
lean_object* v_i_1105_; lean_object* v_ys_1106_; lean_object* v___x_1107_; 
v_i_1105_ = lean_ctor_get(v_t_1103_, 0);
lean_inc_ref(v_i_1105_);
v_ys_1106_ = lean_ctor_get(v_t_1103_, 1);
lean_inc_ref(v_ys_1106_);
lean_dec_ref_known(v_t_1103_, 2);
v___x_1107_ = lean_apply_2(v_k_1104_, v_i_1105_, v_ys_1106_);
return v___x_1107_;
}
case 2:
{
lean_object* v_x_1108_; lean_object* v_i_1109_; uint8_t v_updtHeader_1110_; lean_object* v_ys_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; 
v_x_1108_ = lean_ctor_get(v_t_1103_, 0);
lean_inc(v_x_1108_);
v_i_1109_ = lean_ctor_get(v_t_1103_, 1);
lean_inc_ref(v_i_1109_);
v_updtHeader_1110_ = lean_ctor_get_uint8(v_t_1103_, sizeof(void*)*3);
v_ys_1111_ = lean_ctor_get(v_t_1103_, 2);
lean_inc_ref(v_ys_1111_);
lean_dec_ref_known(v_t_1103_, 3);
v___x_1112_ = lean_box(v_updtHeader_1110_);
v___x_1113_ = lean_apply_4(v_k_1104_, v_x_1108_, v_i_1109_, v___x_1112_, v_ys_1111_);
return v___x_1113_;
}
case 5:
{
lean_object* v_n_1114_; lean_object* v_offset_1115_; lean_object* v_x_1116_; lean_object* v___x_1117_; 
v_n_1114_ = lean_ctor_get(v_t_1103_, 0);
lean_inc(v_n_1114_);
v_offset_1115_ = lean_ctor_get(v_t_1103_, 1);
lean_inc(v_offset_1115_);
v_x_1116_ = lean_ctor_get(v_t_1103_, 2);
lean_inc(v_x_1116_);
lean_dec_ref_known(v_t_1103_, 3);
v___x_1117_ = lean_apply_3(v_k_1104_, v_n_1114_, v_offset_1115_, v_x_1116_);
return v___x_1117_;
}
case 6:
{
lean_object* v_c_1118_; lean_object* v_ys_1119_; lean_object* v_mod_1120_; lean_object* v___x_1121_; 
v_c_1118_ = lean_ctor_get(v_t_1103_, 0);
lean_inc(v_c_1118_);
v_ys_1119_ = lean_ctor_get(v_t_1103_, 1);
lean_inc_ref(v_ys_1119_);
v_mod_1120_ = lean_ctor_get(v_t_1103_, 2);
lean_inc(v_mod_1120_);
lean_dec_ref_known(v_t_1103_, 3);
v___x_1121_ = lean_apply_3(v_k_1104_, v_c_1118_, v_ys_1119_, v_mod_1120_);
return v___x_1121_;
}
case 7:
{
lean_object* v_c_1122_; lean_object* v_ys_1123_; lean_object* v_mod_1124_; lean_object* v___x_1125_; 
v_c_1122_ = lean_ctor_get(v_t_1103_, 0);
lean_inc(v_c_1122_);
v_ys_1123_ = lean_ctor_get(v_t_1103_, 1);
lean_inc_ref(v_ys_1123_);
v_mod_1124_ = lean_ctor_get(v_t_1103_, 2);
lean_inc(v_mod_1124_);
lean_dec_ref_known(v_t_1103_, 3);
v___x_1125_ = lean_apply_3(v_k_1104_, v_c_1122_, v_ys_1123_, v_mod_1124_);
return v___x_1125_;
}
case 8:
{
lean_object* v_x_1126_; lean_object* v_ys_1127_; lean_object* v___x_1128_; 
v_x_1126_ = lean_ctor_get(v_t_1103_, 0);
lean_inc(v_x_1126_);
v_ys_1127_ = lean_ctor_get(v_t_1103_, 1);
lean_inc_ref(v_ys_1127_);
lean_dec_ref_known(v_t_1103_, 2);
v___x_1128_ = lean_apply_2(v_k_1104_, v_x_1126_, v_ys_1127_);
return v___x_1128_;
}
case 10:
{
lean_object* v_x_1129_; lean_object* v___x_1130_; 
v_x_1129_ = lean_ctor_get(v_t_1103_, 0);
lean_inc(v_x_1129_);
lean_dec_ref_known(v_t_1103_, 1);
v___x_1130_ = lean_apply_1(v_k_1104_, v_x_1129_);
return v___x_1130_;
}
case 11:
{
lean_object* v_v_1131_; lean_object* v___x_1132_; 
v_v_1131_ = lean_ctor_get(v_t_1103_, 0);
lean_inc_ref(v_v_1131_);
lean_dec_ref_known(v_t_1103_, 1);
v___x_1132_ = lean_apply_1(v_k_1104_, v_v_1131_);
return v___x_1132_;
}
case 12:
{
lean_object* v_x_1133_; lean_object* v___x_1134_; 
v_x_1133_ = lean_ctor_get(v_t_1103_, 0);
lean_inc(v_x_1133_);
lean_dec_ref_known(v_t_1103_, 1);
v___x_1134_ = lean_apply_1(v_k_1104_, v_x_1133_);
return v___x_1134_;
}
default: 
{
lean_object* v_n_1135_; lean_object* v_x_1136_; lean_object* v___x_1137_; 
v_n_1135_ = lean_ctor_get(v_t_1103_, 0);
lean_inc(v_n_1135_);
v_x_1136_ = lean_ctor_get(v_t_1103_, 1);
lean_inc(v_x_1136_);
lean_dec_ref(v_t_1103_);
v___x_1137_ = lean_apply_2(v_k_1104_, v_n_1135_, v_x_1136_);
return v___x_1137_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim(lean_object* v_motive_1138_, lean_object* v_ctorIdx_1139_, lean_object* v_t_1140_, lean_object* v_h_1141_, lean_object* v_k_1142_){
_start:
{
lean_object* v___x_1143_; 
v___x_1143_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1140_, v_k_1142_);
return v___x_1143_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim___boxed(lean_object* v_motive_1144_, lean_object* v_ctorIdx_1145_, lean_object* v_t_1146_, lean_object* v_h_1147_, lean_object* v_k_1148_){
_start:
{
lean_object* v_res_1149_; 
v_res_1149_ = l_Lean_IR_Expr_ctorElim(v_motive_1144_, v_ctorIdx_1145_, v_t_1146_, v_h_1147_, v_k_1148_);
lean_dec(v_ctorIdx_1145_);
return v_res_1149_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctor_elim___redArg(lean_object* v_t_1150_, lean_object* v_ctor_1151_){
_start:
{
lean_object* v___x_1152_; 
v___x_1152_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1150_, v_ctor_1151_);
return v___x_1152_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctor_elim(lean_object* v_motive_1153_, lean_object* v_t_1154_, lean_object* v_h_1155_, lean_object* v_ctor_1156_){
_start:
{
lean_object* v___x_1157_; 
v___x_1157_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1154_, v_ctor_1156_);
return v___x_1157_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reset_elim___redArg(lean_object* v_t_1158_, lean_object* v_reset_1159_){
_start:
{
lean_object* v___x_1160_; 
v___x_1160_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1158_, v_reset_1159_);
return v___x_1160_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reset_elim(lean_object* v_motive_1161_, lean_object* v_t_1162_, lean_object* v_h_1163_, lean_object* v_reset_1164_){
_start:
{
lean_object* v___x_1165_; 
v___x_1165_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1162_, v_reset_1164_);
return v___x_1165_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reuse_elim___redArg(lean_object* v_t_1166_, lean_object* v_reuse_1167_){
_start:
{
lean_object* v___x_1168_; 
v___x_1168_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1166_, v_reuse_1167_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reuse_elim(lean_object* v_motive_1169_, lean_object* v_t_1170_, lean_object* v_h_1171_, lean_object* v_reuse_1172_){
_start:
{
lean_object* v___x_1173_; 
v___x_1173_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1170_, v_reuse_1172_);
return v___x_1173_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_proj_elim___redArg(lean_object* v_t_1174_, lean_object* v_proj_1175_){
_start:
{
lean_object* v___x_1176_; 
v___x_1176_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1174_, v_proj_1175_);
return v___x_1176_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_proj_elim(lean_object* v_motive_1177_, lean_object* v_t_1178_, lean_object* v_h_1179_, lean_object* v_proj_1180_){
_start:
{
lean_object* v___x_1181_; 
v___x_1181_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1178_, v_proj_1180_);
return v___x_1181_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_uproj_elim___redArg(lean_object* v_t_1182_, lean_object* v_uproj_1183_){
_start:
{
lean_object* v___x_1184_; 
v___x_1184_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1182_, v_uproj_1183_);
return v___x_1184_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_uproj_elim(lean_object* v_motive_1185_, lean_object* v_t_1186_, lean_object* v_h_1187_, lean_object* v_uproj_1188_){
_start:
{
lean_object* v___x_1189_; 
v___x_1189_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1186_, v_uproj_1188_);
return v___x_1189_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_sproj_elim___redArg(lean_object* v_t_1190_, lean_object* v_sproj_1191_){
_start:
{
lean_object* v___x_1192_; 
v___x_1192_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1190_, v_sproj_1191_);
return v___x_1192_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_sproj_elim(lean_object* v_motive_1193_, lean_object* v_t_1194_, lean_object* v_h_1195_, lean_object* v_sproj_1196_){
_start:
{
lean_object* v___x_1197_; 
v___x_1197_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1194_, v_sproj_1196_);
return v___x_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_fap_elim___redArg(lean_object* v_t_1198_, lean_object* v_fap_1199_){
_start:
{
lean_object* v___x_1200_; 
v___x_1200_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1198_, v_fap_1199_);
return v___x_1200_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_fap_elim(lean_object* v_motive_1201_, lean_object* v_t_1202_, lean_object* v_h_1203_, lean_object* v_fap_1204_){
_start:
{
lean_object* v___x_1205_; 
v___x_1205_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1202_, v_fap_1204_);
return v___x_1205_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_pap_elim___redArg(lean_object* v_t_1206_, lean_object* v_pap_1207_){
_start:
{
lean_object* v___x_1208_; 
v___x_1208_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1206_, v_pap_1207_);
return v___x_1208_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_pap_elim(lean_object* v_motive_1209_, lean_object* v_t_1210_, lean_object* v_h_1211_, lean_object* v_pap_1212_){
_start:
{
lean_object* v___x_1213_; 
v___x_1213_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1210_, v_pap_1212_);
return v___x_1213_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ap_elim___redArg(lean_object* v_t_1214_, lean_object* v_ap_1215_){
_start:
{
lean_object* v___x_1216_; 
v___x_1216_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1214_, v_ap_1215_);
return v___x_1216_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ap_elim(lean_object* v_motive_1217_, lean_object* v_t_1218_, lean_object* v_h_1219_, lean_object* v_ap_1220_){
_start:
{
lean_object* v___x_1221_; 
v___x_1221_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1218_, v_ap_1220_);
return v___x_1221_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_box_elim___redArg(lean_object* v_t_1222_, lean_object* v_box_1223_){
_start:
{
lean_object* v___x_1224_; 
v___x_1224_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1222_, v_box_1223_);
return v___x_1224_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_box_elim(lean_object* v_motive_1225_, lean_object* v_t_1226_, lean_object* v_h_1227_, lean_object* v_box_1228_){
_start:
{
lean_object* v___x_1229_; 
v___x_1229_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1226_, v_box_1228_);
return v___x_1229_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_unbox_elim___redArg(lean_object* v_t_1230_, lean_object* v_unbox_1231_){
_start:
{
lean_object* v___x_1232_; 
v___x_1232_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1230_, v_unbox_1231_);
return v___x_1232_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_unbox_elim(lean_object* v_motive_1233_, lean_object* v_t_1234_, lean_object* v_h_1235_, lean_object* v_unbox_1236_){
_start:
{
lean_object* v___x_1237_; 
v___x_1237_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1234_, v_unbox_1236_);
return v___x_1237_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_lit_elim___redArg(lean_object* v_t_1238_, lean_object* v_lit_1239_){
_start:
{
lean_object* v___x_1240_; 
v___x_1240_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1238_, v_lit_1239_);
return v___x_1240_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_lit_elim(lean_object* v_motive_1241_, lean_object* v_t_1242_, lean_object* v_h_1243_, lean_object* v_lit_1244_){
_start:
{
lean_object* v___x_1245_; 
v___x_1245_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1242_, v_lit_1244_);
return v___x_1245_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_isShared_elim___redArg(lean_object* v_t_1246_, lean_object* v_isShared_1247_){
_start:
{
lean_object* v___x_1248_; 
v___x_1248_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1246_, v_isShared_1247_);
return v___x_1248_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_isShared_elim(lean_object* v_motive_1249_, lean_object* v_t_1250_, lean_object* v_h_1251_, lean_object* v_isShared_1252_){
_start:
{
lean_object* v___x_1253_; 
v___x_1253_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1250_, v_isShared_1252_);
return v___x_1253_;
}
}
static lean_object* _init_l_Lean_IR_instReprParam_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___x_1276_ = lean_unsigned_to_nat(5u);
v___x_1277_ = lean_nat_to_int(v___x_1276_);
return v___x_1277_;
}
}
static lean_object* _init_l_Lean_IR_instReprParam_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_1281_; lean_object* v___x_1282_; 
v___x_1281_ = lean_unsigned_to_nat(10u);
v___x_1282_ = lean_nat_to_int(v___x_1281_);
return v___x_1282_;
}
}
static lean_object* _init_l_Lean_IR_instReprParam_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_1286_; lean_object* v___x_1287_; 
v___x_1286_ = lean_unsigned_to_nat(6u);
v___x_1287_ = lean_nat_to_int(v___x_1286_);
return v___x_1287_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr___redArg(lean_object* v_x_1288_){
_start:
{
lean_object* v_x_1289_; uint8_t v_borrow_1290_; lean_object* v_ty_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; uint8_t v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; 
v_x_1289_ = lean_ctor_get(v_x_1288_, 0);
lean_inc(v_x_1289_);
v_borrow_1290_ = lean_ctor_get_uint8(v_x_1288_, sizeof(void*)*2);
v_ty_1291_ = lean_ctor_get(v_x_1288_, 1);
lean_inc(v_ty_1291_);
lean_dec_ref(v_x_1288_);
v___x_1292_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__5));
v___x_1293_ = ((lean_object*)(l_Lean_IR_instReprParam_repr___redArg___closed__3));
v___x_1294_ = lean_obj_once(&l_Lean_IR_instReprParam_repr___redArg___closed__4, &l_Lean_IR_instReprParam_repr___redArg___closed__4_once, _init_l_Lean_IR_instReprParam_repr___redArg___closed__4);
v___x_1295_ = lean_unsigned_to_nat(0u);
v___x_1296_ = l_Lean_IR_instReprVarId_repr___redArg(v_x_1289_);
lean_dec(v_x_1289_);
v___x_1297_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1297_, 0, v___x_1294_);
lean_ctor_set(v___x_1297_, 1, v___x_1296_);
v___x_1298_ = 0;
v___x_1299_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1299_, 0, v___x_1297_);
lean_ctor_set_uint8(v___x_1299_, sizeof(void*)*1, v___x_1298_);
v___x_1300_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1300_, 0, v___x_1293_);
lean_ctor_set(v___x_1300_, 1, v___x_1299_);
v___x_1301_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__2));
v___x_1302_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1302_, 0, v___x_1300_);
lean_ctor_set(v___x_1302_, 1, v___x_1301_);
v___x_1303_ = lean_box(1);
v___x_1304_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1304_, 0, v___x_1302_);
lean_ctor_set(v___x_1304_, 1, v___x_1303_);
v___x_1305_ = ((lean_object*)(l_Lean_IR_instReprParam_repr___redArg___closed__6));
v___x_1306_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1306_, 0, v___x_1304_);
lean_ctor_set(v___x_1306_, 1, v___x_1305_);
v___x_1307_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1307_, 0, v___x_1306_);
lean_ctor_set(v___x_1307_, 1, v___x_1292_);
v___x_1308_ = lean_obj_once(&l_Lean_IR_instReprParam_repr___redArg___closed__7, &l_Lean_IR_instReprParam_repr___redArg___closed__7_once, _init_l_Lean_IR_instReprParam_repr___redArg___closed__7);
v___x_1309_ = l_Bool_repr___redArg(v_borrow_1290_);
v___x_1310_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1310_, 0, v___x_1308_);
lean_ctor_set(v___x_1310_, 1, v___x_1309_);
v___x_1311_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1311_, 0, v___x_1310_);
lean_ctor_set_uint8(v___x_1311_, sizeof(void*)*1, v___x_1298_);
v___x_1312_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1312_, 0, v___x_1307_);
lean_ctor_set(v___x_1312_, 1, v___x_1311_);
v___x_1313_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1313_, 0, v___x_1312_);
lean_ctor_set(v___x_1313_, 1, v___x_1301_);
v___x_1314_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1314_, 0, v___x_1313_);
lean_ctor_set(v___x_1314_, 1, v___x_1303_);
v___x_1315_ = ((lean_object*)(l_Lean_IR_instReprParam_repr___redArg___closed__9));
v___x_1316_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1316_, 0, v___x_1314_);
lean_ctor_set(v___x_1316_, 1, v___x_1315_);
v___x_1317_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1317_, 0, v___x_1316_);
lean_ctor_set(v___x_1317_, 1, v___x_1292_);
v___x_1318_ = lean_obj_once(&l_Lean_IR_instReprParam_repr___redArg___closed__10, &l_Lean_IR_instReprParam_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprParam_repr___redArg___closed__10);
v___x_1319_ = l_Lean_IR_instReprIRType_repr(v_ty_1291_, v___x_1295_);
v___x_1320_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1320_, 0, v___x_1318_);
lean_ctor_set(v___x_1320_, 1, v___x_1319_);
v___x_1321_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1321_, 0, v___x_1320_);
lean_ctor_set_uint8(v___x_1321_, sizeof(void*)*1, v___x_1298_);
v___x_1322_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1322_, 0, v___x_1317_);
lean_ctor_set(v___x_1322_, 1, v___x_1321_);
v___x_1323_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__10, &l_Lean_IR_instReprVarId_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__10);
v___x_1324_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__11));
v___x_1325_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1325_, 0, v___x_1324_);
lean_ctor_set(v___x_1325_, 1, v___x_1322_);
v___x_1326_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__12));
v___x_1327_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1327_, 0, v___x_1325_);
lean_ctor_set(v___x_1327_, 1, v___x_1326_);
v___x_1328_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1328_, 0, v___x_1323_);
lean_ctor_set(v___x_1328_, 1, v___x_1327_);
v___x_1329_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1329_, 0, v___x_1328_);
lean_ctor_set_uint8(v___x_1329_, sizeof(void*)*1, v___x_1298_);
return v___x_1329_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr(lean_object* v_x_1330_, lean_object* v_prec_1331_){
_start:
{
lean_object* v___x_1332_; 
v___x_1332_ = l_Lean_IR_instReprParam_repr___redArg(v_x_1330_);
return v___x_1332_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr___boxed(lean_object* v_x_1333_, lean_object* v_prec_1334_){
_start:
{
lean_object* v_res_1335_; 
v_res_1335_ = l_Lean_IR_instReprParam_repr(v_x_1333_, v_prec_1334_);
lean_dec(v_prec_1334_);
return v_res_1335_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorIdx___impl(lean_object* v_x_1338_){
_start:
{
lean_object* v___x_1339_; 
v___x_1339_ = lean_obj_tag_nat(v_x_1338_);
return v___x_1339_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorIdx___impl___boxed(lean_object* v_x_1340_){
_start:
{
lean_object* v_res_1341_; 
v_res_1341_ = l_Lean_IR_Alt_ctorIdx___impl(v_x_1340_);
lean_dec_ref(v_x_1340_);
return v_res_1341_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim___redArg(lean_object* v_t_1342_, lean_object* v_k_1343_){
_start:
{
if (lean_ptr_tag(v_t_1342_) == 0)
{
lean_object* v_info_1344_; lean_object* v_b_1345_; lean_object* v___x_1346_; 
v_info_1344_ = lean_ctor_get(v_t_1342_, 0);
lean_inc_ref(v_info_1344_);
v_b_1345_ = lean_ctor_get(v_t_1342_, 1);
lean_inc(v_b_1345_);
lean_dec_ref_known(v_t_1342_, 2);
v___x_1346_ = lean_apply_2(v_k_1343_, v_info_1344_, v_b_1345_);
return v___x_1346_;
}
else
{
lean_object* v_b_1347_; lean_object* v___x_1348_; 
v_b_1347_ = lean_ctor_get(v_t_1342_, 0);
lean_inc(v_b_1347_);
lean_dec_ref_known(v_t_1342_, 1);
v___x_1348_ = lean_apply_1(v_k_1343_, v_b_1347_);
return v___x_1348_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim(lean_object* v_motive__1_1349_, lean_object* v_ctorIdx_1350_, lean_object* v_t_1351_, lean_object* v_h_1352_, lean_object* v_k_1353_){
_start:
{
lean_object* v___x_1354_; 
v___x_1354_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1351_, v_k_1353_);
return v___x_1354_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim___boxed(lean_object* v_motive__1_1355_, lean_object* v_ctorIdx_1356_, lean_object* v_t_1357_, lean_object* v_h_1358_, lean_object* v_k_1359_){
_start:
{
lean_object* v_res_1360_; 
v_res_1360_ = l_Lean_IR_Alt_ctorElim(v_motive__1_1355_, v_ctorIdx_1356_, v_t_1357_, v_h_1358_, v_k_1359_);
lean_dec(v_ctorIdx_1356_);
return v_res_1360_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctor_elim___redArg(lean_object* v_t_1361_, lean_object* v_ctor_1362_){
_start:
{
lean_object* v___x_1363_; 
v___x_1363_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1361_, v_ctor_1362_);
return v___x_1363_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctor_elim(lean_object* v_motive__1_1364_, lean_object* v_t_1365_, lean_object* v_h_1366_, lean_object* v_ctor_1367_){
_start:
{
lean_object* v___x_1368_; 
v___x_1368_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1365_, v_ctor_1367_);
return v___x_1368_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_default_elim___redArg(lean_object* v_t_1369_, lean_object* v_default_1370_){
_start:
{
lean_object* v___x_1371_; 
v___x_1371_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1369_, v_default_1370_);
return v___x_1371_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_default_elim(lean_object* v_motive__1_1372_, lean_object* v_t_1373_, lean_object* v_h_1374_, lean_object* v_default_1375_){
_start:
{
lean_object* v___x_1376_; 
v___x_1376_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1373_, v_default_1375_);
return v___x_1376_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorIdx___impl(lean_object* v_x_1377_){
_start:
{
lean_object* v___x_1378_; 
v___x_1378_ = lean_obj_tag_nat(v_x_1377_);
return v___x_1378_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorIdx___impl___boxed(lean_object* v_x_1379_){
_start:
{
lean_object* v_res_1380_; 
v_res_1380_ = l_Lean_IR_FnBody_ctorIdx___impl(v_x_1379_);
lean_dec(v_x_1379_);
return v_res_1380_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim___redArg(lean_object* v_t_1381_, lean_object* v_k_1382_){
_start:
{
switch(lean_obj_tag(v_t_1381_))
{
case 0:
{
lean_object* v_x_1383_; lean_object* v_ty_1384_; lean_object* v_e_1385_; lean_object* v_b_1386_; lean_object* v___x_1387_; 
v_x_1383_ = lean_ctor_get(v_t_1381_, 0);
lean_inc(v_x_1383_);
v_ty_1384_ = lean_ctor_get(v_t_1381_, 1);
lean_inc(v_ty_1384_);
v_e_1385_ = lean_ctor_get(v_t_1381_, 2);
lean_inc_ref(v_e_1385_);
v_b_1386_ = lean_ctor_get(v_t_1381_, 3);
lean_inc(v_b_1386_);
lean_dec_ref_known(v_t_1381_, 4);
v___x_1387_ = lean_apply_4(v_k_1382_, v_x_1383_, v_ty_1384_, v_e_1385_, v_b_1386_);
return v___x_1387_;
}
case 1:
{
lean_object* v_j_1388_; lean_object* v_xs_1389_; lean_object* v_v_1390_; lean_object* v_b_1391_; lean_object* v___x_1392_; 
v_j_1388_ = lean_ctor_get(v_t_1381_, 0);
lean_inc(v_j_1388_);
v_xs_1389_ = lean_ctor_get(v_t_1381_, 1);
lean_inc_ref(v_xs_1389_);
v_v_1390_ = lean_ctor_get(v_t_1381_, 2);
lean_inc(v_v_1390_);
v_b_1391_ = lean_ctor_get(v_t_1381_, 3);
lean_inc(v_b_1391_);
lean_dec_ref_known(v_t_1381_, 4);
v___x_1392_ = lean_apply_4(v_k_1382_, v_j_1388_, v_xs_1389_, v_v_1390_, v_b_1391_);
return v___x_1392_;
}
case 3:
{
lean_object* v_x_1393_; lean_object* v_cidx_1394_; lean_object* v_b_1395_; lean_object* v___x_1396_; 
v_x_1393_ = lean_ctor_get(v_t_1381_, 0);
lean_inc(v_x_1393_);
v_cidx_1394_ = lean_ctor_get(v_t_1381_, 1);
lean_inc(v_cidx_1394_);
v_b_1395_ = lean_ctor_get(v_t_1381_, 2);
lean_inc(v_b_1395_);
lean_dec_ref_known(v_t_1381_, 3);
v___x_1396_ = lean_apply_3(v_k_1382_, v_x_1393_, v_cidx_1394_, v_b_1395_);
return v___x_1396_;
}
case 5:
{
lean_object* v_x_1397_; lean_object* v_i_1398_; lean_object* v_offset_1399_; lean_object* v_y_1400_; lean_object* v_ty_1401_; lean_object* v_b_1402_; lean_object* v___x_1403_; 
v_x_1397_ = lean_ctor_get(v_t_1381_, 0);
lean_inc(v_x_1397_);
v_i_1398_ = lean_ctor_get(v_t_1381_, 1);
lean_inc(v_i_1398_);
v_offset_1399_ = lean_ctor_get(v_t_1381_, 2);
lean_inc(v_offset_1399_);
v_y_1400_ = lean_ctor_get(v_t_1381_, 3);
lean_inc(v_y_1400_);
v_ty_1401_ = lean_ctor_get(v_t_1381_, 4);
lean_inc(v_ty_1401_);
v_b_1402_ = lean_ctor_get(v_t_1381_, 5);
lean_inc(v_b_1402_);
lean_dec_ref_known(v_t_1381_, 6);
v___x_1403_ = lean_apply_6(v_k_1382_, v_x_1397_, v_i_1398_, v_offset_1399_, v_y_1400_, v_ty_1401_, v_b_1402_);
return v___x_1403_;
}
case 6:
{
lean_object* v_x_1404_; lean_object* v_n_1405_; uint8_t v_c_1406_; uint8_t v_persistent_1407_; lean_object* v_b_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; 
v_x_1404_ = lean_ctor_get(v_t_1381_, 0);
lean_inc(v_x_1404_);
v_n_1405_ = lean_ctor_get(v_t_1381_, 1);
lean_inc(v_n_1405_);
v_c_1406_ = lean_ctor_get_uint8(v_t_1381_, sizeof(void*)*3);
v_persistent_1407_ = lean_ctor_get_uint8(v_t_1381_, sizeof(void*)*3 + 1);
v_b_1408_ = lean_ctor_get(v_t_1381_, 2);
lean_inc(v_b_1408_);
lean_dec_ref_known(v_t_1381_, 3);
v___x_1409_ = lean_box(v_c_1406_);
v___x_1410_ = lean_box(v_persistent_1407_);
v___x_1411_ = lean_apply_5(v_k_1382_, v_x_1404_, v_n_1405_, v___x_1409_, v___x_1410_, v_b_1408_);
return v___x_1411_;
}
case 7:
{
lean_object* v_x_1412_; lean_object* v_n_1413_; uint8_t v_c_1414_; uint8_t v_persistent_1415_; lean_object* v_b_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; 
v_x_1412_ = lean_ctor_get(v_t_1381_, 0);
lean_inc(v_x_1412_);
v_n_1413_ = lean_ctor_get(v_t_1381_, 1);
lean_inc(v_n_1413_);
v_c_1414_ = lean_ctor_get_uint8(v_t_1381_, sizeof(void*)*3);
v_persistent_1415_ = lean_ctor_get_uint8(v_t_1381_, sizeof(void*)*3 + 1);
v_b_1416_ = lean_ctor_get(v_t_1381_, 2);
lean_inc(v_b_1416_);
lean_dec_ref_known(v_t_1381_, 3);
v___x_1417_ = lean_box(v_c_1414_);
v___x_1418_ = lean_box(v_persistent_1415_);
v___x_1419_ = lean_apply_5(v_k_1382_, v_x_1412_, v_n_1413_, v___x_1417_, v___x_1418_, v_b_1416_);
return v___x_1419_;
}
case 8:
{
lean_object* v_x_1420_; lean_object* v_b_1421_; lean_object* v___x_1422_; 
v_x_1420_ = lean_ctor_get(v_t_1381_, 0);
lean_inc(v_x_1420_);
v_b_1421_ = lean_ctor_get(v_t_1381_, 1);
lean_inc(v_b_1421_);
lean_dec_ref_known(v_t_1381_, 2);
v___x_1422_ = lean_apply_2(v_k_1382_, v_x_1420_, v_b_1421_);
return v___x_1422_;
}
case 9:
{
lean_object* v_tid_1423_; lean_object* v_x_1424_; lean_object* v_xType_1425_; lean_object* v_cs_1426_; lean_object* v___x_1427_; 
v_tid_1423_ = lean_ctor_get(v_t_1381_, 0);
lean_inc(v_tid_1423_);
v_x_1424_ = lean_ctor_get(v_t_1381_, 1);
lean_inc(v_x_1424_);
v_xType_1425_ = lean_ctor_get(v_t_1381_, 2);
lean_inc(v_xType_1425_);
v_cs_1426_ = lean_ctor_get(v_t_1381_, 3);
lean_inc_ref(v_cs_1426_);
lean_dec_ref_known(v_t_1381_, 4);
v___x_1427_ = lean_apply_4(v_k_1382_, v_tid_1423_, v_x_1424_, v_xType_1425_, v_cs_1426_);
return v___x_1427_;
}
case 10:
{
lean_object* v_x_1428_; lean_object* v___x_1429_; 
v_x_1428_ = lean_ctor_get(v_t_1381_, 0);
lean_inc(v_x_1428_);
lean_dec_ref_known(v_t_1381_, 1);
v___x_1429_ = lean_apply_1(v_k_1382_, v_x_1428_);
return v___x_1429_;
}
case 11:
{
lean_object* v_j_1430_; lean_object* v_ys_1431_; lean_object* v___x_1432_; 
v_j_1430_ = lean_ctor_get(v_t_1381_, 0);
lean_inc(v_j_1430_);
v_ys_1431_ = lean_ctor_get(v_t_1381_, 1);
lean_inc_ref(v_ys_1431_);
lean_dec_ref_known(v_t_1381_, 2);
v___x_1432_ = lean_apply_2(v_k_1382_, v_j_1430_, v_ys_1431_);
return v___x_1432_;
}
case 12:
{
return v_k_1382_;
}
default: 
{
lean_object* v_x_1433_; lean_object* v_i_1434_; lean_object* v_y_1435_; lean_object* v_b_1436_; lean_object* v___x_1437_; 
v_x_1433_ = lean_ctor_get(v_t_1381_, 0);
lean_inc(v_x_1433_);
v_i_1434_ = lean_ctor_get(v_t_1381_, 1);
lean_inc(v_i_1434_);
v_y_1435_ = lean_ctor_get(v_t_1381_, 2);
lean_inc(v_y_1435_);
v_b_1436_ = lean_ctor_get(v_t_1381_, 3);
lean_inc(v_b_1436_);
lean_dec(v_t_1381_);
v___x_1437_ = lean_apply_4(v_k_1382_, v_x_1433_, v_i_1434_, v_y_1435_, v_b_1436_);
return v___x_1437_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim(lean_object* v_motive__2_1438_, lean_object* v_ctorIdx_1439_, lean_object* v_t_1440_, lean_object* v_h_1441_, lean_object* v_k_1442_){
_start:
{
lean_object* v___x_1443_; 
v___x_1443_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1440_, v_k_1442_);
return v___x_1443_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim___boxed(lean_object* v_motive__2_1444_, lean_object* v_ctorIdx_1445_, lean_object* v_t_1446_, lean_object* v_h_1447_, lean_object* v_k_1448_){
_start:
{
lean_object* v_res_1449_; 
v_res_1449_ = l_Lean_IR_FnBody_ctorElim(v_motive__2_1444_, v_ctorIdx_1445_, v_t_1446_, v_h_1447_, v_k_1448_);
lean_dec(v_ctorIdx_1445_);
return v_res_1449_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_vdecl_elim___redArg(lean_object* v_t_1450_, lean_object* v_vdecl_1451_){
_start:
{
lean_object* v___x_1452_; 
v___x_1452_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1450_, v_vdecl_1451_);
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_vdecl_elim(lean_object* v_motive__2_1453_, lean_object* v_t_1454_, lean_object* v_h_1455_, lean_object* v_vdecl_1456_){
_start:
{
lean_object* v___x_1457_; 
v___x_1457_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1454_, v_vdecl_1456_);
return v___x_1457_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jdecl_elim___redArg(lean_object* v_t_1458_, lean_object* v_jdecl_1459_){
_start:
{
lean_object* v___x_1460_; 
v___x_1460_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1458_, v_jdecl_1459_);
return v___x_1460_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jdecl_elim(lean_object* v_motive__2_1461_, lean_object* v_t_1462_, lean_object* v_h_1463_, lean_object* v_jdecl_1464_){
_start:
{
lean_object* v___x_1465_; 
v___x_1465_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1462_, v_jdecl_1464_);
return v___x_1465_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_set_elim___redArg(lean_object* v_t_1466_, lean_object* v_set_1467_){
_start:
{
lean_object* v___x_1468_; 
v___x_1468_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1466_, v_set_1467_);
return v___x_1468_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_set_elim(lean_object* v_motive__2_1469_, lean_object* v_t_1470_, lean_object* v_h_1471_, lean_object* v_set_1472_){
_start:
{
lean_object* v___x_1473_; 
v___x_1473_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1470_, v_set_1472_);
return v___x_1473_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setTag_elim___redArg(lean_object* v_t_1474_, lean_object* v_setTag_1475_){
_start:
{
lean_object* v___x_1476_; 
v___x_1476_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1474_, v_setTag_1475_);
return v___x_1476_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setTag_elim(lean_object* v_motive__2_1477_, lean_object* v_t_1478_, lean_object* v_h_1479_, lean_object* v_setTag_1480_){
_start:
{
lean_object* v___x_1481_; 
v___x_1481_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1478_, v_setTag_1480_);
return v___x_1481_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_uset_elim___redArg(lean_object* v_t_1482_, lean_object* v_uset_1483_){
_start:
{
lean_object* v___x_1484_; 
v___x_1484_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1482_, v_uset_1483_);
return v___x_1484_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_uset_elim(lean_object* v_motive__2_1485_, lean_object* v_t_1486_, lean_object* v_h_1487_, lean_object* v_uset_1488_){
_start:
{
lean_object* v___x_1489_; 
v___x_1489_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1486_, v_uset_1488_);
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_sset_elim___redArg(lean_object* v_t_1490_, lean_object* v_sset_1491_){
_start:
{
lean_object* v___x_1492_; 
v___x_1492_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1490_, v_sset_1491_);
return v___x_1492_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_sset_elim(lean_object* v_motive__2_1493_, lean_object* v_t_1494_, lean_object* v_h_1495_, lean_object* v_sset_1496_){
_start:
{
lean_object* v___x_1497_; 
v___x_1497_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1494_, v_sset_1496_);
return v___x_1497_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_inc_elim___redArg(lean_object* v_t_1498_, lean_object* v_inc_1499_){
_start:
{
lean_object* v___x_1500_; 
v___x_1500_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1498_, v_inc_1499_);
return v___x_1500_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_inc_elim(lean_object* v_motive__2_1501_, lean_object* v_t_1502_, lean_object* v_h_1503_, lean_object* v_inc_1504_){
_start:
{
lean_object* v___x_1505_; 
v___x_1505_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1502_, v_inc_1504_);
return v___x_1505_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_dec_elim___redArg(lean_object* v_t_1506_, lean_object* v_dec_1507_){
_start:
{
lean_object* v___x_1508_; 
v___x_1508_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1506_, v_dec_1507_);
return v___x_1508_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_dec_elim(lean_object* v_motive__2_1509_, lean_object* v_t_1510_, lean_object* v_h_1511_, lean_object* v_dec_1512_){
_start:
{
lean_object* v___x_1513_; 
v___x_1513_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1510_, v_dec_1512_);
return v___x_1513_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_del_elim___redArg(lean_object* v_t_1514_, lean_object* v_del_1515_){
_start:
{
lean_object* v___x_1516_; 
v___x_1516_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1514_, v_del_1515_);
return v___x_1516_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_del_elim(lean_object* v_motive__2_1517_, lean_object* v_t_1518_, lean_object* v_h_1519_, lean_object* v_del_1520_){
_start:
{
lean_object* v___x_1521_; 
v___x_1521_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1518_, v_del_1520_);
return v___x_1521_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_case_elim___redArg(lean_object* v_t_1522_, lean_object* v_case_1523_){
_start:
{
lean_object* v___x_1524_; 
v___x_1524_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1522_, v_case_1523_);
return v___x_1524_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_case_elim(lean_object* v_motive__2_1525_, lean_object* v_t_1526_, lean_object* v_h_1527_, lean_object* v_case_1528_){
_start:
{
lean_object* v___x_1529_; 
v___x_1529_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1526_, v_case_1528_);
return v___x_1529_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ret_elim___redArg(lean_object* v_t_1530_, lean_object* v_ret_1531_){
_start:
{
lean_object* v___x_1532_; 
v___x_1532_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1530_, v_ret_1531_);
return v___x_1532_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ret_elim(lean_object* v_motive__2_1533_, lean_object* v_t_1534_, lean_object* v_h_1535_, lean_object* v_ret_1536_){
_start:
{
lean_object* v___x_1537_; 
v___x_1537_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1534_, v_ret_1536_);
return v___x_1537_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jmp_elim___redArg(lean_object* v_t_1538_, lean_object* v_jmp_1539_){
_start:
{
lean_object* v___x_1540_; 
v___x_1540_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1538_, v_jmp_1539_);
return v___x_1540_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jmp_elim(lean_object* v_motive__2_1541_, lean_object* v_t_1542_, lean_object* v_h_1543_, lean_object* v_jmp_1544_){
_start:
{
lean_object* v___x_1545_; 
v___x_1545_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1542_, v_jmp_1544_);
return v___x_1545_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_unreachable_elim___redArg(lean_object* v_t_1546_, lean_object* v_unreachable_1547_){
_start:
{
lean_object* v___x_1548_; 
v___x_1548_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1546_, v_unreachable_1547_);
return v___x_1548_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_unreachable_elim(lean_object* v_motive__2_1549_, lean_object* v_t_1550_, lean_object* v_h_1551_, lean_object* v_unreachable_1552_){
_start:
{
lean_object* v___x_1553_; 
v___x_1553_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1550_, v_unreachable_1552_);
return v___x_1553_;
}
}
static lean_object* _init_l_Lean_IR_FnBody_nil(void){
_start:
{
lean_object* v___x_1568_; 
v___x_1568_ = lean_box(12);
return v___x_1568_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_isTerminal(lean_object* v_x_1569_){
_start:
{
switch(lean_obj_tag(v_x_1569_))
{
case 9:
{
uint8_t v___x_1570_; 
v___x_1570_ = 1;
return v___x_1570_;
}
case 10:
{
uint8_t v___x_1571_; 
v___x_1571_ = 1;
return v___x_1571_;
}
case 11:
{
uint8_t v___x_1572_; 
v___x_1572_ = 1;
return v___x_1572_;
}
case 12:
{
uint8_t v___x_1573_; 
v___x_1573_ = 1;
return v___x_1573_;
}
default: 
{
uint8_t v___x_1574_; 
v___x_1574_ = 0;
return v___x_1574_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_isTerminal___boxed(lean_object* v_x_1575_){
_start:
{
uint8_t v_res_1576_; lean_object* v_r_1577_; 
v_res_1576_ = l_Lean_IR_FnBody_isTerminal(v_x_1575_);
lean_dec(v_x_1575_);
v_r_1577_ = lean_box(v_res_1576_);
return v_r_1577_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_body(lean_object* v_x_1578_){
_start:
{
switch(lean_obj_tag(v_x_1578_))
{
case 0:
{
lean_object* v_b_1579_; 
v_b_1579_ = lean_ctor_get(v_x_1578_, 3);
lean_inc(v_b_1579_);
return v_b_1579_;
}
case 1:
{
lean_object* v_b_1580_; 
v_b_1580_ = lean_ctor_get(v_x_1578_, 3);
lean_inc(v_b_1580_);
return v_b_1580_;
}
case 2:
{
lean_object* v_b_1581_; 
v_b_1581_ = lean_ctor_get(v_x_1578_, 3);
lean_inc(v_b_1581_);
return v_b_1581_;
}
case 4:
{
lean_object* v_b_1582_; 
v_b_1582_ = lean_ctor_get(v_x_1578_, 3);
lean_inc(v_b_1582_);
return v_b_1582_;
}
case 5:
{
lean_object* v_b_1583_; 
v_b_1583_ = lean_ctor_get(v_x_1578_, 5);
lean_inc(v_b_1583_);
return v_b_1583_;
}
case 3:
{
lean_object* v_b_1584_; 
v_b_1584_ = lean_ctor_get(v_x_1578_, 2);
lean_inc(v_b_1584_);
return v_b_1584_;
}
case 6:
{
lean_object* v_b_1585_; 
v_b_1585_ = lean_ctor_get(v_x_1578_, 2);
lean_inc(v_b_1585_);
return v_b_1585_;
}
case 7:
{
lean_object* v_b_1586_; 
v_b_1586_ = lean_ctor_get(v_x_1578_, 2);
lean_inc(v_b_1586_);
return v_b_1586_;
}
case 8:
{
lean_object* v_b_1587_; 
v_b_1587_ = lean_ctor_get(v_x_1578_, 1);
lean_inc(v_b_1587_);
return v_b_1587_;
}
default: 
{
lean_inc(v_x_1578_);
return v_x_1578_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_body___boxed(lean_object* v_x_1588_){
_start:
{
lean_object* v_res_1589_; 
v_res_1589_ = l_Lean_IR_FnBody_body(v_x_1588_);
lean_dec(v_x_1588_);
return v_res_1589_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setBody(lean_object* v_x_1590_, lean_object* v_x_1591_){
_start:
{
switch(lean_obj_tag(v_x_1590_))
{
case 0:
{
lean_object* v_x_1592_; lean_object* v_ty_1593_; lean_object* v_e_1594_; lean_object* v___x_1596_; uint8_t v_isShared_1597_; uint8_t v_isSharedCheck_1601_; 
v_x_1592_ = lean_ctor_get(v_x_1590_, 0);
v_ty_1593_ = lean_ctor_get(v_x_1590_, 1);
v_e_1594_ = lean_ctor_get(v_x_1590_, 2);
v_isSharedCheck_1601_ = !lean_is_exclusive(v_x_1590_);
if (v_isSharedCheck_1601_ == 0)
{
lean_object* v_unused_1602_; 
v_unused_1602_ = lean_ctor_get(v_x_1590_, 3);
lean_dec(v_unused_1602_);
v___x_1596_ = v_x_1590_;
v_isShared_1597_ = v_isSharedCheck_1601_;
goto v_resetjp_1595_;
}
else
{
lean_inc(v_e_1594_);
lean_inc(v_ty_1593_);
lean_inc(v_x_1592_);
lean_dec(v_x_1590_);
v___x_1596_ = lean_box(0);
v_isShared_1597_ = v_isSharedCheck_1601_;
goto v_resetjp_1595_;
}
v_resetjp_1595_:
{
lean_object* v___x_1599_; 
if (v_isShared_1597_ == 0)
{
lean_ctor_set(v___x_1596_, 3, v_x_1591_);
v___x_1599_ = v___x_1596_;
goto v_reusejp_1598_;
}
else
{
lean_object* v_reuseFailAlloc_1600_; 
v_reuseFailAlloc_1600_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1600_, 0, v_x_1592_);
lean_ctor_set(v_reuseFailAlloc_1600_, 1, v_ty_1593_);
lean_ctor_set(v_reuseFailAlloc_1600_, 2, v_e_1594_);
lean_ctor_set(v_reuseFailAlloc_1600_, 3, v_x_1591_);
v___x_1599_ = v_reuseFailAlloc_1600_;
goto v_reusejp_1598_;
}
v_reusejp_1598_:
{
return v___x_1599_;
}
}
}
case 1:
{
lean_object* v_j_1603_; lean_object* v_xs_1604_; lean_object* v_v_1605_; lean_object* v___x_1607_; uint8_t v_isShared_1608_; uint8_t v_isSharedCheck_1612_; 
v_j_1603_ = lean_ctor_get(v_x_1590_, 0);
v_xs_1604_ = lean_ctor_get(v_x_1590_, 1);
v_v_1605_ = lean_ctor_get(v_x_1590_, 2);
v_isSharedCheck_1612_ = !lean_is_exclusive(v_x_1590_);
if (v_isSharedCheck_1612_ == 0)
{
lean_object* v_unused_1613_; 
v_unused_1613_ = lean_ctor_get(v_x_1590_, 3);
lean_dec(v_unused_1613_);
v___x_1607_ = v_x_1590_;
v_isShared_1608_ = v_isSharedCheck_1612_;
goto v_resetjp_1606_;
}
else
{
lean_inc(v_v_1605_);
lean_inc(v_xs_1604_);
lean_inc(v_j_1603_);
lean_dec(v_x_1590_);
v___x_1607_ = lean_box(0);
v_isShared_1608_ = v_isSharedCheck_1612_;
goto v_resetjp_1606_;
}
v_resetjp_1606_:
{
lean_object* v___x_1610_; 
if (v_isShared_1608_ == 0)
{
lean_ctor_set(v___x_1607_, 3, v_x_1591_);
v___x_1610_ = v___x_1607_;
goto v_reusejp_1609_;
}
else
{
lean_object* v_reuseFailAlloc_1611_; 
v_reuseFailAlloc_1611_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1611_, 0, v_j_1603_);
lean_ctor_set(v_reuseFailAlloc_1611_, 1, v_xs_1604_);
lean_ctor_set(v_reuseFailAlloc_1611_, 2, v_v_1605_);
lean_ctor_set(v_reuseFailAlloc_1611_, 3, v_x_1591_);
v___x_1610_ = v_reuseFailAlloc_1611_;
goto v_reusejp_1609_;
}
v_reusejp_1609_:
{
return v___x_1610_;
}
}
}
case 2:
{
lean_object* v_x_1614_; lean_object* v_i_1615_; lean_object* v_y_1616_; lean_object* v___x_1618_; uint8_t v_isShared_1619_; uint8_t v_isSharedCheck_1623_; 
v_x_1614_ = lean_ctor_get(v_x_1590_, 0);
v_i_1615_ = lean_ctor_get(v_x_1590_, 1);
v_y_1616_ = lean_ctor_get(v_x_1590_, 2);
v_isSharedCheck_1623_ = !lean_is_exclusive(v_x_1590_);
if (v_isSharedCheck_1623_ == 0)
{
lean_object* v_unused_1624_; 
v_unused_1624_ = lean_ctor_get(v_x_1590_, 3);
lean_dec(v_unused_1624_);
v___x_1618_ = v_x_1590_;
v_isShared_1619_ = v_isSharedCheck_1623_;
goto v_resetjp_1617_;
}
else
{
lean_inc(v_y_1616_);
lean_inc(v_i_1615_);
lean_inc(v_x_1614_);
lean_dec(v_x_1590_);
v___x_1618_ = lean_box(0);
v_isShared_1619_ = v_isSharedCheck_1623_;
goto v_resetjp_1617_;
}
v_resetjp_1617_:
{
lean_object* v___x_1621_; 
if (v_isShared_1619_ == 0)
{
lean_ctor_set(v___x_1618_, 3, v_x_1591_);
v___x_1621_ = v___x_1618_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1622_; 
v_reuseFailAlloc_1622_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1622_, 0, v_x_1614_);
lean_ctor_set(v_reuseFailAlloc_1622_, 1, v_i_1615_);
lean_ctor_set(v_reuseFailAlloc_1622_, 2, v_y_1616_);
lean_ctor_set(v_reuseFailAlloc_1622_, 3, v_x_1591_);
v___x_1621_ = v_reuseFailAlloc_1622_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
return v___x_1621_;
}
}
}
case 4:
{
lean_object* v_x_1625_; lean_object* v_i_1626_; lean_object* v_y_1627_; lean_object* v___x_1629_; uint8_t v_isShared_1630_; uint8_t v_isSharedCheck_1634_; 
v_x_1625_ = lean_ctor_get(v_x_1590_, 0);
v_i_1626_ = lean_ctor_get(v_x_1590_, 1);
v_y_1627_ = lean_ctor_get(v_x_1590_, 2);
v_isSharedCheck_1634_ = !lean_is_exclusive(v_x_1590_);
if (v_isSharedCheck_1634_ == 0)
{
lean_object* v_unused_1635_; 
v_unused_1635_ = lean_ctor_get(v_x_1590_, 3);
lean_dec(v_unused_1635_);
v___x_1629_ = v_x_1590_;
v_isShared_1630_ = v_isSharedCheck_1634_;
goto v_resetjp_1628_;
}
else
{
lean_inc(v_y_1627_);
lean_inc(v_i_1626_);
lean_inc(v_x_1625_);
lean_dec(v_x_1590_);
v___x_1629_ = lean_box(0);
v_isShared_1630_ = v_isSharedCheck_1634_;
goto v_resetjp_1628_;
}
v_resetjp_1628_:
{
lean_object* v___x_1632_; 
if (v_isShared_1630_ == 0)
{
lean_ctor_set(v___x_1629_, 3, v_x_1591_);
v___x_1632_ = v___x_1629_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1633_; 
v_reuseFailAlloc_1633_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1633_, 0, v_x_1625_);
lean_ctor_set(v_reuseFailAlloc_1633_, 1, v_i_1626_);
lean_ctor_set(v_reuseFailAlloc_1633_, 2, v_y_1627_);
lean_ctor_set(v_reuseFailAlloc_1633_, 3, v_x_1591_);
v___x_1632_ = v_reuseFailAlloc_1633_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
return v___x_1632_;
}
}
}
case 5:
{
lean_object* v_x_1636_; lean_object* v_i_1637_; lean_object* v_offset_1638_; lean_object* v_y_1639_; lean_object* v_ty_1640_; lean_object* v___x_1642_; uint8_t v_isShared_1643_; uint8_t v_isSharedCheck_1647_; 
v_x_1636_ = lean_ctor_get(v_x_1590_, 0);
v_i_1637_ = lean_ctor_get(v_x_1590_, 1);
v_offset_1638_ = lean_ctor_get(v_x_1590_, 2);
v_y_1639_ = lean_ctor_get(v_x_1590_, 3);
v_ty_1640_ = lean_ctor_get(v_x_1590_, 4);
v_isSharedCheck_1647_ = !lean_is_exclusive(v_x_1590_);
if (v_isSharedCheck_1647_ == 0)
{
lean_object* v_unused_1648_; 
v_unused_1648_ = lean_ctor_get(v_x_1590_, 5);
lean_dec(v_unused_1648_);
v___x_1642_ = v_x_1590_;
v_isShared_1643_ = v_isSharedCheck_1647_;
goto v_resetjp_1641_;
}
else
{
lean_inc(v_ty_1640_);
lean_inc(v_y_1639_);
lean_inc(v_offset_1638_);
lean_inc(v_i_1637_);
lean_inc(v_x_1636_);
lean_dec(v_x_1590_);
v___x_1642_ = lean_box(0);
v_isShared_1643_ = v_isSharedCheck_1647_;
goto v_resetjp_1641_;
}
v_resetjp_1641_:
{
lean_object* v___x_1645_; 
if (v_isShared_1643_ == 0)
{
lean_ctor_set(v___x_1642_, 5, v_x_1591_);
v___x_1645_ = v___x_1642_;
goto v_reusejp_1644_;
}
else
{
lean_object* v_reuseFailAlloc_1646_; 
v_reuseFailAlloc_1646_ = lean_alloc_ctor(5, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1646_, 0, v_x_1636_);
lean_ctor_set(v_reuseFailAlloc_1646_, 1, v_i_1637_);
lean_ctor_set(v_reuseFailAlloc_1646_, 2, v_offset_1638_);
lean_ctor_set(v_reuseFailAlloc_1646_, 3, v_y_1639_);
lean_ctor_set(v_reuseFailAlloc_1646_, 4, v_ty_1640_);
lean_ctor_set(v_reuseFailAlloc_1646_, 5, v_x_1591_);
v___x_1645_ = v_reuseFailAlloc_1646_;
goto v_reusejp_1644_;
}
v_reusejp_1644_:
{
return v___x_1645_;
}
}
}
case 3:
{
lean_object* v_x_1649_; lean_object* v_cidx_1650_; lean_object* v___x_1652_; uint8_t v_isShared_1653_; uint8_t v_isSharedCheck_1657_; 
v_x_1649_ = lean_ctor_get(v_x_1590_, 0);
v_cidx_1650_ = lean_ctor_get(v_x_1590_, 1);
v_isSharedCheck_1657_ = !lean_is_exclusive(v_x_1590_);
if (v_isSharedCheck_1657_ == 0)
{
lean_object* v_unused_1658_; 
v_unused_1658_ = lean_ctor_get(v_x_1590_, 2);
lean_dec(v_unused_1658_);
v___x_1652_ = v_x_1590_;
v_isShared_1653_ = v_isSharedCheck_1657_;
goto v_resetjp_1651_;
}
else
{
lean_inc(v_cidx_1650_);
lean_inc(v_x_1649_);
lean_dec(v_x_1590_);
v___x_1652_ = lean_box(0);
v_isShared_1653_ = v_isSharedCheck_1657_;
goto v_resetjp_1651_;
}
v_resetjp_1651_:
{
lean_object* v___x_1655_; 
if (v_isShared_1653_ == 0)
{
lean_ctor_set(v___x_1652_, 2, v_x_1591_);
v___x_1655_ = v___x_1652_;
goto v_reusejp_1654_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v_x_1649_);
lean_ctor_set(v_reuseFailAlloc_1656_, 1, v_cidx_1650_);
lean_ctor_set(v_reuseFailAlloc_1656_, 2, v_x_1591_);
v___x_1655_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1654_;
}
v_reusejp_1654_:
{
return v___x_1655_;
}
}
}
case 6:
{
lean_object* v_x_1659_; lean_object* v_n_1660_; uint8_t v_c_1661_; uint8_t v_persistent_1662_; lean_object* v___x_1664_; uint8_t v_isShared_1665_; uint8_t v_isSharedCheck_1669_; 
v_x_1659_ = lean_ctor_get(v_x_1590_, 0);
v_n_1660_ = lean_ctor_get(v_x_1590_, 1);
v_c_1661_ = lean_ctor_get_uint8(v_x_1590_, sizeof(void*)*3);
v_persistent_1662_ = lean_ctor_get_uint8(v_x_1590_, sizeof(void*)*3 + 1);
v_isSharedCheck_1669_ = !lean_is_exclusive(v_x_1590_);
if (v_isSharedCheck_1669_ == 0)
{
lean_object* v_unused_1670_; 
v_unused_1670_ = lean_ctor_get(v_x_1590_, 2);
lean_dec(v_unused_1670_);
v___x_1664_ = v_x_1590_;
v_isShared_1665_ = v_isSharedCheck_1669_;
goto v_resetjp_1663_;
}
else
{
lean_inc(v_n_1660_);
lean_inc(v_x_1659_);
lean_dec(v_x_1590_);
v___x_1664_ = lean_box(0);
v_isShared_1665_ = v_isSharedCheck_1669_;
goto v_resetjp_1663_;
}
v_resetjp_1663_:
{
lean_object* v___x_1667_; 
if (v_isShared_1665_ == 0)
{
lean_ctor_set(v___x_1664_, 2, v_x_1591_);
v___x_1667_ = v___x_1664_;
goto v_reusejp_1666_;
}
else
{
lean_object* v_reuseFailAlloc_1668_; 
v_reuseFailAlloc_1668_ = lean_alloc_ctor(6, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1668_, 0, v_x_1659_);
lean_ctor_set(v_reuseFailAlloc_1668_, 1, v_n_1660_);
lean_ctor_set(v_reuseFailAlloc_1668_, 2, v_x_1591_);
lean_ctor_set_uint8(v_reuseFailAlloc_1668_, sizeof(void*)*3, v_c_1661_);
lean_ctor_set_uint8(v_reuseFailAlloc_1668_, sizeof(void*)*3 + 1, v_persistent_1662_);
v___x_1667_ = v_reuseFailAlloc_1668_;
goto v_reusejp_1666_;
}
v_reusejp_1666_:
{
return v___x_1667_;
}
}
}
case 7:
{
lean_object* v_x_1671_; lean_object* v_n_1672_; uint8_t v_c_1673_; uint8_t v_persistent_1674_; lean_object* v___x_1676_; uint8_t v_isShared_1677_; uint8_t v_isSharedCheck_1681_; 
v_x_1671_ = lean_ctor_get(v_x_1590_, 0);
v_n_1672_ = lean_ctor_get(v_x_1590_, 1);
v_c_1673_ = lean_ctor_get_uint8(v_x_1590_, sizeof(void*)*3);
v_persistent_1674_ = lean_ctor_get_uint8(v_x_1590_, sizeof(void*)*3 + 1);
v_isSharedCheck_1681_ = !lean_is_exclusive(v_x_1590_);
if (v_isSharedCheck_1681_ == 0)
{
lean_object* v_unused_1682_; 
v_unused_1682_ = lean_ctor_get(v_x_1590_, 2);
lean_dec(v_unused_1682_);
v___x_1676_ = v_x_1590_;
v_isShared_1677_ = v_isSharedCheck_1681_;
goto v_resetjp_1675_;
}
else
{
lean_inc(v_n_1672_);
lean_inc(v_x_1671_);
lean_dec(v_x_1590_);
v___x_1676_ = lean_box(0);
v_isShared_1677_ = v_isSharedCheck_1681_;
goto v_resetjp_1675_;
}
v_resetjp_1675_:
{
lean_object* v___x_1679_; 
if (v_isShared_1677_ == 0)
{
lean_ctor_set(v___x_1676_, 2, v_x_1591_);
v___x_1679_ = v___x_1676_;
goto v_reusejp_1678_;
}
else
{
lean_object* v_reuseFailAlloc_1680_; 
v_reuseFailAlloc_1680_ = lean_alloc_ctor(7, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1680_, 0, v_x_1671_);
lean_ctor_set(v_reuseFailAlloc_1680_, 1, v_n_1672_);
lean_ctor_set(v_reuseFailAlloc_1680_, 2, v_x_1591_);
lean_ctor_set_uint8(v_reuseFailAlloc_1680_, sizeof(void*)*3, v_c_1673_);
lean_ctor_set_uint8(v_reuseFailAlloc_1680_, sizeof(void*)*3 + 1, v_persistent_1674_);
v___x_1679_ = v_reuseFailAlloc_1680_;
goto v_reusejp_1678_;
}
v_reusejp_1678_:
{
return v___x_1679_;
}
}
}
case 8:
{
lean_object* v_x_1683_; lean_object* v___x_1685_; uint8_t v_isShared_1686_; uint8_t v_isSharedCheck_1690_; 
v_x_1683_ = lean_ctor_get(v_x_1590_, 0);
v_isSharedCheck_1690_ = !lean_is_exclusive(v_x_1590_);
if (v_isSharedCheck_1690_ == 0)
{
lean_object* v_unused_1691_; 
v_unused_1691_ = lean_ctor_get(v_x_1590_, 1);
lean_dec(v_unused_1691_);
v___x_1685_ = v_x_1590_;
v_isShared_1686_ = v_isSharedCheck_1690_;
goto v_resetjp_1684_;
}
else
{
lean_inc(v_x_1683_);
lean_dec(v_x_1590_);
v___x_1685_ = lean_box(0);
v_isShared_1686_ = v_isSharedCheck_1690_;
goto v_resetjp_1684_;
}
v_resetjp_1684_:
{
lean_object* v___x_1688_; 
if (v_isShared_1686_ == 0)
{
lean_ctor_set(v___x_1685_, 1, v_x_1591_);
v___x_1688_ = v___x_1685_;
goto v_reusejp_1687_;
}
else
{
lean_object* v_reuseFailAlloc_1689_; 
v_reuseFailAlloc_1689_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1689_, 0, v_x_1683_);
lean_ctor_set(v_reuseFailAlloc_1689_, 1, v_x_1591_);
v___x_1688_ = v_reuseFailAlloc_1689_;
goto v_reusejp_1687_;
}
v_reusejp_1687_:
{
return v___x_1688_;
}
}
}
default: 
{
lean_dec(v_x_1591_);
return v_x_1590_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_resetBody(lean_object* v_b_1692_){
_start:
{
lean_object* v___x_1693_; lean_object* v___x_1694_; 
v___x_1693_ = lean_box(12);
v___x_1694_ = l_Lean_IR_FnBody_setBody(v_b_1692_, v___x_1693_);
return v___x_1694_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_split(lean_object* v_b_1695_){
_start:
{
lean_object* v___y_1697_; 
switch(lean_obj_tag(v_b_1695_))
{
case 0:
{
lean_object* v_b_1701_; 
v_b_1701_ = lean_ctor_get(v_b_1695_, 3);
lean_inc(v_b_1701_);
v___y_1697_ = v_b_1701_;
goto v___jp_1696_;
}
case 1:
{
lean_object* v_b_1702_; 
v_b_1702_ = lean_ctor_get(v_b_1695_, 3);
lean_inc(v_b_1702_);
v___y_1697_ = v_b_1702_;
goto v___jp_1696_;
}
case 2:
{
lean_object* v_b_1703_; 
v_b_1703_ = lean_ctor_get(v_b_1695_, 3);
lean_inc(v_b_1703_);
v___y_1697_ = v_b_1703_;
goto v___jp_1696_;
}
case 4:
{
lean_object* v_b_1704_; 
v_b_1704_ = lean_ctor_get(v_b_1695_, 3);
lean_inc(v_b_1704_);
v___y_1697_ = v_b_1704_;
goto v___jp_1696_;
}
case 5:
{
lean_object* v_b_1705_; 
v_b_1705_ = lean_ctor_get(v_b_1695_, 5);
lean_inc(v_b_1705_);
v___y_1697_ = v_b_1705_;
goto v___jp_1696_;
}
case 3:
{
lean_object* v_b_1706_; 
v_b_1706_ = lean_ctor_get(v_b_1695_, 2);
lean_inc(v_b_1706_);
v___y_1697_ = v_b_1706_;
goto v___jp_1696_;
}
case 6:
{
lean_object* v_b_1707_; 
v_b_1707_ = lean_ctor_get(v_b_1695_, 2);
lean_inc(v_b_1707_);
v___y_1697_ = v_b_1707_;
goto v___jp_1696_;
}
case 7:
{
lean_object* v_b_1708_; 
v_b_1708_ = lean_ctor_get(v_b_1695_, 2);
lean_inc(v_b_1708_);
v___y_1697_ = v_b_1708_;
goto v___jp_1696_;
}
case 8:
{
lean_object* v_b_1709_; 
v_b_1709_ = lean_ctor_get(v_b_1695_, 1);
lean_inc(v_b_1709_);
v___y_1697_ = v_b_1709_;
goto v___jp_1696_;
}
default: 
{
lean_inc(v_b_1695_);
v___y_1697_ = v_b_1695_;
goto v___jp_1696_;
}
}
v___jp_1696_:
{
lean_object* v___x_1698_; lean_object* v_c_1699_; lean_object* v___x_1700_; 
v___x_1698_ = lean_box(12);
v_c_1699_ = l_Lean_IR_FnBody_setBody(v_b_1695_, v___x_1698_);
v___x_1700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1700_, 0, v_c_1699_);
lean_ctor_set(v___x_1700_, 1, v___y_1697_);
return v___x_1700_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_body(lean_object* v_x_1710_){
_start:
{
if (lean_ptr_tag(v_x_1710_) == 0)
{
lean_object* v_b_1711_; 
v_b_1711_ = lean_ctor_get(v_x_1710_, 1);
lean_inc(v_b_1711_);
return v_b_1711_;
}
else
{
lean_object* v_b_1712_; 
v_b_1712_ = lean_ctor_get(v_x_1710_, 0);
lean_inc(v_b_1712_);
return v_b_1712_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_body___boxed(lean_object* v_x_1713_){
_start:
{
lean_object* v_res_1714_; 
v_res_1714_ = l_Lean_IR_Alt_body(v_x_1713_);
lean_dec_ref(v_x_1713_);
return v_res_1714_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_setBody(lean_object* v_x_1715_, lean_object* v_x_1716_){
_start:
{
if (lean_ptr_tag(v_x_1715_) == 0)
{
lean_object* v_info_1717_; lean_object* v___x_1719_; uint8_t v_isShared_1720_; uint8_t v_isSharedCheck_1724_; 
v_info_1717_ = lean_ctor_get(v_x_1715_, 0);
v_isSharedCheck_1724_ = !lean_is_exclusive(v_x_1715_);
if (v_isSharedCheck_1724_ == 0)
{
lean_object* v_unused_1725_; 
v_unused_1725_ = lean_ctor_get(v_x_1715_, 1);
lean_dec(v_unused_1725_);
v___x_1719_ = v_x_1715_;
v_isShared_1720_ = v_isSharedCheck_1724_;
goto v_resetjp_1718_;
}
else
{
lean_inc(v_info_1717_);
lean_dec(v_x_1715_);
v___x_1719_ = lean_box(0);
v_isShared_1720_ = v_isSharedCheck_1724_;
goto v_resetjp_1718_;
}
v_resetjp_1718_:
{
lean_object* v___x_1722_; 
if (v_isShared_1720_ == 0)
{
lean_ctor_set(v___x_1719_, 1, v_x_1716_);
v___x_1722_ = v___x_1719_;
goto v_reusejp_1721_;
}
else
{
lean_object* v_reuseFailAlloc_1723_; 
v_reuseFailAlloc_1723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1723_, 0, v_info_1717_);
lean_ctor_set(v_reuseFailAlloc_1723_, 1, v_x_1716_);
v___x_1722_ = v_reuseFailAlloc_1723_;
goto v_reusejp_1721_;
}
v_reusejp_1721_:
{
return v___x_1722_;
}
}
}
else
{
lean_object* v___x_1727_; uint8_t v_isShared_1728_; uint8_t v_isSharedCheck_1732_; 
v_isSharedCheck_1732_ = !lean_is_exclusive(v_x_1715_);
if (v_isSharedCheck_1732_ == 0)
{
lean_object* v_unused_1733_; 
v_unused_1733_ = lean_ctor_get(v_x_1715_, 0);
lean_dec(v_unused_1733_);
v___x_1727_ = v_x_1715_;
v_isShared_1728_ = v_isSharedCheck_1732_;
goto v_resetjp_1726_;
}
else
{
lean_dec(v_x_1715_);
v___x_1727_ = lean_box(0);
v_isShared_1728_ = v_isSharedCheck_1732_;
goto v_resetjp_1726_;
}
v_resetjp_1726_:
{
lean_object* v___x_1730_; 
if (v_isShared_1728_ == 0)
{
lean_ctor_set(v___x_1727_, 0, v_x_1716_);
v___x_1730_ = v___x_1727_;
goto v_reusejp_1729_;
}
else
{
lean_object* v_reuseFailAlloc_1731_; 
v_reuseFailAlloc_1731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1731_, 0, v_x_1716_);
v___x_1730_ = v_reuseFailAlloc_1731_;
goto v_reusejp_1729_;
}
v_reusejp_1729_:
{
return v___x_1730_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBody(lean_object* v_f_1734_, lean_object* v_x_1735_){
_start:
{
if (lean_ptr_tag(v_x_1735_) == 0)
{
lean_object* v_info_1736_; lean_object* v_b_1737_; lean_object* v___x_1739_; uint8_t v_isShared_1740_; uint8_t v_isSharedCheck_1745_; 
v_info_1736_ = lean_ctor_get(v_x_1735_, 0);
v_b_1737_ = lean_ctor_get(v_x_1735_, 1);
v_isSharedCheck_1745_ = !lean_is_exclusive(v_x_1735_);
if (v_isSharedCheck_1745_ == 0)
{
v___x_1739_ = v_x_1735_;
v_isShared_1740_ = v_isSharedCheck_1745_;
goto v_resetjp_1738_;
}
else
{
lean_inc(v_b_1737_);
lean_inc(v_info_1736_);
lean_dec(v_x_1735_);
v___x_1739_ = lean_box(0);
v_isShared_1740_ = v_isSharedCheck_1745_;
goto v_resetjp_1738_;
}
v_resetjp_1738_:
{
lean_object* v___x_1741_; lean_object* v___x_1743_; 
v___x_1741_ = lean_apply_1(v_f_1734_, v_b_1737_);
if (v_isShared_1740_ == 0)
{
lean_ctor_set(v___x_1739_, 1, v___x_1741_);
v___x_1743_ = v___x_1739_;
goto v_reusejp_1742_;
}
else
{
lean_object* v_reuseFailAlloc_1744_; 
v_reuseFailAlloc_1744_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1744_, 0, v_info_1736_);
lean_ctor_set(v_reuseFailAlloc_1744_, 1, v___x_1741_);
v___x_1743_ = v_reuseFailAlloc_1744_;
goto v_reusejp_1742_;
}
v_reusejp_1742_:
{
return v___x_1743_;
}
}
}
else
{
lean_object* v_b_1746_; lean_object* v___x_1748_; uint8_t v_isShared_1749_; uint8_t v_isSharedCheck_1754_; 
v_b_1746_ = lean_ctor_get(v_x_1735_, 0);
v_isSharedCheck_1754_ = !lean_is_exclusive(v_x_1735_);
if (v_isSharedCheck_1754_ == 0)
{
v___x_1748_ = v_x_1735_;
v_isShared_1749_ = v_isSharedCheck_1754_;
goto v_resetjp_1747_;
}
else
{
lean_inc(v_b_1746_);
lean_dec(v_x_1735_);
v___x_1748_ = lean_box(0);
v_isShared_1749_ = v_isSharedCheck_1754_;
goto v_resetjp_1747_;
}
v_resetjp_1747_:
{
lean_object* v___x_1750_; lean_object* v___x_1752_; 
v___x_1750_ = lean_apply_1(v_f_1734_, v_b_1746_);
if (v_isShared_1749_ == 0)
{
lean_ctor_set(v___x_1748_, 0, v___x_1750_);
v___x_1752_ = v___x_1748_;
goto v_reusejp_1751_;
}
else
{
lean_object* v_reuseFailAlloc_1753_; 
v_reuseFailAlloc_1753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1753_, 0, v___x_1750_);
v___x_1752_ = v_reuseFailAlloc_1753_;
goto v_reusejp_1751_;
}
v_reusejp_1751_:
{
return v___x_1752_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg___lam__0(lean_object* v_info_1755_, lean_object* v_b_1756_){
_start:
{
lean_object* v___x_1757_; 
v___x_1757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1757_, 0, v_info_1755_);
lean_ctor_set(v___x_1757_, 1, v_b_1756_);
return v___x_1757_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg___lam__1(lean_object* v_b_1758_){
_start:
{
lean_object* v___x_1759_; 
v___x_1759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1759_, 0, v_b_1758_);
return v___x_1759_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg(lean_object* v_inst_1761_, lean_object* v_f_1762_, lean_object* v_x_1763_){
_start:
{
lean_object* v_toApplicative_1764_; 
v_toApplicative_1764_ = lean_ctor_get(v_inst_1761_, 0);
lean_inc_ref(v_toApplicative_1764_);
lean_dec_ref(v_inst_1761_);
if (lean_ptr_tag(v_x_1763_) == 0)
{
lean_object* v_toFunctor_1765_; lean_object* v_info_1766_; lean_object* v_b_1767_; lean_object* v_map_1768_; lean_object* v___f_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; 
v_toFunctor_1765_ = lean_ctor_get(v_toApplicative_1764_, 0);
lean_inc_ref(v_toFunctor_1765_);
lean_dec_ref(v_toApplicative_1764_);
v_info_1766_ = lean_ctor_get(v_x_1763_, 0);
lean_inc_ref(v_info_1766_);
v_b_1767_ = lean_ctor_get(v_x_1763_, 1);
lean_inc(v_b_1767_);
lean_dec_ref_known(v_x_1763_, 2);
v_map_1768_ = lean_ctor_get(v_toFunctor_1765_, 0);
lean_inc(v_map_1768_);
lean_dec_ref(v_toFunctor_1765_);
v___f_1769_ = lean_alloc_closure((void*)(l_Lean_IR_Alt_modifyBodyM___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1769_, 0, v_info_1766_);
v___x_1770_ = lean_apply_1(v_f_1762_, v_b_1767_);
v___x_1771_ = lean_apply_4(v_map_1768_, lean_box(0), lean_box(0), v___f_1769_, v___x_1770_);
return v___x_1771_;
}
else
{
lean_object* v_toFunctor_1772_; lean_object* v_b_1773_; lean_object* v_map_1774_; lean_object* v___f_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; 
v_toFunctor_1772_ = lean_ctor_get(v_toApplicative_1764_, 0);
lean_inc_ref(v_toFunctor_1772_);
lean_dec_ref(v_toApplicative_1764_);
v_b_1773_ = lean_ctor_get(v_x_1763_, 0);
lean_inc(v_b_1773_);
lean_dec_ref_known(v_x_1763_, 1);
v_map_1774_ = lean_ctor_get(v_toFunctor_1772_, 0);
lean_inc(v_map_1774_);
lean_dec_ref(v_toFunctor_1772_);
v___f_1775_ = ((lean_object*)(l_Lean_IR_Alt_modifyBodyM___redArg___closed__0));
v___x_1776_ = lean_apply_1(v_f_1762_, v_b_1773_);
v___x_1777_ = lean_apply_4(v_map_1774_, lean_box(0), lean_box(0), v___f_1775_, v___x_1776_);
return v___x_1777_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM(lean_object* v_m_1778_, lean_object* v_inst_1779_, lean_object* v_f_1780_, lean_object* v_x_1781_){
_start:
{
lean_object* v_toApplicative_1782_; 
v_toApplicative_1782_ = lean_ctor_get(v_inst_1779_, 0);
lean_inc_ref(v_toApplicative_1782_);
lean_dec_ref(v_inst_1779_);
if (lean_ptr_tag(v_x_1781_) == 0)
{
lean_object* v_toFunctor_1783_; lean_object* v_info_1784_; lean_object* v_b_1785_; lean_object* v_map_1786_; lean_object* v___f_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; 
v_toFunctor_1783_ = lean_ctor_get(v_toApplicative_1782_, 0);
lean_inc_ref(v_toFunctor_1783_);
lean_dec_ref(v_toApplicative_1782_);
v_info_1784_ = lean_ctor_get(v_x_1781_, 0);
lean_inc_ref(v_info_1784_);
v_b_1785_ = lean_ctor_get(v_x_1781_, 1);
lean_inc(v_b_1785_);
lean_dec_ref_known(v_x_1781_, 2);
v_map_1786_ = lean_ctor_get(v_toFunctor_1783_, 0);
lean_inc(v_map_1786_);
lean_dec_ref(v_toFunctor_1783_);
v___f_1787_ = lean_alloc_closure((void*)(l_Lean_IR_Alt_modifyBodyM___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1787_, 0, v_info_1784_);
v___x_1788_ = lean_apply_1(v_f_1780_, v_b_1785_);
v___x_1789_ = lean_apply_4(v_map_1786_, lean_box(0), lean_box(0), v___f_1787_, v___x_1788_);
return v___x_1789_;
}
else
{
lean_object* v_toFunctor_1790_; lean_object* v_b_1791_; lean_object* v_map_1792_; lean_object* v___f_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; 
v_toFunctor_1790_ = lean_ctor_get(v_toApplicative_1782_, 0);
lean_inc_ref(v_toFunctor_1790_);
lean_dec_ref(v_toApplicative_1782_);
v_b_1791_ = lean_ctor_get(v_x_1781_, 0);
lean_inc(v_b_1791_);
lean_dec_ref_known(v_x_1781_, 1);
v_map_1792_ = lean_ctor_get(v_toFunctor_1790_, 0);
lean_inc(v_map_1792_);
lean_dec_ref(v_toFunctor_1790_);
v___f_1793_ = ((lean_object*)(l_Lean_IR_Alt_modifyBodyM___redArg___closed__0));
v___x_1794_ = lean_apply_1(v_f_1780_, v_b_1791_);
v___x_1795_ = lean_apply_4(v_map_1792_, lean_box(0), lean_box(0), v___f_1793_, v___x_1794_);
return v___x_1795_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Alt_isDefault(lean_object* v_x_1796_){
_start:
{
if (lean_ptr_tag(v_x_1796_) == 0)
{
uint8_t v___x_1797_; 
v___x_1797_ = 0;
return v___x_1797_;
}
else
{
uint8_t v___x_1798_; 
v___x_1798_ = 1;
return v___x_1798_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_isDefault___boxed(lean_object* v_x_1799_){
_start:
{
uint8_t v_res_1800_; lean_object* v_r_1801_; 
v_res_1800_ = l_Lean_IR_Alt_isDefault(v_x_1799_);
lean_dec_ref(v_x_1799_);
v_r_1801_ = lean_box(v_res_1800_);
return v_r_1801_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_push(lean_object* v_bs_1802_, lean_object* v_b_1803_){
_start:
{
lean_object* v___x_1804_; lean_object* v_b_1805_; lean_object* v___x_1806_; 
v___x_1804_ = lean_box(12);
v_b_1805_ = l_Lean_IR_FnBody_setBody(v_b_1803_, v___x_1804_);
v___x_1806_ = lean_array_push(v_bs_1802_, v_b_1805_);
return v___x_1806_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_flattenAux(lean_object* v_b_1807_, lean_object* v_r_1808_){
_start:
{
lean_object* v___y_1810_; uint8_t v___x_1813_; 
v___x_1813_ = l_Lean_IR_FnBody_isTerminal(v_b_1807_);
if (v___x_1813_ == 0)
{
switch(lean_obj_tag(v_b_1807_))
{
case 0:
{
lean_object* v_b_1814_; 
v_b_1814_ = lean_ctor_get(v_b_1807_, 3);
lean_inc(v_b_1814_);
v___y_1810_ = v_b_1814_;
goto v___jp_1809_;
}
case 1:
{
lean_object* v_b_1815_; 
v_b_1815_ = lean_ctor_get(v_b_1807_, 3);
lean_inc(v_b_1815_);
v___y_1810_ = v_b_1815_;
goto v___jp_1809_;
}
case 2:
{
lean_object* v_b_1816_; 
v_b_1816_ = lean_ctor_get(v_b_1807_, 3);
lean_inc(v_b_1816_);
v___y_1810_ = v_b_1816_;
goto v___jp_1809_;
}
case 4:
{
lean_object* v_b_1817_; 
v_b_1817_ = lean_ctor_get(v_b_1807_, 3);
lean_inc(v_b_1817_);
v___y_1810_ = v_b_1817_;
goto v___jp_1809_;
}
case 5:
{
lean_object* v_b_1818_; 
v_b_1818_ = lean_ctor_get(v_b_1807_, 5);
lean_inc(v_b_1818_);
v___y_1810_ = v_b_1818_;
goto v___jp_1809_;
}
case 3:
{
lean_object* v_b_1819_; 
v_b_1819_ = lean_ctor_get(v_b_1807_, 2);
lean_inc(v_b_1819_);
v___y_1810_ = v_b_1819_;
goto v___jp_1809_;
}
case 6:
{
lean_object* v_b_1820_; 
v_b_1820_ = lean_ctor_get(v_b_1807_, 2);
lean_inc(v_b_1820_);
v___y_1810_ = v_b_1820_;
goto v___jp_1809_;
}
case 7:
{
lean_object* v_b_1821_; 
v_b_1821_ = lean_ctor_get(v_b_1807_, 2);
lean_inc(v_b_1821_);
v___y_1810_ = v_b_1821_;
goto v___jp_1809_;
}
case 8:
{
lean_object* v_b_1822_; 
v_b_1822_ = lean_ctor_get(v_b_1807_, 1);
lean_inc(v_b_1822_);
v___y_1810_ = v_b_1822_;
goto v___jp_1809_;
}
default: 
{
lean_inc(v_b_1807_);
v___y_1810_ = v_b_1807_;
goto v___jp_1809_;
}
}
}
else
{
lean_object* v___x_1823_; 
v___x_1823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1823_, 0, v_r_1808_);
lean_ctor_set(v___x_1823_, 1, v_b_1807_);
return v___x_1823_;
}
v___jp_1809_:
{
lean_object* v___x_1811_; 
v___x_1811_ = l_Lean_IR_push(v_r_1808_, v_b_1807_);
v_b_1807_ = v___y_1810_;
v_r_1808_ = v___x_1811_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_flatten(lean_object* v_b_1826_){
_start:
{
lean_object* v___x_1827_; lean_object* v___x_1828_; 
v___x_1827_ = ((lean_object*)(l_Lean_IR_FnBody_flatten___closed__0));
v___x_1828_ = l_Lean_IR_flattenAux(v_b_1826_, v___x_1827_);
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_reshapeAux_spec__0(lean_object* v___x_1829_, lean_object* v_msg_1830_){
_start:
{
lean_object* v___x_1831_; 
v___x_1831_ = lean_panic_fn_borrowed(v___x_1829_, v_msg_1830_);
return v___x_1831_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_reshapeAux_spec__0___boxed(lean_object* v___x_1832_, lean_object* v_msg_1833_){
_start:
{
lean_object* v_res_1834_; 
v_res_1834_ = l_panic___at___00Lean_IR_reshapeAux_spec__0(v___x_1832_, v_msg_1833_);
lean_dec_ref(v___x_1832_);
return v_res_1834_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_reshapeAux(lean_object* v_a_1839_, lean_object* v_i_1840_, lean_object* v_b_1841_){
_start:
{
lean_object* v___x_1842_; uint8_t v___x_1843_; 
v___x_1842_ = lean_unsigned_to_nat(0u);
v___x_1843_ = lean_nat_dec_eq(v_i_1840_, v___x_1842_);
if (v___x_1843_ == 0)
{
lean_object* v___x_1844_; lean_object* v_i_1845_; lean_object* v_fst_1847_; lean_object* v_snd_1848_; lean_object* v___x_1851_; lean_object* v___x_1852_; uint8_t v___x_1853_; 
v___x_1844_ = lean_unsigned_to_nat(1u);
v_i_1845_ = lean_nat_sub(v_i_1840_, v___x_1844_);
lean_dec(v_i_1840_);
v___x_1851_ = ((lean_object*)(l_Lean_IR_instInhabitedFnBody_default__1));
v___x_1852_ = lean_array_get_size(v_a_1839_);
v___x_1853_ = lean_nat_dec_lt(v_i_1845_, v___x_1852_);
if (v___x_1853_ == 0)
{
lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v_fst_1866_; lean_object* v_snd_1867_; 
v___x_1854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1854_, 0, v___x_1851_);
lean_ctor_set(v___x_1854_, 1, v_a_1839_);
v___x_1855_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__0));
v___x_1856_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__1));
v___x_1857_ = lean_unsigned_to_nat(468u);
v___x_1858_ = lean_unsigned_to_nat(4u);
v___x_1859_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__2));
v___x_1860_ = l_Nat_reprFast(v_i_1845_);
v___x_1861_ = lean_string_append(v___x_1859_, v___x_1860_);
lean_dec_ref(v___x_1860_);
v___x_1862_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__3));
v___x_1863_ = lean_string_append(v___x_1861_, v___x_1862_);
v___x_1864_ = l_mkPanicMessageWithDecl(v___x_1855_, v___x_1856_, v___x_1857_, v___x_1858_, v___x_1863_);
lean_dec_ref(v___x_1863_);
v___x_1865_ = lean_panic_fn_borrowed(v___x_1854_, v___x_1864_);
lean_dec_ref_known(v___x_1854_, 2);
v_fst_1866_ = lean_ctor_get(v___x_1865_, 0);
lean_inc(v_fst_1866_);
v_snd_1867_ = lean_ctor_get(v___x_1865_, 1);
lean_inc(v_snd_1867_);
lean_dec(v___x_1865_);
v_fst_1847_ = v_fst_1866_;
v_snd_1848_ = v_snd_1867_;
goto v___jp_1846_;
}
else
{
lean_object* v_e_1868_; lean_object* v_xs_x27_1869_; 
v_e_1868_ = lean_array_fget(v_a_1839_, v_i_1845_);
v_xs_x27_1869_ = lean_array_fset(v_a_1839_, v_i_1845_, v___x_1851_);
v_fst_1847_ = v_e_1868_;
v_snd_1848_ = v_xs_x27_1869_;
goto v___jp_1846_;
}
v___jp_1846_:
{
lean_object* v_b_1849_; 
v_b_1849_ = l_Lean_IR_FnBody_setBody(v_fst_1847_, v_b_1841_);
v_a_1839_ = v_snd_1848_;
v_i_1840_ = v_i_1845_;
v_b_1841_ = v_b_1849_;
goto _start;
}
}
else
{
lean_dec(v_i_1840_);
lean_dec_ref(v_a_1839_);
return v_b_1841_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_reshape(lean_object* v_bs_1870_, lean_object* v_term_1871_){
_start:
{
lean_object* v___x_1872_; lean_object* v___x_1873_; 
v___x_1872_ = lean_array_get_size(v_bs_1870_);
v___x_1873_ = l_Lean_IR_reshapeAux(v_bs_1870_, v___x_1872_, v_term_1871_);
return v___x_1873_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPs___lam__0(lean_object* v_f_1874_, lean_object* v_x_1875_){
_start:
{
if (lean_obj_tag(v_x_1875_) == 1)
{
lean_object* v_j_1876_; lean_object* v_xs_1877_; lean_object* v_v_1878_; lean_object* v_b_1879_; lean_object* v___x_1881_; uint8_t v_isShared_1882_; uint8_t v_isSharedCheck_1887_; 
v_j_1876_ = lean_ctor_get(v_x_1875_, 0);
v_xs_1877_ = lean_ctor_get(v_x_1875_, 1);
v_v_1878_ = lean_ctor_get(v_x_1875_, 2);
v_b_1879_ = lean_ctor_get(v_x_1875_, 3);
v_isSharedCheck_1887_ = !lean_is_exclusive(v_x_1875_);
if (v_isSharedCheck_1887_ == 0)
{
v___x_1881_ = v_x_1875_;
v_isShared_1882_ = v_isSharedCheck_1887_;
goto v_resetjp_1880_;
}
else
{
lean_inc(v_b_1879_);
lean_inc(v_v_1878_);
lean_inc(v_xs_1877_);
lean_inc(v_j_1876_);
lean_dec(v_x_1875_);
v___x_1881_ = lean_box(0);
v_isShared_1882_ = v_isSharedCheck_1887_;
goto v_resetjp_1880_;
}
v_resetjp_1880_:
{
lean_object* v___x_1883_; lean_object* v___x_1885_; 
v___x_1883_ = lean_apply_1(v_f_1874_, v_v_1878_);
if (v_isShared_1882_ == 0)
{
lean_ctor_set(v___x_1881_, 2, v___x_1883_);
v___x_1885_ = v___x_1881_;
goto v_reusejp_1884_;
}
else
{
lean_object* v_reuseFailAlloc_1886_; 
v_reuseFailAlloc_1886_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1886_, 0, v_j_1876_);
lean_ctor_set(v_reuseFailAlloc_1886_, 1, v_xs_1877_);
lean_ctor_set(v_reuseFailAlloc_1886_, 2, v___x_1883_);
lean_ctor_set(v_reuseFailAlloc_1886_, 3, v_b_1879_);
v___x_1885_ = v_reuseFailAlloc_1886_;
goto v_reusejp_1884_;
}
v_reusejp_1884_:
{
return v___x_1885_;
}
}
}
else
{
lean_dec_ref(v_f_1874_);
return v_x_1875_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPs(lean_object* v_bs_1907_, lean_object* v_f_1908_){
_start:
{
lean_object* v___f_1909_; lean_object* v___x_1910_; size_t v_sz_1911_; size_t v___x_1912_; lean_object* v___x_1913_; 
v___f_1909_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPs___lam__0), 2, 1);
lean_closure_set(v___f_1909_, 0, v_f_1908_);
v___x_1910_ = ((lean_object*)(l_Lean_IR_modifyJPs___closed__9));
v_sz_1911_ = lean_array_size(v_bs_1907_);
v___x_1912_ = ((size_t)0ULL);
v___x_1913_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1910_, v___f_1909_, v_sz_1911_, v___x_1912_, v_bs_1907_);
return v___x_1913_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg___lam__0(lean_object* v_j_1914_, lean_object* v_xs_1915_, lean_object* v_b_1916_, lean_object* v_toPure_1917_, lean_object* v_____do__lift_1918_){
_start:
{
lean_object* v___x_1919_; lean_object* v___x_1920_; 
v___x_1919_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1919_, 0, v_j_1914_);
lean_ctor_set(v___x_1919_, 1, v_xs_1915_);
lean_ctor_set(v___x_1919_, 2, v_____do__lift_1918_);
lean_ctor_set(v___x_1919_, 3, v_b_1916_);
v___x_1920_ = lean_apply_2(v_toPure_1917_, lean_box(0), v___x_1919_);
return v___x_1920_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg___lam__1(lean_object* v_toPure_1921_, lean_object* v_f_1922_, lean_object* v_toBind_1923_, lean_object* v_b_1924_){
_start:
{
if (lean_obj_tag(v_b_1924_) == 1)
{
lean_object* v_j_1925_; lean_object* v_xs_1926_; lean_object* v_v_1927_; lean_object* v_b_1928_; lean_object* v___f_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; 
v_j_1925_ = lean_ctor_get(v_b_1924_, 0);
lean_inc(v_j_1925_);
v_xs_1926_ = lean_ctor_get(v_b_1924_, 1);
lean_inc_ref(v_xs_1926_);
v_v_1927_ = lean_ctor_get(v_b_1924_, 2);
lean_inc(v_v_1927_);
v_b_1928_ = lean_ctor_get(v_b_1924_, 3);
lean_inc(v_b_1928_);
lean_dec_ref_known(v_b_1924_, 4);
v___f_1929_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPsM___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1929_, 0, v_j_1925_);
lean_closure_set(v___f_1929_, 1, v_xs_1926_);
lean_closure_set(v___f_1929_, 2, v_b_1928_);
lean_closure_set(v___f_1929_, 3, v_toPure_1921_);
v___x_1930_ = lean_apply_1(v_f_1922_, v_v_1927_);
v___x_1931_ = lean_apply_4(v_toBind_1923_, lean_box(0), lean_box(0), v___x_1930_, v___f_1929_);
return v___x_1931_;
}
else
{
lean_object* v___x_1932_; 
lean_dec(v_toBind_1923_);
lean_dec(v_f_1922_);
v___x_1932_ = lean_apply_2(v_toPure_1921_, lean_box(0), v_b_1924_);
return v___x_1932_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg(lean_object* v_inst_1933_, lean_object* v_bs_1934_, lean_object* v_f_1935_){
_start:
{
lean_object* v_toApplicative_1936_; lean_object* v_toBind_1937_; lean_object* v_toPure_1938_; lean_object* v___f_1939_; size_t v_sz_1940_; size_t v___x_1941_; lean_object* v___x_1942_; 
v_toApplicative_1936_ = lean_ctor_get(v_inst_1933_, 0);
v_toBind_1937_ = lean_ctor_get(v_inst_1933_, 1);
v_toPure_1938_ = lean_ctor_get(v_toApplicative_1936_, 1);
lean_inc(v_toBind_1937_);
lean_inc(v_toPure_1938_);
v___f_1939_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPsM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1939_, 0, v_toPure_1938_);
lean_closure_set(v___f_1939_, 1, v_f_1935_);
lean_closure_set(v___f_1939_, 2, v_toBind_1937_);
v_sz_1940_ = lean_array_size(v_bs_1934_);
v___x_1941_ = ((size_t)0ULL);
v___x_1942_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1933_, v___f_1939_, v_sz_1940_, v___x_1941_, v_bs_1934_);
return v___x_1942_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM(lean_object* v_m_1943_, lean_object* v_inst_1944_, lean_object* v_bs_1945_, lean_object* v_f_1946_){
_start:
{
lean_object* v_toApplicative_1947_; lean_object* v_toBind_1948_; lean_object* v_toPure_1949_; lean_object* v___f_1950_; size_t v_sz_1951_; size_t v___x_1952_; lean_object* v___x_1953_; 
v_toApplicative_1947_ = lean_ctor_get(v_inst_1944_, 0);
v_toBind_1948_ = lean_ctor_get(v_inst_1944_, 1);
v_toPure_1949_ = lean_ctor_get(v_toApplicative_1947_, 1);
lean_inc(v_toBind_1948_);
lean_inc(v_toPure_1949_);
v___f_1950_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPsM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1950_, 0, v_toPure_1949_);
lean_closure_set(v___f_1950_, 1, v_f_1946_);
lean_closure_set(v___f_1950_, 2, v_toBind_1948_);
v_sz_1951_ = lean_array_size(v_bs_1945_);
v___x_1952_ = ((size_t)0ULL);
v___x_1953_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1944_, v___f_1950_, v_sz_1951_, v___x_1952_, v_bs_1945_);
return v___x_1953_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorIdx___impl(lean_object* v_x_1954_){
_start:
{
lean_object* v___x_1955_; 
v___x_1955_ = lean_obj_tag_nat(v_x_1954_);
return v___x_1955_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorIdx___impl___boxed(lean_object* v_x_1956_){
_start:
{
lean_object* v_res_1957_; 
v_res_1957_ = l_Lean_IR_Decl_ctorIdx___impl(v_x_1956_);
lean_dec_ref(v_x_1956_);
return v_res_1957_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim___redArg(lean_object* v_t_1958_, lean_object* v_k_1959_){
_start:
{
if (lean_ptr_tag(v_t_1958_) == 0)
{
lean_object* v_f_1960_; lean_object* v_xs_1961_; lean_object* v_type_1962_; lean_object* v_body_1963_; lean_object* v_info_1964_; lean_object* v___x_1965_; 
v_f_1960_ = lean_ctor_get(v_t_1958_, 0);
lean_inc(v_f_1960_);
v_xs_1961_ = lean_ctor_get(v_t_1958_, 1);
lean_inc_ref(v_xs_1961_);
v_type_1962_ = lean_ctor_get(v_t_1958_, 2);
lean_inc(v_type_1962_);
v_body_1963_ = lean_ctor_get(v_t_1958_, 3);
lean_inc(v_body_1963_);
v_info_1964_ = lean_ctor_get(v_t_1958_, 4);
lean_inc_ref(v_info_1964_);
lean_dec_ref_known(v_t_1958_, 5);
v___x_1965_ = lean_apply_5(v_k_1959_, v_f_1960_, v_xs_1961_, v_type_1962_, v_body_1963_, v_info_1964_);
return v___x_1965_;
}
else
{
lean_object* v_f_1966_; lean_object* v_xs_1967_; lean_object* v_type_1968_; lean_object* v_ext_1969_; lean_object* v___x_1970_; 
v_f_1966_ = lean_ctor_get(v_t_1958_, 0);
lean_inc(v_f_1966_);
v_xs_1967_ = lean_ctor_get(v_t_1958_, 1);
lean_inc_ref(v_xs_1967_);
v_type_1968_ = lean_ctor_get(v_t_1958_, 2);
lean_inc(v_type_1968_);
v_ext_1969_ = lean_ctor_get(v_t_1958_, 3);
lean_inc(v_ext_1969_);
lean_dec_ref_known(v_t_1958_, 4);
v___x_1970_ = lean_apply_4(v_k_1959_, v_f_1966_, v_xs_1967_, v_type_1968_, v_ext_1969_);
return v___x_1970_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim(lean_object* v_motive_1971_, lean_object* v_ctorIdx_1972_, lean_object* v_t_1973_, lean_object* v_h_1974_, lean_object* v_k_1975_){
_start:
{
lean_object* v___x_1976_; 
v___x_1976_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1973_, v_k_1975_);
return v___x_1976_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim___boxed(lean_object* v_motive_1977_, lean_object* v_ctorIdx_1978_, lean_object* v_t_1979_, lean_object* v_h_1980_, lean_object* v_k_1981_){
_start:
{
lean_object* v_res_1982_; 
v_res_1982_ = l_Lean_IR_Decl_ctorElim(v_motive_1977_, v_ctorIdx_1978_, v_t_1979_, v_h_1980_, v_k_1981_);
lean_dec(v_ctorIdx_1978_);
return v_res_1982_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_fdecl_elim___redArg(lean_object* v_t_1983_, lean_object* v_fdecl_1984_){
_start:
{
lean_object* v___x_1985_; 
v___x_1985_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1983_, v_fdecl_1984_);
return v___x_1985_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_fdecl_elim(lean_object* v_motive_1986_, lean_object* v_t_1987_, lean_object* v_h_1988_, lean_object* v_fdecl_1989_){
_start:
{
lean_object* v___x_1990_; 
v___x_1990_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1987_, v_fdecl_1989_);
return v___x_1990_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_extern_elim___redArg(lean_object* v_t_1991_, lean_object* v_extern_1992_){
_start:
{
lean_object* v___x_1993_; 
v___x_1993_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1991_, v_extern_1992_);
return v___x_1993_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_extern_elim(lean_object* v_motive_1994_, lean_object* v_t_1995_, lean_object* v_h_1996_, lean_object* v_extern_1997_){
_start:
{
lean_object* v___x_1998_; 
v___x_1998_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1995_, v_extern_1997_);
return v___x_1998_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_name(lean_object* v_x_2008_){
_start:
{
lean_object* v_f_2009_; 
v_f_2009_ = lean_ctor_get(v_x_2008_, 0);
lean_inc(v_f_2009_);
return v_f_2009_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_name___boxed(lean_object* v_x_2010_){
_start:
{
lean_object* v_res_2011_; 
v_res_2011_ = l_Lean_IR_Decl_name(v_x_2010_);
lean_dec_ref(v_x_2010_);
return v_res_2011_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_params(lean_object* v_x_2012_){
_start:
{
lean_object* v_xs_2013_; 
v_xs_2013_ = lean_ctor_get(v_x_2012_, 1);
lean_inc_ref(v_xs_2013_);
return v_xs_2013_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_params___boxed(lean_object* v_x_2014_){
_start:
{
lean_object* v_res_2015_; 
v_res_2015_ = l_Lean_IR_Decl_params(v_x_2014_);
lean_dec_ref(v_x_2014_);
return v_res_2015_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_resultType(lean_object* v_x_2016_){
_start:
{
lean_object* v_type_2017_; 
v_type_2017_ = lean_ctor_get(v_x_2016_, 2);
lean_inc(v_type_2017_);
return v_type_2017_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_resultType___boxed(lean_object* v_x_2018_){
_start:
{
lean_object* v_res_2019_; 
v_res_2019_ = l_Lean_IR_Decl_resultType(v_x_2018_);
lean_dec_ref(v_x_2018_);
return v_res_2019_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Decl_isExtern(lean_object* v_x_2020_){
_start:
{
if (lean_ptr_tag(v_x_2020_) == 1)
{
uint8_t v___x_2021_; 
v___x_2021_ = 1;
return v___x_2021_;
}
else
{
uint8_t v___x_2022_; 
v___x_2022_ = 0;
return v___x_2022_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_isExtern___boxed(lean_object* v_x_2023_){
_start:
{
uint8_t v_res_2024_; lean_object* v_r_2025_; 
v_res_2024_ = l_Lean_IR_Decl_isExtern(v_x_2023_);
lean_dec_ref(v_x_2023_);
v_r_2025_ = lean_box(v_res_2024_);
return v_r_2025_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_getInfo(lean_object* v_x_2029_){
_start:
{
if (lean_ptr_tag(v_x_2029_) == 0)
{
lean_object* v_info_2030_; 
v_info_2030_ = lean_ctor_get(v_x_2029_, 4);
lean_inc_ref(v_info_2030_);
return v_info_2030_;
}
else
{
lean_object* v___x_2031_; 
v___x_2031_ = ((lean_object*)(l_Lean_IR_Decl_getInfo___closed__0));
return v___x_2031_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_getInfo___boxed(lean_object* v_x_2032_){
_start:
{
lean_object* v_res_2033_; 
v_res_2033_ = l_Lean_IR_Decl_getInfo(v_x_2032_);
lean_dec_ref(v_x_2032_);
return v_res_2033_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_Decl_updateBody_x21_spec__0(lean_object* v_msg_2034_){
_start:
{
lean_object* v___x_2035_; lean_object* v___x_2036_; 
v___x_2035_ = ((lean_object*)(l_Lean_IR_instInhabitedDecl_default));
v___x_2036_ = lean_panic_fn_borrowed(v___x_2035_, v_msg_2034_);
return v___x_2036_;
}
}
static lean_object* _init_l_Lean_IR_Decl_updateBody_x21___closed__3(void){
_start:
{
lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; 
v___x_2040_ = ((lean_object*)(l_Lean_IR_Decl_updateBody_x21___closed__2));
v___x_2041_ = lean_unsigned_to_nat(9u);
v___x_2042_ = lean_unsigned_to_nat(387u);
v___x_2043_ = ((lean_object*)(l_Lean_IR_Decl_updateBody_x21___closed__1));
v___x_2044_ = ((lean_object*)(l_Lean_IR_Decl_updateBody_x21___closed__0));
v___x_2045_ = l_mkPanicMessageWithDecl(v___x_2044_, v___x_2043_, v___x_2042_, v___x_2041_, v___x_2040_);
return v___x_2045_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_updateBody_x21(lean_object* v_d_2046_, lean_object* v_bNew_2047_){
_start:
{
if (lean_ptr_tag(v_d_2046_) == 0)
{
lean_object* v_f_2048_; lean_object* v_xs_2049_; lean_object* v_type_2050_; lean_object* v_info_2051_; lean_object* v___x_2053_; uint8_t v_isShared_2054_; uint8_t v_isSharedCheck_2058_; 
v_f_2048_ = lean_ctor_get(v_d_2046_, 0);
v_xs_2049_ = lean_ctor_get(v_d_2046_, 1);
v_type_2050_ = lean_ctor_get(v_d_2046_, 2);
v_info_2051_ = lean_ctor_get(v_d_2046_, 4);
v_isSharedCheck_2058_ = !lean_is_exclusive(v_d_2046_);
if (v_isSharedCheck_2058_ == 0)
{
lean_object* v_unused_2059_; 
v_unused_2059_ = lean_ctor_get(v_d_2046_, 3);
lean_dec(v_unused_2059_);
v___x_2053_ = v_d_2046_;
v_isShared_2054_ = v_isSharedCheck_2058_;
goto v_resetjp_2052_;
}
else
{
lean_inc(v_info_2051_);
lean_inc(v_type_2050_);
lean_inc(v_xs_2049_);
lean_inc(v_f_2048_);
lean_dec(v_d_2046_);
v___x_2053_ = lean_box(0);
v_isShared_2054_ = v_isSharedCheck_2058_;
goto v_resetjp_2052_;
}
v_resetjp_2052_:
{
lean_object* v___x_2056_; 
if (v_isShared_2054_ == 0)
{
lean_ctor_set(v___x_2053_, 3, v_bNew_2047_);
v___x_2056_ = v___x_2053_;
goto v_reusejp_2055_;
}
else
{
lean_object* v_reuseFailAlloc_2057_; 
v_reuseFailAlloc_2057_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2057_, 0, v_f_2048_);
lean_ctor_set(v_reuseFailAlloc_2057_, 1, v_xs_2049_);
lean_ctor_set(v_reuseFailAlloc_2057_, 2, v_type_2050_);
lean_ctor_set(v_reuseFailAlloc_2057_, 3, v_bNew_2047_);
lean_ctor_set(v_reuseFailAlloc_2057_, 4, v_info_2051_);
v___x_2056_ = v_reuseFailAlloc_2057_;
goto v_reusejp_2055_;
}
v_reusejp_2055_:
{
return v___x_2056_;
}
}
}
else
{
lean_object* v___x_2060_; lean_object* v___x_2061_; 
lean_dec(v_bNew_2047_);
lean_dec_ref(v_d_2046_);
v___x_2060_ = lean_obj_once(&l_Lean_IR_Decl_updateBody_x21___closed__3, &l_Lean_IR_Decl_updateBody_x21___closed__3_once, _init_l_Lean_IR_Decl_updateBody_x21___closed__3);
v___x_2061_ = l_panic___at___00Lean_IR_Decl_updateBody_x21_spec__0(v___x_2060_);
return v___x_2061_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkDummyExternDecl(lean_object* v_f_2062_, lean_object* v_xs_2063_, lean_object* v_ty_2064_){
_start:
{
lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; 
v___x_2065_ = lean_box(12);
v___x_2066_ = ((lean_object*)(l_Lean_IR_Decl_getInfo___closed__0));
v___x_2067_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2067_, 0, v_f_2062_);
lean_ctor_set(v___x_2067_, 1, v_xs_2063_);
lean_ctor_set(v___x_2067_, 2, v_ty_2064_);
lean_ctor_set(v___x_2067_, 3, v___x_2065_);
lean_ctor_set(v___x_2067_, 4, v___x_2066_);
return v___x_2067_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(lean_object* v_k_2068_, lean_object* v_v_2069_, lean_object* v_t_2070_){
_start:
{
if (!lean_is_scalar(v_t_2070_))
{
lean_object* v_size_2071_; lean_object* v_k_2072_; lean_object* v_v_2073_; lean_object* v_l_2074_; lean_object* v_r_2075_; lean_object* v___x_2077_; uint8_t v_isShared_2078_; uint8_t v_isSharedCheck_2338_; 
v_size_2071_ = lean_ctor_get(v_t_2070_, 0);
v_k_2072_ = lean_ctor_get(v_t_2070_, 1);
v_v_2073_ = lean_ctor_get(v_t_2070_, 2);
v_l_2074_ = lean_ctor_get(v_t_2070_, 3);
v_r_2075_ = lean_ctor_get(v_t_2070_, 4);
v_isSharedCheck_2338_ = !lean_is_exclusive(v_t_2070_);
if (v_isSharedCheck_2338_ == 0)
{
v___x_2077_ = v_t_2070_;
v_isShared_2078_ = v_isSharedCheck_2338_;
goto v_resetjp_2076_;
}
else
{
lean_inc(v_r_2075_);
lean_inc(v_l_2074_);
lean_inc(v_v_2073_);
lean_inc(v_k_2072_);
lean_inc(v_size_2071_);
lean_dec(v_t_2070_);
v___x_2077_ = lean_box(0);
v_isShared_2078_ = v_isSharedCheck_2338_;
goto v_resetjp_2076_;
}
v_resetjp_2076_:
{
uint8_t v___x_2079_; 
v___x_2079_ = lean_nat_dec_lt(v_k_2068_, v_k_2072_);
if (v___x_2079_ == 0)
{
uint8_t v___x_2080_; 
v___x_2080_ = lean_nat_dec_eq(v_k_2068_, v_k_2072_);
if (v___x_2080_ == 0)
{
lean_object* v_impl_2081_; lean_object* v___x_2082_; 
lean_dec(v_size_2071_);
v_impl_2081_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_k_2068_, v_v_2069_, v_r_2075_);
v___x_2082_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_2074_))
{
lean_object* v_size_2083_; lean_object* v_size_2084_; lean_object* v_k_2085_; lean_object* v_v_2086_; lean_object* v_l_2087_; lean_object* v_r_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; uint8_t v___x_2091_; 
v_size_2083_ = lean_ctor_get(v_l_2074_, 0);
v_size_2084_ = lean_ctor_get(v_impl_2081_, 0);
v_k_2085_ = lean_ctor_get(v_impl_2081_, 1);
v_v_2086_ = lean_ctor_get(v_impl_2081_, 2);
v_l_2087_ = lean_ctor_get(v_impl_2081_, 3);
lean_inc(v_l_2087_);
v_r_2088_ = lean_ctor_get(v_impl_2081_, 4);
v___x_2089_ = lean_unsigned_to_nat(3u);
v___x_2090_ = lean_nat_mul(v___x_2089_, v_size_2083_);
v___x_2091_ = lean_nat_dec_lt(v___x_2090_, v_size_2084_);
lean_dec(v___x_2090_);
if (v___x_2091_ == 0)
{
lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2095_; 
lean_dec(v_l_2087_);
v___x_2092_ = lean_nat_add(v___x_2082_, v_size_2083_);
v___x_2093_ = lean_nat_add(v___x_2092_, v_size_2084_);
lean_dec(v___x_2092_);
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 4, v_impl_2081_);
lean_ctor_set(v___x_2077_, 0, v___x_2093_);
v___x_2095_ = v___x_2077_;
goto v_reusejp_2094_;
}
else
{
lean_object* v_reuseFailAlloc_2096_; 
v_reuseFailAlloc_2096_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2096_, 0, v___x_2093_);
lean_ctor_set(v_reuseFailAlloc_2096_, 1, v_k_2072_);
lean_ctor_set(v_reuseFailAlloc_2096_, 2, v_v_2073_);
lean_ctor_set(v_reuseFailAlloc_2096_, 3, v_l_2074_);
lean_ctor_set(v_reuseFailAlloc_2096_, 4, v_impl_2081_);
v___x_2095_ = v_reuseFailAlloc_2096_;
goto v_reusejp_2094_;
}
v_reusejp_2094_:
{
return v___x_2095_;
}
}
else
{
lean_object* v___x_2098_; uint8_t v_isShared_2099_; uint8_t v_isSharedCheck_2151_; 
lean_inc(v_r_2088_);
lean_inc(v_v_2086_);
lean_inc(v_k_2085_);
lean_inc(v_size_2084_);
v_isSharedCheck_2151_ = !lean_is_exclusive(v_impl_2081_);
if (v_isSharedCheck_2151_ == 0)
{
lean_object* v_unused_2152_; lean_object* v_unused_2153_; lean_object* v_unused_2154_; lean_object* v_unused_2155_; lean_object* v_unused_2156_; 
v_unused_2152_ = lean_ctor_get(v_impl_2081_, 4);
lean_dec(v_unused_2152_);
v_unused_2153_ = lean_ctor_get(v_impl_2081_, 3);
lean_dec(v_unused_2153_);
v_unused_2154_ = lean_ctor_get(v_impl_2081_, 2);
lean_dec(v_unused_2154_);
v_unused_2155_ = lean_ctor_get(v_impl_2081_, 1);
lean_dec(v_unused_2155_);
v_unused_2156_ = lean_ctor_get(v_impl_2081_, 0);
lean_dec(v_unused_2156_);
v___x_2098_ = v_impl_2081_;
v_isShared_2099_ = v_isSharedCheck_2151_;
goto v_resetjp_2097_;
}
else
{
lean_dec(v_impl_2081_);
v___x_2098_ = lean_box(0);
v_isShared_2099_ = v_isSharedCheck_2151_;
goto v_resetjp_2097_;
}
v_resetjp_2097_:
{
lean_object* v_size_2100_; lean_object* v_k_2101_; lean_object* v_v_2102_; lean_object* v_l_2103_; lean_object* v_r_2104_; lean_object* v_size_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; uint8_t v___x_2108_; 
v_size_2100_ = lean_ctor_get(v_l_2087_, 0);
v_k_2101_ = lean_ctor_get(v_l_2087_, 1);
v_v_2102_ = lean_ctor_get(v_l_2087_, 2);
v_l_2103_ = lean_ctor_get(v_l_2087_, 3);
v_r_2104_ = lean_ctor_get(v_l_2087_, 4);
v_size_2105_ = lean_ctor_get(v_r_2088_, 0);
v___x_2106_ = lean_unsigned_to_nat(2u);
v___x_2107_ = lean_nat_mul(v___x_2106_, v_size_2105_);
v___x_2108_ = lean_nat_dec_lt(v_size_2100_, v___x_2107_);
lean_dec(v___x_2107_);
if (v___x_2108_ == 0)
{
lean_object* v___x_2110_; uint8_t v_isShared_2111_; uint8_t v_isSharedCheck_2136_; 
lean_inc(v_r_2104_);
lean_inc(v_l_2103_);
lean_inc(v_v_2102_);
lean_inc(v_k_2101_);
v_isSharedCheck_2136_ = !lean_is_exclusive(v_l_2087_);
if (v_isSharedCheck_2136_ == 0)
{
lean_object* v_unused_2137_; lean_object* v_unused_2138_; lean_object* v_unused_2139_; lean_object* v_unused_2140_; lean_object* v_unused_2141_; 
v_unused_2137_ = lean_ctor_get(v_l_2087_, 4);
lean_dec(v_unused_2137_);
v_unused_2138_ = lean_ctor_get(v_l_2087_, 3);
lean_dec(v_unused_2138_);
v_unused_2139_ = lean_ctor_get(v_l_2087_, 2);
lean_dec(v_unused_2139_);
v_unused_2140_ = lean_ctor_get(v_l_2087_, 1);
lean_dec(v_unused_2140_);
v_unused_2141_ = lean_ctor_get(v_l_2087_, 0);
lean_dec(v_unused_2141_);
v___x_2110_ = v_l_2087_;
v_isShared_2111_ = v_isSharedCheck_2136_;
goto v_resetjp_2109_;
}
else
{
lean_dec(v_l_2087_);
v___x_2110_ = lean_box(0);
v_isShared_2111_ = v_isSharedCheck_2136_;
goto v_resetjp_2109_;
}
v_resetjp_2109_:
{
lean_object* v___x_2112_; lean_object* v___x_2113_; lean_object* v___y_2115_; lean_object* v___y_2116_; lean_object* v___y_2117_; lean_object* v___y_2126_; 
v___x_2112_ = lean_nat_add(v___x_2082_, v_size_2083_);
v___x_2113_ = lean_nat_add(v___x_2112_, v_size_2084_);
lean_dec(v_size_2084_);
if (!lean_is_scalar(v_l_2103_))
{
lean_object* v_size_2134_; 
v_size_2134_ = lean_ctor_get(v_l_2103_, 0);
lean_inc(v_size_2134_);
v___y_2126_ = v_size_2134_;
goto v___jp_2125_;
}
else
{
lean_object* v___x_2135_; 
v___x_2135_ = lean_unsigned_to_nat(0u);
v___y_2126_ = v___x_2135_;
goto v___jp_2125_;
}
v___jp_2114_:
{
lean_object* v___x_2118_; lean_object* v___x_2120_; 
v___x_2118_ = lean_nat_add(v___y_2116_, v___y_2117_);
lean_dec(v___y_2117_);
lean_dec(v___y_2116_);
if (v_isShared_2111_ == 0)
{
lean_ctor_set(v___x_2110_, 4, v_r_2088_);
lean_ctor_set(v___x_2110_, 3, v_r_2104_);
lean_ctor_set(v___x_2110_, 2, v_v_2086_);
lean_ctor_set(v___x_2110_, 1, v_k_2085_);
lean_ctor_set(v___x_2110_, 0, v___x_2118_);
v___x_2120_ = v___x_2110_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2124_; 
v_reuseFailAlloc_2124_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2124_, 0, v___x_2118_);
lean_ctor_set(v_reuseFailAlloc_2124_, 1, v_k_2085_);
lean_ctor_set(v_reuseFailAlloc_2124_, 2, v_v_2086_);
lean_ctor_set(v_reuseFailAlloc_2124_, 3, v_r_2104_);
lean_ctor_set(v_reuseFailAlloc_2124_, 4, v_r_2088_);
v___x_2120_ = v_reuseFailAlloc_2124_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
lean_object* v___x_2122_; 
if (v_isShared_2099_ == 0)
{
lean_ctor_set(v___x_2098_, 4, v___x_2120_);
lean_ctor_set(v___x_2098_, 3, v___y_2115_);
lean_ctor_set(v___x_2098_, 2, v_v_2102_);
lean_ctor_set(v___x_2098_, 1, v_k_2101_);
lean_ctor_set(v___x_2098_, 0, v___x_2113_);
v___x_2122_ = v___x_2098_;
goto v_reusejp_2121_;
}
else
{
lean_object* v_reuseFailAlloc_2123_; 
v_reuseFailAlloc_2123_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2123_, 0, v___x_2113_);
lean_ctor_set(v_reuseFailAlloc_2123_, 1, v_k_2101_);
lean_ctor_set(v_reuseFailAlloc_2123_, 2, v_v_2102_);
lean_ctor_set(v_reuseFailAlloc_2123_, 3, v___y_2115_);
lean_ctor_set(v_reuseFailAlloc_2123_, 4, v___x_2120_);
v___x_2122_ = v_reuseFailAlloc_2123_;
goto v_reusejp_2121_;
}
v_reusejp_2121_:
{
return v___x_2122_;
}
}
}
v___jp_2125_:
{
lean_object* v___x_2127_; lean_object* v___x_2129_; 
v___x_2127_ = lean_nat_add(v___x_2112_, v___y_2126_);
lean_dec(v___y_2126_);
lean_dec(v___x_2112_);
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 4, v_l_2103_);
lean_ctor_set(v___x_2077_, 0, v___x_2127_);
v___x_2129_ = v___x_2077_;
goto v_reusejp_2128_;
}
else
{
lean_object* v_reuseFailAlloc_2133_; 
v_reuseFailAlloc_2133_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2133_, 0, v___x_2127_);
lean_ctor_set(v_reuseFailAlloc_2133_, 1, v_k_2072_);
lean_ctor_set(v_reuseFailAlloc_2133_, 2, v_v_2073_);
lean_ctor_set(v_reuseFailAlloc_2133_, 3, v_l_2074_);
lean_ctor_set(v_reuseFailAlloc_2133_, 4, v_l_2103_);
v___x_2129_ = v_reuseFailAlloc_2133_;
goto v_reusejp_2128_;
}
v_reusejp_2128_:
{
lean_object* v___x_2130_; 
v___x_2130_ = lean_nat_add(v___x_2082_, v_size_2105_);
if (!lean_is_scalar(v_r_2104_))
{
lean_object* v_size_2131_; 
v_size_2131_ = lean_ctor_get(v_r_2104_, 0);
lean_inc(v_size_2131_);
v___y_2115_ = v___x_2129_;
v___y_2116_ = v___x_2130_;
v___y_2117_ = v_size_2131_;
goto v___jp_2114_;
}
else
{
lean_object* v___x_2132_; 
v___x_2132_ = lean_unsigned_to_nat(0u);
v___y_2115_ = v___x_2129_;
v___y_2116_ = v___x_2130_;
v___y_2117_ = v___x_2132_;
goto v___jp_2114_;
}
}
}
}
}
else
{
lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2146_; 
v___x_2142_ = lean_nat_add(v___x_2082_, v_size_2083_);
v___x_2143_ = lean_nat_add(v___x_2142_, v_size_2084_);
lean_dec(v_size_2084_);
v___x_2144_ = lean_nat_add(v___x_2142_, v_size_2100_);
lean_dec(v___x_2142_);
if (v_isShared_2099_ == 0)
{
lean_ctor_set(v___x_2098_, 4, v_l_2087_);
lean_ctor_set(v___x_2098_, 3, v_l_2074_);
lean_ctor_set(v___x_2098_, 2, v_v_2073_);
lean_ctor_set(v___x_2098_, 1, v_k_2072_);
lean_ctor_set(v___x_2098_, 0, v___x_2144_);
v___x_2146_ = v___x_2098_;
goto v_reusejp_2145_;
}
else
{
lean_object* v_reuseFailAlloc_2150_; 
v_reuseFailAlloc_2150_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2150_, 0, v___x_2144_);
lean_ctor_set(v_reuseFailAlloc_2150_, 1, v_k_2072_);
lean_ctor_set(v_reuseFailAlloc_2150_, 2, v_v_2073_);
lean_ctor_set(v_reuseFailAlloc_2150_, 3, v_l_2074_);
lean_ctor_set(v_reuseFailAlloc_2150_, 4, v_l_2087_);
v___x_2146_ = v_reuseFailAlloc_2150_;
goto v_reusejp_2145_;
}
v_reusejp_2145_:
{
lean_object* v___x_2148_; 
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 4, v_r_2088_);
lean_ctor_set(v___x_2077_, 3, v___x_2146_);
lean_ctor_set(v___x_2077_, 2, v_v_2086_);
lean_ctor_set(v___x_2077_, 1, v_k_2085_);
lean_ctor_set(v___x_2077_, 0, v___x_2143_);
v___x_2148_ = v___x_2077_;
goto v_reusejp_2147_;
}
else
{
lean_object* v_reuseFailAlloc_2149_; 
v_reuseFailAlloc_2149_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2149_, 0, v___x_2143_);
lean_ctor_set(v_reuseFailAlloc_2149_, 1, v_k_2085_);
lean_ctor_set(v_reuseFailAlloc_2149_, 2, v_v_2086_);
lean_ctor_set(v_reuseFailAlloc_2149_, 3, v___x_2146_);
lean_ctor_set(v_reuseFailAlloc_2149_, 4, v_r_2088_);
v___x_2148_ = v_reuseFailAlloc_2149_;
goto v_reusejp_2147_;
}
v_reusejp_2147_:
{
return v___x_2148_;
}
}
}
}
}
}
else
{
lean_object* v_l_2157_; 
v_l_2157_ = lean_ctor_get(v_impl_2081_, 3);
lean_inc(v_l_2157_);
if (!lean_is_scalar(v_l_2157_))
{
lean_object* v_r_2158_; lean_object* v_k_2159_; lean_object* v_v_2160_; lean_object* v___x_2162_; uint8_t v_isShared_2163_; uint8_t v_isSharedCheck_2183_; 
v_r_2158_ = lean_ctor_get(v_impl_2081_, 4);
v_k_2159_ = lean_ctor_get(v_impl_2081_, 1);
v_v_2160_ = lean_ctor_get(v_impl_2081_, 2);
v_isSharedCheck_2183_ = !lean_is_exclusive(v_impl_2081_);
if (v_isSharedCheck_2183_ == 0)
{
lean_object* v_unused_2184_; lean_object* v_unused_2185_; 
v_unused_2184_ = lean_ctor_get(v_impl_2081_, 3);
lean_dec(v_unused_2184_);
v_unused_2185_ = lean_ctor_get(v_impl_2081_, 0);
lean_dec(v_unused_2185_);
v___x_2162_ = v_impl_2081_;
v_isShared_2163_ = v_isSharedCheck_2183_;
goto v_resetjp_2161_;
}
else
{
lean_inc(v_r_2158_);
lean_inc(v_v_2160_);
lean_inc(v_k_2159_);
lean_dec(v_impl_2081_);
v___x_2162_ = lean_box(0);
v_isShared_2163_ = v_isSharedCheck_2183_;
goto v_resetjp_2161_;
}
v_resetjp_2161_:
{
lean_object* v_k_2164_; lean_object* v_v_2165_; lean_object* v___x_2167_; uint8_t v_isShared_2168_; uint8_t v_isSharedCheck_2179_; 
v_k_2164_ = lean_ctor_get(v_l_2157_, 1);
v_v_2165_ = lean_ctor_get(v_l_2157_, 2);
v_isSharedCheck_2179_ = !lean_is_exclusive(v_l_2157_);
if (v_isSharedCheck_2179_ == 0)
{
lean_object* v_unused_2180_; lean_object* v_unused_2181_; lean_object* v_unused_2182_; 
v_unused_2180_ = lean_ctor_get(v_l_2157_, 4);
lean_dec(v_unused_2180_);
v_unused_2181_ = lean_ctor_get(v_l_2157_, 3);
lean_dec(v_unused_2181_);
v_unused_2182_ = lean_ctor_get(v_l_2157_, 0);
lean_dec(v_unused_2182_);
v___x_2167_ = v_l_2157_;
v_isShared_2168_ = v_isSharedCheck_2179_;
goto v_resetjp_2166_;
}
else
{
lean_inc(v_v_2165_);
lean_inc(v_k_2164_);
lean_dec(v_l_2157_);
v___x_2167_ = lean_box(0);
v_isShared_2168_ = v_isSharedCheck_2179_;
goto v_resetjp_2166_;
}
v_resetjp_2166_:
{
lean_object* v___x_2169_; lean_object* v___x_2171_; 
v___x_2169_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2158_, 2);
if (v_isShared_2168_ == 0)
{
lean_ctor_set(v___x_2167_, 4, v_r_2158_);
lean_ctor_set(v___x_2167_, 3, v_r_2158_);
lean_ctor_set(v___x_2167_, 2, v_v_2073_);
lean_ctor_set(v___x_2167_, 1, v_k_2072_);
lean_ctor_set(v___x_2167_, 0, v___x_2082_);
v___x_2171_ = v___x_2167_;
goto v_reusejp_2170_;
}
else
{
lean_object* v_reuseFailAlloc_2178_; 
v_reuseFailAlloc_2178_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2178_, 0, v___x_2082_);
lean_ctor_set(v_reuseFailAlloc_2178_, 1, v_k_2072_);
lean_ctor_set(v_reuseFailAlloc_2178_, 2, v_v_2073_);
lean_ctor_set(v_reuseFailAlloc_2178_, 3, v_r_2158_);
lean_ctor_set(v_reuseFailAlloc_2178_, 4, v_r_2158_);
v___x_2171_ = v_reuseFailAlloc_2178_;
goto v_reusejp_2170_;
}
v_reusejp_2170_:
{
lean_object* v___x_2173_; 
lean_inc(v_r_2158_);
if (v_isShared_2163_ == 0)
{
lean_ctor_set(v___x_2162_, 3, v_r_2158_);
lean_ctor_set(v___x_2162_, 0, v___x_2082_);
v___x_2173_ = v___x_2162_;
goto v_reusejp_2172_;
}
else
{
lean_object* v_reuseFailAlloc_2177_; 
v_reuseFailAlloc_2177_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2177_, 0, v___x_2082_);
lean_ctor_set(v_reuseFailAlloc_2177_, 1, v_k_2159_);
lean_ctor_set(v_reuseFailAlloc_2177_, 2, v_v_2160_);
lean_ctor_set(v_reuseFailAlloc_2177_, 3, v_r_2158_);
lean_ctor_set(v_reuseFailAlloc_2177_, 4, v_r_2158_);
v___x_2173_ = v_reuseFailAlloc_2177_;
goto v_reusejp_2172_;
}
v_reusejp_2172_:
{
lean_object* v___x_2175_; 
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 4, v___x_2173_);
lean_ctor_set(v___x_2077_, 3, v___x_2171_);
lean_ctor_set(v___x_2077_, 2, v_v_2165_);
lean_ctor_set(v___x_2077_, 1, v_k_2164_);
lean_ctor_set(v___x_2077_, 0, v___x_2169_);
v___x_2175_ = v___x_2077_;
goto v_reusejp_2174_;
}
else
{
lean_object* v_reuseFailAlloc_2176_; 
v_reuseFailAlloc_2176_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2176_, 0, v___x_2169_);
lean_ctor_set(v_reuseFailAlloc_2176_, 1, v_k_2164_);
lean_ctor_set(v_reuseFailAlloc_2176_, 2, v_v_2165_);
lean_ctor_set(v_reuseFailAlloc_2176_, 3, v___x_2171_);
lean_ctor_set(v_reuseFailAlloc_2176_, 4, v___x_2173_);
v___x_2175_ = v_reuseFailAlloc_2176_;
goto v_reusejp_2174_;
}
v_reusejp_2174_:
{
return v___x_2175_;
}
}
}
}
}
}
else
{
lean_object* v_r_2186_; 
v_r_2186_ = lean_ctor_get(v_impl_2081_, 4);
lean_inc(v_r_2186_);
if (!lean_is_scalar(v_r_2186_))
{
lean_object* v_k_2187_; lean_object* v_v_2188_; lean_object* v___x_2190_; uint8_t v_isShared_2191_; uint8_t v_isSharedCheck_2199_; 
v_k_2187_ = lean_ctor_get(v_impl_2081_, 1);
v_v_2188_ = lean_ctor_get(v_impl_2081_, 2);
v_isSharedCheck_2199_ = !lean_is_exclusive(v_impl_2081_);
if (v_isSharedCheck_2199_ == 0)
{
lean_object* v_unused_2200_; lean_object* v_unused_2201_; lean_object* v_unused_2202_; 
v_unused_2200_ = lean_ctor_get(v_impl_2081_, 4);
lean_dec(v_unused_2200_);
v_unused_2201_ = lean_ctor_get(v_impl_2081_, 3);
lean_dec(v_unused_2201_);
v_unused_2202_ = lean_ctor_get(v_impl_2081_, 0);
lean_dec(v_unused_2202_);
v___x_2190_ = v_impl_2081_;
v_isShared_2191_ = v_isSharedCheck_2199_;
goto v_resetjp_2189_;
}
else
{
lean_inc(v_v_2188_);
lean_inc(v_k_2187_);
lean_dec(v_impl_2081_);
v___x_2190_ = lean_box(0);
v_isShared_2191_ = v_isSharedCheck_2199_;
goto v_resetjp_2189_;
}
v_resetjp_2189_:
{
lean_object* v___x_2192_; lean_object* v___x_2194_; 
v___x_2192_ = lean_unsigned_to_nat(3u);
if (v_isShared_2191_ == 0)
{
lean_ctor_set(v___x_2190_, 4, v_l_2157_);
lean_ctor_set(v___x_2190_, 2, v_v_2073_);
lean_ctor_set(v___x_2190_, 1, v_k_2072_);
lean_ctor_set(v___x_2190_, 0, v___x_2082_);
v___x_2194_ = v___x_2190_;
goto v_reusejp_2193_;
}
else
{
lean_object* v_reuseFailAlloc_2198_; 
v_reuseFailAlloc_2198_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2198_, 0, v___x_2082_);
lean_ctor_set(v_reuseFailAlloc_2198_, 1, v_k_2072_);
lean_ctor_set(v_reuseFailAlloc_2198_, 2, v_v_2073_);
lean_ctor_set(v_reuseFailAlloc_2198_, 3, v_l_2157_);
lean_ctor_set(v_reuseFailAlloc_2198_, 4, v_l_2157_);
v___x_2194_ = v_reuseFailAlloc_2198_;
goto v_reusejp_2193_;
}
v_reusejp_2193_:
{
lean_object* v___x_2196_; 
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 4, v_r_2186_);
lean_ctor_set(v___x_2077_, 3, v___x_2194_);
lean_ctor_set(v___x_2077_, 2, v_v_2188_);
lean_ctor_set(v___x_2077_, 1, v_k_2187_);
lean_ctor_set(v___x_2077_, 0, v___x_2192_);
v___x_2196_ = v___x_2077_;
goto v_reusejp_2195_;
}
else
{
lean_object* v_reuseFailAlloc_2197_; 
v_reuseFailAlloc_2197_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2197_, 0, v___x_2192_);
lean_ctor_set(v_reuseFailAlloc_2197_, 1, v_k_2187_);
lean_ctor_set(v_reuseFailAlloc_2197_, 2, v_v_2188_);
lean_ctor_set(v_reuseFailAlloc_2197_, 3, v___x_2194_);
lean_ctor_set(v_reuseFailAlloc_2197_, 4, v_r_2186_);
v___x_2196_ = v_reuseFailAlloc_2197_;
goto v_reusejp_2195_;
}
v_reusejp_2195_:
{
return v___x_2196_;
}
}
}
}
else
{
lean_object* v___x_2203_; lean_object* v___x_2205_; 
v___x_2203_ = lean_unsigned_to_nat(2u);
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 4, v_impl_2081_);
lean_ctor_set(v___x_2077_, 3, v_r_2186_);
lean_ctor_set(v___x_2077_, 0, v___x_2203_);
v___x_2205_ = v___x_2077_;
goto v_reusejp_2204_;
}
else
{
lean_object* v_reuseFailAlloc_2206_; 
v_reuseFailAlloc_2206_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2206_, 0, v___x_2203_);
lean_ctor_set(v_reuseFailAlloc_2206_, 1, v_k_2072_);
lean_ctor_set(v_reuseFailAlloc_2206_, 2, v_v_2073_);
lean_ctor_set(v_reuseFailAlloc_2206_, 3, v_r_2186_);
lean_ctor_set(v_reuseFailAlloc_2206_, 4, v_impl_2081_);
v___x_2205_ = v_reuseFailAlloc_2206_;
goto v_reusejp_2204_;
}
v_reusejp_2204_:
{
return v___x_2205_;
}
}
}
}
}
else
{
lean_object* v___x_2208_; 
lean_dec(v_v_2073_);
lean_dec(v_k_2072_);
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 2, v_v_2069_);
lean_ctor_set(v___x_2077_, 1, v_k_2068_);
v___x_2208_ = v___x_2077_;
goto v_reusejp_2207_;
}
else
{
lean_object* v_reuseFailAlloc_2209_; 
v_reuseFailAlloc_2209_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2209_, 0, v_size_2071_);
lean_ctor_set(v_reuseFailAlloc_2209_, 1, v_k_2068_);
lean_ctor_set(v_reuseFailAlloc_2209_, 2, v_v_2069_);
lean_ctor_set(v_reuseFailAlloc_2209_, 3, v_l_2074_);
lean_ctor_set(v_reuseFailAlloc_2209_, 4, v_r_2075_);
v___x_2208_ = v_reuseFailAlloc_2209_;
goto v_reusejp_2207_;
}
v_reusejp_2207_:
{
return v___x_2208_;
}
}
}
else
{
lean_object* v_impl_2210_; lean_object* v___x_2211_; 
lean_dec(v_size_2071_);
v_impl_2210_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_k_2068_, v_v_2069_, v_l_2074_);
v___x_2211_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_2075_))
{
lean_object* v_size_2212_; lean_object* v_size_2213_; lean_object* v_k_2214_; lean_object* v_v_2215_; lean_object* v_l_2216_; lean_object* v_r_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; uint8_t v___x_2220_; 
v_size_2212_ = lean_ctor_get(v_r_2075_, 0);
v_size_2213_ = lean_ctor_get(v_impl_2210_, 0);
v_k_2214_ = lean_ctor_get(v_impl_2210_, 1);
v_v_2215_ = lean_ctor_get(v_impl_2210_, 2);
v_l_2216_ = lean_ctor_get(v_impl_2210_, 3);
v_r_2217_ = lean_ctor_get(v_impl_2210_, 4);
lean_inc(v_r_2217_);
v___x_2218_ = lean_unsigned_to_nat(3u);
v___x_2219_ = lean_nat_mul(v___x_2218_, v_size_2212_);
v___x_2220_ = lean_nat_dec_lt(v___x_2219_, v_size_2213_);
lean_dec(v___x_2219_);
if (v___x_2220_ == 0)
{
lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2224_; 
lean_dec(v_r_2217_);
v___x_2221_ = lean_nat_add(v___x_2211_, v_size_2213_);
v___x_2222_ = lean_nat_add(v___x_2221_, v_size_2212_);
lean_dec(v___x_2221_);
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 3, v_impl_2210_);
lean_ctor_set(v___x_2077_, 0, v___x_2222_);
v___x_2224_ = v___x_2077_;
goto v_reusejp_2223_;
}
else
{
lean_object* v_reuseFailAlloc_2225_; 
v_reuseFailAlloc_2225_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2225_, 0, v___x_2222_);
lean_ctor_set(v_reuseFailAlloc_2225_, 1, v_k_2072_);
lean_ctor_set(v_reuseFailAlloc_2225_, 2, v_v_2073_);
lean_ctor_set(v_reuseFailAlloc_2225_, 3, v_impl_2210_);
lean_ctor_set(v_reuseFailAlloc_2225_, 4, v_r_2075_);
v___x_2224_ = v_reuseFailAlloc_2225_;
goto v_reusejp_2223_;
}
v_reusejp_2223_:
{
return v___x_2224_;
}
}
else
{
lean_object* v___x_2227_; uint8_t v_isShared_2228_; uint8_t v_isSharedCheck_2282_; 
lean_inc(v_l_2216_);
lean_inc(v_v_2215_);
lean_inc(v_k_2214_);
lean_inc(v_size_2213_);
v_isSharedCheck_2282_ = !lean_is_exclusive(v_impl_2210_);
if (v_isSharedCheck_2282_ == 0)
{
lean_object* v_unused_2283_; lean_object* v_unused_2284_; lean_object* v_unused_2285_; lean_object* v_unused_2286_; lean_object* v_unused_2287_; 
v_unused_2283_ = lean_ctor_get(v_impl_2210_, 4);
lean_dec(v_unused_2283_);
v_unused_2284_ = lean_ctor_get(v_impl_2210_, 3);
lean_dec(v_unused_2284_);
v_unused_2285_ = lean_ctor_get(v_impl_2210_, 2);
lean_dec(v_unused_2285_);
v_unused_2286_ = lean_ctor_get(v_impl_2210_, 1);
lean_dec(v_unused_2286_);
v_unused_2287_ = lean_ctor_get(v_impl_2210_, 0);
lean_dec(v_unused_2287_);
v___x_2227_ = v_impl_2210_;
v_isShared_2228_ = v_isSharedCheck_2282_;
goto v_resetjp_2226_;
}
else
{
lean_dec(v_impl_2210_);
v___x_2227_ = lean_box(0);
v_isShared_2228_ = v_isSharedCheck_2282_;
goto v_resetjp_2226_;
}
v_resetjp_2226_:
{
lean_object* v_size_2229_; lean_object* v_size_2230_; lean_object* v_k_2231_; lean_object* v_v_2232_; lean_object* v_l_2233_; lean_object* v_r_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; uint8_t v___x_2237_; 
v_size_2229_ = lean_ctor_get(v_l_2216_, 0);
v_size_2230_ = lean_ctor_get(v_r_2217_, 0);
v_k_2231_ = lean_ctor_get(v_r_2217_, 1);
v_v_2232_ = lean_ctor_get(v_r_2217_, 2);
v_l_2233_ = lean_ctor_get(v_r_2217_, 3);
v_r_2234_ = lean_ctor_get(v_r_2217_, 4);
v___x_2235_ = lean_unsigned_to_nat(2u);
v___x_2236_ = lean_nat_mul(v___x_2235_, v_size_2229_);
v___x_2237_ = lean_nat_dec_lt(v_size_2230_, v___x_2236_);
lean_dec(v___x_2236_);
if (v___x_2237_ == 0)
{
lean_object* v___x_2239_; uint8_t v_isShared_2240_; uint8_t v_isSharedCheck_2266_; 
lean_inc(v_r_2234_);
lean_inc(v_l_2233_);
lean_inc(v_v_2232_);
lean_inc(v_k_2231_);
v_isSharedCheck_2266_ = !lean_is_exclusive(v_r_2217_);
if (v_isSharedCheck_2266_ == 0)
{
lean_object* v_unused_2267_; lean_object* v_unused_2268_; lean_object* v_unused_2269_; lean_object* v_unused_2270_; lean_object* v_unused_2271_; 
v_unused_2267_ = lean_ctor_get(v_r_2217_, 4);
lean_dec(v_unused_2267_);
v_unused_2268_ = lean_ctor_get(v_r_2217_, 3);
lean_dec(v_unused_2268_);
v_unused_2269_ = lean_ctor_get(v_r_2217_, 2);
lean_dec(v_unused_2269_);
v_unused_2270_ = lean_ctor_get(v_r_2217_, 1);
lean_dec(v_unused_2270_);
v_unused_2271_ = lean_ctor_get(v_r_2217_, 0);
lean_dec(v_unused_2271_);
v___x_2239_ = v_r_2217_;
v_isShared_2240_ = v_isSharedCheck_2266_;
goto v_resetjp_2238_;
}
else
{
lean_dec(v_r_2217_);
v___x_2239_ = lean_box(0);
v_isShared_2240_ = v_isSharedCheck_2266_;
goto v_resetjp_2238_;
}
v_resetjp_2238_:
{
lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___y_2244_; lean_object* v___y_2245_; lean_object* v___y_2246_; lean_object* v___x_2254_; lean_object* v___y_2256_; 
v___x_2241_ = lean_nat_add(v___x_2211_, v_size_2213_);
lean_dec(v_size_2213_);
v___x_2242_ = lean_nat_add(v___x_2241_, v_size_2212_);
lean_dec(v___x_2241_);
v___x_2254_ = lean_nat_add(v___x_2211_, v_size_2229_);
if (!lean_is_scalar(v_l_2233_))
{
lean_object* v_size_2264_; 
v_size_2264_ = lean_ctor_get(v_l_2233_, 0);
lean_inc(v_size_2264_);
v___y_2256_ = v_size_2264_;
goto v___jp_2255_;
}
else
{
lean_object* v___x_2265_; 
v___x_2265_ = lean_unsigned_to_nat(0u);
v___y_2256_ = v___x_2265_;
goto v___jp_2255_;
}
v___jp_2243_:
{
lean_object* v___x_2247_; lean_object* v___x_2249_; 
v___x_2247_ = lean_nat_add(v___y_2244_, v___y_2246_);
lean_dec(v___y_2246_);
lean_dec(v___y_2244_);
if (v_isShared_2240_ == 0)
{
lean_ctor_set(v___x_2239_, 4, v_r_2075_);
lean_ctor_set(v___x_2239_, 3, v_r_2234_);
lean_ctor_set(v___x_2239_, 2, v_v_2073_);
lean_ctor_set(v___x_2239_, 1, v_k_2072_);
lean_ctor_set(v___x_2239_, 0, v___x_2247_);
v___x_2249_ = v___x_2239_;
goto v_reusejp_2248_;
}
else
{
lean_object* v_reuseFailAlloc_2253_; 
v_reuseFailAlloc_2253_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2253_, 0, v___x_2247_);
lean_ctor_set(v_reuseFailAlloc_2253_, 1, v_k_2072_);
lean_ctor_set(v_reuseFailAlloc_2253_, 2, v_v_2073_);
lean_ctor_set(v_reuseFailAlloc_2253_, 3, v_r_2234_);
lean_ctor_set(v_reuseFailAlloc_2253_, 4, v_r_2075_);
v___x_2249_ = v_reuseFailAlloc_2253_;
goto v_reusejp_2248_;
}
v_reusejp_2248_:
{
lean_object* v___x_2251_; 
if (v_isShared_2228_ == 0)
{
lean_ctor_set(v___x_2227_, 4, v___x_2249_);
lean_ctor_set(v___x_2227_, 3, v___y_2245_);
lean_ctor_set(v___x_2227_, 2, v_v_2232_);
lean_ctor_set(v___x_2227_, 1, v_k_2231_);
lean_ctor_set(v___x_2227_, 0, v___x_2242_);
v___x_2251_ = v___x_2227_;
goto v_reusejp_2250_;
}
else
{
lean_object* v_reuseFailAlloc_2252_; 
v_reuseFailAlloc_2252_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2252_, 0, v___x_2242_);
lean_ctor_set(v_reuseFailAlloc_2252_, 1, v_k_2231_);
lean_ctor_set(v_reuseFailAlloc_2252_, 2, v_v_2232_);
lean_ctor_set(v_reuseFailAlloc_2252_, 3, v___y_2245_);
lean_ctor_set(v_reuseFailAlloc_2252_, 4, v___x_2249_);
v___x_2251_ = v_reuseFailAlloc_2252_;
goto v_reusejp_2250_;
}
v_reusejp_2250_:
{
return v___x_2251_;
}
}
}
v___jp_2255_:
{
lean_object* v___x_2257_; lean_object* v___x_2259_; 
v___x_2257_ = lean_nat_add(v___x_2254_, v___y_2256_);
lean_dec(v___y_2256_);
lean_dec(v___x_2254_);
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 4, v_l_2233_);
lean_ctor_set(v___x_2077_, 3, v_l_2216_);
lean_ctor_set(v___x_2077_, 2, v_v_2215_);
lean_ctor_set(v___x_2077_, 1, v_k_2214_);
lean_ctor_set(v___x_2077_, 0, v___x_2257_);
v___x_2259_ = v___x_2077_;
goto v_reusejp_2258_;
}
else
{
lean_object* v_reuseFailAlloc_2263_; 
v_reuseFailAlloc_2263_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2263_, 0, v___x_2257_);
lean_ctor_set(v_reuseFailAlloc_2263_, 1, v_k_2214_);
lean_ctor_set(v_reuseFailAlloc_2263_, 2, v_v_2215_);
lean_ctor_set(v_reuseFailAlloc_2263_, 3, v_l_2216_);
lean_ctor_set(v_reuseFailAlloc_2263_, 4, v_l_2233_);
v___x_2259_ = v_reuseFailAlloc_2263_;
goto v_reusejp_2258_;
}
v_reusejp_2258_:
{
lean_object* v___x_2260_; 
v___x_2260_ = lean_nat_add(v___x_2211_, v_size_2212_);
if (!lean_is_scalar(v_r_2234_))
{
lean_object* v_size_2261_; 
v_size_2261_ = lean_ctor_get(v_r_2234_, 0);
lean_inc(v_size_2261_);
v___y_2244_ = v___x_2260_;
v___y_2245_ = v___x_2259_;
v___y_2246_ = v_size_2261_;
goto v___jp_2243_;
}
else
{
lean_object* v___x_2262_; 
v___x_2262_ = lean_unsigned_to_nat(0u);
v___y_2244_ = v___x_2260_;
v___y_2245_ = v___x_2259_;
v___y_2246_ = v___x_2262_;
goto v___jp_2243_;
}
}
}
}
}
else
{
lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2277_; 
v___x_2272_ = lean_nat_add(v___x_2211_, v_size_2213_);
lean_dec(v_size_2213_);
v___x_2273_ = lean_nat_add(v___x_2272_, v_size_2212_);
lean_dec(v___x_2272_);
v___x_2274_ = lean_nat_add(v___x_2211_, v_size_2212_);
v___x_2275_ = lean_nat_add(v___x_2274_, v_size_2230_);
lean_dec(v___x_2274_);
if (v_isShared_2228_ == 0)
{
lean_ctor_set(v___x_2227_, 4, v_r_2075_);
lean_ctor_set(v___x_2227_, 3, v_r_2217_);
lean_ctor_set(v___x_2227_, 2, v_v_2073_);
lean_ctor_set(v___x_2227_, 1, v_k_2072_);
lean_ctor_set(v___x_2227_, 0, v___x_2275_);
v___x_2277_ = v___x_2227_;
goto v_reusejp_2276_;
}
else
{
lean_object* v_reuseFailAlloc_2281_; 
v_reuseFailAlloc_2281_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2281_, 0, v___x_2275_);
lean_ctor_set(v_reuseFailAlloc_2281_, 1, v_k_2072_);
lean_ctor_set(v_reuseFailAlloc_2281_, 2, v_v_2073_);
lean_ctor_set(v_reuseFailAlloc_2281_, 3, v_r_2217_);
lean_ctor_set(v_reuseFailAlloc_2281_, 4, v_r_2075_);
v___x_2277_ = v_reuseFailAlloc_2281_;
goto v_reusejp_2276_;
}
v_reusejp_2276_:
{
lean_object* v___x_2279_; 
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 4, v___x_2277_);
lean_ctor_set(v___x_2077_, 3, v_l_2216_);
lean_ctor_set(v___x_2077_, 2, v_v_2215_);
lean_ctor_set(v___x_2077_, 1, v_k_2214_);
lean_ctor_set(v___x_2077_, 0, v___x_2273_);
v___x_2279_ = v___x_2077_;
goto v_reusejp_2278_;
}
else
{
lean_object* v_reuseFailAlloc_2280_; 
v_reuseFailAlloc_2280_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2280_, 0, v___x_2273_);
lean_ctor_set(v_reuseFailAlloc_2280_, 1, v_k_2214_);
lean_ctor_set(v_reuseFailAlloc_2280_, 2, v_v_2215_);
lean_ctor_set(v_reuseFailAlloc_2280_, 3, v_l_2216_);
lean_ctor_set(v_reuseFailAlloc_2280_, 4, v___x_2277_);
v___x_2279_ = v_reuseFailAlloc_2280_;
goto v_reusejp_2278_;
}
v_reusejp_2278_:
{
return v___x_2279_;
}
}
}
}
}
}
else
{
lean_object* v_l_2288_; 
v_l_2288_ = lean_ctor_get(v_impl_2210_, 3);
if (!lean_is_scalar(v_l_2288_))
{
lean_object* v_r_2289_; lean_object* v_k_2290_; lean_object* v_v_2291_; lean_object* v___x_2293_; uint8_t v_isShared_2294_; uint8_t v_isSharedCheck_2302_; 
lean_inc_ref(v_l_2288_);
v_r_2289_ = lean_ctor_get(v_impl_2210_, 4);
v_k_2290_ = lean_ctor_get(v_impl_2210_, 1);
v_v_2291_ = lean_ctor_get(v_impl_2210_, 2);
v_isSharedCheck_2302_ = !lean_is_exclusive(v_impl_2210_);
if (v_isSharedCheck_2302_ == 0)
{
lean_object* v_unused_2303_; lean_object* v_unused_2304_; 
v_unused_2303_ = lean_ctor_get(v_impl_2210_, 3);
lean_dec(v_unused_2303_);
v_unused_2304_ = lean_ctor_get(v_impl_2210_, 0);
lean_dec(v_unused_2304_);
v___x_2293_ = v_impl_2210_;
v_isShared_2294_ = v_isSharedCheck_2302_;
goto v_resetjp_2292_;
}
else
{
lean_inc(v_r_2289_);
lean_inc(v_v_2291_);
lean_inc(v_k_2290_);
lean_dec(v_impl_2210_);
v___x_2293_ = lean_box(0);
v_isShared_2294_ = v_isSharedCheck_2302_;
goto v_resetjp_2292_;
}
v_resetjp_2292_:
{
lean_object* v___x_2295_; lean_object* v___x_2297_; 
v___x_2295_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2289_);
if (v_isShared_2294_ == 0)
{
lean_ctor_set(v___x_2293_, 3, v_r_2289_);
lean_ctor_set(v___x_2293_, 2, v_v_2073_);
lean_ctor_set(v___x_2293_, 1, v_k_2072_);
lean_ctor_set(v___x_2293_, 0, v___x_2211_);
v___x_2297_ = v___x_2293_;
goto v_reusejp_2296_;
}
else
{
lean_object* v_reuseFailAlloc_2301_; 
v_reuseFailAlloc_2301_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2301_, 0, v___x_2211_);
lean_ctor_set(v_reuseFailAlloc_2301_, 1, v_k_2072_);
lean_ctor_set(v_reuseFailAlloc_2301_, 2, v_v_2073_);
lean_ctor_set(v_reuseFailAlloc_2301_, 3, v_r_2289_);
lean_ctor_set(v_reuseFailAlloc_2301_, 4, v_r_2289_);
v___x_2297_ = v_reuseFailAlloc_2301_;
goto v_reusejp_2296_;
}
v_reusejp_2296_:
{
lean_object* v___x_2299_; 
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 4, v___x_2297_);
lean_ctor_set(v___x_2077_, 3, v_l_2288_);
lean_ctor_set(v___x_2077_, 2, v_v_2291_);
lean_ctor_set(v___x_2077_, 1, v_k_2290_);
lean_ctor_set(v___x_2077_, 0, v___x_2295_);
v___x_2299_ = v___x_2077_;
goto v_reusejp_2298_;
}
else
{
lean_object* v_reuseFailAlloc_2300_; 
v_reuseFailAlloc_2300_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2300_, 0, v___x_2295_);
lean_ctor_set(v_reuseFailAlloc_2300_, 1, v_k_2290_);
lean_ctor_set(v_reuseFailAlloc_2300_, 2, v_v_2291_);
lean_ctor_set(v_reuseFailAlloc_2300_, 3, v_l_2288_);
lean_ctor_set(v_reuseFailAlloc_2300_, 4, v___x_2297_);
v___x_2299_ = v_reuseFailAlloc_2300_;
goto v_reusejp_2298_;
}
v_reusejp_2298_:
{
return v___x_2299_;
}
}
}
}
else
{
lean_object* v_r_2305_; 
v_r_2305_ = lean_ctor_get(v_impl_2210_, 4);
lean_inc(v_r_2305_);
if (!lean_is_scalar(v_r_2305_))
{
lean_object* v_k_2306_; lean_object* v_v_2307_; lean_object* v___x_2309_; uint8_t v_isShared_2310_; uint8_t v_isSharedCheck_2330_; 
lean_inc(v_l_2288_);
v_k_2306_ = lean_ctor_get(v_impl_2210_, 1);
v_v_2307_ = lean_ctor_get(v_impl_2210_, 2);
v_isSharedCheck_2330_ = !lean_is_exclusive(v_impl_2210_);
if (v_isSharedCheck_2330_ == 0)
{
lean_object* v_unused_2331_; lean_object* v_unused_2332_; lean_object* v_unused_2333_; 
v_unused_2331_ = lean_ctor_get(v_impl_2210_, 4);
lean_dec(v_unused_2331_);
v_unused_2332_ = lean_ctor_get(v_impl_2210_, 3);
lean_dec(v_unused_2332_);
v_unused_2333_ = lean_ctor_get(v_impl_2210_, 0);
lean_dec(v_unused_2333_);
v___x_2309_ = v_impl_2210_;
v_isShared_2310_ = v_isSharedCheck_2330_;
goto v_resetjp_2308_;
}
else
{
lean_inc(v_v_2307_);
lean_inc(v_k_2306_);
lean_dec(v_impl_2210_);
v___x_2309_ = lean_box(0);
v_isShared_2310_ = v_isSharedCheck_2330_;
goto v_resetjp_2308_;
}
v_resetjp_2308_:
{
lean_object* v_k_2311_; lean_object* v_v_2312_; lean_object* v___x_2314_; uint8_t v_isShared_2315_; uint8_t v_isSharedCheck_2326_; 
v_k_2311_ = lean_ctor_get(v_r_2305_, 1);
v_v_2312_ = lean_ctor_get(v_r_2305_, 2);
v_isSharedCheck_2326_ = !lean_is_exclusive(v_r_2305_);
if (v_isSharedCheck_2326_ == 0)
{
lean_object* v_unused_2327_; lean_object* v_unused_2328_; lean_object* v_unused_2329_; 
v_unused_2327_ = lean_ctor_get(v_r_2305_, 4);
lean_dec(v_unused_2327_);
v_unused_2328_ = lean_ctor_get(v_r_2305_, 3);
lean_dec(v_unused_2328_);
v_unused_2329_ = lean_ctor_get(v_r_2305_, 0);
lean_dec(v_unused_2329_);
v___x_2314_ = v_r_2305_;
v_isShared_2315_ = v_isSharedCheck_2326_;
goto v_resetjp_2313_;
}
else
{
lean_inc(v_v_2312_);
lean_inc(v_k_2311_);
lean_dec(v_r_2305_);
v___x_2314_ = lean_box(0);
v_isShared_2315_ = v_isSharedCheck_2326_;
goto v_resetjp_2313_;
}
v_resetjp_2313_:
{
lean_object* v___x_2316_; lean_object* v___x_2318_; 
v___x_2316_ = lean_unsigned_to_nat(3u);
if (v_isShared_2315_ == 0)
{
lean_ctor_set(v___x_2314_, 4, v_l_2288_);
lean_ctor_set(v___x_2314_, 3, v_l_2288_);
lean_ctor_set(v___x_2314_, 2, v_v_2307_);
lean_ctor_set(v___x_2314_, 1, v_k_2306_);
lean_ctor_set(v___x_2314_, 0, v___x_2211_);
v___x_2318_ = v___x_2314_;
goto v_reusejp_2317_;
}
else
{
lean_object* v_reuseFailAlloc_2325_; 
v_reuseFailAlloc_2325_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2325_, 0, v___x_2211_);
lean_ctor_set(v_reuseFailAlloc_2325_, 1, v_k_2306_);
lean_ctor_set(v_reuseFailAlloc_2325_, 2, v_v_2307_);
lean_ctor_set(v_reuseFailAlloc_2325_, 3, v_l_2288_);
lean_ctor_set(v_reuseFailAlloc_2325_, 4, v_l_2288_);
v___x_2318_ = v_reuseFailAlloc_2325_;
goto v_reusejp_2317_;
}
v_reusejp_2317_:
{
lean_object* v___x_2320_; 
if (v_isShared_2310_ == 0)
{
lean_ctor_set(v___x_2309_, 4, v_l_2288_);
lean_ctor_set(v___x_2309_, 2, v_v_2073_);
lean_ctor_set(v___x_2309_, 1, v_k_2072_);
lean_ctor_set(v___x_2309_, 0, v___x_2211_);
v___x_2320_ = v___x_2309_;
goto v_reusejp_2319_;
}
else
{
lean_object* v_reuseFailAlloc_2324_; 
v_reuseFailAlloc_2324_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2324_, 0, v___x_2211_);
lean_ctor_set(v_reuseFailAlloc_2324_, 1, v_k_2072_);
lean_ctor_set(v_reuseFailAlloc_2324_, 2, v_v_2073_);
lean_ctor_set(v_reuseFailAlloc_2324_, 3, v_l_2288_);
lean_ctor_set(v_reuseFailAlloc_2324_, 4, v_l_2288_);
v___x_2320_ = v_reuseFailAlloc_2324_;
goto v_reusejp_2319_;
}
v_reusejp_2319_:
{
lean_object* v___x_2322_; 
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 4, v___x_2320_);
lean_ctor_set(v___x_2077_, 3, v___x_2318_);
lean_ctor_set(v___x_2077_, 2, v_v_2312_);
lean_ctor_set(v___x_2077_, 1, v_k_2311_);
lean_ctor_set(v___x_2077_, 0, v___x_2316_);
v___x_2322_ = v___x_2077_;
goto v_reusejp_2321_;
}
else
{
lean_object* v_reuseFailAlloc_2323_; 
v_reuseFailAlloc_2323_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2323_, 0, v___x_2316_);
lean_ctor_set(v_reuseFailAlloc_2323_, 1, v_k_2311_);
lean_ctor_set(v_reuseFailAlloc_2323_, 2, v_v_2312_);
lean_ctor_set(v_reuseFailAlloc_2323_, 3, v___x_2318_);
lean_ctor_set(v_reuseFailAlloc_2323_, 4, v___x_2320_);
v___x_2322_ = v_reuseFailAlloc_2323_;
goto v_reusejp_2321_;
}
v_reusejp_2321_:
{
return v___x_2322_;
}
}
}
}
}
}
else
{
lean_object* v___x_2334_; lean_object* v___x_2336_; 
v___x_2334_ = lean_unsigned_to_nat(2u);
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 4, v_r_2305_);
lean_ctor_set(v___x_2077_, 3, v_impl_2210_);
lean_ctor_set(v___x_2077_, 0, v___x_2334_);
v___x_2336_ = v___x_2077_;
goto v_reusejp_2335_;
}
else
{
lean_object* v_reuseFailAlloc_2337_; 
v_reuseFailAlloc_2337_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2337_, 0, v___x_2334_);
lean_ctor_set(v_reuseFailAlloc_2337_, 1, v_k_2072_);
lean_ctor_set(v_reuseFailAlloc_2337_, 2, v_v_2073_);
lean_ctor_set(v_reuseFailAlloc_2337_, 3, v_impl_2210_);
lean_ctor_set(v_reuseFailAlloc_2337_, 4, v_r_2305_);
v___x_2336_ = v_reuseFailAlloc_2337_;
goto v_reusejp_2335_;
}
v_reusejp_2335_:
{
return v___x_2336_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2339_; lean_object* v___x_2340_; 
v___x_2339_ = lean_unsigned_to_nat(1u);
v___x_2340_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2340_, 0, v___x_2339_);
lean_ctor_set(v___x_2340_, 1, v_k_2068_);
lean_ctor_set(v___x_2340_, 2, v_v_2069_);
lean_ctor_set(v___x_2340_, 3, v_t_2070_);
lean_ctor_set(v___x_2340_, 4, v_t_2070_);
return v___x_2340_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(lean_object* v_k_2341_, lean_object* v_t_2342_){
_start:
{
if (!lean_is_scalar(v_t_2342_))
{
lean_object* v_k_2343_; lean_object* v_l_2344_; lean_object* v_r_2345_; uint8_t v___x_2346_; 
v_k_2343_ = lean_ctor_get(v_t_2342_, 1);
v_l_2344_ = lean_ctor_get(v_t_2342_, 3);
v_r_2345_ = lean_ctor_get(v_t_2342_, 4);
v___x_2346_ = lean_nat_dec_lt(v_k_2341_, v_k_2343_);
if (v___x_2346_ == 0)
{
uint8_t v___x_2347_; 
v___x_2347_ = lean_nat_dec_eq(v_k_2341_, v_k_2343_);
if (v___x_2347_ == 0)
{
v_t_2342_ = v_r_2345_;
goto _start;
}
else
{
return v___x_2347_;
}
}
else
{
v_t_2342_ = v_l_2344_;
goto _start;
}
}
else
{
uint8_t v___x_2350_; 
v___x_2350_ = 0;
return v___x_2350_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg___boxed(lean_object* v_k_2351_, lean_object* v_t_2352_){
_start:
{
uint8_t v_res_2353_; lean_object* v_r_2354_; 
v_res_2353_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_k_2351_, v_t_2352_);
lean_dec(v_t_2352_);
lean_dec(v_k_2351_);
v_r_2354_ = lean_box(v_res_2353_);
return v_r_2354_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkIndexSet(lean_object* v_idx_2355_){
_start:
{
lean_object* v___x_2356_; uint8_t v___x_2357_; 
v___x_2356_ = lean_box(1);
v___x_2357_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_idx_2355_, v___x_2356_);
if (v___x_2357_ == 0)
{
lean_object* v___x_2358_; lean_object* v___x_2359_; 
v___x_2358_ = lean_box(0);
v___x_2359_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_idx_2355_, v___x_2358_, v___x_2356_);
return v___x_2359_;
}
else
{
lean_dec(v_idx_2355_);
return v___x_2356_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0(lean_object* v_00_u03b2_2360_, lean_object* v_k_2361_, lean_object* v_t_2362_){
_start:
{
uint8_t v___x_2363_; 
v___x_2363_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_k_2361_, v_t_2362_);
return v___x_2363_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___boxed(lean_object* v_00_u03b2_2364_, lean_object* v_k_2365_, lean_object* v_t_2366_){
_start:
{
uint8_t v_res_2367_; lean_object* v_r_2368_; 
v_res_2367_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0(v_00_u03b2_2364_, v_k_2365_, v_t_2366_);
lean_dec(v_t_2366_);
lean_dec(v_k_2365_);
v_r_2368_ = lean_box(v_res_2367_);
return v_r_2368_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1(lean_object* v_00_u03b2_2369_, lean_object* v_k_2370_, lean_object* v_v_2371_, lean_object* v_t_2372_, lean_object* v_hl_2373_){
_start:
{
lean_object* v___x_2374_; 
v___x_2374_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_k_2370_, v_v_2371_, v_t_2372_);
return v___x_2374_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorIdx___impl(lean_object* v_x_2375_){
_start:
{
lean_object* v___x_2376_; 
v___x_2376_ = lean_obj_tag_nat(v_x_2375_);
return v___x_2376_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorIdx___impl___boxed(lean_object* v_x_2377_){
_start:
{
lean_object* v_res_2378_; 
v_res_2378_ = l_Lean_IR_LocalContextEntry_ctorIdx___impl(v_x_2377_);
lean_dec_ref(v_x_2377_);
return v_res_2378_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim___redArg(lean_object* v_t_2379_, lean_object* v_k_2380_){
_start:
{
if (lean_ptr_tag(v_t_2379_) == 0)
{
lean_object* v_a_2381_; lean_object* v___x_2382_; 
v_a_2381_ = lean_ctor_get(v_t_2379_, 0);
lean_inc(v_a_2381_);
lean_dec_ref_known(v_t_2379_, 1);
v___x_2382_ = lean_apply_1(v_k_2380_, v_a_2381_);
return v___x_2382_;
}
else
{
lean_object* v_a_2383_; lean_object* v_a_2384_; lean_object* v___x_2385_; 
v_a_2383_ = lean_ctor_get(v_t_2379_, 0);
lean_inc(v_a_2383_);
v_a_2384_ = lean_ctor_get(v_t_2379_, 1);
lean_inc_ref(v_a_2384_);
lean_dec_ref_known(v_t_2379_, 2);
v___x_2385_ = lean_apply_2(v_k_2380_, v_a_2383_, v_a_2384_);
return v___x_2385_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim(lean_object* v_motive_2386_, lean_object* v_ctorIdx_2387_, lean_object* v_t_2388_, lean_object* v_h_2389_, lean_object* v_k_2390_){
_start:
{
lean_object* v___x_2391_; 
v___x_2391_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2388_, v_k_2390_);
return v___x_2391_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim___boxed(lean_object* v_motive_2392_, lean_object* v_ctorIdx_2393_, lean_object* v_t_2394_, lean_object* v_h_2395_, lean_object* v_k_2396_){
_start:
{
lean_object* v_res_2397_; 
v_res_2397_ = l_Lean_IR_LocalContextEntry_ctorElim(v_motive_2392_, v_ctorIdx_2393_, v_t_2394_, v_h_2395_, v_k_2396_);
lean_dec(v_ctorIdx_2393_);
return v_res_2397_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_param_elim___redArg(lean_object* v_t_2398_, lean_object* v_param_2399_){
_start:
{
lean_object* v___x_2400_; 
v___x_2400_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2398_, v_param_2399_);
return v___x_2400_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_param_elim(lean_object* v_motive_2401_, lean_object* v_t_2402_, lean_object* v_h_2403_, lean_object* v_param_2404_){
_start:
{
lean_object* v___x_2405_; 
v___x_2405_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2402_, v_param_2404_);
return v___x_2405_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_localVar_elim___redArg(lean_object* v_t_2406_, lean_object* v_localVar_2407_){
_start:
{
lean_object* v___x_2408_; 
v___x_2408_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2406_, v_localVar_2407_);
return v___x_2408_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_localVar_elim(lean_object* v_motive_2409_, lean_object* v_t_2410_, lean_object* v_h_2411_, lean_object* v_localVar_2412_){
_start:
{
lean_object* v___x_2413_; 
v___x_2413_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2410_, v_localVar_2412_);
return v___x_2413_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addLocal(lean_object* v_ctx_2414_, lean_object* v_x_2415_, lean_object* v_t_2416_, lean_object* v_v_2417_){
_start:
{
lean_object* v_vars_2418_; lean_object* v_jps_2419_; lean_object* v___x_2421_; uint8_t v_isShared_2422_; uint8_t v_isSharedCheck_2428_; 
v_vars_2418_ = lean_ctor_get(v_ctx_2414_, 0);
v_jps_2419_ = lean_ctor_get(v_ctx_2414_, 1);
v_isSharedCheck_2428_ = !lean_is_exclusive(v_ctx_2414_);
if (v_isSharedCheck_2428_ == 0)
{
v___x_2421_ = v_ctx_2414_;
v_isShared_2422_ = v_isSharedCheck_2428_;
goto v_resetjp_2420_;
}
else
{
lean_inc(v_jps_2419_);
lean_inc(v_vars_2418_);
lean_dec(v_ctx_2414_);
v___x_2421_ = lean_box(0);
v_isShared_2422_ = v_isSharedCheck_2428_;
goto v_resetjp_2420_;
}
v_resetjp_2420_:
{
lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2426_; 
v___x_2423_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2423_, 0, v_t_2416_);
lean_ctor_set(v___x_2423_, 1, v_v_2417_);
v___x_2424_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_x_2415_, v___x_2423_, v_vars_2418_);
if (v_isShared_2422_ == 0)
{
lean_ctor_set(v___x_2421_, 0, v___x_2424_);
v___x_2426_ = v___x_2421_;
goto v_reusejp_2425_;
}
else
{
lean_object* v_reuseFailAlloc_2427_; 
v_reuseFailAlloc_2427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2427_, 0, v___x_2424_);
lean_ctor_set(v_reuseFailAlloc_2427_, 1, v_jps_2419_);
v___x_2426_ = v_reuseFailAlloc_2427_;
goto v_reusejp_2425_;
}
v_reusejp_2425_:
{
return v___x_2426_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addJP(lean_object* v_ctx_2429_, lean_object* v_j_2430_, lean_object* v_xs_2431_, lean_object* v_b_2432_){
_start:
{
lean_object* v_vars_2433_; lean_object* v_jps_2434_; lean_object* v___x_2436_; uint8_t v_isShared_2437_; uint8_t v_isSharedCheck_2443_; 
v_vars_2433_ = lean_ctor_get(v_ctx_2429_, 0);
v_jps_2434_ = lean_ctor_get(v_ctx_2429_, 1);
v_isSharedCheck_2443_ = !lean_is_exclusive(v_ctx_2429_);
if (v_isSharedCheck_2443_ == 0)
{
v___x_2436_ = v_ctx_2429_;
v_isShared_2437_ = v_isSharedCheck_2443_;
goto v_resetjp_2435_;
}
else
{
lean_inc(v_jps_2434_);
lean_inc(v_vars_2433_);
lean_dec(v_ctx_2429_);
v___x_2436_ = lean_box(0);
v_isShared_2437_ = v_isSharedCheck_2443_;
goto v_resetjp_2435_;
}
v_resetjp_2435_:
{
lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2441_; 
v___x_2438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2438_, 0, v_xs_2431_);
lean_ctor_set(v___x_2438_, 1, v_b_2432_);
v___x_2439_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_j_2430_, v___x_2438_, v_jps_2434_);
if (v_isShared_2437_ == 0)
{
lean_ctor_set(v___x_2436_, 1, v___x_2439_);
v___x_2441_ = v___x_2436_;
goto v_reusejp_2440_;
}
else
{
lean_object* v_reuseFailAlloc_2442_; 
v_reuseFailAlloc_2442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2442_, 0, v_vars_2433_);
lean_ctor_set(v_reuseFailAlloc_2442_, 1, v___x_2439_);
v___x_2441_ = v_reuseFailAlloc_2442_;
goto v_reusejp_2440_;
}
v_reusejp_2440_:
{
return v___x_2441_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParam(lean_object* v_ctx_2444_, lean_object* v_p_2445_){
_start:
{
lean_object* v_vars_2446_; lean_object* v_jps_2447_; lean_object* v___x_2449_; uint8_t v_isShared_2450_; uint8_t v_isSharedCheck_2458_; 
v_vars_2446_ = lean_ctor_get(v_ctx_2444_, 0);
v_jps_2447_ = lean_ctor_get(v_ctx_2444_, 1);
v_isSharedCheck_2458_ = !lean_is_exclusive(v_ctx_2444_);
if (v_isSharedCheck_2458_ == 0)
{
v___x_2449_ = v_ctx_2444_;
v_isShared_2450_ = v_isSharedCheck_2458_;
goto v_resetjp_2448_;
}
else
{
lean_inc(v_jps_2447_);
lean_inc(v_vars_2446_);
lean_dec(v_ctx_2444_);
v___x_2449_ = lean_box(0);
v_isShared_2450_ = v_isSharedCheck_2458_;
goto v_resetjp_2448_;
}
v_resetjp_2448_:
{
lean_object* v_x_2451_; lean_object* v_ty_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2456_; 
v_x_2451_ = lean_ctor_get(v_p_2445_, 0);
lean_inc(v_x_2451_);
v_ty_2452_ = lean_ctor_get(v_p_2445_, 1);
lean_inc(v_ty_2452_);
lean_dec_ref(v_p_2445_);
v___x_2453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2453_, 0, v_ty_2452_);
v___x_2454_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_x_2451_, v___x_2453_, v_vars_2446_);
if (v_isShared_2450_ == 0)
{
lean_ctor_set(v___x_2449_, 0, v___x_2454_);
v___x_2456_ = v___x_2449_;
goto v_reusejp_2455_;
}
else
{
lean_object* v_reuseFailAlloc_2457_; 
v_reuseFailAlloc_2457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2457_, 0, v___x_2454_);
lean_ctor_set(v_reuseFailAlloc_2457_, 1, v_jps_2447_);
v___x_2456_ = v_reuseFailAlloc_2457_;
goto v_reusejp_2455_;
}
v_reusejp_2455_:
{
return v___x_2456_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(lean_object* v_as_2459_, size_t v_i_2460_, size_t v_stop_2461_, lean_object* v_b_2462_){
_start:
{
uint8_t v___x_2463_; 
v___x_2463_ = lean_usize_dec_eq(v_i_2460_, v_stop_2461_);
if (v___x_2463_ == 0)
{
lean_object* v___x_2464_; lean_object* v___x_2465_; size_t v___x_2466_; size_t v___x_2467_; 
v___x_2464_ = lean_array_uget_borrowed(v_as_2459_, v_i_2460_);
lean_inc(v___x_2464_);
v___x_2465_ = l_Lean_IR_LocalContext_addParam(v_b_2462_, v___x_2464_);
v___x_2466_ = ((size_t)1ULL);
v___x_2467_ = lean_usize_add(v_i_2460_, v___x_2466_);
v_i_2460_ = v___x_2467_;
v_b_2462_ = v___x_2465_;
goto _start;
}
else
{
return v_b_2462_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0___boxed(lean_object* v_as_2469_, lean_object* v_i_2470_, lean_object* v_stop_2471_, lean_object* v_b_2472_){
_start:
{
size_t v_i_boxed_2473_; size_t v_stop_boxed_2474_; lean_object* v_res_2475_; 
v_i_boxed_2473_ = lean_unbox_usize(v_i_2470_);
lean_dec(v_i_2470_);
v_stop_boxed_2474_ = lean_unbox_usize(v_stop_2471_);
lean_dec(v_stop_2471_);
v_res_2475_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(v_as_2469_, v_i_boxed_2473_, v_stop_boxed_2474_, v_b_2472_);
lean_dec_ref(v_as_2469_);
return v_res_2475_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParams(lean_object* v_ctx_2476_, lean_object* v_ps_2477_){
_start:
{
lean_object* v___x_2478_; lean_object* v___x_2479_; uint8_t v___x_2480_; 
v___x_2478_ = lean_unsigned_to_nat(0u);
v___x_2479_ = lean_array_get_size(v_ps_2477_);
v___x_2480_ = lean_nat_dec_lt(v___x_2478_, v___x_2479_);
if (v___x_2480_ == 0)
{
return v_ctx_2476_;
}
else
{
size_t v___x_2481_; size_t v___x_2482_; lean_object* v___x_2483_; 
v___x_2481_ = ((size_t)0ULL);
v___x_2482_ = lean_usize_of_nat(v___x_2479_);
v___x_2483_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(v_ps_2477_, v___x_2481_, v___x_2482_, v_ctx_2476_);
return v___x_2483_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParams___boxed(lean_object* v_ctx_2484_, lean_object* v_ps_2485_){
_start:
{
lean_object* v_res_2486_; 
v_res_2486_ = l_Lean_IR_LocalContext_addParams(v_ctx_2484_, v_ps_2485_);
lean_dec_ref(v_ps_2485_);
return v_res_2486_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isJP(lean_object* v_ctx_2487_, lean_object* v_j_2488_){
_start:
{
lean_object* v_jps_2489_; uint8_t v___x_2490_; 
v_jps_2489_ = lean_ctor_get(v_ctx_2487_, 1);
v___x_2490_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_j_2488_, v_jps_2489_);
return v___x_2490_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isJP___boxed(lean_object* v_ctx_2491_, lean_object* v_j_2492_){
_start:
{
uint8_t v_res_2493_; lean_object* v_r_2494_; 
v_res_2493_ = l_Lean_IR_LocalContext_isJP(v_ctx_2491_, v_j_2492_);
lean_dec(v_j_2492_);
lean_dec_ref(v_ctx_2491_);
v_r_2494_ = lean_box(v_res_2493_);
return v_r_2494_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(lean_object* v_t_2495_, lean_object* v_k_2496_){
_start:
{
if (!lean_is_scalar(v_t_2495_))
{
lean_object* v_k_2497_; lean_object* v_v_2498_; lean_object* v_l_2499_; lean_object* v_r_2500_; uint8_t v___x_2501_; 
v_k_2497_ = lean_ctor_get(v_t_2495_, 1);
v_v_2498_ = lean_ctor_get(v_t_2495_, 2);
v_l_2499_ = lean_ctor_get(v_t_2495_, 3);
v_r_2500_ = lean_ctor_get(v_t_2495_, 4);
v___x_2501_ = lean_nat_dec_lt(v_k_2496_, v_k_2497_);
if (v___x_2501_ == 0)
{
uint8_t v___x_2502_; 
v___x_2502_ = lean_nat_dec_eq(v_k_2496_, v_k_2497_);
if (v___x_2502_ == 0)
{
v_t_2495_ = v_r_2500_;
goto _start;
}
else
{
lean_object* v___x_2504_; 
lean_inc(v_v_2498_);
v___x_2504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2504_, 0, v_v_2498_);
return v___x_2504_;
}
}
else
{
v_t_2495_ = v_l_2499_;
goto _start;
}
}
else
{
lean_object* v___x_2506_; 
v___x_2506_ = lean_box(0);
return v___x_2506_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg___boxed(lean_object* v_t_2507_, lean_object* v_k_2508_){
_start:
{
lean_object* v_res_2509_; 
v_res_2509_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_t_2507_, v_k_2508_);
lean_dec(v_k_2508_);
lean_dec(v_t_2507_);
return v_res_2509_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPBody(lean_object* v_ctx_2510_, lean_object* v_j_2511_){
_start:
{
lean_object* v_jps_2512_; lean_object* v___x_2513_; 
v_jps_2512_ = lean_ctor_get(v_ctx_2510_, 1);
v___x_2513_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_jps_2512_, v_j_2511_);
if (!lean_is_scalar(v___x_2513_))
{
lean_object* v_val_2515_; lean_object* v___x_2517_; uint8_t v_isShared_2518_; uint8_t v_isSharedCheck_2523_; 
v_val_2515_ = lean_ctor_get(v___x_2513_, 0);
v_isSharedCheck_2523_ = !lean_is_exclusive(v___x_2513_);
if (v_isSharedCheck_2523_ == 0)
{
v___x_2517_ = v___x_2513_;
v_isShared_2518_ = v_isSharedCheck_2523_;
goto v_resetjp_2516_;
}
else
{
lean_inc(v_val_2515_);
lean_dec(v___x_2513_);
v___x_2517_ = lean_box(0);
v_isShared_2518_ = v_isSharedCheck_2523_;
goto v_resetjp_2516_;
}
v_resetjp_2516_:
{
lean_object* v_snd_2519_; lean_object* v___x_2521_; 
v_snd_2519_ = lean_ctor_get(v_val_2515_, 1);
lean_inc(v_snd_2519_);
lean_dec(v_val_2515_);
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 0, v_snd_2519_);
v___x_2521_ = v___x_2517_;
goto v_reusejp_2520_;
}
else
{
lean_object* v_reuseFailAlloc_2522_; 
v_reuseFailAlloc_2522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2522_, 0, v_snd_2519_);
v___x_2521_ = v_reuseFailAlloc_2522_;
goto v_reusejp_2520_;
}
v_reusejp_2520_:
{
return v___x_2521_;
}
}
}
else
{
lean_object* v___x_2514_; 
v___x_2514_ = lean_box(0);
return v___x_2514_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPBody___boxed(lean_object* v_ctx_2524_, lean_object* v_j_2525_){
_start:
{
lean_object* v_res_2526_; 
v_res_2526_ = l_Lean_IR_LocalContext_getJPBody(v_ctx_2524_, v_j_2525_);
lean_dec(v_j_2525_);
lean_dec_ref(v_ctx_2524_);
return v_res_2526_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0(lean_object* v_00_u03b4_2527_, lean_object* v_t_2528_, lean_object* v_k_2529_){
_start:
{
lean_object* v___x_2530_; 
v___x_2530_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_t_2528_, v_k_2529_);
return v___x_2530_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___boxed(lean_object* v_00_u03b4_2531_, lean_object* v_t_2532_, lean_object* v_k_2533_){
_start:
{
lean_object* v_res_2534_; 
v_res_2534_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0(v_00_u03b4_2531_, v_t_2532_, v_k_2533_);
lean_dec(v_k_2533_);
lean_dec(v_t_2532_);
return v_res_2534_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPParams(lean_object* v_ctx_2535_, lean_object* v_j_2536_){
_start:
{
lean_object* v_jps_2537_; lean_object* v___x_2538_; 
v_jps_2537_ = lean_ctor_get(v_ctx_2535_, 1);
v___x_2538_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_jps_2537_, v_j_2536_);
if (!lean_is_scalar(v___x_2538_))
{
lean_object* v_val_2540_; lean_object* v___x_2542_; uint8_t v_isShared_2543_; uint8_t v_isSharedCheck_2548_; 
v_val_2540_ = lean_ctor_get(v___x_2538_, 0);
v_isSharedCheck_2548_ = !lean_is_exclusive(v___x_2538_);
if (v_isSharedCheck_2548_ == 0)
{
v___x_2542_ = v___x_2538_;
v_isShared_2543_ = v_isSharedCheck_2548_;
goto v_resetjp_2541_;
}
else
{
lean_inc(v_val_2540_);
lean_dec(v___x_2538_);
v___x_2542_ = lean_box(0);
v_isShared_2543_ = v_isSharedCheck_2548_;
goto v_resetjp_2541_;
}
v_resetjp_2541_:
{
lean_object* v_fst_2544_; lean_object* v___x_2546_; 
v_fst_2544_ = lean_ctor_get(v_val_2540_, 0);
lean_inc(v_fst_2544_);
lean_dec(v_val_2540_);
if (v_isShared_2543_ == 0)
{
lean_ctor_set(v___x_2542_, 0, v_fst_2544_);
v___x_2546_ = v___x_2542_;
goto v_reusejp_2545_;
}
else
{
lean_object* v_reuseFailAlloc_2547_; 
v_reuseFailAlloc_2547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2547_, 0, v_fst_2544_);
v___x_2546_ = v_reuseFailAlloc_2547_;
goto v_reusejp_2545_;
}
v_reusejp_2545_:
{
return v___x_2546_;
}
}
}
else
{
lean_object* v___x_2539_; 
v___x_2539_ = lean_box(0);
return v___x_2539_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPParams___boxed(lean_object* v_ctx_2549_, lean_object* v_j_2550_){
_start:
{
lean_object* v_res_2551_; 
v_res_2551_ = l_Lean_IR_LocalContext_getJPParams(v_ctx_2549_, v_j_2550_);
lean_dec(v_j_2550_);
lean_dec_ref(v_ctx_2549_);
return v_res_2551_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isParam(lean_object* v_ctx_2552_, lean_object* v_x_2553_){
_start:
{
lean_object* v_vars_2554_; lean_object* v___x_2555_; 
v_vars_2554_ = lean_ctor_get(v_ctx_2552_, 0);
v___x_2555_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_2554_, v_x_2553_);
if (lean_obj_tag(v___x_2555_) == 1)
{
lean_object* v_val_2556_; 
v_val_2556_ = lean_ctor_get(v___x_2555_, 0);
lean_inc(v_val_2556_);
lean_dec_ref_known(v___x_2555_, 1);
if (lean_obj_tag(v_val_2556_) == 0)
{
uint8_t v___x_2557_; 
lean_dec_ref_known(v_val_2556_, 1);
v___x_2557_ = 1;
return v___x_2557_;
}
else
{
uint8_t v___x_2558_; 
lean_dec(v_val_2556_);
v___x_2558_ = 0;
return v___x_2558_;
}
}
else
{
uint8_t v___x_2559_; 
lean_dec(v___x_2555_);
v___x_2559_ = 0;
return v___x_2559_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isParam___boxed(lean_object* v_ctx_2560_, lean_object* v_x_2561_){
_start:
{
uint8_t v_res_2562_; lean_object* v_r_2563_; 
v_res_2562_ = l_Lean_IR_LocalContext_isParam(v_ctx_2560_, v_x_2561_);
lean_dec(v_x_2561_);
lean_dec_ref(v_ctx_2560_);
v_r_2563_ = lean_box(v_res_2562_);
return v_r_2563_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isLocalVar(lean_object* v_ctx_2564_, lean_object* v_x_2565_){
_start:
{
lean_object* v_vars_2566_; lean_object* v___x_2567_; 
v_vars_2566_ = lean_ctor_get(v_ctx_2564_, 0);
v___x_2567_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_2566_, v_x_2565_);
if (lean_obj_tag(v___x_2567_) == 1)
{
lean_object* v_val_2568_; 
v_val_2568_ = lean_ctor_get(v___x_2567_, 0);
lean_inc(v_val_2568_);
lean_dec_ref_known(v___x_2567_, 1);
if (lean_obj_tag(v_val_2568_) == 1)
{
uint8_t v___x_2569_; 
lean_dec_ref_known(v_val_2568_, 2);
v___x_2569_ = 1;
return v___x_2569_;
}
else
{
uint8_t v___x_2570_; 
lean_dec(v_val_2568_);
v___x_2570_ = 0;
return v___x_2570_;
}
}
else
{
uint8_t v___x_2571_; 
lean_dec(v___x_2567_);
v___x_2571_ = 0;
return v___x_2571_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isLocalVar___boxed(lean_object* v_ctx_2572_, lean_object* v_x_2573_){
_start:
{
uint8_t v_res_2574_; lean_object* v_r_2575_; 
v_res_2574_ = l_Lean_IR_LocalContext_isLocalVar(v_ctx_2572_, v_x_2573_);
lean_dec(v_x_2573_);
lean_dec_ref(v_ctx_2572_);
v_r_2575_ = lean_box(v_res_2574_);
return v_r_2575_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(lean_object* v_k_2576_, lean_object* v_t_2577_){
_start:
{
if (!lean_is_scalar(v_t_2577_))
{
lean_object* v_k_2578_; lean_object* v_v_2579_; lean_object* v_l_2580_; lean_object* v_r_2581_; lean_object* v___x_2583_; uint8_t v_isShared_2584_; uint8_t v_isSharedCheck_3209_; 
v_k_2578_ = lean_ctor_get(v_t_2577_, 1);
v_v_2579_ = lean_ctor_get(v_t_2577_, 2);
v_l_2580_ = lean_ctor_get(v_t_2577_, 3);
v_r_2581_ = lean_ctor_get(v_t_2577_, 4);
v_isSharedCheck_3209_ = !lean_is_exclusive(v_t_2577_);
if (v_isSharedCheck_3209_ == 0)
{
lean_object* v_unused_3210_; 
v_unused_3210_ = lean_ctor_get(v_t_2577_, 0);
lean_dec(v_unused_3210_);
v___x_2583_ = v_t_2577_;
v_isShared_2584_ = v_isSharedCheck_3209_;
goto v_resetjp_2582_;
}
else
{
lean_inc(v_r_2581_);
lean_inc(v_l_2580_);
lean_inc(v_v_2579_);
lean_inc(v_k_2578_);
lean_dec(v_t_2577_);
v___x_2583_ = lean_box(0);
v_isShared_2584_ = v_isSharedCheck_3209_;
goto v_resetjp_2582_;
}
v_resetjp_2582_:
{
uint8_t v___x_2585_; 
v___x_2585_ = lean_nat_dec_lt(v_k_2576_, v_k_2578_);
if (v___x_2585_ == 0)
{
uint8_t v___x_2586_; 
v___x_2586_ = lean_nat_dec_eq(v_k_2576_, v_k_2578_);
if (v___x_2586_ == 0)
{
lean_object* v_impl_2587_; lean_object* v___x_2588_; 
v_impl_2587_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_2576_, v_r_2581_);
v___x_2588_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_2587_))
{
if (!lean_is_scalar(v_l_2580_))
{
lean_object* v_size_2589_; lean_object* v_size_2590_; lean_object* v_k_2591_; lean_object* v_v_2592_; lean_object* v_l_2593_; lean_object* v_r_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; uint8_t v___x_2597_; 
v_size_2589_ = lean_ctor_get(v_impl_2587_, 0);
v_size_2590_ = lean_ctor_get(v_l_2580_, 0);
v_k_2591_ = lean_ctor_get(v_l_2580_, 1);
v_v_2592_ = lean_ctor_get(v_l_2580_, 2);
v_l_2593_ = lean_ctor_get(v_l_2580_, 3);
v_r_2594_ = lean_ctor_get(v_l_2580_, 4);
lean_inc(v_r_2594_);
v___x_2595_ = lean_unsigned_to_nat(3u);
v___x_2596_ = lean_nat_mul(v___x_2595_, v_size_2589_);
v___x_2597_ = lean_nat_dec_lt(v___x_2596_, v_size_2590_);
lean_dec(v___x_2596_);
if (v___x_2597_ == 0)
{
lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2601_; 
lean_dec(v_r_2594_);
v___x_2598_ = lean_nat_add(v___x_2588_, v_size_2590_);
v___x_2599_ = lean_nat_add(v___x_2598_, v_size_2589_);
lean_dec(v___x_2598_);
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 4, v_impl_2587_);
lean_ctor_set(v___x_2583_, 0, v___x_2599_);
v___x_2601_ = v___x_2583_;
goto v_reusejp_2600_;
}
else
{
lean_object* v_reuseFailAlloc_2602_; 
v_reuseFailAlloc_2602_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2602_, 0, v___x_2599_);
lean_ctor_set(v_reuseFailAlloc_2602_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_2602_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_2602_, 3, v_l_2580_);
lean_ctor_set(v_reuseFailAlloc_2602_, 4, v_impl_2587_);
v___x_2601_ = v_reuseFailAlloc_2602_;
goto v_reusejp_2600_;
}
v_reusejp_2600_:
{
return v___x_2601_;
}
}
else
{
lean_object* v___x_2604_; uint8_t v_isShared_2605_; uint8_t v_isSharedCheck_2659_; 
lean_inc(v_l_2593_);
lean_inc(v_v_2592_);
lean_inc(v_k_2591_);
lean_inc(v_size_2590_);
v_isSharedCheck_2659_ = !lean_is_exclusive(v_l_2580_);
if (v_isSharedCheck_2659_ == 0)
{
lean_object* v_unused_2660_; lean_object* v_unused_2661_; lean_object* v_unused_2662_; lean_object* v_unused_2663_; lean_object* v_unused_2664_; 
v_unused_2660_ = lean_ctor_get(v_l_2580_, 4);
lean_dec(v_unused_2660_);
v_unused_2661_ = lean_ctor_get(v_l_2580_, 3);
lean_dec(v_unused_2661_);
v_unused_2662_ = lean_ctor_get(v_l_2580_, 2);
lean_dec(v_unused_2662_);
v_unused_2663_ = lean_ctor_get(v_l_2580_, 1);
lean_dec(v_unused_2663_);
v_unused_2664_ = lean_ctor_get(v_l_2580_, 0);
lean_dec(v_unused_2664_);
v___x_2604_ = v_l_2580_;
v_isShared_2605_ = v_isSharedCheck_2659_;
goto v_resetjp_2603_;
}
else
{
lean_dec(v_l_2580_);
v___x_2604_ = lean_box(0);
v_isShared_2605_ = v_isSharedCheck_2659_;
goto v_resetjp_2603_;
}
v_resetjp_2603_:
{
lean_object* v_size_2606_; lean_object* v_size_2607_; lean_object* v_k_2608_; lean_object* v_v_2609_; lean_object* v_l_2610_; lean_object* v_r_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; uint8_t v___x_2614_; 
v_size_2606_ = lean_ctor_get(v_l_2593_, 0);
v_size_2607_ = lean_ctor_get(v_r_2594_, 0);
v_k_2608_ = lean_ctor_get(v_r_2594_, 1);
v_v_2609_ = lean_ctor_get(v_r_2594_, 2);
v_l_2610_ = lean_ctor_get(v_r_2594_, 3);
v_r_2611_ = lean_ctor_get(v_r_2594_, 4);
v___x_2612_ = lean_unsigned_to_nat(2u);
v___x_2613_ = lean_nat_mul(v___x_2612_, v_size_2606_);
v___x_2614_ = lean_nat_dec_lt(v_size_2607_, v___x_2613_);
lean_dec(v___x_2613_);
if (v___x_2614_ == 0)
{
lean_object* v___x_2616_; uint8_t v_isShared_2617_; uint8_t v_isSharedCheck_2643_; 
lean_inc(v_r_2611_);
lean_inc(v_l_2610_);
lean_inc(v_v_2609_);
lean_inc(v_k_2608_);
v_isSharedCheck_2643_ = !lean_is_exclusive(v_r_2594_);
if (v_isSharedCheck_2643_ == 0)
{
lean_object* v_unused_2644_; lean_object* v_unused_2645_; lean_object* v_unused_2646_; lean_object* v_unused_2647_; lean_object* v_unused_2648_; 
v_unused_2644_ = lean_ctor_get(v_r_2594_, 4);
lean_dec(v_unused_2644_);
v_unused_2645_ = lean_ctor_get(v_r_2594_, 3);
lean_dec(v_unused_2645_);
v_unused_2646_ = lean_ctor_get(v_r_2594_, 2);
lean_dec(v_unused_2646_);
v_unused_2647_ = lean_ctor_get(v_r_2594_, 1);
lean_dec(v_unused_2647_);
v_unused_2648_ = lean_ctor_get(v_r_2594_, 0);
lean_dec(v_unused_2648_);
v___x_2616_ = v_r_2594_;
v_isShared_2617_ = v_isSharedCheck_2643_;
goto v_resetjp_2615_;
}
else
{
lean_dec(v_r_2594_);
v___x_2616_ = lean_box(0);
v_isShared_2617_ = v_isSharedCheck_2643_;
goto v_resetjp_2615_;
}
v_resetjp_2615_:
{
lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___y_2621_; lean_object* v___y_2622_; lean_object* v___y_2623_; lean_object* v___x_2631_; lean_object* v___y_2633_; 
v___x_2618_ = lean_nat_add(v___x_2588_, v_size_2590_);
lean_dec(v_size_2590_);
v___x_2619_ = lean_nat_add(v___x_2618_, v_size_2589_);
lean_dec(v___x_2618_);
v___x_2631_ = lean_nat_add(v___x_2588_, v_size_2606_);
if (!lean_is_scalar(v_l_2610_))
{
lean_object* v_size_2641_; 
v_size_2641_ = lean_ctor_get(v_l_2610_, 0);
lean_inc(v_size_2641_);
v___y_2633_ = v_size_2641_;
goto v___jp_2632_;
}
else
{
lean_object* v___x_2642_; 
v___x_2642_ = lean_unsigned_to_nat(0u);
v___y_2633_ = v___x_2642_;
goto v___jp_2632_;
}
v___jp_2620_:
{
lean_object* v___x_2624_; lean_object* v___x_2626_; 
v___x_2624_ = lean_nat_add(v___y_2621_, v___y_2623_);
lean_dec(v___y_2623_);
lean_dec(v___y_2621_);
if (v_isShared_2617_ == 0)
{
lean_ctor_set(v___x_2616_, 4, v_impl_2587_);
lean_ctor_set(v___x_2616_, 3, v_r_2611_);
lean_ctor_set(v___x_2616_, 2, v_v_2579_);
lean_ctor_set(v___x_2616_, 1, v_k_2578_);
lean_ctor_set(v___x_2616_, 0, v___x_2624_);
v___x_2626_ = v___x_2616_;
goto v_reusejp_2625_;
}
else
{
lean_object* v_reuseFailAlloc_2630_; 
v_reuseFailAlloc_2630_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2630_, 0, v___x_2624_);
lean_ctor_set(v_reuseFailAlloc_2630_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_2630_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_2630_, 3, v_r_2611_);
lean_ctor_set(v_reuseFailAlloc_2630_, 4, v_impl_2587_);
v___x_2626_ = v_reuseFailAlloc_2630_;
goto v_reusejp_2625_;
}
v_reusejp_2625_:
{
lean_object* v___x_2628_; 
if (v_isShared_2605_ == 0)
{
lean_ctor_set(v___x_2604_, 4, v___x_2626_);
lean_ctor_set(v___x_2604_, 3, v___y_2622_);
lean_ctor_set(v___x_2604_, 2, v_v_2609_);
lean_ctor_set(v___x_2604_, 1, v_k_2608_);
lean_ctor_set(v___x_2604_, 0, v___x_2619_);
v___x_2628_ = v___x_2604_;
goto v_reusejp_2627_;
}
else
{
lean_object* v_reuseFailAlloc_2629_; 
v_reuseFailAlloc_2629_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2629_, 0, v___x_2619_);
lean_ctor_set(v_reuseFailAlloc_2629_, 1, v_k_2608_);
lean_ctor_set(v_reuseFailAlloc_2629_, 2, v_v_2609_);
lean_ctor_set(v_reuseFailAlloc_2629_, 3, v___y_2622_);
lean_ctor_set(v_reuseFailAlloc_2629_, 4, v___x_2626_);
v___x_2628_ = v_reuseFailAlloc_2629_;
goto v_reusejp_2627_;
}
v_reusejp_2627_:
{
return v___x_2628_;
}
}
}
v___jp_2632_:
{
lean_object* v___x_2634_; lean_object* v___x_2636_; 
v___x_2634_ = lean_nat_add(v___x_2631_, v___y_2633_);
lean_dec(v___y_2633_);
lean_dec(v___x_2631_);
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 4, v_l_2610_);
lean_ctor_set(v___x_2583_, 3, v_l_2593_);
lean_ctor_set(v___x_2583_, 2, v_v_2592_);
lean_ctor_set(v___x_2583_, 1, v_k_2591_);
lean_ctor_set(v___x_2583_, 0, v___x_2634_);
v___x_2636_ = v___x_2583_;
goto v_reusejp_2635_;
}
else
{
lean_object* v_reuseFailAlloc_2640_; 
v_reuseFailAlloc_2640_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2640_, 0, v___x_2634_);
lean_ctor_set(v_reuseFailAlloc_2640_, 1, v_k_2591_);
lean_ctor_set(v_reuseFailAlloc_2640_, 2, v_v_2592_);
lean_ctor_set(v_reuseFailAlloc_2640_, 3, v_l_2593_);
lean_ctor_set(v_reuseFailAlloc_2640_, 4, v_l_2610_);
v___x_2636_ = v_reuseFailAlloc_2640_;
goto v_reusejp_2635_;
}
v_reusejp_2635_:
{
lean_object* v___x_2637_; 
v___x_2637_ = lean_nat_add(v___x_2588_, v_size_2589_);
if (!lean_is_scalar(v_r_2611_))
{
lean_object* v_size_2638_; 
v_size_2638_ = lean_ctor_get(v_r_2611_, 0);
lean_inc(v_size_2638_);
v___y_2621_ = v___x_2637_;
v___y_2622_ = v___x_2636_;
v___y_2623_ = v_size_2638_;
goto v___jp_2620_;
}
else
{
lean_object* v___x_2639_; 
v___x_2639_ = lean_unsigned_to_nat(0u);
v___y_2621_ = v___x_2637_;
v___y_2622_ = v___x_2636_;
v___y_2623_ = v___x_2639_;
goto v___jp_2620_;
}
}
}
}
}
else
{
lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2654_; 
v___x_2649_ = lean_nat_add(v___x_2588_, v_size_2590_);
lean_dec(v_size_2590_);
v___x_2650_ = lean_nat_add(v___x_2649_, v_size_2589_);
lean_dec(v___x_2649_);
v___x_2651_ = lean_nat_add(v___x_2588_, v_size_2589_);
v___x_2652_ = lean_nat_add(v___x_2651_, v_size_2607_);
lean_dec(v___x_2651_);
if (v_isShared_2605_ == 0)
{
lean_ctor_set(v___x_2604_, 4, v_impl_2587_);
lean_ctor_set(v___x_2604_, 3, v_r_2594_);
lean_ctor_set(v___x_2604_, 2, v_v_2579_);
lean_ctor_set(v___x_2604_, 1, v_k_2578_);
lean_ctor_set(v___x_2604_, 0, v___x_2652_);
v___x_2654_ = v___x_2604_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2658_; 
v_reuseFailAlloc_2658_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2658_, 0, v___x_2652_);
lean_ctor_set(v_reuseFailAlloc_2658_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_2658_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_2658_, 3, v_r_2594_);
lean_ctor_set(v_reuseFailAlloc_2658_, 4, v_impl_2587_);
v___x_2654_ = v_reuseFailAlloc_2658_;
goto v_reusejp_2653_;
}
v_reusejp_2653_:
{
lean_object* v___x_2656_; 
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 4, v___x_2654_);
lean_ctor_set(v___x_2583_, 3, v_l_2593_);
lean_ctor_set(v___x_2583_, 2, v_v_2592_);
lean_ctor_set(v___x_2583_, 1, v_k_2591_);
lean_ctor_set(v___x_2583_, 0, v___x_2650_);
v___x_2656_ = v___x_2583_;
goto v_reusejp_2655_;
}
else
{
lean_object* v_reuseFailAlloc_2657_; 
v_reuseFailAlloc_2657_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2657_, 0, v___x_2650_);
lean_ctor_set(v_reuseFailAlloc_2657_, 1, v_k_2591_);
lean_ctor_set(v_reuseFailAlloc_2657_, 2, v_v_2592_);
lean_ctor_set(v_reuseFailAlloc_2657_, 3, v_l_2593_);
lean_ctor_set(v_reuseFailAlloc_2657_, 4, v___x_2654_);
v___x_2656_ = v_reuseFailAlloc_2657_;
goto v_reusejp_2655_;
}
v_reusejp_2655_:
{
return v___x_2656_;
}
}
}
}
}
}
else
{
lean_object* v_size_2665_; lean_object* v___x_2666_; lean_object* v___x_2668_; 
v_size_2665_ = lean_ctor_get(v_impl_2587_, 0);
v___x_2666_ = lean_nat_add(v___x_2588_, v_size_2665_);
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 4, v_impl_2587_);
lean_ctor_set(v___x_2583_, 0, v___x_2666_);
v___x_2668_ = v___x_2583_;
goto v_reusejp_2667_;
}
else
{
lean_object* v_reuseFailAlloc_2669_; 
v_reuseFailAlloc_2669_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2669_, 0, v___x_2666_);
lean_ctor_set(v_reuseFailAlloc_2669_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_2669_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_2669_, 3, v_l_2580_);
lean_ctor_set(v_reuseFailAlloc_2669_, 4, v_impl_2587_);
v___x_2668_ = v_reuseFailAlloc_2669_;
goto v_reusejp_2667_;
}
v_reusejp_2667_:
{
return v___x_2668_;
}
}
}
else
{
if (!lean_is_scalar(v_l_2580_))
{
lean_object* v_l_2670_; 
v_l_2670_ = lean_ctor_get(v_l_2580_, 3);
if (!lean_is_scalar(v_l_2670_))
{
lean_object* v_r_2671_; 
lean_inc_ref(v_l_2670_);
v_r_2671_ = lean_ctor_get(v_l_2580_, 4);
lean_inc(v_r_2671_);
if (!lean_is_scalar(v_r_2671_))
{
lean_object* v_size_2672_; lean_object* v_k_2673_; lean_object* v_v_2674_; lean_object* v___x_2676_; uint8_t v_isShared_2677_; uint8_t v_isSharedCheck_2687_; 
v_size_2672_ = lean_ctor_get(v_l_2580_, 0);
v_k_2673_ = lean_ctor_get(v_l_2580_, 1);
v_v_2674_ = lean_ctor_get(v_l_2580_, 2);
v_isSharedCheck_2687_ = !lean_is_exclusive(v_l_2580_);
if (v_isSharedCheck_2687_ == 0)
{
lean_object* v_unused_2688_; lean_object* v_unused_2689_; 
v_unused_2688_ = lean_ctor_get(v_l_2580_, 4);
lean_dec(v_unused_2688_);
v_unused_2689_ = lean_ctor_get(v_l_2580_, 3);
lean_dec(v_unused_2689_);
v___x_2676_ = v_l_2580_;
v_isShared_2677_ = v_isSharedCheck_2687_;
goto v_resetjp_2675_;
}
else
{
lean_inc(v_v_2674_);
lean_inc(v_k_2673_);
lean_inc(v_size_2672_);
lean_dec(v_l_2580_);
v___x_2676_ = lean_box(0);
v_isShared_2677_ = v_isSharedCheck_2687_;
goto v_resetjp_2675_;
}
v_resetjp_2675_:
{
lean_object* v_size_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2682_; 
v_size_2678_ = lean_ctor_get(v_r_2671_, 0);
v___x_2679_ = lean_nat_add(v___x_2588_, v_size_2672_);
lean_dec(v_size_2672_);
v___x_2680_ = lean_nat_add(v___x_2588_, v_size_2678_);
if (v_isShared_2677_ == 0)
{
lean_ctor_set(v___x_2676_, 4, v_impl_2587_);
lean_ctor_set(v___x_2676_, 3, v_r_2671_);
lean_ctor_set(v___x_2676_, 2, v_v_2579_);
lean_ctor_set(v___x_2676_, 1, v_k_2578_);
lean_ctor_set(v___x_2676_, 0, v___x_2680_);
v___x_2682_ = v___x_2676_;
goto v_reusejp_2681_;
}
else
{
lean_object* v_reuseFailAlloc_2686_; 
v_reuseFailAlloc_2686_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2686_, 0, v___x_2680_);
lean_ctor_set(v_reuseFailAlloc_2686_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_2686_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_2686_, 3, v_r_2671_);
lean_ctor_set(v_reuseFailAlloc_2686_, 4, v_impl_2587_);
v___x_2682_ = v_reuseFailAlloc_2686_;
goto v_reusejp_2681_;
}
v_reusejp_2681_:
{
lean_object* v___x_2684_; 
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 4, v___x_2682_);
lean_ctor_set(v___x_2583_, 3, v_l_2670_);
lean_ctor_set(v___x_2583_, 2, v_v_2674_);
lean_ctor_set(v___x_2583_, 1, v_k_2673_);
lean_ctor_set(v___x_2583_, 0, v___x_2679_);
v___x_2684_ = v___x_2583_;
goto v_reusejp_2683_;
}
else
{
lean_object* v_reuseFailAlloc_2685_; 
v_reuseFailAlloc_2685_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2685_, 0, v___x_2679_);
lean_ctor_set(v_reuseFailAlloc_2685_, 1, v_k_2673_);
lean_ctor_set(v_reuseFailAlloc_2685_, 2, v_v_2674_);
lean_ctor_set(v_reuseFailAlloc_2685_, 3, v_l_2670_);
lean_ctor_set(v_reuseFailAlloc_2685_, 4, v___x_2682_);
v___x_2684_ = v_reuseFailAlloc_2685_;
goto v_reusejp_2683_;
}
v_reusejp_2683_:
{
return v___x_2684_;
}
}
}
}
else
{
lean_object* v_k_2690_; lean_object* v_v_2691_; lean_object* v___x_2693_; uint8_t v_isShared_2694_; uint8_t v_isSharedCheck_2702_; 
v_k_2690_ = lean_ctor_get(v_l_2580_, 1);
v_v_2691_ = lean_ctor_get(v_l_2580_, 2);
v_isSharedCheck_2702_ = !lean_is_exclusive(v_l_2580_);
if (v_isSharedCheck_2702_ == 0)
{
lean_object* v_unused_2703_; lean_object* v_unused_2704_; lean_object* v_unused_2705_; 
v_unused_2703_ = lean_ctor_get(v_l_2580_, 4);
lean_dec(v_unused_2703_);
v_unused_2704_ = lean_ctor_get(v_l_2580_, 3);
lean_dec(v_unused_2704_);
v_unused_2705_ = lean_ctor_get(v_l_2580_, 0);
lean_dec(v_unused_2705_);
v___x_2693_ = v_l_2580_;
v_isShared_2694_ = v_isSharedCheck_2702_;
goto v_resetjp_2692_;
}
else
{
lean_inc(v_v_2691_);
lean_inc(v_k_2690_);
lean_dec(v_l_2580_);
v___x_2693_ = lean_box(0);
v_isShared_2694_ = v_isSharedCheck_2702_;
goto v_resetjp_2692_;
}
v_resetjp_2692_:
{
lean_object* v___x_2695_; lean_object* v___x_2697_; 
v___x_2695_ = lean_unsigned_to_nat(3u);
if (v_isShared_2694_ == 0)
{
lean_ctor_set(v___x_2693_, 3, v_r_2671_);
lean_ctor_set(v___x_2693_, 2, v_v_2579_);
lean_ctor_set(v___x_2693_, 1, v_k_2578_);
lean_ctor_set(v___x_2693_, 0, v___x_2588_);
v___x_2697_ = v___x_2693_;
goto v_reusejp_2696_;
}
else
{
lean_object* v_reuseFailAlloc_2701_; 
v_reuseFailAlloc_2701_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2701_, 0, v___x_2588_);
lean_ctor_set(v_reuseFailAlloc_2701_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_2701_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_2701_, 3, v_r_2671_);
lean_ctor_set(v_reuseFailAlloc_2701_, 4, v_r_2671_);
v___x_2697_ = v_reuseFailAlloc_2701_;
goto v_reusejp_2696_;
}
v_reusejp_2696_:
{
lean_object* v___x_2699_; 
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 4, v___x_2697_);
lean_ctor_set(v___x_2583_, 3, v_l_2670_);
lean_ctor_set(v___x_2583_, 2, v_v_2691_);
lean_ctor_set(v___x_2583_, 1, v_k_2690_);
lean_ctor_set(v___x_2583_, 0, v___x_2695_);
v___x_2699_ = v___x_2583_;
goto v_reusejp_2698_;
}
else
{
lean_object* v_reuseFailAlloc_2700_; 
v_reuseFailAlloc_2700_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2700_, 0, v___x_2695_);
lean_ctor_set(v_reuseFailAlloc_2700_, 1, v_k_2690_);
lean_ctor_set(v_reuseFailAlloc_2700_, 2, v_v_2691_);
lean_ctor_set(v_reuseFailAlloc_2700_, 3, v_l_2670_);
lean_ctor_set(v_reuseFailAlloc_2700_, 4, v___x_2697_);
v___x_2699_ = v_reuseFailAlloc_2700_;
goto v_reusejp_2698_;
}
v_reusejp_2698_:
{
return v___x_2699_;
}
}
}
}
}
else
{
lean_object* v_r_2706_; 
v_r_2706_ = lean_ctor_get(v_l_2580_, 4);
lean_inc(v_r_2706_);
if (!lean_is_scalar(v_r_2706_))
{
lean_object* v_k_2707_; lean_object* v_v_2708_; lean_object* v___x_2710_; uint8_t v_isShared_2711_; uint8_t v_isSharedCheck_2731_; 
lean_inc(v_l_2670_);
v_k_2707_ = lean_ctor_get(v_l_2580_, 1);
v_v_2708_ = lean_ctor_get(v_l_2580_, 2);
v_isSharedCheck_2731_ = !lean_is_exclusive(v_l_2580_);
if (v_isSharedCheck_2731_ == 0)
{
lean_object* v_unused_2732_; lean_object* v_unused_2733_; lean_object* v_unused_2734_; 
v_unused_2732_ = lean_ctor_get(v_l_2580_, 4);
lean_dec(v_unused_2732_);
v_unused_2733_ = lean_ctor_get(v_l_2580_, 3);
lean_dec(v_unused_2733_);
v_unused_2734_ = lean_ctor_get(v_l_2580_, 0);
lean_dec(v_unused_2734_);
v___x_2710_ = v_l_2580_;
v_isShared_2711_ = v_isSharedCheck_2731_;
goto v_resetjp_2709_;
}
else
{
lean_inc(v_v_2708_);
lean_inc(v_k_2707_);
lean_dec(v_l_2580_);
v___x_2710_ = lean_box(0);
v_isShared_2711_ = v_isSharedCheck_2731_;
goto v_resetjp_2709_;
}
v_resetjp_2709_:
{
lean_object* v_k_2712_; lean_object* v_v_2713_; lean_object* v___x_2715_; uint8_t v_isShared_2716_; uint8_t v_isSharedCheck_2727_; 
v_k_2712_ = lean_ctor_get(v_r_2706_, 1);
v_v_2713_ = lean_ctor_get(v_r_2706_, 2);
v_isSharedCheck_2727_ = !lean_is_exclusive(v_r_2706_);
if (v_isSharedCheck_2727_ == 0)
{
lean_object* v_unused_2728_; lean_object* v_unused_2729_; lean_object* v_unused_2730_; 
v_unused_2728_ = lean_ctor_get(v_r_2706_, 4);
lean_dec(v_unused_2728_);
v_unused_2729_ = lean_ctor_get(v_r_2706_, 3);
lean_dec(v_unused_2729_);
v_unused_2730_ = lean_ctor_get(v_r_2706_, 0);
lean_dec(v_unused_2730_);
v___x_2715_ = v_r_2706_;
v_isShared_2716_ = v_isSharedCheck_2727_;
goto v_resetjp_2714_;
}
else
{
lean_inc(v_v_2713_);
lean_inc(v_k_2712_);
lean_dec(v_r_2706_);
v___x_2715_ = lean_box(0);
v_isShared_2716_ = v_isSharedCheck_2727_;
goto v_resetjp_2714_;
}
v_resetjp_2714_:
{
lean_object* v___x_2717_; lean_object* v___x_2719_; 
v___x_2717_ = lean_unsigned_to_nat(3u);
if (v_isShared_2716_ == 0)
{
lean_ctor_set(v___x_2715_, 4, v_l_2670_);
lean_ctor_set(v___x_2715_, 3, v_l_2670_);
lean_ctor_set(v___x_2715_, 2, v_v_2708_);
lean_ctor_set(v___x_2715_, 1, v_k_2707_);
lean_ctor_set(v___x_2715_, 0, v___x_2588_);
v___x_2719_ = v___x_2715_;
goto v_reusejp_2718_;
}
else
{
lean_object* v_reuseFailAlloc_2726_; 
v_reuseFailAlloc_2726_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2726_, 0, v___x_2588_);
lean_ctor_set(v_reuseFailAlloc_2726_, 1, v_k_2707_);
lean_ctor_set(v_reuseFailAlloc_2726_, 2, v_v_2708_);
lean_ctor_set(v_reuseFailAlloc_2726_, 3, v_l_2670_);
lean_ctor_set(v_reuseFailAlloc_2726_, 4, v_l_2670_);
v___x_2719_ = v_reuseFailAlloc_2726_;
goto v_reusejp_2718_;
}
v_reusejp_2718_:
{
lean_object* v___x_2721_; 
if (v_isShared_2711_ == 0)
{
lean_ctor_set(v___x_2710_, 4, v_l_2670_);
lean_ctor_set(v___x_2710_, 2, v_v_2579_);
lean_ctor_set(v___x_2710_, 1, v_k_2578_);
lean_ctor_set(v___x_2710_, 0, v___x_2588_);
v___x_2721_ = v___x_2710_;
goto v_reusejp_2720_;
}
else
{
lean_object* v_reuseFailAlloc_2725_; 
v_reuseFailAlloc_2725_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2725_, 0, v___x_2588_);
lean_ctor_set(v_reuseFailAlloc_2725_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_2725_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_2725_, 3, v_l_2670_);
lean_ctor_set(v_reuseFailAlloc_2725_, 4, v_l_2670_);
v___x_2721_ = v_reuseFailAlloc_2725_;
goto v_reusejp_2720_;
}
v_reusejp_2720_:
{
lean_object* v___x_2723_; 
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 4, v___x_2721_);
lean_ctor_set(v___x_2583_, 3, v___x_2719_);
lean_ctor_set(v___x_2583_, 2, v_v_2713_);
lean_ctor_set(v___x_2583_, 1, v_k_2712_);
lean_ctor_set(v___x_2583_, 0, v___x_2717_);
v___x_2723_ = v___x_2583_;
goto v_reusejp_2722_;
}
else
{
lean_object* v_reuseFailAlloc_2724_; 
v_reuseFailAlloc_2724_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2724_, 0, v___x_2717_);
lean_ctor_set(v_reuseFailAlloc_2724_, 1, v_k_2712_);
lean_ctor_set(v_reuseFailAlloc_2724_, 2, v_v_2713_);
lean_ctor_set(v_reuseFailAlloc_2724_, 3, v___x_2719_);
lean_ctor_set(v_reuseFailAlloc_2724_, 4, v___x_2721_);
v___x_2723_ = v_reuseFailAlloc_2724_;
goto v_reusejp_2722_;
}
v_reusejp_2722_:
{
return v___x_2723_;
}
}
}
}
}
}
else
{
lean_object* v___x_2735_; lean_object* v___x_2737_; 
v___x_2735_ = lean_unsigned_to_nat(2u);
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 4, v_r_2706_);
lean_ctor_set(v___x_2583_, 0, v___x_2735_);
v___x_2737_ = v___x_2583_;
goto v_reusejp_2736_;
}
else
{
lean_object* v_reuseFailAlloc_2738_; 
v_reuseFailAlloc_2738_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2738_, 0, v___x_2735_);
lean_ctor_set(v_reuseFailAlloc_2738_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_2738_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_2738_, 3, v_l_2580_);
lean_ctor_set(v_reuseFailAlloc_2738_, 4, v_r_2706_);
v___x_2737_ = v_reuseFailAlloc_2738_;
goto v_reusejp_2736_;
}
v_reusejp_2736_:
{
return v___x_2737_;
}
}
}
}
else
{
lean_object* v___x_2740_; 
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 4, v_l_2580_);
lean_ctor_set(v___x_2583_, 0, v___x_2588_);
v___x_2740_ = v___x_2583_;
goto v_reusejp_2739_;
}
else
{
lean_object* v_reuseFailAlloc_2741_; 
v_reuseFailAlloc_2741_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2741_, 0, v___x_2588_);
lean_ctor_set(v_reuseFailAlloc_2741_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_2741_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_2741_, 3, v_l_2580_);
lean_ctor_set(v_reuseFailAlloc_2741_, 4, v_l_2580_);
v___x_2740_ = v_reuseFailAlloc_2741_;
goto v_reusejp_2739_;
}
v_reusejp_2739_:
{
return v___x_2740_;
}
}
}
}
else
{
lean_del_object(v___x_2583_);
lean_dec(v_v_2579_);
lean_dec(v_k_2578_);
if (!lean_is_scalar(v_l_2580_))
{
if (!lean_is_scalar(v_r_2581_))
{
lean_object* v_size_2742_; lean_object* v_k_2743_; lean_object* v_v_2744_; lean_object* v_l_2745_; lean_object* v_r_2746_; lean_object* v_size_2747_; lean_object* v_k_2748_; lean_object* v_v_2749_; lean_object* v_l_2750_; lean_object* v_r_2751_; lean_object* v___x_2752_; uint8_t v___x_2753_; 
v_size_2742_ = lean_ctor_get(v_l_2580_, 0);
v_k_2743_ = lean_ctor_get(v_l_2580_, 1);
v_v_2744_ = lean_ctor_get(v_l_2580_, 2);
v_l_2745_ = lean_ctor_get(v_l_2580_, 3);
v_r_2746_ = lean_ctor_get(v_l_2580_, 4);
lean_inc(v_r_2746_);
v_size_2747_ = lean_ctor_get(v_r_2581_, 0);
v_k_2748_ = lean_ctor_get(v_r_2581_, 1);
v_v_2749_ = lean_ctor_get(v_r_2581_, 2);
v_l_2750_ = lean_ctor_get(v_r_2581_, 3);
lean_inc(v_l_2750_);
v_r_2751_ = lean_ctor_get(v_r_2581_, 4);
v___x_2752_ = lean_unsigned_to_nat(1u);
v___x_2753_ = lean_nat_dec_lt(v_size_2742_, v_size_2747_);
if (v___x_2753_ == 0)
{
lean_object* v___x_2755_; uint8_t v_isShared_2756_; uint8_t v_isSharedCheck_2889_; 
lean_inc(v_l_2745_);
lean_inc(v_v_2744_);
lean_inc(v_k_2743_);
v_isSharedCheck_2889_ = !lean_is_exclusive(v_l_2580_);
if (v_isSharedCheck_2889_ == 0)
{
lean_object* v_unused_2890_; lean_object* v_unused_2891_; lean_object* v_unused_2892_; lean_object* v_unused_2893_; lean_object* v_unused_2894_; 
v_unused_2890_ = lean_ctor_get(v_l_2580_, 4);
lean_dec(v_unused_2890_);
v_unused_2891_ = lean_ctor_get(v_l_2580_, 3);
lean_dec(v_unused_2891_);
v_unused_2892_ = lean_ctor_get(v_l_2580_, 2);
lean_dec(v_unused_2892_);
v_unused_2893_ = lean_ctor_get(v_l_2580_, 1);
lean_dec(v_unused_2893_);
v_unused_2894_ = lean_ctor_get(v_l_2580_, 0);
lean_dec(v_unused_2894_);
v___x_2755_ = v_l_2580_;
v_isShared_2756_ = v_isSharedCheck_2889_;
goto v_resetjp_2754_;
}
else
{
lean_dec(v_l_2580_);
v___x_2755_ = lean_box(0);
v_isShared_2756_ = v_isSharedCheck_2889_;
goto v_resetjp_2754_;
}
v_resetjp_2754_:
{
lean_object* v___x_2757_; lean_object* v_tree_2758_; 
v___x_2757_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_2743_, v_v_2744_, v_l_2745_, v_r_2746_);
v_tree_2758_ = lean_ctor_get(v___x_2757_, 2);
if (!lean_is_scalar(v_tree_2758_))
{
lean_object* v_k_2759_; lean_object* v_v_2760_; lean_object* v_size_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; uint8_t v___x_2764_; 
lean_inc_ref(v_tree_2758_);
v_k_2759_ = lean_ctor_get(v___x_2757_, 0);
lean_inc(v_k_2759_);
v_v_2760_ = lean_ctor_get(v___x_2757_, 1);
lean_inc(v_v_2760_);
lean_dec_ref(v___x_2757_);
v_size_2761_ = lean_ctor_get(v_tree_2758_, 0);
v___x_2762_ = lean_unsigned_to_nat(3u);
v___x_2763_ = lean_nat_mul(v___x_2762_, v_size_2761_);
v___x_2764_ = lean_nat_dec_lt(v___x_2763_, v_size_2747_);
lean_dec(v___x_2763_);
if (v___x_2764_ == 0)
{
lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2768_; 
lean_dec(v_l_2750_);
v___x_2765_ = lean_nat_add(v___x_2752_, v_size_2761_);
v___x_2766_ = lean_nat_add(v___x_2765_, v_size_2747_);
lean_dec(v___x_2765_);
if (v_isShared_2756_ == 0)
{
lean_ctor_set(v___x_2755_, 4, v_r_2581_);
lean_ctor_set(v___x_2755_, 3, v_tree_2758_);
lean_ctor_set(v___x_2755_, 2, v_v_2760_);
lean_ctor_set(v___x_2755_, 1, v_k_2759_);
lean_ctor_set(v___x_2755_, 0, v___x_2766_);
v___x_2768_ = v___x_2755_;
goto v_reusejp_2767_;
}
else
{
lean_object* v_reuseFailAlloc_2769_; 
v_reuseFailAlloc_2769_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2769_, 0, v___x_2766_);
lean_ctor_set(v_reuseFailAlloc_2769_, 1, v_k_2759_);
lean_ctor_set(v_reuseFailAlloc_2769_, 2, v_v_2760_);
lean_ctor_set(v_reuseFailAlloc_2769_, 3, v_tree_2758_);
lean_ctor_set(v_reuseFailAlloc_2769_, 4, v_r_2581_);
v___x_2768_ = v_reuseFailAlloc_2769_;
goto v_reusejp_2767_;
}
v_reusejp_2767_:
{
return v___x_2768_;
}
}
else
{
lean_object* v___x_2771_; uint8_t v_isShared_2772_; uint8_t v_isSharedCheck_2824_; 
lean_inc(v_r_2751_);
lean_inc(v_v_2749_);
lean_inc(v_k_2748_);
lean_inc(v_size_2747_);
v_isSharedCheck_2824_ = !lean_is_exclusive(v_r_2581_);
if (v_isSharedCheck_2824_ == 0)
{
lean_object* v_unused_2825_; lean_object* v_unused_2826_; lean_object* v_unused_2827_; lean_object* v_unused_2828_; lean_object* v_unused_2829_; 
v_unused_2825_ = lean_ctor_get(v_r_2581_, 4);
lean_dec(v_unused_2825_);
v_unused_2826_ = lean_ctor_get(v_r_2581_, 3);
lean_dec(v_unused_2826_);
v_unused_2827_ = lean_ctor_get(v_r_2581_, 2);
lean_dec(v_unused_2827_);
v_unused_2828_ = lean_ctor_get(v_r_2581_, 1);
lean_dec(v_unused_2828_);
v_unused_2829_ = lean_ctor_get(v_r_2581_, 0);
lean_dec(v_unused_2829_);
v___x_2771_ = v_r_2581_;
v_isShared_2772_ = v_isSharedCheck_2824_;
goto v_resetjp_2770_;
}
else
{
lean_dec(v_r_2581_);
v___x_2771_ = lean_box(0);
v_isShared_2772_ = v_isSharedCheck_2824_;
goto v_resetjp_2770_;
}
v_resetjp_2770_:
{
lean_object* v_size_2773_; lean_object* v_k_2774_; lean_object* v_v_2775_; lean_object* v_l_2776_; lean_object* v_r_2777_; lean_object* v_size_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; uint8_t v___x_2781_; 
v_size_2773_ = lean_ctor_get(v_l_2750_, 0);
v_k_2774_ = lean_ctor_get(v_l_2750_, 1);
v_v_2775_ = lean_ctor_get(v_l_2750_, 2);
v_l_2776_ = lean_ctor_get(v_l_2750_, 3);
v_r_2777_ = lean_ctor_get(v_l_2750_, 4);
v_size_2778_ = lean_ctor_get(v_r_2751_, 0);
v___x_2779_ = lean_unsigned_to_nat(2u);
v___x_2780_ = lean_nat_mul(v___x_2779_, v_size_2778_);
v___x_2781_ = lean_nat_dec_lt(v_size_2773_, v___x_2780_);
lean_dec(v___x_2780_);
if (v___x_2781_ == 0)
{
lean_object* v___x_2783_; uint8_t v_isShared_2784_; uint8_t v_isSharedCheck_2809_; 
lean_inc(v_r_2777_);
lean_inc(v_l_2776_);
lean_inc(v_v_2775_);
lean_inc(v_k_2774_);
v_isSharedCheck_2809_ = !lean_is_exclusive(v_l_2750_);
if (v_isSharedCheck_2809_ == 0)
{
lean_object* v_unused_2810_; lean_object* v_unused_2811_; lean_object* v_unused_2812_; lean_object* v_unused_2813_; lean_object* v_unused_2814_; 
v_unused_2810_ = lean_ctor_get(v_l_2750_, 4);
lean_dec(v_unused_2810_);
v_unused_2811_ = lean_ctor_get(v_l_2750_, 3);
lean_dec(v_unused_2811_);
v_unused_2812_ = lean_ctor_get(v_l_2750_, 2);
lean_dec(v_unused_2812_);
v_unused_2813_ = lean_ctor_get(v_l_2750_, 1);
lean_dec(v_unused_2813_);
v_unused_2814_ = lean_ctor_get(v_l_2750_, 0);
lean_dec(v_unused_2814_);
v___x_2783_ = v_l_2750_;
v_isShared_2784_ = v_isSharedCheck_2809_;
goto v_resetjp_2782_;
}
else
{
lean_dec(v_l_2750_);
v___x_2783_ = lean_box(0);
v_isShared_2784_ = v_isSharedCheck_2809_;
goto v_resetjp_2782_;
}
v_resetjp_2782_:
{
lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___y_2788_; lean_object* v___y_2789_; lean_object* v___y_2790_; lean_object* v___y_2799_; 
v___x_2785_ = lean_nat_add(v___x_2752_, v_size_2761_);
v___x_2786_ = lean_nat_add(v___x_2785_, v_size_2747_);
lean_dec(v_size_2747_);
if (!lean_is_scalar(v_l_2776_))
{
lean_object* v_size_2807_; 
v_size_2807_ = lean_ctor_get(v_l_2776_, 0);
lean_inc(v_size_2807_);
v___y_2799_ = v_size_2807_;
goto v___jp_2798_;
}
else
{
lean_object* v___x_2808_; 
v___x_2808_ = lean_unsigned_to_nat(0u);
v___y_2799_ = v___x_2808_;
goto v___jp_2798_;
}
v___jp_2787_:
{
lean_object* v___x_2791_; lean_object* v___x_2793_; 
v___x_2791_ = lean_nat_add(v___y_2788_, v___y_2790_);
lean_dec(v___y_2790_);
lean_dec(v___y_2788_);
if (v_isShared_2784_ == 0)
{
lean_ctor_set(v___x_2783_, 4, v_r_2751_);
lean_ctor_set(v___x_2783_, 3, v_r_2777_);
lean_ctor_set(v___x_2783_, 2, v_v_2749_);
lean_ctor_set(v___x_2783_, 1, v_k_2748_);
lean_ctor_set(v___x_2783_, 0, v___x_2791_);
v___x_2793_ = v___x_2783_;
goto v_reusejp_2792_;
}
else
{
lean_object* v_reuseFailAlloc_2797_; 
v_reuseFailAlloc_2797_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2797_, 0, v___x_2791_);
lean_ctor_set(v_reuseFailAlloc_2797_, 1, v_k_2748_);
lean_ctor_set(v_reuseFailAlloc_2797_, 2, v_v_2749_);
lean_ctor_set(v_reuseFailAlloc_2797_, 3, v_r_2777_);
lean_ctor_set(v_reuseFailAlloc_2797_, 4, v_r_2751_);
v___x_2793_ = v_reuseFailAlloc_2797_;
goto v_reusejp_2792_;
}
v_reusejp_2792_:
{
lean_object* v___x_2795_; 
if (v_isShared_2772_ == 0)
{
lean_ctor_set(v___x_2771_, 4, v___x_2793_);
lean_ctor_set(v___x_2771_, 3, v___y_2789_);
lean_ctor_set(v___x_2771_, 2, v_v_2775_);
lean_ctor_set(v___x_2771_, 1, v_k_2774_);
lean_ctor_set(v___x_2771_, 0, v___x_2786_);
v___x_2795_ = v___x_2771_;
goto v_reusejp_2794_;
}
else
{
lean_object* v_reuseFailAlloc_2796_; 
v_reuseFailAlloc_2796_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2796_, 0, v___x_2786_);
lean_ctor_set(v_reuseFailAlloc_2796_, 1, v_k_2774_);
lean_ctor_set(v_reuseFailAlloc_2796_, 2, v_v_2775_);
lean_ctor_set(v_reuseFailAlloc_2796_, 3, v___y_2789_);
lean_ctor_set(v_reuseFailAlloc_2796_, 4, v___x_2793_);
v___x_2795_ = v_reuseFailAlloc_2796_;
goto v_reusejp_2794_;
}
v_reusejp_2794_:
{
return v___x_2795_;
}
}
}
v___jp_2798_:
{
lean_object* v___x_2800_; lean_object* v___x_2802_; 
v___x_2800_ = lean_nat_add(v___x_2785_, v___y_2799_);
lean_dec(v___y_2799_);
lean_dec(v___x_2785_);
if (v_isShared_2756_ == 0)
{
lean_ctor_set(v___x_2755_, 4, v_l_2776_);
lean_ctor_set(v___x_2755_, 3, v_tree_2758_);
lean_ctor_set(v___x_2755_, 2, v_v_2760_);
lean_ctor_set(v___x_2755_, 1, v_k_2759_);
lean_ctor_set(v___x_2755_, 0, v___x_2800_);
v___x_2802_ = v___x_2755_;
goto v_reusejp_2801_;
}
else
{
lean_object* v_reuseFailAlloc_2806_; 
v_reuseFailAlloc_2806_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2806_, 0, v___x_2800_);
lean_ctor_set(v_reuseFailAlloc_2806_, 1, v_k_2759_);
lean_ctor_set(v_reuseFailAlloc_2806_, 2, v_v_2760_);
lean_ctor_set(v_reuseFailAlloc_2806_, 3, v_tree_2758_);
lean_ctor_set(v_reuseFailAlloc_2806_, 4, v_l_2776_);
v___x_2802_ = v_reuseFailAlloc_2806_;
goto v_reusejp_2801_;
}
v_reusejp_2801_:
{
lean_object* v___x_2803_; 
v___x_2803_ = lean_nat_add(v___x_2752_, v_size_2778_);
if (!lean_is_scalar(v_r_2777_))
{
lean_object* v_size_2804_; 
v_size_2804_ = lean_ctor_get(v_r_2777_, 0);
lean_inc(v_size_2804_);
v___y_2788_ = v___x_2803_;
v___y_2789_ = v___x_2802_;
v___y_2790_ = v_size_2804_;
goto v___jp_2787_;
}
else
{
lean_object* v___x_2805_; 
v___x_2805_ = lean_unsigned_to_nat(0u);
v___y_2788_ = v___x_2803_;
v___y_2789_ = v___x_2802_;
v___y_2790_ = v___x_2805_;
goto v___jp_2787_;
}
}
}
}
}
else
{
lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2819_; 
v___x_2815_ = lean_nat_add(v___x_2752_, v_size_2761_);
v___x_2816_ = lean_nat_add(v___x_2815_, v_size_2747_);
lean_dec(v_size_2747_);
v___x_2817_ = lean_nat_add(v___x_2815_, v_size_2773_);
lean_dec(v___x_2815_);
if (v_isShared_2772_ == 0)
{
lean_ctor_set(v___x_2771_, 4, v_l_2750_);
lean_ctor_set(v___x_2771_, 3, v_tree_2758_);
lean_ctor_set(v___x_2771_, 2, v_v_2760_);
lean_ctor_set(v___x_2771_, 1, v_k_2759_);
lean_ctor_set(v___x_2771_, 0, v___x_2817_);
v___x_2819_ = v___x_2771_;
goto v_reusejp_2818_;
}
else
{
lean_object* v_reuseFailAlloc_2823_; 
v_reuseFailAlloc_2823_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2823_, 0, v___x_2817_);
lean_ctor_set(v_reuseFailAlloc_2823_, 1, v_k_2759_);
lean_ctor_set(v_reuseFailAlloc_2823_, 2, v_v_2760_);
lean_ctor_set(v_reuseFailAlloc_2823_, 3, v_tree_2758_);
lean_ctor_set(v_reuseFailAlloc_2823_, 4, v_l_2750_);
v___x_2819_ = v_reuseFailAlloc_2823_;
goto v_reusejp_2818_;
}
v_reusejp_2818_:
{
lean_object* v___x_2821_; 
if (v_isShared_2756_ == 0)
{
lean_ctor_set(v___x_2755_, 4, v_r_2751_);
lean_ctor_set(v___x_2755_, 3, v___x_2819_);
lean_ctor_set(v___x_2755_, 2, v_v_2749_);
lean_ctor_set(v___x_2755_, 1, v_k_2748_);
lean_ctor_set(v___x_2755_, 0, v___x_2816_);
v___x_2821_ = v___x_2755_;
goto v_reusejp_2820_;
}
else
{
lean_object* v_reuseFailAlloc_2822_; 
v_reuseFailAlloc_2822_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2822_, 0, v___x_2816_);
lean_ctor_set(v_reuseFailAlloc_2822_, 1, v_k_2748_);
lean_ctor_set(v_reuseFailAlloc_2822_, 2, v_v_2749_);
lean_ctor_set(v_reuseFailAlloc_2822_, 3, v___x_2819_);
lean_ctor_set(v_reuseFailAlloc_2822_, 4, v_r_2751_);
v___x_2821_ = v_reuseFailAlloc_2822_;
goto v_reusejp_2820_;
}
v_reusejp_2820_:
{
return v___x_2821_;
}
}
}
}
}
}
else
{
lean_object* v___x_2831_; uint8_t v_isShared_2832_; uint8_t v_isSharedCheck_2883_; 
lean_inc(v_r_2751_);
lean_inc(v_v_2749_);
lean_inc(v_k_2748_);
lean_inc(v_size_2747_);
v_isSharedCheck_2883_ = !lean_is_exclusive(v_r_2581_);
if (v_isSharedCheck_2883_ == 0)
{
lean_object* v_unused_2884_; lean_object* v_unused_2885_; lean_object* v_unused_2886_; lean_object* v_unused_2887_; lean_object* v_unused_2888_; 
v_unused_2884_ = lean_ctor_get(v_r_2581_, 4);
lean_dec(v_unused_2884_);
v_unused_2885_ = lean_ctor_get(v_r_2581_, 3);
lean_dec(v_unused_2885_);
v_unused_2886_ = lean_ctor_get(v_r_2581_, 2);
lean_dec(v_unused_2886_);
v_unused_2887_ = lean_ctor_get(v_r_2581_, 1);
lean_dec(v_unused_2887_);
v_unused_2888_ = lean_ctor_get(v_r_2581_, 0);
lean_dec(v_unused_2888_);
v___x_2831_ = v_r_2581_;
v_isShared_2832_ = v_isSharedCheck_2883_;
goto v_resetjp_2830_;
}
else
{
lean_dec(v_r_2581_);
v___x_2831_ = lean_box(0);
v_isShared_2832_ = v_isSharedCheck_2883_;
goto v_resetjp_2830_;
}
v_resetjp_2830_:
{
if (!lean_is_scalar(v_l_2750_))
{
if (!lean_is_scalar(v_r_2751_))
{
lean_object* v_k_2833_; lean_object* v_v_2834_; lean_object* v_size_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2839_; 
lean_inc(v_tree_2758_);
v_k_2833_ = lean_ctor_get(v___x_2757_, 0);
lean_inc(v_k_2833_);
v_v_2834_ = lean_ctor_get(v___x_2757_, 1);
lean_inc(v_v_2834_);
lean_dec_ref(v___x_2757_);
v_size_2835_ = lean_ctor_get(v_l_2750_, 0);
v___x_2836_ = lean_nat_add(v___x_2752_, v_size_2747_);
lean_dec(v_size_2747_);
v___x_2837_ = lean_nat_add(v___x_2752_, v_size_2835_);
if (v_isShared_2832_ == 0)
{
lean_ctor_set(v___x_2831_, 4, v_l_2750_);
lean_ctor_set(v___x_2831_, 3, v_tree_2758_);
lean_ctor_set(v___x_2831_, 2, v_v_2834_);
lean_ctor_set(v___x_2831_, 1, v_k_2833_);
lean_ctor_set(v___x_2831_, 0, v___x_2837_);
v___x_2839_ = v___x_2831_;
goto v_reusejp_2838_;
}
else
{
lean_object* v_reuseFailAlloc_2843_; 
v_reuseFailAlloc_2843_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2843_, 0, v___x_2837_);
lean_ctor_set(v_reuseFailAlloc_2843_, 1, v_k_2833_);
lean_ctor_set(v_reuseFailAlloc_2843_, 2, v_v_2834_);
lean_ctor_set(v_reuseFailAlloc_2843_, 3, v_tree_2758_);
lean_ctor_set(v_reuseFailAlloc_2843_, 4, v_l_2750_);
v___x_2839_ = v_reuseFailAlloc_2843_;
goto v_reusejp_2838_;
}
v_reusejp_2838_:
{
lean_object* v___x_2841_; 
if (v_isShared_2756_ == 0)
{
lean_ctor_set(v___x_2755_, 4, v_r_2751_);
lean_ctor_set(v___x_2755_, 3, v___x_2839_);
lean_ctor_set(v___x_2755_, 2, v_v_2749_);
lean_ctor_set(v___x_2755_, 1, v_k_2748_);
lean_ctor_set(v___x_2755_, 0, v___x_2836_);
v___x_2841_ = v___x_2755_;
goto v_reusejp_2840_;
}
else
{
lean_object* v_reuseFailAlloc_2842_; 
v_reuseFailAlloc_2842_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2842_, 0, v___x_2836_);
lean_ctor_set(v_reuseFailAlloc_2842_, 1, v_k_2748_);
lean_ctor_set(v_reuseFailAlloc_2842_, 2, v_v_2749_);
lean_ctor_set(v_reuseFailAlloc_2842_, 3, v___x_2839_);
lean_ctor_set(v_reuseFailAlloc_2842_, 4, v_r_2751_);
v___x_2841_ = v_reuseFailAlloc_2842_;
goto v_reusejp_2840_;
}
v_reusejp_2840_:
{
return v___x_2841_;
}
}
}
else
{
lean_object* v_k_2844_; lean_object* v_v_2845_; lean_object* v_k_2846_; lean_object* v_v_2847_; lean_object* v___x_2849_; uint8_t v_isShared_2850_; uint8_t v_isSharedCheck_2861_; 
lean_dec(v_size_2747_);
v_k_2844_ = lean_ctor_get(v___x_2757_, 0);
lean_inc(v_k_2844_);
v_v_2845_ = lean_ctor_get(v___x_2757_, 1);
lean_inc(v_v_2845_);
lean_dec_ref(v___x_2757_);
v_k_2846_ = lean_ctor_get(v_l_2750_, 1);
v_v_2847_ = lean_ctor_get(v_l_2750_, 2);
v_isSharedCheck_2861_ = !lean_is_exclusive(v_l_2750_);
if (v_isSharedCheck_2861_ == 0)
{
lean_object* v_unused_2862_; lean_object* v_unused_2863_; lean_object* v_unused_2864_; 
v_unused_2862_ = lean_ctor_get(v_l_2750_, 4);
lean_dec(v_unused_2862_);
v_unused_2863_ = lean_ctor_get(v_l_2750_, 3);
lean_dec(v_unused_2863_);
v_unused_2864_ = lean_ctor_get(v_l_2750_, 0);
lean_dec(v_unused_2864_);
v___x_2849_ = v_l_2750_;
v_isShared_2850_ = v_isSharedCheck_2861_;
goto v_resetjp_2848_;
}
else
{
lean_inc(v_v_2847_);
lean_inc(v_k_2846_);
lean_dec(v_l_2750_);
v___x_2849_ = lean_box(0);
v_isShared_2850_ = v_isSharedCheck_2861_;
goto v_resetjp_2848_;
}
v_resetjp_2848_:
{
lean_object* v___x_2851_; lean_object* v___x_2853_; 
v___x_2851_ = lean_unsigned_to_nat(3u);
if (v_isShared_2850_ == 0)
{
lean_ctor_set(v___x_2849_, 4, v_r_2751_);
lean_ctor_set(v___x_2849_, 3, v_r_2751_);
lean_ctor_set(v___x_2849_, 2, v_v_2845_);
lean_ctor_set(v___x_2849_, 1, v_k_2844_);
lean_ctor_set(v___x_2849_, 0, v___x_2752_);
v___x_2853_ = v___x_2849_;
goto v_reusejp_2852_;
}
else
{
lean_object* v_reuseFailAlloc_2860_; 
v_reuseFailAlloc_2860_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2860_, 0, v___x_2752_);
lean_ctor_set(v_reuseFailAlloc_2860_, 1, v_k_2844_);
lean_ctor_set(v_reuseFailAlloc_2860_, 2, v_v_2845_);
lean_ctor_set(v_reuseFailAlloc_2860_, 3, v_r_2751_);
lean_ctor_set(v_reuseFailAlloc_2860_, 4, v_r_2751_);
v___x_2853_ = v_reuseFailAlloc_2860_;
goto v_reusejp_2852_;
}
v_reusejp_2852_:
{
lean_object* v___x_2855_; 
if (v_isShared_2832_ == 0)
{
lean_ctor_set(v___x_2831_, 3, v_r_2751_);
lean_ctor_set(v___x_2831_, 0, v___x_2752_);
v___x_2855_ = v___x_2831_;
goto v_reusejp_2854_;
}
else
{
lean_object* v_reuseFailAlloc_2859_; 
v_reuseFailAlloc_2859_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2859_, 0, v___x_2752_);
lean_ctor_set(v_reuseFailAlloc_2859_, 1, v_k_2748_);
lean_ctor_set(v_reuseFailAlloc_2859_, 2, v_v_2749_);
lean_ctor_set(v_reuseFailAlloc_2859_, 3, v_r_2751_);
lean_ctor_set(v_reuseFailAlloc_2859_, 4, v_r_2751_);
v___x_2855_ = v_reuseFailAlloc_2859_;
goto v_reusejp_2854_;
}
v_reusejp_2854_:
{
lean_object* v___x_2857_; 
if (v_isShared_2756_ == 0)
{
lean_ctor_set(v___x_2755_, 4, v___x_2855_);
lean_ctor_set(v___x_2755_, 3, v___x_2853_);
lean_ctor_set(v___x_2755_, 2, v_v_2847_);
lean_ctor_set(v___x_2755_, 1, v_k_2846_);
lean_ctor_set(v___x_2755_, 0, v___x_2851_);
v___x_2857_ = v___x_2755_;
goto v_reusejp_2856_;
}
else
{
lean_object* v_reuseFailAlloc_2858_; 
v_reuseFailAlloc_2858_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2858_, 0, v___x_2851_);
lean_ctor_set(v_reuseFailAlloc_2858_, 1, v_k_2846_);
lean_ctor_set(v_reuseFailAlloc_2858_, 2, v_v_2847_);
lean_ctor_set(v_reuseFailAlloc_2858_, 3, v___x_2853_);
lean_ctor_set(v_reuseFailAlloc_2858_, 4, v___x_2855_);
v___x_2857_ = v_reuseFailAlloc_2858_;
goto v_reusejp_2856_;
}
v_reusejp_2856_:
{
return v___x_2857_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_2751_))
{
lean_object* v_k_2865_; lean_object* v_v_2866_; lean_object* v___x_2867_; lean_object* v___x_2869_; 
lean_dec(v_size_2747_);
v_k_2865_ = lean_ctor_get(v___x_2757_, 0);
lean_inc(v_k_2865_);
v_v_2866_ = lean_ctor_get(v___x_2757_, 1);
lean_inc(v_v_2866_);
lean_dec_ref(v___x_2757_);
v___x_2867_ = lean_unsigned_to_nat(3u);
if (v_isShared_2832_ == 0)
{
lean_ctor_set(v___x_2831_, 4, v_l_2750_);
lean_ctor_set(v___x_2831_, 2, v_v_2866_);
lean_ctor_set(v___x_2831_, 1, v_k_2865_);
lean_ctor_set(v___x_2831_, 0, v___x_2752_);
v___x_2869_ = v___x_2831_;
goto v_reusejp_2868_;
}
else
{
lean_object* v_reuseFailAlloc_2873_; 
v_reuseFailAlloc_2873_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2873_, 0, v___x_2752_);
lean_ctor_set(v_reuseFailAlloc_2873_, 1, v_k_2865_);
lean_ctor_set(v_reuseFailAlloc_2873_, 2, v_v_2866_);
lean_ctor_set(v_reuseFailAlloc_2873_, 3, v_l_2750_);
lean_ctor_set(v_reuseFailAlloc_2873_, 4, v_l_2750_);
v___x_2869_ = v_reuseFailAlloc_2873_;
goto v_reusejp_2868_;
}
v_reusejp_2868_:
{
lean_object* v___x_2871_; 
if (v_isShared_2756_ == 0)
{
lean_ctor_set(v___x_2755_, 4, v_r_2751_);
lean_ctor_set(v___x_2755_, 3, v___x_2869_);
lean_ctor_set(v___x_2755_, 2, v_v_2749_);
lean_ctor_set(v___x_2755_, 1, v_k_2748_);
lean_ctor_set(v___x_2755_, 0, v___x_2867_);
v___x_2871_ = v___x_2755_;
goto v_reusejp_2870_;
}
else
{
lean_object* v_reuseFailAlloc_2872_; 
v_reuseFailAlloc_2872_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2872_, 0, v___x_2867_);
lean_ctor_set(v_reuseFailAlloc_2872_, 1, v_k_2748_);
lean_ctor_set(v_reuseFailAlloc_2872_, 2, v_v_2749_);
lean_ctor_set(v_reuseFailAlloc_2872_, 3, v___x_2869_);
lean_ctor_set(v_reuseFailAlloc_2872_, 4, v_r_2751_);
v___x_2871_ = v_reuseFailAlloc_2872_;
goto v_reusejp_2870_;
}
v_reusejp_2870_:
{
return v___x_2871_;
}
}
}
else
{
lean_object* v_k_2874_; lean_object* v_v_2875_; lean_object* v___x_2877_; 
v_k_2874_ = lean_ctor_get(v___x_2757_, 0);
lean_inc(v_k_2874_);
v_v_2875_ = lean_ctor_get(v___x_2757_, 1);
lean_inc(v_v_2875_);
lean_dec_ref(v___x_2757_);
if (v_isShared_2832_ == 0)
{
lean_ctor_set(v___x_2831_, 3, v_r_2751_);
v___x_2877_ = v___x_2831_;
goto v_reusejp_2876_;
}
else
{
lean_object* v_reuseFailAlloc_2882_; 
v_reuseFailAlloc_2882_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2882_, 0, v_size_2747_);
lean_ctor_set(v_reuseFailAlloc_2882_, 1, v_k_2748_);
lean_ctor_set(v_reuseFailAlloc_2882_, 2, v_v_2749_);
lean_ctor_set(v_reuseFailAlloc_2882_, 3, v_r_2751_);
lean_ctor_set(v_reuseFailAlloc_2882_, 4, v_r_2751_);
v___x_2877_ = v_reuseFailAlloc_2882_;
goto v_reusejp_2876_;
}
v_reusejp_2876_:
{
lean_object* v___x_2878_; lean_object* v___x_2880_; 
v___x_2878_ = lean_unsigned_to_nat(2u);
if (v_isShared_2756_ == 0)
{
lean_ctor_set(v___x_2755_, 4, v___x_2877_);
lean_ctor_set(v___x_2755_, 3, v_r_2751_);
lean_ctor_set(v___x_2755_, 2, v_v_2875_);
lean_ctor_set(v___x_2755_, 1, v_k_2874_);
lean_ctor_set(v___x_2755_, 0, v___x_2878_);
v___x_2880_ = v___x_2755_;
goto v_reusejp_2879_;
}
else
{
lean_object* v_reuseFailAlloc_2881_; 
v_reuseFailAlloc_2881_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2881_, 0, v___x_2878_);
lean_ctor_set(v_reuseFailAlloc_2881_, 1, v_k_2874_);
lean_ctor_set(v_reuseFailAlloc_2881_, 2, v_v_2875_);
lean_ctor_set(v_reuseFailAlloc_2881_, 3, v_r_2751_);
lean_ctor_set(v_reuseFailAlloc_2881_, 4, v___x_2877_);
v___x_2880_ = v_reuseFailAlloc_2881_;
goto v_reusejp_2879_;
}
v_reusejp_2879_:
{
return v___x_2880_;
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
lean_object* v___x_2896_; uint8_t v_isShared_2897_; uint8_t v_isSharedCheck_3038_; 
lean_inc(v_r_2751_);
lean_inc(v_v_2749_);
lean_inc(v_k_2748_);
v_isSharedCheck_3038_ = !lean_is_exclusive(v_r_2581_);
if (v_isSharedCheck_3038_ == 0)
{
lean_object* v_unused_3039_; lean_object* v_unused_3040_; lean_object* v_unused_3041_; lean_object* v_unused_3042_; lean_object* v_unused_3043_; 
v_unused_3039_ = lean_ctor_get(v_r_2581_, 4);
lean_dec(v_unused_3039_);
v_unused_3040_ = lean_ctor_get(v_r_2581_, 3);
lean_dec(v_unused_3040_);
v_unused_3041_ = lean_ctor_get(v_r_2581_, 2);
lean_dec(v_unused_3041_);
v_unused_3042_ = lean_ctor_get(v_r_2581_, 1);
lean_dec(v_unused_3042_);
v_unused_3043_ = lean_ctor_get(v_r_2581_, 0);
lean_dec(v_unused_3043_);
v___x_2896_ = v_r_2581_;
v_isShared_2897_ = v_isSharedCheck_3038_;
goto v_resetjp_2895_;
}
else
{
lean_dec(v_r_2581_);
v___x_2896_ = lean_box(0);
v_isShared_2897_ = v_isSharedCheck_3038_;
goto v_resetjp_2895_;
}
v_resetjp_2895_:
{
lean_object* v___x_2898_; lean_object* v_tree_2899_; 
v___x_2898_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_2748_, v_v_2749_, v_l_2750_, v_r_2751_);
v_tree_2899_ = lean_ctor_get(v___x_2898_, 2);
if (!lean_is_scalar(v_tree_2899_))
{
lean_object* v_k_2900_; lean_object* v_v_2901_; lean_object* v_size_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; uint8_t v___x_2905_; 
lean_inc_ref(v_tree_2899_);
v_k_2900_ = lean_ctor_get(v___x_2898_, 0);
lean_inc(v_k_2900_);
v_v_2901_ = lean_ctor_get(v___x_2898_, 1);
lean_inc(v_v_2901_);
lean_dec_ref(v___x_2898_);
v_size_2902_ = lean_ctor_get(v_tree_2899_, 0);
v___x_2903_ = lean_unsigned_to_nat(3u);
v___x_2904_ = lean_nat_mul(v___x_2903_, v_size_2902_);
v___x_2905_ = lean_nat_dec_lt(v___x_2904_, v_size_2742_);
lean_dec(v___x_2904_);
if (v___x_2905_ == 0)
{
lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2909_; 
lean_dec(v_r_2746_);
v___x_2906_ = lean_nat_add(v___x_2752_, v_size_2742_);
v___x_2907_ = lean_nat_add(v___x_2906_, v_size_2902_);
lean_dec(v___x_2906_);
if (v_isShared_2897_ == 0)
{
lean_ctor_set(v___x_2896_, 4, v_tree_2899_);
lean_ctor_set(v___x_2896_, 3, v_l_2580_);
lean_ctor_set(v___x_2896_, 2, v_v_2901_);
lean_ctor_set(v___x_2896_, 1, v_k_2900_);
lean_ctor_set(v___x_2896_, 0, v___x_2907_);
v___x_2909_ = v___x_2896_;
goto v_reusejp_2908_;
}
else
{
lean_object* v_reuseFailAlloc_2910_; 
v_reuseFailAlloc_2910_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2910_, 0, v___x_2907_);
lean_ctor_set(v_reuseFailAlloc_2910_, 1, v_k_2900_);
lean_ctor_set(v_reuseFailAlloc_2910_, 2, v_v_2901_);
lean_ctor_set(v_reuseFailAlloc_2910_, 3, v_l_2580_);
lean_ctor_set(v_reuseFailAlloc_2910_, 4, v_tree_2899_);
v___x_2909_ = v_reuseFailAlloc_2910_;
goto v_reusejp_2908_;
}
v_reusejp_2908_:
{
return v___x_2909_;
}
}
else
{
lean_object* v___x_2912_; uint8_t v_isShared_2913_; uint8_t v_isSharedCheck_2967_; 
lean_inc(v_l_2745_);
lean_inc(v_v_2744_);
lean_inc(v_k_2743_);
lean_inc(v_size_2742_);
v_isSharedCheck_2967_ = !lean_is_exclusive(v_l_2580_);
if (v_isSharedCheck_2967_ == 0)
{
lean_object* v_unused_2968_; lean_object* v_unused_2969_; lean_object* v_unused_2970_; lean_object* v_unused_2971_; lean_object* v_unused_2972_; 
v_unused_2968_ = lean_ctor_get(v_l_2580_, 4);
lean_dec(v_unused_2968_);
v_unused_2969_ = lean_ctor_get(v_l_2580_, 3);
lean_dec(v_unused_2969_);
v_unused_2970_ = lean_ctor_get(v_l_2580_, 2);
lean_dec(v_unused_2970_);
v_unused_2971_ = lean_ctor_get(v_l_2580_, 1);
lean_dec(v_unused_2971_);
v_unused_2972_ = lean_ctor_get(v_l_2580_, 0);
lean_dec(v_unused_2972_);
v___x_2912_ = v_l_2580_;
v_isShared_2913_ = v_isSharedCheck_2967_;
goto v_resetjp_2911_;
}
else
{
lean_dec(v_l_2580_);
v___x_2912_ = lean_box(0);
v_isShared_2913_ = v_isSharedCheck_2967_;
goto v_resetjp_2911_;
}
v_resetjp_2911_:
{
lean_object* v_size_2914_; lean_object* v_size_2915_; lean_object* v_k_2916_; lean_object* v_v_2917_; lean_object* v_l_2918_; lean_object* v_r_2919_; lean_object* v___x_2920_; lean_object* v___x_2921_; uint8_t v___x_2922_; 
v_size_2914_ = lean_ctor_get(v_l_2745_, 0);
v_size_2915_ = lean_ctor_get(v_r_2746_, 0);
v_k_2916_ = lean_ctor_get(v_r_2746_, 1);
v_v_2917_ = lean_ctor_get(v_r_2746_, 2);
v_l_2918_ = lean_ctor_get(v_r_2746_, 3);
v_r_2919_ = lean_ctor_get(v_r_2746_, 4);
v___x_2920_ = lean_unsigned_to_nat(2u);
v___x_2921_ = lean_nat_mul(v___x_2920_, v_size_2914_);
v___x_2922_ = lean_nat_dec_lt(v_size_2915_, v___x_2921_);
lean_dec(v___x_2921_);
if (v___x_2922_ == 0)
{
lean_object* v___x_2924_; uint8_t v_isShared_2925_; uint8_t v_isSharedCheck_2951_; 
lean_inc(v_r_2919_);
lean_inc(v_l_2918_);
lean_inc(v_v_2917_);
lean_inc(v_k_2916_);
v_isSharedCheck_2951_ = !lean_is_exclusive(v_r_2746_);
if (v_isSharedCheck_2951_ == 0)
{
lean_object* v_unused_2952_; lean_object* v_unused_2953_; lean_object* v_unused_2954_; lean_object* v_unused_2955_; lean_object* v_unused_2956_; 
v_unused_2952_ = lean_ctor_get(v_r_2746_, 4);
lean_dec(v_unused_2952_);
v_unused_2953_ = lean_ctor_get(v_r_2746_, 3);
lean_dec(v_unused_2953_);
v_unused_2954_ = lean_ctor_get(v_r_2746_, 2);
lean_dec(v_unused_2954_);
v_unused_2955_ = lean_ctor_get(v_r_2746_, 1);
lean_dec(v_unused_2955_);
v_unused_2956_ = lean_ctor_get(v_r_2746_, 0);
lean_dec(v_unused_2956_);
v___x_2924_ = v_r_2746_;
v_isShared_2925_ = v_isSharedCheck_2951_;
goto v_resetjp_2923_;
}
else
{
lean_dec(v_r_2746_);
v___x_2924_ = lean_box(0);
v_isShared_2925_ = v_isSharedCheck_2951_;
goto v_resetjp_2923_;
}
v_resetjp_2923_:
{
lean_object* v___x_2926_; lean_object* v___x_2927_; lean_object* v___y_2929_; lean_object* v___y_2930_; lean_object* v___y_2931_; lean_object* v___x_2939_; lean_object* v___y_2941_; 
v___x_2926_ = lean_nat_add(v___x_2752_, v_size_2742_);
lean_dec(v_size_2742_);
v___x_2927_ = lean_nat_add(v___x_2926_, v_size_2902_);
lean_dec(v___x_2926_);
v___x_2939_ = lean_nat_add(v___x_2752_, v_size_2914_);
if (!lean_is_scalar(v_l_2918_))
{
lean_object* v_size_2949_; 
v_size_2949_ = lean_ctor_get(v_l_2918_, 0);
lean_inc(v_size_2949_);
v___y_2941_ = v_size_2949_;
goto v___jp_2940_;
}
else
{
lean_object* v___x_2950_; 
v___x_2950_ = lean_unsigned_to_nat(0u);
v___y_2941_ = v___x_2950_;
goto v___jp_2940_;
}
v___jp_2928_:
{
lean_object* v___x_2932_; lean_object* v___x_2934_; 
v___x_2932_ = lean_nat_add(v___y_2929_, v___y_2931_);
lean_dec(v___y_2931_);
lean_dec(v___y_2929_);
if (v_isShared_2925_ == 0)
{
lean_ctor_set(v___x_2924_, 4, v_tree_2899_);
lean_ctor_set(v___x_2924_, 3, v_r_2919_);
lean_ctor_set(v___x_2924_, 2, v_v_2901_);
lean_ctor_set(v___x_2924_, 1, v_k_2900_);
lean_ctor_set(v___x_2924_, 0, v___x_2932_);
v___x_2934_ = v___x_2924_;
goto v_reusejp_2933_;
}
else
{
lean_object* v_reuseFailAlloc_2938_; 
v_reuseFailAlloc_2938_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2938_, 0, v___x_2932_);
lean_ctor_set(v_reuseFailAlloc_2938_, 1, v_k_2900_);
lean_ctor_set(v_reuseFailAlloc_2938_, 2, v_v_2901_);
lean_ctor_set(v_reuseFailAlloc_2938_, 3, v_r_2919_);
lean_ctor_set(v_reuseFailAlloc_2938_, 4, v_tree_2899_);
v___x_2934_ = v_reuseFailAlloc_2938_;
goto v_reusejp_2933_;
}
v_reusejp_2933_:
{
lean_object* v___x_2936_; 
if (v_isShared_2897_ == 0)
{
lean_ctor_set(v___x_2896_, 4, v___x_2934_);
lean_ctor_set(v___x_2896_, 3, v___y_2930_);
lean_ctor_set(v___x_2896_, 2, v_v_2917_);
lean_ctor_set(v___x_2896_, 1, v_k_2916_);
lean_ctor_set(v___x_2896_, 0, v___x_2927_);
v___x_2936_ = v___x_2896_;
goto v_reusejp_2935_;
}
else
{
lean_object* v_reuseFailAlloc_2937_; 
v_reuseFailAlloc_2937_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2937_, 0, v___x_2927_);
lean_ctor_set(v_reuseFailAlloc_2937_, 1, v_k_2916_);
lean_ctor_set(v_reuseFailAlloc_2937_, 2, v_v_2917_);
lean_ctor_set(v_reuseFailAlloc_2937_, 3, v___y_2930_);
lean_ctor_set(v_reuseFailAlloc_2937_, 4, v___x_2934_);
v___x_2936_ = v_reuseFailAlloc_2937_;
goto v_reusejp_2935_;
}
v_reusejp_2935_:
{
return v___x_2936_;
}
}
}
v___jp_2940_:
{
lean_object* v___x_2942_; lean_object* v___x_2944_; 
v___x_2942_ = lean_nat_add(v___x_2939_, v___y_2941_);
lean_dec(v___y_2941_);
lean_dec(v___x_2939_);
if (v_isShared_2913_ == 0)
{
lean_ctor_set(v___x_2912_, 4, v_l_2918_);
lean_ctor_set(v___x_2912_, 0, v___x_2942_);
v___x_2944_ = v___x_2912_;
goto v_reusejp_2943_;
}
else
{
lean_object* v_reuseFailAlloc_2948_; 
v_reuseFailAlloc_2948_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2948_, 0, v___x_2942_);
lean_ctor_set(v_reuseFailAlloc_2948_, 1, v_k_2743_);
lean_ctor_set(v_reuseFailAlloc_2948_, 2, v_v_2744_);
lean_ctor_set(v_reuseFailAlloc_2948_, 3, v_l_2745_);
lean_ctor_set(v_reuseFailAlloc_2948_, 4, v_l_2918_);
v___x_2944_ = v_reuseFailAlloc_2948_;
goto v_reusejp_2943_;
}
v_reusejp_2943_:
{
lean_object* v___x_2945_; 
v___x_2945_ = lean_nat_add(v___x_2752_, v_size_2902_);
if (!lean_is_scalar(v_r_2919_))
{
lean_object* v_size_2946_; 
v_size_2946_ = lean_ctor_get(v_r_2919_, 0);
lean_inc(v_size_2946_);
v___y_2929_ = v___x_2945_;
v___y_2930_ = v___x_2944_;
v___y_2931_ = v_size_2946_;
goto v___jp_2928_;
}
else
{
lean_object* v___x_2947_; 
v___x_2947_ = lean_unsigned_to_nat(0u);
v___y_2929_ = v___x_2945_;
v___y_2930_ = v___x_2944_;
v___y_2931_ = v___x_2947_;
goto v___jp_2928_;
}
}
}
}
}
else
{
lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2962_; 
v___x_2957_ = lean_nat_add(v___x_2752_, v_size_2742_);
lean_dec(v_size_2742_);
v___x_2958_ = lean_nat_add(v___x_2957_, v_size_2902_);
lean_dec(v___x_2957_);
v___x_2959_ = lean_nat_add(v___x_2752_, v_size_2902_);
v___x_2960_ = lean_nat_add(v___x_2959_, v_size_2915_);
lean_dec(v___x_2959_);
if (v_isShared_2897_ == 0)
{
lean_ctor_set(v___x_2896_, 4, v_tree_2899_);
lean_ctor_set(v___x_2896_, 3, v_r_2746_);
lean_ctor_set(v___x_2896_, 2, v_v_2901_);
lean_ctor_set(v___x_2896_, 1, v_k_2900_);
lean_ctor_set(v___x_2896_, 0, v___x_2960_);
v___x_2962_ = v___x_2896_;
goto v_reusejp_2961_;
}
else
{
lean_object* v_reuseFailAlloc_2966_; 
v_reuseFailAlloc_2966_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2966_, 0, v___x_2960_);
lean_ctor_set(v_reuseFailAlloc_2966_, 1, v_k_2900_);
lean_ctor_set(v_reuseFailAlloc_2966_, 2, v_v_2901_);
lean_ctor_set(v_reuseFailAlloc_2966_, 3, v_r_2746_);
lean_ctor_set(v_reuseFailAlloc_2966_, 4, v_tree_2899_);
v___x_2962_ = v_reuseFailAlloc_2966_;
goto v_reusejp_2961_;
}
v_reusejp_2961_:
{
lean_object* v___x_2964_; 
if (v_isShared_2913_ == 0)
{
lean_ctor_set(v___x_2912_, 4, v___x_2962_);
lean_ctor_set(v___x_2912_, 0, v___x_2958_);
v___x_2964_ = v___x_2912_;
goto v_reusejp_2963_;
}
else
{
lean_object* v_reuseFailAlloc_2965_; 
v_reuseFailAlloc_2965_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2965_, 0, v___x_2958_);
lean_ctor_set(v_reuseFailAlloc_2965_, 1, v_k_2743_);
lean_ctor_set(v_reuseFailAlloc_2965_, 2, v_v_2744_);
lean_ctor_set(v_reuseFailAlloc_2965_, 3, v_l_2745_);
lean_ctor_set(v_reuseFailAlloc_2965_, 4, v___x_2962_);
v___x_2964_ = v_reuseFailAlloc_2965_;
goto v_reusejp_2963_;
}
v_reusejp_2963_:
{
return v___x_2964_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_2745_))
{
lean_object* v___x_2974_; uint8_t v_isShared_2975_; uint8_t v_isSharedCheck_2996_; 
lean_inc_ref(v_l_2745_);
lean_inc(v_v_2744_);
lean_inc(v_k_2743_);
lean_inc(v_size_2742_);
v_isSharedCheck_2996_ = !lean_is_exclusive(v_l_2580_);
if (v_isSharedCheck_2996_ == 0)
{
lean_object* v_unused_2997_; lean_object* v_unused_2998_; lean_object* v_unused_2999_; lean_object* v_unused_3000_; lean_object* v_unused_3001_; 
v_unused_2997_ = lean_ctor_get(v_l_2580_, 4);
lean_dec(v_unused_2997_);
v_unused_2998_ = lean_ctor_get(v_l_2580_, 3);
lean_dec(v_unused_2998_);
v_unused_2999_ = lean_ctor_get(v_l_2580_, 2);
lean_dec(v_unused_2999_);
v_unused_3000_ = lean_ctor_get(v_l_2580_, 1);
lean_dec(v_unused_3000_);
v_unused_3001_ = lean_ctor_get(v_l_2580_, 0);
lean_dec(v_unused_3001_);
v___x_2974_ = v_l_2580_;
v_isShared_2975_ = v_isSharedCheck_2996_;
goto v_resetjp_2973_;
}
else
{
lean_dec(v_l_2580_);
v___x_2974_ = lean_box(0);
v_isShared_2975_ = v_isSharedCheck_2996_;
goto v_resetjp_2973_;
}
v_resetjp_2973_:
{
if (!lean_is_scalar(v_r_2746_))
{
lean_object* v_k_2976_; lean_object* v_v_2977_; lean_object* v_size_2978_; lean_object* v___x_2979_; lean_object* v___x_2980_; lean_object* v___x_2982_; 
lean_inc(v_tree_2899_);
v_k_2976_ = lean_ctor_get(v___x_2898_, 0);
lean_inc(v_k_2976_);
v_v_2977_ = lean_ctor_get(v___x_2898_, 1);
lean_inc(v_v_2977_);
lean_dec_ref(v___x_2898_);
v_size_2978_ = lean_ctor_get(v_r_2746_, 0);
v___x_2979_ = lean_nat_add(v___x_2752_, v_size_2742_);
lean_dec(v_size_2742_);
v___x_2980_ = lean_nat_add(v___x_2752_, v_size_2978_);
if (v_isShared_2897_ == 0)
{
lean_ctor_set(v___x_2896_, 4, v_tree_2899_);
lean_ctor_set(v___x_2896_, 3, v_r_2746_);
lean_ctor_set(v___x_2896_, 2, v_v_2977_);
lean_ctor_set(v___x_2896_, 1, v_k_2976_);
lean_ctor_set(v___x_2896_, 0, v___x_2980_);
v___x_2982_ = v___x_2896_;
goto v_reusejp_2981_;
}
else
{
lean_object* v_reuseFailAlloc_2986_; 
v_reuseFailAlloc_2986_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2986_, 0, v___x_2980_);
lean_ctor_set(v_reuseFailAlloc_2986_, 1, v_k_2976_);
lean_ctor_set(v_reuseFailAlloc_2986_, 2, v_v_2977_);
lean_ctor_set(v_reuseFailAlloc_2986_, 3, v_r_2746_);
lean_ctor_set(v_reuseFailAlloc_2986_, 4, v_tree_2899_);
v___x_2982_ = v_reuseFailAlloc_2986_;
goto v_reusejp_2981_;
}
v_reusejp_2981_:
{
lean_object* v___x_2984_; 
if (v_isShared_2975_ == 0)
{
lean_ctor_set(v___x_2974_, 4, v___x_2982_);
lean_ctor_set(v___x_2974_, 0, v___x_2979_);
v___x_2984_ = v___x_2974_;
goto v_reusejp_2983_;
}
else
{
lean_object* v_reuseFailAlloc_2985_; 
v_reuseFailAlloc_2985_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2985_, 0, v___x_2979_);
lean_ctor_set(v_reuseFailAlloc_2985_, 1, v_k_2743_);
lean_ctor_set(v_reuseFailAlloc_2985_, 2, v_v_2744_);
lean_ctor_set(v_reuseFailAlloc_2985_, 3, v_l_2745_);
lean_ctor_set(v_reuseFailAlloc_2985_, 4, v___x_2982_);
v___x_2984_ = v_reuseFailAlloc_2985_;
goto v_reusejp_2983_;
}
v_reusejp_2983_:
{
return v___x_2984_;
}
}
}
else
{
lean_object* v_k_2987_; lean_object* v_v_2988_; lean_object* v___x_2989_; lean_object* v___x_2991_; 
lean_dec(v_size_2742_);
v_k_2987_ = lean_ctor_get(v___x_2898_, 0);
lean_inc(v_k_2987_);
v_v_2988_ = lean_ctor_get(v___x_2898_, 1);
lean_inc(v_v_2988_);
lean_dec_ref(v___x_2898_);
v___x_2989_ = lean_unsigned_to_nat(3u);
if (v_isShared_2897_ == 0)
{
lean_ctor_set(v___x_2896_, 4, v_r_2746_);
lean_ctor_set(v___x_2896_, 3, v_r_2746_);
lean_ctor_set(v___x_2896_, 2, v_v_2988_);
lean_ctor_set(v___x_2896_, 1, v_k_2987_);
lean_ctor_set(v___x_2896_, 0, v___x_2752_);
v___x_2991_ = v___x_2896_;
goto v_reusejp_2990_;
}
else
{
lean_object* v_reuseFailAlloc_2995_; 
v_reuseFailAlloc_2995_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2995_, 0, v___x_2752_);
lean_ctor_set(v_reuseFailAlloc_2995_, 1, v_k_2987_);
lean_ctor_set(v_reuseFailAlloc_2995_, 2, v_v_2988_);
lean_ctor_set(v_reuseFailAlloc_2995_, 3, v_r_2746_);
lean_ctor_set(v_reuseFailAlloc_2995_, 4, v_r_2746_);
v___x_2991_ = v_reuseFailAlloc_2995_;
goto v_reusejp_2990_;
}
v_reusejp_2990_:
{
lean_object* v___x_2993_; 
if (v_isShared_2975_ == 0)
{
lean_ctor_set(v___x_2974_, 4, v___x_2991_);
lean_ctor_set(v___x_2974_, 0, v___x_2989_);
v___x_2993_ = v___x_2974_;
goto v_reusejp_2992_;
}
else
{
lean_object* v_reuseFailAlloc_2994_; 
v_reuseFailAlloc_2994_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2994_, 0, v___x_2989_);
lean_ctor_set(v_reuseFailAlloc_2994_, 1, v_k_2743_);
lean_ctor_set(v_reuseFailAlloc_2994_, 2, v_v_2744_);
lean_ctor_set(v_reuseFailAlloc_2994_, 3, v_l_2745_);
lean_ctor_set(v_reuseFailAlloc_2994_, 4, v___x_2991_);
v___x_2993_ = v_reuseFailAlloc_2994_;
goto v_reusejp_2992_;
}
v_reusejp_2992_:
{
return v___x_2993_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_2746_))
{
lean_object* v___x_3003_; uint8_t v_isShared_3004_; uint8_t v_isSharedCheck_3026_; 
lean_inc(v_l_2745_);
lean_inc(v_v_2744_);
lean_inc(v_k_2743_);
v_isSharedCheck_3026_ = !lean_is_exclusive(v_l_2580_);
if (v_isSharedCheck_3026_ == 0)
{
lean_object* v_unused_3027_; lean_object* v_unused_3028_; lean_object* v_unused_3029_; lean_object* v_unused_3030_; lean_object* v_unused_3031_; 
v_unused_3027_ = lean_ctor_get(v_l_2580_, 4);
lean_dec(v_unused_3027_);
v_unused_3028_ = lean_ctor_get(v_l_2580_, 3);
lean_dec(v_unused_3028_);
v_unused_3029_ = lean_ctor_get(v_l_2580_, 2);
lean_dec(v_unused_3029_);
v_unused_3030_ = lean_ctor_get(v_l_2580_, 1);
lean_dec(v_unused_3030_);
v_unused_3031_ = lean_ctor_get(v_l_2580_, 0);
lean_dec(v_unused_3031_);
v___x_3003_ = v_l_2580_;
v_isShared_3004_ = v_isSharedCheck_3026_;
goto v_resetjp_3002_;
}
else
{
lean_dec(v_l_2580_);
v___x_3003_ = lean_box(0);
v_isShared_3004_ = v_isSharedCheck_3026_;
goto v_resetjp_3002_;
}
v_resetjp_3002_:
{
lean_object* v_k_3005_; lean_object* v_v_3006_; lean_object* v_k_3007_; lean_object* v_v_3008_; lean_object* v___x_3010_; uint8_t v_isShared_3011_; uint8_t v_isSharedCheck_3022_; 
v_k_3005_ = lean_ctor_get(v___x_2898_, 0);
lean_inc(v_k_3005_);
v_v_3006_ = lean_ctor_get(v___x_2898_, 1);
lean_inc(v_v_3006_);
lean_dec_ref(v___x_2898_);
v_k_3007_ = lean_ctor_get(v_r_2746_, 1);
v_v_3008_ = lean_ctor_get(v_r_2746_, 2);
v_isSharedCheck_3022_ = !lean_is_exclusive(v_r_2746_);
if (v_isSharedCheck_3022_ == 0)
{
lean_object* v_unused_3023_; lean_object* v_unused_3024_; lean_object* v_unused_3025_; 
v_unused_3023_ = lean_ctor_get(v_r_2746_, 4);
lean_dec(v_unused_3023_);
v_unused_3024_ = lean_ctor_get(v_r_2746_, 3);
lean_dec(v_unused_3024_);
v_unused_3025_ = lean_ctor_get(v_r_2746_, 0);
lean_dec(v_unused_3025_);
v___x_3010_ = v_r_2746_;
v_isShared_3011_ = v_isSharedCheck_3022_;
goto v_resetjp_3009_;
}
else
{
lean_inc(v_v_3008_);
lean_inc(v_k_3007_);
lean_dec(v_r_2746_);
v___x_3010_ = lean_box(0);
v_isShared_3011_ = v_isSharedCheck_3022_;
goto v_resetjp_3009_;
}
v_resetjp_3009_:
{
lean_object* v___x_3012_; lean_object* v___x_3014_; 
v___x_3012_ = lean_unsigned_to_nat(3u);
if (v_isShared_3011_ == 0)
{
lean_ctor_set(v___x_3010_, 4, v_l_2745_);
lean_ctor_set(v___x_3010_, 3, v_l_2745_);
lean_ctor_set(v___x_3010_, 2, v_v_2744_);
lean_ctor_set(v___x_3010_, 1, v_k_2743_);
lean_ctor_set(v___x_3010_, 0, v___x_2752_);
v___x_3014_ = v___x_3010_;
goto v_reusejp_3013_;
}
else
{
lean_object* v_reuseFailAlloc_3021_; 
v_reuseFailAlloc_3021_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3021_, 0, v___x_2752_);
lean_ctor_set(v_reuseFailAlloc_3021_, 1, v_k_2743_);
lean_ctor_set(v_reuseFailAlloc_3021_, 2, v_v_2744_);
lean_ctor_set(v_reuseFailAlloc_3021_, 3, v_l_2745_);
lean_ctor_set(v_reuseFailAlloc_3021_, 4, v_l_2745_);
v___x_3014_ = v_reuseFailAlloc_3021_;
goto v_reusejp_3013_;
}
v_reusejp_3013_:
{
lean_object* v___x_3016_; 
if (v_isShared_2897_ == 0)
{
lean_ctor_set(v___x_2896_, 4, v_l_2745_);
lean_ctor_set(v___x_2896_, 3, v_l_2745_);
lean_ctor_set(v___x_2896_, 2, v_v_3006_);
lean_ctor_set(v___x_2896_, 1, v_k_3005_);
lean_ctor_set(v___x_2896_, 0, v___x_2752_);
v___x_3016_ = v___x_2896_;
goto v_reusejp_3015_;
}
else
{
lean_object* v_reuseFailAlloc_3020_; 
v_reuseFailAlloc_3020_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3020_, 0, v___x_2752_);
lean_ctor_set(v_reuseFailAlloc_3020_, 1, v_k_3005_);
lean_ctor_set(v_reuseFailAlloc_3020_, 2, v_v_3006_);
lean_ctor_set(v_reuseFailAlloc_3020_, 3, v_l_2745_);
lean_ctor_set(v_reuseFailAlloc_3020_, 4, v_l_2745_);
v___x_3016_ = v_reuseFailAlloc_3020_;
goto v_reusejp_3015_;
}
v_reusejp_3015_:
{
lean_object* v___x_3018_; 
if (v_isShared_3004_ == 0)
{
lean_ctor_set(v___x_3003_, 4, v___x_3016_);
lean_ctor_set(v___x_3003_, 3, v___x_3014_);
lean_ctor_set(v___x_3003_, 2, v_v_3008_);
lean_ctor_set(v___x_3003_, 1, v_k_3007_);
lean_ctor_set(v___x_3003_, 0, v___x_3012_);
v___x_3018_ = v___x_3003_;
goto v_reusejp_3017_;
}
else
{
lean_object* v_reuseFailAlloc_3019_; 
v_reuseFailAlloc_3019_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3019_, 0, v___x_3012_);
lean_ctor_set(v_reuseFailAlloc_3019_, 1, v_k_3007_);
lean_ctor_set(v_reuseFailAlloc_3019_, 2, v_v_3008_);
lean_ctor_set(v_reuseFailAlloc_3019_, 3, v___x_3014_);
lean_ctor_set(v_reuseFailAlloc_3019_, 4, v___x_3016_);
v___x_3018_ = v_reuseFailAlloc_3019_;
goto v_reusejp_3017_;
}
v_reusejp_3017_:
{
return v___x_3018_;
}
}
}
}
}
}
else
{
lean_object* v_k_3032_; lean_object* v_v_3033_; lean_object* v___x_3034_; lean_object* v___x_3036_; 
v_k_3032_ = lean_ctor_get(v___x_2898_, 0);
lean_inc(v_k_3032_);
v_v_3033_ = lean_ctor_get(v___x_2898_, 1);
lean_inc(v_v_3033_);
lean_dec_ref(v___x_2898_);
v___x_3034_ = lean_unsigned_to_nat(2u);
if (v_isShared_2897_ == 0)
{
lean_ctor_set(v___x_2896_, 4, v_r_2746_);
lean_ctor_set(v___x_2896_, 3, v_l_2580_);
lean_ctor_set(v___x_2896_, 2, v_v_3033_);
lean_ctor_set(v___x_2896_, 1, v_k_3032_);
lean_ctor_set(v___x_2896_, 0, v___x_3034_);
v___x_3036_ = v___x_2896_;
goto v_reusejp_3035_;
}
else
{
lean_object* v_reuseFailAlloc_3037_; 
v_reuseFailAlloc_3037_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3037_, 0, v___x_3034_);
lean_ctor_set(v_reuseFailAlloc_3037_, 1, v_k_3032_);
lean_ctor_set(v_reuseFailAlloc_3037_, 2, v_v_3033_);
lean_ctor_set(v_reuseFailAlloc_3037_, 3, v_l_2580_);
lean_ctor_set(v_reuseFailAlloc_3037_, 4, v_r_2746_);
v___x_3036_ = v_reuseFailAlloc_3037_;
goto v_reusejp_3035_;
}
v_reusejp_3035_:
{
return v___x_3036_;
}
}
}
}
}
}
}
else
{
return v_l_2580_;
}
}
else
{
return v_r_2581_;
}
}
}
else
{
lean_object* v_impl_3044_; lean_object* v___x_3045_; 
v_impl_3044_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_2576_, v_l_2580_);
v___x_3045_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_3044_))
{
if (!lean_is_scalar(v_r_2581_))
{
lean_object* v_size_3046_; lean_object* v_size_3047_; lean_object* v_k_3048_; lean_object* v_v_3049_; lean_object* v_l_3050_; lean_object* v_r_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; uint8_t v___x_3054_; 
v_size_3046_ = lean_ctor_get(v_impl_3044_, 0);
v_size_3047_ = lean_ctor_get(v_r_2581_, 0);
v_k_3048_ = lean_ctor_get(v_r_2581_, 1);
v_v_3049_ = lean_ctor_get(v_r_2581_, 2);
v_l_3050_ = lean_ctor_get(v_r_2581_, 3);
lean_inc(v_l_3050_);
v_r_3051_ = lean_ctor_get(v_r_2581_, 4);
v___x_3052_ = lean_unsigned_to_nat(3u);
v___x_3053_ = lean_nat_mul(v___x_3052_, v_size_3046_);
v___x_3054_ = lean_nat_dec_lt(v___x_3053_, v_size_3047_);
lean_dec(v___x_3053_);
if (v___x_3054_ == 0)
{
lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3058_; 
lean_dec(v_l_3050_);
v___x_3055_ = lean_nat_add(v___x_3045_, v_size_3046_);
v___x_3056_ = lean_nat_add(v___x_3055_, v_size_3047_);
lean_dec(v___x_3055_);
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 3, v_impl_3044_);
lean_ctor_set(v___x_2583_, 0, v___x_3056_);
v___x_3058_ = v___x_2583_;
goto v_reusejp_3057_;
}
else
{
lean_object* v_reuseFailAlloc_3059_; 
v_reuseFailAlloc_3059_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3059_, 0, v___x_3056_);
lean_ctor_set(v_reuseFailAlloc_3059_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_3059_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_3059_, 3, v_impl_3044_);
lean_ctor_set(v_reuseFailAlloc_3059_, 4, v_r_2581_);
v___x_3058_ = v_reuseFailAlloc_3059_;
goto v_reusejp_3057_;
}
v_reusejp_3057_:
{
return v___x_3058_;
}
}
else
{
lean_object* v___x_3061_; uint8_t v_isShared_3062_; uint8_t v_isSharedCheck_3114_; 
lean_inc(v_r_3051_);
lean_inc(v_v_3049_);
lean_inc(v_k_3048_);
lean_inc(v_size_3047_);
v_isSharedCheck_3114_ = !lean_is_exclusive(v_r_2581_);
if (v_isSharedCheck_3114_ == 0)
{
lean_object* v_unused_3115_; lean_object* v_unused_3116_; lean_object* v_unused_3117_; lean_object* v_unused_3118_; lean_object* v_unused_3119_; 
v_unused_3115_ = lean_ctor_get(v_r_2581_, 4);
lean_dec(v_unused_3115_);
v_unused_3116_ = lean_ctor_get(v_r_2581_, 3);
lean_dec(v_unused_3116_);
v_unused_3117_ = lean_ctor_get(v_r_2581_, 2);
lean_dec(v_unused_3117_);
v_unused_3118_ = lean_ctor_get(v_r_2581_, 1);
lean_dec(v_unused_3118_);
v_unused_3119_ = lean_ctor_get(v_r_2581_, 0);
lean_dec(v_unused_3119_);
v___x_3061_ = v_r_2581_;
v_isShared_3062_ = v_isSharedCheck_3114_;
goto v_resetjp_3060_;
}
else
{
lean_dec(v_r_2581_);
v___x_3061_ = lean_box(0);
v_isShared_3062_ = v_isSharedCheck_3114_;
goto v_resetjp_3060_;
}
v_resetjp_3060_:
{
lean_object* v_size_3063_; lean_object* v_k_3064_; lean_object* v_v_3065_; lean_object* v_l_3066_; lean_object* v_r_3067_; lean_object* v_size_3068_; lean_object* v___x_3069_; lean_object* v___x_3070_; uint8_t v___x_3071_; 
v_size_3063_ = lean_ctor_get(v_l_3050_, 0);
v_k_3064_ = lean_ctor_get(v_l_3050_, 1);
v_v_3065_ = lean_ctor_get(v_l_3050_, 2);
v_l_3066_ = lean_ctor_get(v_l_3050_, 3);
v_r_3067_ = lean_ctor_get(v_l_3050_, 4);
v_size_3068_ = lean_ctor_get(v_r_3051_, 0);
v___x_3069_ = lean_unsigned_to_nat(2u);
v___x_3070_ = lean_nat_mul(v___x_3069_, v_size_3068_);
v___x_3071_ = lean_nat_dec_lt(v_size_3063_, v___x_3070_);
lean_dec(v___x_3070_);
if (v___x_3071_ == 0)
{
lean_object* v___x_3073_; uint8_t v_isShared_3074_; uint8_t v_isSharedCheck_3099_; 
lean_inc(v_r_3067_);
lean_inc(v_l_3066_);
lean_inc(v_v_3065_);
lean_inc(v_k_3064_);
v_isSharedCheck_3099_ = !lean_is_exclusive(v_l_3050_);
if (v_isSharedCheck_3099_ == 0)
{
lean_object* v_unused_3100_; lean_object* v_unused_3101_; lean_object* v_unused_3102_; lean_object* v_unused_3103_; lean_object* v_unused_3104_; 
v_unused_3100_ = lean_ctor_get(v_l_3050_, 4);
lean_dec(v_unused_3100_);
v_unused_3101_ = lean_ctor_get(v_l_3050_, 3);
lean_dec(v_unused_3101_);
v_unused_3102_ = lean_ctor_get(v_l_3050_, 2);
lean_dec(v_unused_3102_);
v_unused_3103_ = lean_ctor_get(v_l_3050_, 1);
lean_dec(v_unused_3103_);
v_unused_3104_ = lean_ctor_get(v_l_3050_, 0);
lean_dec(v_unused_3104_);
v___x_3073_ = v_l_3050_;
v_isShared_3074_ = v_isSharedCheck_3099_;
goto v_resetjp_3072_;
}
else
{
lean_dec(v_l_3050_);
v___x_3073_ = lean_box(0);
v_isShared_3074_ = v_isSharedCheck_3099_;
goto v_resetjp_3072_;
}
v_resetjp_3072_:
{
lean_object* v___x_3075_; lean_object* v___x_3076_; lean_object* v___y_3078_; lean_object* v___y_3079_; lean_object* v___y_3080_; lean_object* v___y_3089_; 
v___x_3075_ = lean_nat_add(v___x_3045_, v_size_3046_);
v___x_3076_ = lean_nat_add(v___x_3075_, v_size_3047_);
lean_dec(v_size_3047_);
if (!lean_is_scalar(v_l_3066_))
{
lean_object* v_size_3097_; 
v_size_3097_ = lean_ctor_get(v_l_3066_, 0);
lean_inc(v_size_3097_);
v___y_3089_ = v_size_3097_;
goto v___jp_3088_;
}
else
{
lean_object* v___x_3098_; 
v___x_3098_ = lean_unsigned_to_nat(0u);
v___y_3089_ = v___x_3098_;
goto v___jp_3088_;
}
v___jp_3077_:
{
lean_object* v___x_3081_; lean_object* v___x_3083_; 
v___x_3081_ = lean_nat_add(v___y_3078_, v___y_3080_);
lean_dec(v___y_3080_);
lean_dec(v___y_3078_);
if (v_isShared_3074_ == 0)
{
lean_ctor_set(v___x_3073_, 4, v_r_3051_);
lean_ctor_set(v___x_3073_, 3, v_r_3067_);
lean_ctor_set(v___x_3073_, 2, v_v_3049_);
lean_ctor_set(v___x_3073_, 1, v_k_3048_);
lean_ctor_set(v___x_3073_, 0, v___x_3081_);
v___x_3083_ = v___x_3073_;
goto v_reusejp_3082_;
}
else
{
lean_object* v_reuseFailAlloc_3087_; 
v_reuseFailAlloc_3087_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3087_, 0, v___x_3081_);
lean_ctor_set(v_reuseFailAlloc_3087_, 1, v_k_3048_);
lean_ctor_set(v_reuseFailAlloc_3087_, 2, v_v_3049_);
lean_ctor_set(v_reuseFailAlloc_3087_, 3, v_r_3067_);
lean_ctor_set(v_reuseFailAlloc_3087_, 4, v_r_3051_);
v___x_3083_ = v_reuseFailAlloc_3087_;
goto v_reusejp_3082_;
}
v_reusejp_3082_:
{
lean_object* v___x_3085_; 
if (v_isShared_3062_ == 0)
{
lean_ctor_set(v___x_3061_, 4, v___x_3083_);
lean_ctor_set(v___x_3061_, 3, v___y_3079_);
lean_ctor_set(v___x_3061_, 2, v_v_3065_);
lean_ctor_set(v___x_3061_, 1, v_k_3064_);
lean_ctor_set(v___x_3061_, 0, v___x_3076_);
v___x_3085_ = v___x_3061_;
goto v_reusejp_3084_;
}
else
{
lean_object* v_reuseFailAlloc_3086_; 
v_reuseFailAlloc_3086_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3086_, 0, v___x_3076_);
lean_ctor_set(v_reuseFailAlloc_3086_, 1, v_k_3064_);
lean_ctor_set(v_reuseFailAlloc_3086_, 2, v_v_3065_);
lean_ctor_set(v_reuseFailAlloc_3086_, 3, v___y_3079_);
lean_ctor_set(v_reuseFailAlloc_3086_, 4, v___x_3083_);
v___x_3085_ = v_reuseFailAlloc_3086_;
goto v_reusejp_3084_;
}
v_reusejp_3084_:
{
return v___x_3085_;
}
}
}
v___jp_3088_:
{
lean_object* v___x_3090_; lean_object* v___x_3092_; 
v___x_3090_ = lean_nat_add(v___x_3075_, v___y_3089_);
lean_dec(v___y_3089_);
lean_dec(v___x_3075_);
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 4, v_l_3066_);
lean_ctor_set(v___x_2583_, 3, v_impl_3044_);
lean_ctor_set(v___x_2583_, 0, v___x_3090_);
v___x_3092_ = v___x_2583_;
goto v_reusejp_3091_;
}
else
{
lean_object* v_reuseFailAlloc_3096_; 
v_reuseFailAlloc_3096_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3096_, 0, v___x_3090_);
lean_ctor_set(v_reuseFailAlloc_3096_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_3096_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_3096_, 3, v_impl_3044_);
lean_ctor_set(v_reuseFailAlloc_3096_, 4, v_l_3066_);
v___x_3092_ = v_reuseFailAlloc_3096_;
goto v_reusejp_3091_;
}
v_reusejp_3091_:
{
lean_object* v___x_3093_; 
v___x_3093_ = lean_nat_add(v___x_3045_, v_size_3068_);
if (!lean_is_scalar(v_r_3067_))
{
lean_object* v_size_3094_; 
v_size_3094_ = lean_ctor_get(v_r_3067_, 0);
lean_inc(v_size_3094_);
v___y_3078_ = v___x_3093_;
v___y_3079_ = v___x_3092_;
v___y_3080_ = v_size_3094_;
goto v___jp_3077_;
}
else
{
lean_object* v___x_3095_; 
v___x_3095_ = lean_unsigned_to_nat(0u);
v___y_3078_ = v___x_3093_;
v___y_3079_ = v___x_3092_;
v___y_3080_ = v___x_3095_;
goto v___jp_3077_;
}
}
}
}
}
else
{
lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3109_; 
v___x_3105_ = lean_nat_add(v___x_3045_, v_size_3046_);
v___x_3106_ = lean_nat_add(v___x_3105_, v_size_3047_);
lean_dec(v_size_3047_);
v___x_3107_ = lean_nat_add(v___x_3105_, v_size_3063_);
lean_dec(v___x_3105_);
if (v_isShared_3062_ == 0)
{
lean_ctor_set(v___x_3061_, 4, v_l_3050_);
lean_ctor_set(v___x_3061_, 3, v_impl_3044_);
lean_ctor_set(v___x_3061_, 2, v_v_2579_);
lean_ctor_set(v___x_3061_, 1, v_k_2578_);
lean_ctor_set(v___x_3061_, 0, v___x_3107_);
v___x_3109_ = v___x_3061_;
goto v_reusejp_3108_;
}
else
{
lean_object* v_reuseFailAlloc_3113_; 
v_reuseFailAlloc_3113_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3113_, 0, v___x_3107_);
lean_ctor_set(v_reuseFailAlloc_3113_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_3113_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_3113_, 3, v_impl_3044_);
lean_ctor_set(v_reuseFailAlloc_3113_, 4, v_l_3050_);
v___x_3109_ = v_reuseFailAlloc_3113_;
goto v_reusejp_3108_;
}
v_reusejp_3108_:
{
lean_object* v___x_3111_; 
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 4, v_r_3051_);
lean_ctor_set(v___x_2583_, 3, v___x_3109_);
lean_ctor_set(v___x_2583_, 2, v_v_3049_);
lean_ctor_set(v___x_2583_, 1, v_k_3048_);
lean_ctor_set(v___x_2583_, 0, v___x_3106_);
v___x_3111_ = v___x_2583_;
goto v_reusejp_3110_;
}
else
{
lean_object* v_reuseFailAlloc_3112_; 
v_reuseFailAlloc_3112_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3112_, 0, v___x_3106_);
lean_ctor_set(v_reuseFailAlloc_3112_, 1, v_k_3048_);
lean_ctor_set(v_reuseFailAlloc_3112_, 2, v_v_3049_);
lean_ctor_set(v_reuseFailAlloc_3112_, 3, v___x_3109_);
lean_ctor_set(v_reuseFailAlloc_3112_, 4, v_r_3051_);
v___x_3111_ = v_reuseFailAlloc_3112_;
goto v_reusejp_3110_;
}
v_reusejp_3110_:
{
return v___x_3111_;
}
}
}
}
}
}
else
{
lean_object* v_size_3120_; lean_object* v___x_3121_; lean_object* v___x_3123_; 
v_size_3120_ = lean_ctor_get(v_impl_3044_, 0);
v___x_3121_ = lean_nat_add(v___x_3045_, v_size_3120_);
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 3, v_impl_3044_);
lean_ctor_set(v___x_2583_, 0, v___x_3121_);
v___x_3123_ = v___x_2583_;
goto v_reusejp_3122_;
}
else
{
lean_object* v_reuseFailAlloc_3124_; 
v_reuseFailAlloc_3124_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3124_, 0, v___x_3121_);
lean_ctor_set(v_reuseFailAlloc_3124_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_3124_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_3124_, 3, v_impl_3044_);
lean_ctor_set(v_reuseFailAlloc_3124_, 4, v_r_2581_);
v___x_3123_ = v_reuseFailAlloc_3124_;
goto v_reusejp_3122_;
}
v_reusejp_3122_:
{
return v___x_3123_;
}
}
}
else
{
if (!lean_is_scalar(v_r_2581_))
{
lean_object* v_l_3125_; 
v_l_3125_ = lean_ctor_get(v_r_2581_, 3);
lean_inc(v_l_3125_);
if (!lean_is_scalar(v_l_3125_))
{
lean_object* v_r_3126_; 
v_r_3126_ = lean_ctor_get(v_r_2581_, 4);
lean_inc(v_r_3126_);
if (!lean_is_scalar(v_r_3126_))
{
lean_object* v_size_3127_; lean_object* v_k_3128_; lean_object* v_v_3129_; lean_object* v___x_3131_; uint8_t v_isShared_3132_; uint8_t v_isSharedCheck_3142_; 
v_size_3127_ = lean_ctor_get(v_r_2581_, 0);
v_k_3128_ = lean_ctor_get(v_r_2581_, 1);
v_v_3129_ = lean_ctor_get(v_r_2581_, 2);
v_isSharedCheck_3142_ = !lean_is_exclusive(v_r_2581_);
if (v_isSharedCheck_3142_ == 0)
{
lean_object* v_unused_3143_; lean_object* v_unused_3144_; 
v_unused_3143_ = lean_ctor_get(v_r_2581_, 4);
lean_dec(v_unused_3143_);
v_unused_3144_ = lean_ctor_get(v_r_2581_, 3);
lean_dec(v_unused_3144_);
v___x_3131_ = v_r_2581_;
v_isShared_3132_ = v_isSharedCheck_3142_;
goto v_resetjp_3130_;
}
else
{
lean_inc(v_v_3129_);
lean_inc(v_k_3128_);
lean_inc(v_size_3127_);
lean_dec(v_r_2581_);
v___x_3131_ = lean_box(0);
v_isShared_3132_ = v_isSharedCheck_3142_;
goto v_resetjp_3130_;
}
v_resetjp_3130_:
{
lean_object* v_size_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; lean_object* v___x_3137_; 
v_size_3133_ = lean_ctor_get(v_l_3125_, 0);
v___x_3134_ = lean_nat_add(v___x_3045_, v_size_3127_);
lean_dec(v_size_3127_);
v___x_3135_ = lean_nat_add(v___x_3045_, v_size_3133_);
if (v_isShared_3132_ == 0)
{
lean_ctor_set(v___x_3131_, 4, v_l_3125_);
lean_ctor_set(v___x_3131_, 3, v_impl_3044_);
lean_ctor_set(v___x_3131_, 2, v_v_2579_);
lean_ctor_set(v___x_3131_, 1, v_k_2578_);
lean_ctor_set(v___x_3131_, 0, v___x_3135_);
v___x_3137_ = v___x_3131_;
goto v_reusejp_3136_;
}
else
{
lean_object* v_reuseFailAlloc_3141_; 
v_reuseFailAlloc_3141_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3141_, 0, v___x_3135_);
lean_ctor_set(v_reuseFailAlloc_3141_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_3141_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_3141_, 3, v_impl_3044_);
lean_ctor_set(v_reuseFailAlloc_3141_, 4, v_l_3125_);
v___x_3137_ = v_reuseFailAlloc_3141_;
goto v_reusejp_3136_;
}
v_reusejp_3136_:
{
lean_object* v___x_3139_; 
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 4, v_r_3126_);
lean_ctor_set(v___x_2583_, 3, v___x_3137_);
lean_ctor_set(v___x_2583_, 2, v_v_3129_);
lean_ctor_set(v___x_2583_, 1, v_k_3128_);
lean_ctor_set(v___x_2583_, 0, v___x_3134_);
v___x_3139_ = v___x_2583_;
goto v_reusejp_3138_;
}
else
{
lean_object* v_reuseFailAlloc_3140_; 
v_reuseFailAlloc_3140_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3140_, 0, v___x_3134_);
lean_ctor_set(v_reuseFailAlloc_3140_, 1, v_k_3128_);
lean_ctor_set(v_reuseFailAlloc_3140_, 2, v_v_3129_);
lean_ctor_set(v_reuseFailAlloc_3140_, 3, v___x_3137_);
lean_ctor_set(v_reuseFailAlloc_3140_, 4, v_r_3126_);
v___x_3139_ = v_reuseFailAlloc_3140_;
goto v_reusejp_3138_;
}
v_reusejp_3138_:
{
return v___x_3139_;
}
}
}
}
else
{
lean_object* v_k_3145_; lean_object* v_v_3146_; lean_object* v___x_3148_; uint8_t v_isShared_3149_; uint8_t v_isSharedCheck_3169_; 
v_k_3145_ = lean_ctor_get(v_r_2581_, 1);
v_v_3146_ = lean_ctor_get(v_r_2581_, 2);
v_isSharedCheck_3169_ = !lean_is_exclusive(v_r_2581_);
if (v_isSharedCheck_3169_ == 0)
{
lean_object* v_unused_3170_; lean_object* v_unused_3171_; lean_object* v_unused_3172_; 
v_unused_3170_ = lean_ctor_get(v_r_2581_, 4);
lean_dec(v_unused_3170_);
v_unused_3171_ = lean_ctor_get(v_r_2581_, 3);
lean_dec(v_unused_3171_);
v_unused_3172_ = lean_ctor_get(v_r_2581_, 0);
lean_dec(v_unused_3172_);
v___x_3148_ = v_r_2581_;
v_isShared_3149_ = v_isSharedCheck_3169_;
goto v_resetjp_3147_;
}
else
{
lean_inc(v_v_3146_);
lean_inc(v_k_3145_);
lean_dec(v_r_2581_);
v___x_3148_ = lean_box(0);
v_isShared_3149_ = v_isSharedCheck_3169_;
goto v_resetjp_3147_;
}
v_resetjp_3147_:
{
lean_object* v_k_3150_; lean_object* v_v_3151_; lean_object* v___x_3153_; uint8_t v_isShared_3154_; uint8_t v_isSharedCheck_3165_; 
v_k_3150_ = lean_ctor_get(v_l_3125_, 1);
v_v_3151_ = lean_ctor_get(v_l_3125_, 2);
v_isSharedCheck_3165_ = !lean_is_exclusive(v_l_3125_);
if (v_isSharedCheck_3165_ == 0)
{
lean_object* v_unused_3166_; lean_object* v_unused_3167_; lean_object* v_unused_3168_; 
v_unused_3166_ = lean_ctor_get(v_l_3125_, 4);
lean_dec(v_unused_3166_);
v_unused_3167_ = lean_ctor_get(v_l_3125_, 3);
lean_dec(v_unused_3167_);
v_unused_3168_ = lean_ctor_get(v_l_3125_, 0);
lean_dec(v_unused_3168_);
v___x_3153_ = v_l_3125_;
v_isShared_3154_ = v_isSharedCheck_3165_;
goto v_resetjp_3152_;
}
else
{
lean_inc(v_v_3151_);
lean_inc(v_k_3150_);
lean_dec(v_l_3125_);
v___x_3153_ = lean_box(0);
v_isShared_3154_ = v_isSharedCheck_3165_;
goto v_resetjp_3152_;
}
v_resetjp_3152_:
{
lean_object* v___x_3155_; lean_object* v___x_3157_; 
v___x_3155_ = lean_unsigned_to_nat(3u);
if (v_isShared_3154_ == 0)
{
lean_ctor_set(v___x_3153_, 4, v_r_3126_);
lean_ctor_set(v___x_3153_, 3, v_r_3126_);
lean_ctor_set(v___x_3153_, 2, v_v_2579_);
lean_ctor_set(v___x_3153_, 1, v_k_2578_);
lean_ctor_set(v___x_3153_, 0, v___x_3045_);
v___x_3157_ = v___x_3153_;
goto v_reusejp_3156_;
}
else
{
lean_object* v_reuseFailAlloc_3164_; 
v_reuseFailAlloc_3164_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3164_, 0, v___x_3045_);
lean_ctor_set(v_reuseFailAlloc_3164_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_3164_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_3164_, 3, v_r_3126_);
lean_ctor_set(v_reuseFailAlloc_3164_, 4, v_r_3126_);
v___x_3157_ = v_reuseFailAlloc_3164_;
goto v_reusejp_3156_;
}
v_reusejp_3156_:
{
lean_object* v___x_3159_; 
if (v_isShared_3149_ == 0)
{
lean_ctor_set(v___x_3148_, 3, v_r_3126_);
lean_ctor_set(v___x_3148_, 0, v___x_3045_);
v___x_3159_ = v___x_3148_;
goto v_reusejp_3158_;
}
else
{
lean_object* v_reuseFailAlloc_3163_; 
v_reuseFailAlloc_3163_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3163_, 0, v___x_3045_);
lean_ctor_set(v_reuseFailAlloc_3163_, 1, v_k_3145_);
lean_ctor_set(v_reuseFailAlloc_3163_, 2, v_v_3146_);
lean_ctor_set(v_reuseFailAlloc_3163_, 3, v_r_3126_);
lean_ctor_set(v_reuseFailAlloc_3163_, 4, v_r_3126_);
v___x_3159_ = v_reuseFailAlloc_3163_;
goto v_reusejp_3158_;
}
v_reusejp_3158_:
{
lean_object* v___x_3161_; 
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 4, v___x_3159_);
lean_ctor_set(v___x_2583_, 3, v___x_3157_);
lean_ctor_set(v___x_2583_, 2, v_v_3151_);
lean_ctor_set(v___x_2583_, 1, v_k_3150_);
lean_ctor_set(v___x_2583_, 0, v___x_3155_);
v___x_3161_ = v___x_2583_;
goto v_reusejp_3160_;
}
else
{
lean_object* v_reuseFailAlloc_3162_; 
v_reuseFailAlloc_3162_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3162_, 0, v___x_3155_);
lean_ctor_set(v_reuseFailAlloc_3162_, 1, v_k_3150_);
lean_ctor_set(v_reuseFailAlloc_3162_, 2, v_v_3151_);
lean_ctor_set(v_reuseFailAlloc_3162_, 3, v___x_3157_);
lean_ctor_set(v_reuseFailAlloc_3162_, 4, v___x_3159_);
v___x_3161_ = v_reuseFailAlloc_3162_;
goto v_reusejp_3160_;
}
v_reusejp_3160_:
{
return v___x_3161_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_3173_; 
v_r_3173_ = lean_ctor_get(v_r_2581_, 4);
lean_inc(v_r_3173_);
if (!lean_is_scalar(v_r_3173_))
{
lean_object* v_k_3174_; lean_object* v_v_3175_; lean_object* v___x_3177_; uint8_t v_isShared_3178_; uint8_t v_isSharedCheck_3186_; 
v_k_3174_ = lean_ctor_get(v_r_2581_, 1);
v_v_3175_ = lean_ctor_get(v_r_2581_, 2);
v_isSharedCheck_3186_ = !lean_is_exclusive(v_r_2581_);
if (v_isSharedCheck_3186_ == 0)
{
lean_object* v_unused_3187_; lean_object* v_unused_3188_; lean_object* v_unused_3189_; 
v_unused_3187_ = lean_ctor_get(v_r_2581_, 4);
lean_dec(v_unused_3187_);
v_unused_3188_ = lean_ctor_get(v_r_2581_, 3);
lean_dec(v_unused_3188_);
v_unused_3189_ = lean_ctor_get(v_r_2581_, 0);
lean_dec(v_unused_3189_);
v___x_3177_ = v_r_2581_;
v_isShared_3178_ = v_isSharedCheck_3186_;
goto v_resetjp_3176_;
}
else
{
lean_inc(v_v_3175_);
lean_inc(v_k_3174_);
lean_dec(v_r_2581_);
v___x_3177_ = lean_box(0);
v_isShared_3178_ = v_isSharedCheck_3186_;
goto v_resetjp_3176_;
}
v_resetjp_3176_:
{
lean_object* v___x_3179_; lean_object* v___x_3181_; 
v___x_3179_ = lean_unsigned_to_nat(3u);
if (v_isShared_3178_ == 0)
{
lean_ctor_set(v___x_3177_, 4, v_l_3125_);
lean_ctor_set(v___x_3177_, 2, v_v_2579_);
lean_ctor_set(v___x_3177_, 1, v_k_2578_);
lean_ctor_set(v___x_3177_, 0, v___x_3045_);
v___x_3181_ = v___x_3177_;
goto v_reusejp_3180_;
}
else
{
lean_object* v_reuseFailAlloc_3185_; 
v_reuseFailAlloc_3185_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3185_, 0, v___x_3045_);
lean_ctor_set(v_reuseFailAlloc_3185_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_3185_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_3185_, 3, v_l_3125_);
lean_ctor_set(v_reuseFailAlloc_3185_, 4, v_l_3125_);
v___x_3181_ = v_reuseFailAlloc_3185_;
goto v_reusejp_3180_;
}
v_reusejp_3180_:
{
lean_object* v___x_3183_; 
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 4, v_r_3173_);
lean_ctor_set(v___x_2583_, 3, v___x_3181_);
lean_ctor_set(v___x_2583_, 2, v_v_3175_);
lean_ctor_set(v___x_2583_, 1, v_k_3174_);
lean_ctor_set(v___x_2583_, 0, v___x_3179_);
v___x_3183_ = v___x_2583_;
goto v_reusejp_3182_;
}
else
{
lean_object* v_reuseFailAlloc_3184_; 
v_reuseFailAlloc_3184_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3184_, 0, v___x_3179_);
lean_ctor_set(v_reuseFailAlloc_3184_, 1, v_k_3174_);
lean_ctor_set(v_reuseFailAlloc_3184_, 2, v_v_3175_);
lean_ctor_set(v_reuseFailAlloc_3184_, 3, v___x_3181_);
lean_ctor_set(v_reuseFailAlloc_3184_, 4, v_r_3173_);
v___x_3183_ = v_reuseFailAlloc_3184_;
goto v_reusejp_3182_;
}
v_reusejp_3182_:
{
return v___x_3183_;
}
}
}
}
else
{
lean_object* v_size_3190_; lean_object* v_k_3191_; lean_object* v_v_3192_; lean_object* v___x_3194_; uint8_t v_isShared_3195_; uint8_t v_isSharedCheck_3203_; 
v_size_3190_ = lean_ctor_get(v_r_2581_, 0);
v_k_3191_ = lean_ctor_get(v_r_2581_, 1);
v_v_3192_ = lean_ctor_get(v_r_2581_, 2);
v_isSharedCheck_3203_ = !lean_is_exclusive(v_r_2581_);
if (v_isSharedCheck_3203_ == 0)
{
lean_object* v_unused_3204_; lean_object* v_unused_3205_; 
v_unused_3204_ = lean_ctor_get(v_r_2581_, 4);
lean_dec(v_unused_3204_);
v_unused_3205_ = lean_ctor_get(v_r_2581_, 3);
lean_dec(v_unused_3205_);
v___x_3194_ = v_r_2581_;
v_isShared_3195_ = v_isSharedCheck_3203_;
goto v_resetjp_3193_;
}
else
{
lean_inc(v_v_3192_);
lean_inc(v_k_3191_);
lean_inc(v_size_3190_);
lean_dec(v_r_2581_);
v___x_3194_ = lean_box(0);
v_isShared_3195_ = v_isSharedCheck_3203_;
goto v_resetjp_3193_;
}
v_resetjp_3193_:
{
lean_object* v___x_3197_; 
if (v_isShared_3195_ == 0)
{
lean_ctor_set(v___x_3194_, 3, v_r_3173_);
v___x_3197_ = v___x_3194_;
goto v_reusejp_3196_;
}
else
{
lean_object* v_reuseFailAlloc_3202_; 
v_reuseFailAlloc_3202_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3202_, 0, v_size_3190_);
lean_ctor_set(v_reuseFailAlloc_3202_, 1, v_k_3191_);
lean_ctor_set(v_reuseFailAlloc_3202_, 2, v_v_3192_);
lean_ctor_set(v_reuseFailAlloc_3202_, 3, v_r_3173_);
lean_ctor_set(v_reuseFailAlloc_3202_, 4, v_r_3173_);
v___x_3197_ = v_reuseFailAlloc_3202_;
goto v_reusejp_3196_;
}
v_reusejp_3196_:
{
lean_object* v___x_3198_; lean_object* v___x_3200_; 
v___x_3198_ = lean_unsigned_to_nat(2u);
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 4, v___x_3197_);
lean_ctor_set(v___x_2583_, 3, v_r_3173_);
lean_ctor_set(v___x_2583_, 0, v___x_3198_);
v___x_3200_ = v___x_2583_;
goto v_reusejp_3199_;
}
else
{
lean_object* v_reuseFailAlloc_3201_; 
v_reuseFailAlloc_3201_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3201_, 0, v___x_3198_);
lean_ctor_set(v_reuseFailAlloc_3201_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_3201_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_3201_, 3, v_r_3173_);
lean_ctor_set(v_reuseFailAlloc_3201_, 4, v___x_3197_);
v___x_3200_ = v_reuseFailAlloc_3201_;
goto v_reusejp_3199_;
}
v_reusejp_3199_:
{
return v___x_3200_;
}
}
}
}
}
}
else
{
lean_object* v___x_3207_; 
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 3, v_r_2581_);
lean_ctor_set(v___x_2583_, 0, v___x_3045_);
v___x_3207_ = v___x_2583_;
goto v_reusejp_3206_;
}
else
{
lean_object* v_reuseFailAlloc_3208_; 
v_reuseFailAlloc_3208_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3208_, 0, v___x_3045_);
lean_ctor_set(v_reuseFailAlloc_3208_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_3208_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_3208_, 3, v_r_2581_);
lean_ctor_set(v_reuseFailAlloc_3208_, 4, v_r_2581_);
v___x_3207_ = v_reuseFailAlloc_3208_;
goto v_reusejp_3206_;
}
v_reusejp_3206_:
{
return v___x_3207_;
}
}
}
}
}
}
else
{
return v_t_2577_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg___boxed(lean_object* v_k_3211_, lean_object* v_t_3212_){
_start:
{
lean_object* v_res_3213_; 
v_res_3213_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_3211_, v_t_3212_);
lean_dec(v_k_3211_);
return v_res_3213_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_eraseJoinPointDecl(lean_object* v_ctx_3214_, lean_object* v_j_3215_){
_start:
{
lean_object* v_vars_3216_; lean_object* v_jps_3217_; lean_object* v___x_3219_; uint8_t v_isShared_3220_; uint8_t v_isSharedCheck_3225_; 
v_vars_3216_ = lean_ctor_get(v_ctx_3214_, 0);
v_jps_3217_ = lean_ctor_get(v_ctx_3214_, 1);
v_isSharedCheck_3225_ = !lean_is_exclusive(v_ctx_3214_);
if (v_isSharedCheck_3225_ == 0)
{
v___x_3219_ = v_ctx_3214_;
v_isShared_3220_ = v_isSharedCheck_3225_;
goto v_resetjp_3218_;
}
else
{
lean_inc(v_jps_3217_);
lean_inc(v_vars_3216_);
lean_dec(v_ctx_3214_);
v___x_3219_ = lean_box(0);
v_isShared_3220_ = v_isSharedCheck_3225_;
goto v_resetjp_3218_;
}
v_resetjp_3218_:
{
lean_object* v___x_3221_; lean_object* v___x_3223_; 
v___x_3221_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_j_3215_, v_jps_3217_);
if (v_isShared_3220_ == 0)
{
lean_ctor_set(v___x_3219_, 1, v___x_3221_);
v___x_3223_ = v___x_3219_;
goto v_reusejp_3222_;
}
else
{
lean_object* v_reuseFailAlloc_3224_; 
v_reuseFailAlloc_3224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3224_, 0, v_vars_3216_);
lean_ctor_set(v_reuseFailAlloc_3224_, 1, v___x_3221_);
v___x_3223_ = v_reuseFailAlloc_3224_;
goto v_reusejp_3222_;
}
v_reusejp_3222_:
{
return v___x_3223_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_eraseJoinPointDecl___boxed(lean_object* v_ctx_3226_, lean_object* v_j_3227_){
_start:
{
lean_object* v_res_3228_; 
v_res_3228_ = l_Lean_IR_LocalContext_eraseJoinPointDecl(v_ctx_3226_, v_j_3227_);
lean_dec(v_j_3227_);
return v_res_3228_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0(lean_object* v_00_u03b2_3229_, lean_object* v_k_3230_, lean_object* v_t_3231_, lean_object* v_h_3232_){
_start:
{
lean_object* v___x_3233_; 
v___x_3233_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_3230_, v_t_3231_);
return v___x_3233_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___boxed(lean_object* v_00_u03b2_3234_, lean_object* v_k_3235_, lean_object* v_t_3236_, lean_object* v_h_3237_){
_start:
{
lean_object* v_res_3238_; 
v_res_3238_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0(v_00_u03b2_3234_, v_k_3235_, v_t_3236_, v_h_3237_);
lean_dec(v_k_3235_);
return v_res_3238_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getType(lean_object* v_ctx_3239_, lean_object* v_x_3240_){
_start:
{
lean_object* v_vars_3241_; lean_object* v___x_3242_; 
v_vars_3241_ = lean_ctor_get(v_ctx_3239_, 0);
v___x_3242_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_3241_, v_x_3240_);
if (lean_obj_tag(v___x_3242_) == 1)
{
lean_object* v_val_3243_; lean_object* v___x_3245_; uint8_t v_isShared_3246_; uint8_t v_isSharedCheck_3251_; 
v_val_3243_ = lean_ctor_get(v___x_3242_, 0);
v_isSharedCheck_3251_ = !lean_is_exclusive(v___x_3242_);
if (v_isSharedCheck_3251_ == 0)
{
v___x_3245_ = v___x_3242_;
v_isShared_3246_ = v_isSharedCheck_3251_;
goto v_resetjp_3244_;
}
else
{
lean_inc(v_val_3243_);
lean_dec(v___x_3242_);
v___x_3245_ = lean_box(0);
v_isShared_3246_ = v_isSharedCheck_3251_;
goto v_resetjp_3244_;
}
v_resetjp_3244_:
{
lean_object* v_a_3247_; lean_object* v___x_3249_; 
v_a_3247_ = lean_ctor_get(v_val_3243_, 0);
lean_inc(v_a_3247_);
lean_dec(v_val_3243_);
if (v_isShared_3246_ == 0)
{
lean_ctor_set(v___x_3245_, 0, v_a_3247_);
v___x_3249_ = v___x_3245_;
goto v_reusejp_3248_;
}
else
{
lean_object* v_reuseFailAlloc_3250_; 
v_reuseFailAlloc_3250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3250_, 0, v_a_3247_);
v___x_3249_ = v_reuseFailAlloc_3250_;
goto v_reusejp_3248_;
}
v_reusejp_3248_:
{
return v___x_3249_;
}
}
}
else
{
lean_object* v___x_3252_; 
lean_dec(v___x_3242_);
v___x_3252_ = lean_box(0);
return v___x_3252_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getType___boxed(lean_object* v_ctx_3253_, lean_object* v_x_3254_){
_start:
{
lean_object* v_res_3255_; 
v_res_3255_ = l_Lean_IR_LocalContext_getType(v_ctx_3253_, v_x_3254_);
lean_dec(v_x_3254_);
lean_dec_ref(v_ctx_3253_);
return v_res_3255_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getValue(lean_object* v_ctx_3256_, lean_object* v_x_3257_){
_start:
{
lean_object* v_vars_3258_; lean_object* v___x_3259_; 
v_vars_3258_ = lean_ctor_get(v_ctx_3256_, 0);
v___x_3259_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_3258_, v_x_3257_);
if (lean_obj_tag(v___x_3259_) == 1)
{
lean_object* v_val_3260_; lean_object* v___x_3262_; uint8_t v_isShared_3263_; uint8_t v_isSharedCheck_3269_; 
v_val_3260_ = lean_ctor_get(v___x_3259_, 0);
v_isSharedCheck_3269_ = !lean_is_exclusive(v___x_3259_);
if (v_isSharedCheck_3269_ == 0)
{
v___x_3262_ = v___x_3259_;
v_isShared_3263_ = v_isSharedCheck_3269_;
goto v_resetjp_3261_;
}
else
{
lean_inc(v_val_3260_);
lean_dec(v___x_3259_);
v___x_3262_ = lean_box(0);
v_isShared_3263_ = v_isSharedCheck_3269_;
goto v_resetjp_3261_;
}
v_resetjp_3261_:
{
if (lean_obj_tag(v_val_3260_) == 1)
{
lean_object* v_a_3264_; lean_object* v___x_3266_; 
v_a_3264_ = lean_ctor_get(v_val_3260_, 1);
lean_inc_ref(v_a_3264_);
lean_dec_ref_known(v_val_3260_, 2);
if (v_isShared_3263_ == 0)
{
lean_ctor_set(v___x_3262_, 0, v_a_3264_);
v___x_3266_ = v___x_3262_;
goto v_reusejp_3265_;
}
else
{
lean_object* v_reuseFailAlloc_3267_; 
v_reuseFailAlloc_3267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3267_, 0, v_a_3264_);
v___x_3266_ = v_reuseFailAlloc_3267_;
goto v_reusejp_3265_;
}
v_reusejp_3265_:
{
return v___x_3266_;
}
}
else
{
lean_object* v___x_3268_; 
lean_del_object(v___x_3262_);
lean_dec(v_val_3260_);
v___x_3268_ = lean_box(0);
return v___x_3268_;
}
}
}
else
{
lean_object* v___x_3270_; 
lean_dec(v___x_3259_);
v___x_3270_ = lean_box(0);
return v___x_3270_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getValue___boxed(lean_object* v_ctx_3271_, lean_object* v_x_3272_){
_start:
{
lean_object* v_res_3273_; 
v_res_3273_ = l_Lean_IR_LocalContext_getValue(v_ctx_3271_, v_x_3272_);
lean_dec(v_x_3272_);
lean_dec_ref(v_ctx_3271_);
return v_res_3273_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_VarId_alphaEqv(lean_object* v_00_u03c1_3274_, lean_object* v_v_u2081_3275_, lean_object* v_v_u2082_3276_){
_start:
{
lean_object* v___x_3277_; 
v___x_3277_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_00_u03c1_3274_, v_v_u2081_3275_);
if (!lean_is_scalar(v___x_3277_))
{
lean_object* v_val_3279_; uint8_t v___x_3280_; 
v_val_3279_ = lean_ctor_get(v___x_3277_, 0);
lean_inc(v_val_3279_);
lean_dec_ref_known(v___x_3277_, 1);
v___x_3280_ = lean_nat_dec_eq(v_val_3279_, v_v_u2082_3276_);
lean_dec(v_val_3279_);
return v___x_3280_;
}
else
{
uint8_t v___x_3278_; 
v___x_3278_ = lean_nat_dec_eq(v_v_u2081_3275_, v_v_u2082_3276_);
return v___x_3278_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_VarId_alphaEqv___boxed(lean_object* v_00_u03c1_3281_, lean_object* v_v_u2081_3282_, lean_object* v_v_u2082_3283_){
_start:
{
uint8_t v_res_3284_; lean_object* v_r_3285_; 
v_res_3284_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3281_, v_v_u2081_3282_, v_v_u2082_3283_);
lean_dec(v_v_u2082_3283_);
lean_dec(v_v_u2081_3282_);
lean_dec(v_00_u03c1_3281_);
v_r_3285_ = lean_box(v_res_3284_);
return v_r_3285_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Arg_alphaEqv(lean_object* v_00_u03c1_3288_, lean_object* v_x_3289_, lean_object* v_x_3290_){
_start:
{
if (!lean_is_scalar(v_x_3289_))
{
if (lean_obj_tag(v_x_3290_) == 0)
{
lean_object* v_id_3291_; lean_object* v_id_3292_; uint8_t v___x_3293_; 
v_id_3291_ = lean_ctor_get(v_x_3289_, 0);
v_id_3292_ = lean_ctor_get(v_x_3290_, 0);
v___x_3293_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3288_, v_id_3291_, v_id_3292_);
return v___x_3293_;
}
else
{
uint8_t v___x_3294_; 
v___x_3294_ = 0;
return v___x_3294_;
}
}
else
{
if (lean_obj_tag(v_x_3290_) == 1)
{
uint8_t v___x_3295_; 
v___x_3295_ = 1;
return v___x_3295_;
}
else
{
uint8_t v___x_3296_; 
v___x_3296_ = 0;
return v___x_3296_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_alphaEqv___boxed(lean_object* v_00_u03c1_3297_, lean_object* v_x_3298_, lean_object* v_x_3299_){
_start:
{
uint8_t v_res_3300_; lean_object* v_r_3301_; 
v_res_3300_ = l_Lean_IR_Arg_alphaEqv(v_00_u03c1_3297_, v_x_3298_, v_x_3299_);
lean_dec(v_x_3299_);
lean_dec(v_x_3298_);
lean_dec(v_00_u03c1_3297_);
v_r_3301_ = lean_box(v_res_3300_);
return v_r_3301_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(lean_object* v_00_u03c1_3304_, lean_object* v_xs_3305_, lean_object* v_ys_3306_, lean_object* v_x_3307_){
_start:
{
lean_object* v_zero_3308_; uint8_t v_isZero_3309_; 
v_zero_3308_ = lean_unsigned_to_nat(0u);
v_isZero_3309_ = lean_nat_dec_eq(v_x_3307_, v_zero_3308_);
if (v_isZero_3309_ == 1)
{
lean_dec(v_x_3307_);
return v_isZero_3309_;
}
else
{
lean_object* v_one_3310_; lean_object* v_n_3311_; lean_object* v___x_3312_; lean_object* v___x_3313_; uint8_t v___x_3314_; 
v_one_3310_ = lean_unsigned_to_nat(1u);
v_n_3311_ = lean_nat_sub(v_x_3307_, v_one_3310_);
lean_dec(v_x_3307_);
v___x_3312_ = lean_array_fget_borrowed(v_xs_3305_, v_n_3311_);
v___x_3313_ = lean_array_fget_borrowed(v_ys_3306_, v_n_3311_);
v___x_3314_ = l_Lean_IR_Arg_alphaEqv(v_00_u03c1_3304_, v___x_3312_, v___x_3313_);
if (v___x_3314_ == 0)
{
lean_dec(v_n_3311_);
return v___x_3314_;
}
else
{
v_x_3307_ = v_n_3311_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg___boxed(lean_object* v_00_u03c1_3316_, lean_object* v_xs_3317_, lean_object* v_ys_3318_, lean_object* v_x_3319_){
_start:
{
uint8_t v_res_3320_; lean_object* v_r_3321_; 
v_res_3320_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(v_00_u03c1_3316_, v_xs_3317_, v_ys_3318_, v_x_3319_);
lean_dec_ref(v_ys_3318_);
lean_dec_ref(v_xs_3317_);
lean_dec(v_00_u03c1_3316_);
v_r_3321_ = lean_box(v_res_3320_);
return v_r_3321_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_args_alphaEqv(lean_object* v_00_u03c1_3322_, lean_object* v_args_u2081_3323_, lean_object* v_args_u2082_3324_){
_start:
{
lean_object* v___x_3325_; lean_object* v___x_3326_; uint8_t v___x_3327_; 
v___x_3325_ = lean_array_get_size(v_args_u2081_3323_);
v___x_3326_ = lean_array_get_size(v_args_u2082_3324_);
v___x_3327_ = lean_nat_dec_eq(v___x_3325_, v___x_3326_);
if (v___x_3327_ == 0)
{
return v___x_3327_;
}
else
{
uint8_t v___x_3328_; 
v___x_3328_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(v_00_u03c1_3322_, v_args_u2081_3323_, v_args_u2082_3324_, v___x_3325_);
return v___x_3328_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_args_alphaEqv___boxed(lean_object* v_00_u03c1_3329_, lean_object* v_args_u2081_3330_, lean_object* v_args_u2082_3331_){
_start:
{
uint8_t v_res_3332_; lean_object* v_r_3333_; 
v_res_3332_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3329_, v_args_u2081_3330_, v_args_u2082_3331_);
lean_dec_ref(v_args_u2082_3331_);
lean_dec_ref(v_args_u2081_3330_);
lean_dec(v_00_u03c1_3329_);
v_r_3333_ = lean_box(v_res_3332_);
return v_r_3333_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0(lean_object* v_00_u03c1_3334_, lean_object* v_xs_3335_, lean_object* v_ys_3336_, lean_object* v_hsz_3337_, lean_object* v_x_3338_, lean_object* v_x_3339_){
_start:
{
uint8_t v___x_3340_; 
v___x_3340_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(v_00_u03c1_3334_, v_xs_3335_, v_ys_3336_, v_x_3338_);
return v___x_3340_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___boxed(lean_object* v_00_u03c1_3341_, lean_object* v_xs_3342_, lean_object* v_ys_3343_, lean_object* v_hsz_3344_, lean_object* v_x_3345_, lean_object* v_x_3346_){
_start:
{
uint8_t v_res_3347_; lean_object* v_r_3348_; 
v_res_3347_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0(v_00_u03c1_3341_, v_xs_3342_, v_ys_3343_, v_hsz_3344_, v_x_3345_, v_x_3346_);
lean_dec_ref(v_ys_3343_);
lean_dec_ref(v_xs_3342_);
lean_dec(v_00_u03c1_3341_);
v_r_3348_ = lean_box(v_res_3347_);
return v_r_3348_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Expr_alphaEqv(lean_object* v_00_u03c1_3351_, lean_object* v_x_3352_, lean_object* v_x_3353_){
_start:
{
lean_object* v_n_u2081_3355_; lean_object* v_x_u2081_3356_; lean_object* v_n_u2082_3357_; lean_object* v_x_u2082_3358_; lean_object* v_c_u2081_3362_; lean_object* v_ys_u2081_3363_; lean_object* v_c_u2082_3364_; lean_object* v_ys_u2082_3365_; 
switch(lean_ptr_tag(v_x_3352_))
{
case 0:
{
if (lean_ptr_tag(v_x_3353_) == 0)
{
lean_object* v_i_3368_; lean_object* v_ys_3369_; lean_object* v_i_3370_; lean_object* v_ys_3371_; uint8_t v___x_3372_; 
v_i_3368_ = lean_ctor_get(v_x_3352_, 0);
v_ys_3369_ = lean_ctor_get(v_x_3352_, 1);
v_i_3370_ = lean_ctor_get(v_x_3353_, 0);
v_ys_3371_ = lean_ctor_get(v_x_3353_, 1);
v___x_3372_ = l_Lean_IR_instBEqCtorInfo_beq(v_i_3368_, v_i_3370_);
if (v___x_3372_ == 0)
{
return v___x_3372_;
}
else
{
uint8_t v___x_3373_; 
v___x_3373_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3351_, v_ys_3369_, v_ys_3371_);
return v___x_3373_;
}
}
else
{
uint8_t v___x_3374_; 
v___x_3374_ = 0;
return v___x_3374_;
}
}
case 1:
{
if (lean_ptr_tag(v_x_3353_) == 1)
{
lean_object* v_n_3375_; lean_object* v_x_3376_; lean_object* v_n_3377_; lean_object* v_x_3378_; 
v_n_3375_ = lean_ctor_get(v_x_3352_, 0);
v_x_3376_ = lean_ctor_get(v_x_3352_, 1);
v_n_3377_ = lean_ctor_get(v_x_3353_, 0);
v_x_3378_ = lean_ctor_get(v_x_3353_, 1);
v_n_u2081_3355_ = v_n_3375_;
v_x_u2081_3356_ = v_x_3376_;
v_n_u2082_3357_ = v_n_3377_;
v_x_u2082_3358_ = v_x_3378_;
goto v___jp_3354_;
}
else
{
uint8_t v___x_3379_; 
v___x_3379_ = 0;
return v___x_3379_;
}
}
case 2:
{
if (lean_ptr_tag(v_x_3353_) == 2)
{
lean_object* v_x_3380_; lean_object* v_i_3381_; uint8_t v_updtHeader_3382_; lean_object* v_ys_3383_; lean_object* v_x_3384_; lean_object* v_i_3385_; uint8_t v_updtHeader_3386_; lean_object* v_ys_3387_; uint8_t v___x_3388_; 
v_x_3380_ = lean_ctor_get(v_x_3352_, 0);
v_i_3381_ = lean_ctor_get(v_x_3352_, 1);
v_updtHeader_3382_ = lean_ctor_get_uint8(v_x_3352_, sizeof(void*)*3);
v_ys_3383_ = lean_ctor_get(v_x_3352_, 2);
v_x_3384_ = lean_ctor_get(v_x_3353_, 0);
v_i_3385_ = lean_ctor_get(v_x_3353_, 1);
v_updtHeader_3386_ = lean_ctor_get_uint8(v_x_3353_, sizeof(void*)*3);
v_ys_3387_ = lean_ctor_get(v_x_3353_, 2);
v___x_3388_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3351_, v_x_3380_, v_x_3384_);
if (v___x_3388_ == 0)
{
return v___x_3388_;
}
else
{
uint8_t v___x_3389_; 
v___x_3389_ = l_Lean_IR_instBEqCtorInfo_beq(v_i_3381_, v_i_3385_);
if (v___x_3389_ == 0)
{
return v___x_3389_;
}
else
{
if (v_updtHeader_3386_ == 0)
{
if (v_updtHeader_3382_ == 0)
{
uint8_t v___x_3390_; 
v___x_3390_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3351_, v_ys_3383_, v_ys_3387_);
return v___x_3390_;
}
else
{
return v_updtHeader_3386_;
}
}
else
{
if (v_updtHeader_3382_ == 0)
{
return v_updtHeader_3382_;
}
else
{
uint8_t v___x_3391_; 
v___x_3391_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3351_, v_ys_3383_, v_ys_3387_);
return v___x_3391_;
}
}
}
}
}
else
{
uint8_t v___x_3392_; 
v___x_3392_ = 0;
return v___x_3392_;
}
}
case 3:
{
if (lean_ptr_tag(v_x_3353_) == 3)
{
lean_object* v_i_3393_; lean_object* v_x_3394_; lean_object* v_i_3395_; lean_object* v_x_3396_; 
v_i_3393_ = lean_ctor_get(v_x_3352_, 0);
v_x_3394_ = lean_ctor_get(v_x_3352_, 1);
v_i_3395_ = lean_ctor_get(v_x_3353_, 0);
v_x_3396_ = lean_ctor_get(v_x_3353_, 1);
v_n_u2081_3355_ = v_i_3393_;
v_x_u2081_3356_ = v_x_3394_;
v_n_u2082_3357_ = v_i_3395_;
v_x_u2082_3358_ = v_x_3396_;
goto v___jp_3354_;
}
else
{
uint8_t v___x_3397_; 
v___x_3397_ = 0;
return v___x_3397_;
}
}
case 4:
{
if (lean_ptr_tag(v_x_3353_) == 4)
{
lean_object* v_i_3398_; lean_object* v_x_3399_; lean_object* v_i_3400_; lean_object* v_x_3401_; 
v_i_3398_ = lean_ctor_get(v_x_3352_, 0);
v_x_3399_ = lean_ctor_get(v_x_3352_, 1);
v_i_3400_ = lean_ctor_get(v_x_3353_, 0);
v_x_3401_ = lean_ctor_get(v_x_3353_, 1);
v_n_u2081_3355_ = v_i_3398_;
v_x_u2081_3356_ = v_x_3399_;
v_n_u2082_3357_ = v_i_3400_;
v_x_u2082_3358_ = v_x_3401_;
goto v___jp_3354_;
}
else
{
uint8_t v___x_3402_; 
v___x_3402_ = 0;
return v___x_3402_;
}
}
case 5:
{
if (lean_ptr_tag(v_x_3353_) == 5)
{
lean_object* v_n_3403_; lean_object* v_offset_3404_; lean_object* v_x_3405_; lean_object* v_n_3406_; lean_object* v_offset_3407_; lean_object* v_x_3408_; uint8_t v___x_3409_; 
v_n_3403_ = lean_ctor_get(v_x_3352_, 0);
v_offset_3404_ = lean_ctor_get(v_x_3352_, 1);
v_x_3405_ = lean_ctor_get(v_x_3352_, 2);
v_n_3406_ = lean_ctor_get(v_x_3353_, 0);
v_offset_3407_ = lean_ctor_get(v_x_3353_, 1);
v_x_3408_ = lean_ctor_get(v_x_3353_, 2);
v___x_3409_ = lean_nat_dec_eq(v_n_3403_, v_n_3406_);
if (v___x_3409_ == 0)
{
return v___x_3409_;
}
else
{
uint8_t v___x_3410_; 
v___x_3410_ = lean_nat_dec_eq(v_offset_3404_, v_offset_3407_);
if (v___x_3410_ == 0)
{
return v___x_3410_;
}
else
{
uint8_t v___x_3411_; 
v___x_3411_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3351_, v_x_3405_, v_x_3408_);
return v___x_3411_;
}
}
}
else
{
uint8_t v___x_3412_; 
v___x_3412_ = 0;
return v___x_3412_;
}
}
case 6:
{
if (lean_ptr_tag(v_x_3353_) == 6)
{
lean_object* v_c_3413_; lean_object* v_ys_3414_; lean_object* v_c_3415_; lean_object* v_ys_3416_; 
v_c_3413_ = lean_ctor_get(v_x_3352_, 0);
v_ys_3414_ = lean_ctor_get(v_x_3352_, 1);
v_c_3415_ = lean_ctor_get(v_x_3353_, 0);
v_ys_3416_ = lean_ctor_get(v_x_3353_, 1);
v_c_u2081_3362_ = v_c_3413_;
v_ys_u2081_3363_ = v_ys_3414_;
v_c_u2082_3364_ = v_c_3415_;
v_ys_u2082_3365_ = v_ys_3416_;
goto v___jp_3361_;
}
else
{
uint8_t v___x_3417_; 
v___x_3417_ = 0;
return v___x_3417_;
}
}
case 7:
{
if (lean_ptr_tag(v_x_3353_) == 7)
{
lean_object* v_c_3418_; lean_object* v_ys_3419_; lean_object* v_c_3420_; lean_object* v_ys_3421_; 
v_c_3418_ = lean_ctor_get(v_x_3352_, 0);
v_ys_3419_ = lean_ctor_get(v_x_3352_, 1);
v_c_3420_ = lean_ctor_get(v_x_3353_, 0);
v_ys_3421_ = lean_ctor_get(v_x_3353_, 1);
v_c_u2081_3362_ = v_c_3418_;
v_ys_u2081_3363_ = v_ys_3419_;
v_c_u2082_3364_ = v_c_3420_;
v_ys_u2082_3365_ = v_ys_3421_;
goto v___jp_3361_;
}
else
{
uint8_t v___x_3422_; 
v___x_3422_ = 0;
return v___x_3422_;
}
}
case 8:
{
if (lean_ptr_tag(v_x_3353_) == 8)
{
lean_object* v_x_3423_; lean_object* v_ys_3424_; lean_object* v_x_3425_; lean_object* v_ys_3426_; uint8_t v___x_3427_; 
v_x_3423_ = lean_ctor_get(v_x_3352_, 0);
v_ys_3424_ = lean_ctor_get(v_x_3352_, 1);
v_x_3425_ = lean_ctor_get(v_x_3353_, 0);
v_ys_3426_ = lean_ctor_get(v_x_3353_, 1);
v___x_3427_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3351_, v_x_3423_, v_x_3425_);
if (v___x_3427_ == 0)
{
return v___x_3427_;
}
else
{
uint8_t v___x_3428_; 
v___x_3428_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3351_, v_ys_3424_, v_ys_3426_);
return v___x_3428_;
}
}
else
{
uint8_t v___x_3429_; 
v___x_3429_ = 0;
return v___x_3429_;
}
}
case 9:
{
if (lean_ptr_tag(v_x_3353_) == 9)
{
lean_object* v_ty_3430_; lean_object* v_x_3431_; lean_object* v_ty_3432_; lean_object* v_x_3433_; uint8_t v___x_3434_; 
v_ty_3430_ = lean_ctor_get(v_x_3352_, 0);
v_x_3431_ = lean_ctor_get(v_x_3352_, 1);
v_ty_3432_ = lean_ctor_get(v_x_3353_, 0);
v_x_3433_ = lean_ctor_get(v_x_3353_, 1);
v___x_3434_ = l_Lean_IR_instBEqIRType_beq(v_ty_3430_, v_ty_3432_);
if (v___x_3434_ == 0)
{
return v___x_3434_;
}
else
{
uint8_t v___x_3435_; 
v___x_3435_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3351_, v_x_3431_, v_x_3433_);
return v___x_3435_;
}
}
else
{
uint8_t v___x_3436_; 
v___x_3436_ = 0;
return v___x_3436_;
}
}
case 10:
{
if (lean_ptr_tag(v_x_3353_) == 10)
{
lean_object* v_x_3437_; lean_object* v_x_3438_; uint8_t v___x_3439_; 
v_x_3437_ = lean_ctor_get(v_x_3352_, 0);
v_x_3438_ = lean_ctor_get(v_x_3353_, 0);
v___x_3439_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3351_, v_x_3437_, v_x_3438_);
return v___x_3439_;
}
else
{
uint8_t v___x_3440_; 
v___x_3440_ = 0;
return v___x_3440_;
}
}
case 11:
{
if (lean_ptr_tag(v_x_3353_) == 11)
{
lean_object* v_v_3441_; lean_object* v_v_3442_; uint8_t v___x_3443_; 
v_v_3441_ = lean_ctor_get(v_x_3352_, 0);
v_v_3442_ = lean_ctor_get(v_x_3353_, 0);
v___x_3443_ = l_Lean_IR_instBEqLitVal_beq(v_v_3441_, v_v_3442_);
return v___x_3443_;
}
else
{
uint8_t v___x_3444_; 
v___x_3444_ = 0;
return v___x_3444_;
}
}
case 12:
{
if (lean_ptr_tag(v_x_3353_) == 12)
{
lean_object* v_x_3445_; lean_object* v_x_3446_; uint8_t v___x_3447_; 
v_x_3445_ = lean_ctor_get(v_x_3352_, 0);
v_x_3446_ = lean_ctor_get(v_x_3353_, 0);
v___x_3447_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3351_, v_x_3445_, v_x_3446_);
return v___x_3447_;
}
else
{
uint8_t v___x_3448_; 
v___x_3448_ = 0;
return v___x_3448_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_3354_:
{
uint8_t v___x_3359_; 
v___x_3359_ = lean_nat_dec_eq(v_n_u2081_3355_, v_n_u2082_3357_);
if (v___x_3359_ == 0)
{
return v___x_3359_;
}
else
{
uint8_t v___x_3360_; 
v___x_3360_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3351_, v_x_u2081_3356_, v_x_u2082_3358_);
return v___x_3360_;
}
}
v___jp_3361_:
{
uint8_t v___x_3366_; 
v___x_3366_ = lean_name_eq(v_c_u2081_3362_, v_c_u2082_3364_);
if (v___x_3366_ == 0)
{
return v___x_3366_;
}
else
{
uint8_t v___x_3367_; 
v___x_3367_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3351_, v_ys_u2081_3363_, v_ys_u2082_3365_);
return v___x_3367_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_alphaEqv___boxed(lean_object* v_00_u03c1_3449_, lean_object* v_x_3450_, lean_object* v_x_3451_){
_start:
{
uint8_t v_res_3452_; lean_object* v_r_3453_; 
v_res_3452_ = l_Lean_IR_Expr_alphaEqv(v_00_u03c1_3449_, v_x_3450_, v_x_3451_);
lean_dec_ref(v_x_3451_);
lean_dec_ref(v_x_3450_);
lean_dec(v_00_u03c1_3449_);
v_r_3453_ = lean_box(v_res_3452_);
return v_r_3453_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addVarRename(lean_object* v_00_u03c1_3456_, lean_object* v_x_u2081_3457_, lean_object* v_x_u2082_3458_){
_start:
{
uint8_t v___x_3459_; 
v___x_3459_ = lean_nat_dec_eq(v_x_u2081_3457_, v_x_u2082_3458_);
if (v___x_3459_ == 0)
{
lean_object* v___x_3460_; 
v___x_3460_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_x_u2081_3457_, v_x_u2082_3458_, v_00_u03c1_3456_);
return v___x_3460_;
}
else
{
lean_dec(v_x_u2082_3458_);
lean_dec(v_x_u2081_3457_);
return v_00_u03c1_3456_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addParamRename(lean_object* v_00_u03c1_3461_, lean_object* v_p_u2081_3462_, lean_object* v_p_u2082_3463_){
_start:
{
lean_object* v_x_3464_; uint8_t v_borrow_3465_; lean_object* v_ty_3466_; lean_object* v_x_3467_; uint8_t v_borrow_3468_; lean_object* v_ty_3469_; uint8_t v___x_3473_; 
v_x_3464_ = lean_ctor_get(v_p_u2081_3462_, 0);
lean_inc(v_x_3464_);
v_borrow_3465_ = lean_ctor_get_uint8(v_p_u2081_3462_, sizeof(void*)*2);
v_ty_3466_ = lean_ctor_get(v_p_u2081_3462_, 1);
lean_inc(v_ty_3466_);
lean_dec_ref(v_p_u2081_3462_);
v_x_3467_ = lean_ctor_get(v_p_u2082_3463_, 0);
lean_inc(v_x_3467_);
v_borrow_3468_ = lean_ctor_get_uint8(v_p_u2082_3463_, sizeof(void*)*2);
v_ty_3469_ = lean_ctor_get(v_p_u2082_3463_, 1);
lean_inc(v_ty_3469_);
lean_dec_ref(v_p_u2082_3463_);
v___x_3473_ = l_Lean_IR_instBEqIRType_beq(v_ty_3466_, v_ty_3469_);
lean_dec(v_ty_3469_);
lean_dec(v_ty_3466_);
if (v___x_3473_ == 0)
{
lean_object* v___x_3474_; 
lean_dec(v_x_3467_);
lean_dec(v_x_3464_);
lean_dec(v_00_u03c1_3461_);
v___x_3474_ = lean_box(0);
return v___x_3474_;
}
else
{
if (v_borrow_3468_ == 0)
{
if (v_borrow_3465_ == 0)
{
goto v___jp_3470_;
}
else
{
lean_object* v___x_3475_; 
lean_dec(v_x_3467_);
lean_dec(v_x_3464_);
lean_dec(v_00_u03c1_3461_);
v___x_3475_ = lean_box(0);
return v___x_3475_;
}
}
else
{
if (v_borrow_3465_ == 0)
{
lean_object* v___x_3476_; 
lean_dec(v_x_3467_);
lean_dec(v_x_3464_);
lean_dec(v_00_u03c1_3461_);
v___x_3476_ = lean_box(0);
return v___x_3476_;
}
else
{
goto v___jp_3470_;
}
}
}
v___jp_3470_:
{
lean_object* v___x_3471_; lean_object* v___x_3472_; 
v___x_3471_ = l_Lean_IR_addVarRename(v_00_u03c1_3461_, v_x_3464_, v_x_3467_);
v___x_3472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3472_, 0, v___x_3471_);
return v___x_3472_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(lean_object* v_upperBound_3477_, lean_object* v_ps_u2081_3478_, lean_object* v_ps_u2082_3479_, lean_object* v_a_3480_, lean_object* v_b_3481_){
_start:
{
uint8_t v___x_3482_; 
v___x_3482_ = lean_nat_dec_lt(v_a_3480_, v_upperBound_3477_);
if (v___x_3482_ == 0)
{
lean_object* v___x_3483_; 
lean_dec(v_a_3480_);
v___x_3483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3483_, 0, v_b_3481_);
return v___x_3483_;
}
else
{
lean_object* v___x_3484_; lean_object* v___x_3485_; lean_object* v___x_3486_; lean_object* v___x_3487_; 
v___x_3484_ = ((lean_object*)(l_Lean_IR_instInhabitedParam_default));
v___x_3485_ = lean_array_get_borrowed(v___x_3484_, v_ps_u2081_3478_, v_a_3480_);
v___x_3486_ = lean_array_get_borrowed(v___x_3484_, v_ps_u2082_3479_, v_a_3480_);
lean_inc(v___x_3486_);
lean_inc(v___x_3485_);
v___x_3487_ = l_Lean_IR_addParamRename(v_b_3481_, v___x_3485_, v___x_3486_);
if (!lean_is_scalar(v___x_3487_))
{
lean_object* v_val_3488_; lean_object* v___x_3489_; lean_object* v___x_3490_; 
v_val_3488_ = lean_ctor_get(v___x_3487_, 0);
lean_inc(v_val_3488_);
lean_dec_ref_known(v___x_3487_, 1);
v___x_3489_ = lean_unsigned_to_nat(1u);
v___x_3490_ = lean_nat_add(v_a_3480_, v___x_3489_);
lean_dec(v_a_3480_);
v_a_3480_ = v___x_3490_;
v_b_3481_ = v_val_3488_;
goto _start;
}
else
{
lean_dec(v_a_3480_);
return v___x_3487_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg___boxed(lean_object* v_upperBound_3492_, lean_object* v_ps_u2081_3493_, lean_object* v_ps_u2082_3494_, lean_object* v_a_3495_, lean_object* v_b_3496_){
_start:
{
lean_object* v_res_3497_; 
v_res_3497_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(v_upperBound_3492_, v_ps_u2081_3493_, v_ps_u2082_3494_, v_a_3495_, v_b_3496_);
lean_dec_ref(v_ps_u2082_3494_);
lean_dec_ref(v_ps_u2081_3493_);
lean_dec(v_upperBound_3492_);
return v_res_3497_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addParamsRename(lean_object* v_00_u03c1_3498_, lean_object* v_ps_u2081_3499_, lean_object* v_ps_u2082_3500_){
_start:
{
lean_object* v___x_3501_; lean_object* v___x_3502_; uint8_t v___x_3503_; 
v___x_3501_ = lean_array_get_size(v_ps_u2081_3499_);
v___x_3502_ = lean_array_get_size(v_ps_u2082_3500_);
v___x_3503_ = lean_nat_dec_eq(v___x_3501_, v___x_3502_);
if (v___x_3503_ == 0)
{
lean_object* v___x_3504_; 
lean_dec(v_00_u03c1_3498_);
v___x_3504_ = lean_box(0);
return v___x_3504_;
}
else
{
lean_object* v___x_3505_; lean_object* v___x_3506_; 
v___x_3505_ = lean_unsigned_to_nat(0u);
v___x_3506_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(v___x_3501_, v_ps_u2081_3499_, v_ps_u2082_3500_, v___x_3505_, v_00_u03c1_3498_);
return v___x_3506_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addParamsRename___boxed(lean_object* v_00_u03c1_3507_, lean_object* v_ps_u2081_3508_, lean_object* v_ps_u2082_3509_){
_start:
{
lean_object* v_res_3510_; 
v_res_3510_ = l_Lean_IR_addParamsRename(v_00_u03c1_3507_, v_ps_u2081_3508_, v_ps_u2082_3509_);
lean_dec_ref(v_ps_u2082_3509_);
lean_dec_ref(v_ps_u2081_3508_);
return v_res_3510_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0(lean_object* v_upperBound_3511_, lean_object* v_ps_u2081_3512_, lean_object* v_ps_u2082_3513_, lean_object* v_inst_3514_, lean_object* v_R_3515_, lean_object* v_a_3516_, lean_object* v_b_3517_, lean_object* v_c_3518_){
_start:
{
lean_object* v___x_3519_; 
v___x_3519_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(v_upperBound_3511_, v_ps_u2081_3512_, v_ps_u2082_3513_, v_a_3516_, v_b_3517_);
return v___x_3519_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___boxed(lean_object* v_upperBound_3520_, lean_object* v_ps_u2081_3521_, lean_object* v_ps_u2082_3522_, lean_object* v_inst_3523_, lean_object* v_R_3524_, lean_object* v_a_3525_, lean_object* v_b_3526_, lean_object* v_c_3527_){
_start:
{
lean_object* v_res_3528_; 
v_res_3528_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0(v_upperBound_3520_, v_ps_u2081_3521_, v_ps_u2082_3522_, v_inst_3523_, v_R_3524_, v_a_3525_, v_b_3526_, v_c_3527_);
lean_dec_ref(v_ps_u2082_3522_);
lean_dec_ref(v_ps_u2081_3521_);
lean_dec(v_upperBound_3520_);
return v_res_3528_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_alphaEqv(lean_object* v_x_3529_, lean_object* v_x_3530_, lean_object* v_x_3531_){
_start:
{
uint8_t v___y_3533_; uint8_t v___y_3534_; lean_object* v___y_3535_; lean_object* v___y_3536_; lean_object* v___y_3537_; lean_object* v_00_u03c1_3541_; lean_object* v_x_u2081_3542_; lean_object* v_n_u2081_3543_; uint8_t v_c_u2081_3544_; uint8_t v_p_u2081_3545_; lean_object* v_b_u2081_3546_; lean_object* v_x_u2082_3547_; lean_object* v_n_u2082_3548_; uint8_t v_c_u2082_3549_; uint8_t v_p_u2082_3550_; lean_object* v_b_u2082_3551_; 
switch(lean_obj_tag(v_x_3530_))
{
case 0:
{
if (lean_obj_tag(v_x_3531_) == 0)
{
lean_object* v_x_3554_; lean_object* v_ty_3555_; lean_object* v_e_3556_; lean_object* v_b_3557_; lean_object* v_x_3558_; lean_object* v_ty_3559_; lean_object* v_e_3560_; lean_object* v_b_3561_; uint8_t v___x_3562_; 
v_x_3554_ = lean_ctor_get(v_x_3530_, 0);
lean_inc(v_x_3554_);
v_ty_3555_ = lean_ctor_get(v_x_3530_, 1);
lean_inc(v_ty_3555_);
v_e_3556_ = lean_ctor_get(v_x_3530_, 2);
lean_inc_ref(v_e_3556_);
v_b_3557_ = lean_ctor_get(v_x_3530_, 3);
lean_inc(v_b_3557_);
lean_dec_ref_known(v_x_3530_, 4);
v_x_3558_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_x_3558_);
v_ty_3559_ = lean_ctor_get(v_x_3531_, 1);
lean_inc(v_ty_3559_);
v_e_3560_ = lean_ctor_get(v_x_3531_, 2);
lean_inc_ref(v_e_3560_);
v_b_3561_ = lean_ctor_get(v_x_3531_, 3);
lean_inc(v_b_3561_);
lean_dec_ref_known(v_x_3531_, 4);
v___x_3562_ = l_Lean_IR_instBEqIRType_beq(v_ty_3555_, v_ty_3559_);
lean_dec(v_ty_3559_);
lean_dec(v_ty_3555_);
if (v___x_3562_ == 0)
{
lean_dec(v_b_3561_);
lean_dec_ref(v_e_3560_);
lean_dec(v_x_3558_);
lean_dec(v_b_3557_);
lean_dec_ref(v_e_3556_);
lean_dec(v_x_3554_);
lean_dec(v_x_3529_);
return v___x_3562_;
}
else
{
uint8_t v___x_3563_; 
v___x_3563_ = l_Lean_IR_Expr_alphaEqv(v_x_3529_, v_e_3556_, v_e_3560_);
lean_dec_ref(v_e_3560_);
lean_dec_ref(v_e_3556_);
if (v___x_3563_ == 0)
{
lean_dec(v_b_3561_);
lean_dec(v_x_3558_);
lean_dec(v_b_3557_);
lean_dec(v_x_3554_);
lean_dec(v_x_3529_);
return v___x_3563_;
}
else
{
lean_object* v___x_3564_; 
v___x_3564_ = l_Lean_IR_addVarRename(v_x_3529_, v_x_3554_, v_x_3558_);
v_x_3529_ = v___x_3564_;
v_x_3530_ = v_b_3557_;
v_x_3531_ = v_b_3561_;
goto _start;
}
}
}
else
{
uint8_t v___x_3566_; 
lean_dec_ref_known(v_x_3530_, 4);
lean_dec(v_x_3531_);
lean_dec(v_x_3529_);
v___x_3566_ = 0;
return v___x_3566_;
}
}
case 1:
{
if (lean_obj_tag(v_x_3531_) == 1)
{
lean_object* v_j_3567_; lean_object* v_xs_3568_; lean_object* v_v_3569_; lean_object* v_b_3570_; lean_object* v_j_3571_; lean_object* v_xs_3572_; lean_object* v_v_3573_; lean_object* v_b_3574_; lean_object* v___x_3575_; 
v_j_3567_ = lean_ctor_get(v_x_3530_, 0);
lean_inc(v_j_3567_);
v_xs_3568_ = lean_ctor_get(v_x_3530_, 1);
lean_inc_ref(v_xs_3568_);
v_v_3569_ = lean_ctor_get(v_x_3530_, 2);
lean_inc(v_v_3569_);
v_b_3570_ = lean_ctor_get(v_x_3530_, 3);
lean_inc(v_b_3570_);
lean_dec_ref_known(v_x_3530_, 4);
v_j_3571_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_j_3571_);
v_xs_3572_ = lean_ctor_get(v_x_3531_, 1);
lean_inc_ref(v_xs_3572_);
v_v_3573_ = lean_ctor_get(v_x_3531_, 2);
lean_inc(v_v_3573_);
v_b_3574_ = lean_ctor_get(v_x_3531_, 3);
lean_inc(v_b_3574_);
lean_dec_ref_known(v_x_3531_, 4);
lean_inc(v_x_3529_);
v___x_3575_ = l_Lean_IR_addParamsRename(v_x_3529_, v_xs_3568_, v_xs_3572_);
lean_dec_ref(v_xs_3572_);
lean_dec_ref(v_xs_3568_);
if (!lean_is_scalar(v___x_3575_))
{
lean_object* v_val_3577_; uint8_t v___x_3578_; 
v_val_3577_ = lean_ctor_get(v___x_3575_, 0);
lean_inc(v_val_3577_);
lean_dec_ref_known(v___x_3575_, 1);
v___x_3578_ = l_Lean_IR_FnBody_alphaEqv(v_val_3577_, v_v_3569_, v_v_3573_);
if (v___x_3578_ == 0)
{
lean_dec(v_b_3574_);
lean_dec(v_j_3571_);
lean_dec(v_b_3570_);
lean_dec(v_j_3567_);
lean_dec(v_x_3529_);
return v___x_3578_;
}
else
{
lean_object* v___x_3579_; 
v___x_3579_ = l_Lean_IR_addVarRename(v_x_3529_, v_j_3567_, v_j_3571_);
v_x_3529_ = v___x_3579_;
v_x_3530_ = v_b_3570_;
v_x_3531_ = v_b_3574_;
goto _start;
}
}
else
{
uint8_t v___x_3576_; 
lean_dec(v_b_3574_);
lean_dec(v_v_3573_);
lean_dec(v_j_3571_);
lean_dec(v_b_3570_);
lean_dec(v_v_3569_);
lean_dec(v_j_3567_);
lean_dec(v_x_3529_);
v___x_3576_ = 0;
return v___x_3576_;
}
}
else
{
uint8_t v___x_3581_; 
lean_dec_ref_known(v_x_3530_, 4);
lean_dec(v_x_3531_);
lean_dec(v_x_3529_);
v___x_3581_ = 0;
return v___x_3581_;
}
}
case 2:
{
if (lean_obj_tag(v_x_3531_) == 2)
{
lean_object* v_x_3582_; lean_object* v_i_3583_; lean_object* v_y_3584_; lean_object* v_b_3585_; lean_object* v_x_3586_; lean_object* v_i_3587_; lean_object* v_y_3588_; lean_object* v_b_3589_; uint8_t v___x_3590_; 
v_x_3582_ = lean_ctor_get(v_x_3530_, 0);
lean_inc(v_x_3582_);
v_i_3583_ = lean_ctor_get(v_x_3530_, 1);
lean_inc(v_i_3583_);
v_y_3584_ = lean_ctor_get(v_x_3530_, 2);
lean_inc(v_y_3584_);
v_b_3585_ = lean_ctor_get(v_x_3530_, 3);
lean_inc(v_b_3585_);
lean_dec_ref_known(v_x_3530_, 4);
v_x_3586_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_x_3586_);
v_i_3587_ = lean_ctor_get(v_x_3531_, 1);
lean_inc(v_i_3587_);
v_y_3588_ = lean_ctor_get(v_x_3531_, 2);
lean_inc(v_y_3588_);
v_b_3589_ = lean_ctor_get(v_x_3531_, 3);
lean_inc(v_b_3589_);
lean_dec_ref_known(v_x_3531_, 4);
v___x_3590_ = l_Lean_IR_VarId_alphaEqv(v_x_3529_, v_x_3582_, v_x_3586_);
lean_dec(v_x_3586_);
lean_dec(v_x_3582_);
if (v___x_3590_ == 0)
{
lean_dec(v_b_3589_);
lean_dec(v_y_3588_);
lean_dec(v_i_3587_);
lean_dec(v_b_3585_);
lean_dec(v_y_3584_);
lean_dec(v_i_3583_);
lean_dec(v_x_3529_);
return v___x_3590_;
}
else
{
uint8_t v___x_3591_; 
v___x_3591_ = lean_nat_dec_eq(v_i_3583_, v_i_3587_);
lean_dec(v_i_3587_);
lean_dec(v_i_3583_);
if (v___x_3591_ == 0)
{
lean_dec(v_b_3589_);
lean_dec(v_y_3588_);
lean_dec(v_b_3585_);
lean_dec(v_y_3584_);
lean_dec(v_x_3529_);
return v___x_3591_;
}
else
{
uint8_t v___x_3592_; 
v___x_3592_ = l_Lean_IR_Arg_alphaEqv(v_x_3529_, v_y_3584_, v_y_3588_);
lean_dec(v_y_3588_);
lean_dec(v_y_3584_);
if (v___x_3592_ == 0)
{
lean_dec(v_b_3589_);
lean_dec(v_b_3585_);
lean_dec(v_x_3529_);
return v___x_3592_;
}
else
{
v_x_3530_ = v_b_3585_;
v_x_3531_ = v_b_3589_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_3594_; 
lean_dec_ref_known(v_x_3530_, 4);
lean_dec(v_x_3531_);
lean_dec(v_x_3529_);
v___x_3594_ = 0;
return v___x_3594_;
}
}
case 3:
{
if (lean_obj_tag(v_x_3531_) == 3)
{
lean_object* v_x_3595_; lean_object* v_cidx_3596_; lean_object* v_b_3597_; lean_object* v_x_3598_; lean_object* v_cidx_3599_; lean_object* v_b_3600_; uint8_t v___x_3601_; 
v_x_3595_ = lean_ctor_get(v_x_3530_, 0);
lean_inc(v_x_3595_);
v_cidx_3596_ = lean_ctor_get(v_x_3530_, 1);
lean_inc(v_cidx_3596_);
v_b_3597_ = lean_ctor_get(v_x_3530_, 2);
lean_inc(v_b_3597_);
lean_dec_ref_known(v_x_3530_, 3);
v_x_3598_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_x_3598_);
v_cidx_3599_ = lean_ctor_get(v_x_3531_, 1);
lean_inc(v_cidx_3599_);
v_b_3600_ = lean_ctor_get(v_x_3531_, 2);
lean_inc(v_b_3600_);
lean_dec_ref_known(v_x_3531_, 3);
v___x_3601_ = l_Lean_IR_VarId_alphaEqv(v_x_3529_, v_x_3595_, v_x_3598_);
lean_dec(v_x_3598_);
lean_dec(v_x_3595_);
if (v___x_3601_ == 0)
{
lean_dec(v_b_3600_);
lean_dec(v_cidx_3599_);
lean_dec(v_b_3597_);
lean_dec(v_cidx_3596_);
lean_dec(v_x_3529_);
return v___x_3601_;
}
else
{
uint8_t v___x_3602_; 
v___x_3602_ = lean_nat_dec_eq(v_cidx_3596_, v_cidx_3599_);
lean_dec(v_cidx_3599_);
lean_dec(v_cidx_3596_);
if (v___x_3602_ == 0)
{
lean_dec(v_b_3600_);
lean_dec(v_b_3597_);
lean_dec(v_x_3529_);
return v___x_3602_;
}
else
{
v_x_3530_ = v_b_3597_;
v_x_3531_ = v_b_3600_;
goto _start;
}
}
}
else
{
uint8_t v___x_3604_; 
lean_dec_ref_known(v_x_3530_, 3);
lean_dec(v_x_3531_);
lean_dec(v_x_3529_);
v___x_3604_ = 0;
return v___x_3604_;
}
}
case 4:
{
if (lean_obj_tag(v_x_3531_) == 4)
{
lean_object* v_x_3605_; lean_object* v_i_3606_; lean_object* v_y_3607_; lean_object* v_b_3608_; lean_object* v_x_3609_; lean_object* v_i_3610_; lean_object* v_y_3611_; lean_object* v_b_3612_; uint8_t v___x_3613_; 
v_x_3605_ = lean_ctor_get(v_x_3530_, 0);
lean_inc(v_x_3605_);
v_i_3606_ = lean_ctor_get(v_x_3530_, 1);
lean_inc(v_i_3606_);
v_y_3607_ = lean_ctor_get(v_x_3530_, 2);
lean_inc(v_y_3607_);
v_b_3608_ = lean_ctor_get(v_x_3530_, 3);
lean_inc(v_b_3608_);
lean_dec_ref_known(v_x_3530_, 4);
v_x_3609_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_x_3609_);
v_i_3610_ = lean_ctor_get(v_x_3531_, 1);
lean_inc(v_i_3610_);
v_y_3611_ = lean_ctor_get(v_x_3531_, 2);
lean_inc(v_y_3611_);
v_b_3612_ = lean_ctor_get(v_x_3531_, 3);
lean_inc(v_b_3612_);
lean_dec_ref_known(v_x_3531_, 4);
v___x_3613_ = l_Lean_IR_VarId_alphaEqv(v_x_3529_, v_x_3605_, v_x_3609_);
lean_dec(v_x_3609_);
lean_dec(v_x_3605_);
if (v___x_3613_ == 0)
{
lean_dec(v_b_3612_);
lean_dec(v_y_3611_);
lean_dec(v_i_3610_);
lean_dec(v_b_3608_);
lean_dec(v_y_3607_);
lean_dec(v_i_3606_);
lean_dec(v_x_3529_);
return v___x_3613_;
}
else
{
uint8_t v___x_3614_; 
v___x_3614_ = lean_nat_dec_eq(v_i_3606_, v_i_3610_);
lean_dec(v_i_3610_);
lean_dec(v_i_3606_);
if (v___x_3614_ == 0)
{
lean_dec(v_b_3612_);
lean_dec(v_y_3611_);
lean_dec(v_b_3608_);
lean_dec(v_y_3607_);
lean_dec(v_x_3529_);
return v___x_3614_;
}
else
{
uint8_t v___x_3615_; 
v___x_3615_ = l_Lean_IR_VarId_alphaEqv(v_x_3529_, v_y_3607_, v_y_3611_);
lean_dec(v_y_3611_);
lean_dec(v_y_3607_);
if (v___x_3615_ == 0)
{
lean_dec(v_b_3612_);
lean_dec(v_b_3608_);
lean_dec(v_x_3529_);
return v___x_3615_;
}
else
{
v_x_3530_ = v_b_3608_;
v_x_3531_ = v_b_3612_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_3617_; 
lean_dec_ref_known(v_x_3530_, 4);
lean_dec(v_x_3531_);
lean_dec(v_x_3529_);
v___x_3617_ = 0;
return v___x_3617_;
}
}
case 5:
{
if (lean_obj_tag(v_x_3531_) == 5)
{
lean_object* v_x_3618_; lean_object* v_i_3619_; lean_object* v_offset_3620_; lean_object* v_y_3621_; lean_object* v_ty_3622_; lean_object* v_b_3623_; lean_object* v_x_3624_; lean_object* v_i_3625_; lean_object* v_offset_3626_; lean_object* v_y_3627_; lean_object* v_ty_3628_; lean_object* v_b_3629_; uint8_t v___x_3630_; 
v_x_3618_ = lean_ctor_get(v_x_3530_, 0);
lean_inc(v_x_3618_);
v_i_3619_ = lean_ctor_get(v_x_3530_, 1);
lean_inc(v_i_3619_);
v_offset_3620_ = lean_ctor_get(v_x_3530_, 2);
lean_inc(v_offset_3620_);
v_y_3621_ = lean_ctor_get(v_x_3530_, 3);
lean_inc(v_y_3621_);
v_ty_3622_ = lean_ctor_get(v_x_3530_, 4);
lean_inc(v_ty_3622_);
v_b_3623_ = lean_ctor_get(v_x_3530_, 5);
lean_inc(v_b_3623_);
lean_dec_ref_known(v_x_3530_, 6);
v_x_3624_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_x_3624_);
v_i_3625_ = lean_ctor_get(v_x_3531_, 1);
lean_inc(v_i_3625_);
v_offset_3626_ = lean_ctor_get(v_x_3531_, 2);
lean_inc(v_offset_3626_);
v_y_3627_ = lean_ctor_get(v_x_3531_, 3);
lean_inc(v_y_3627_);
v_ty_3628_ = lean_ctor_get(v_x_3531_, 4);
lean_inc(v_ty_3628_);
v_b_3629_ = lean_ctor_get(v_x_3531_, 5);
lean_inc(v_b_3629_);
lean_dec_ref_known(v_x_3531_, 6);
v___x_3630_ = l_Lean_IR_VarId_alphaEqv(v_x_3529_, v_x_3618_, v_x_3624_);
lean_dec(v_x_3624_);
lean_dec(v_x_3618_);
if (v___x_3630_ == 0)
{
lean_dec(v_b_3629_);
lean_dec(v_ty_3628_);
lean_dec(v_y_3627_);
lean_dec(v_offset_3626_);
lean_dec(v_i_3625_);
lean_dec(v_b_3623_);
lean_dec(v_ty_3622_);
lean_dec(v_y_3621_);
lean_dec(v_offset_3620_);
lean_dec(v_i_3619_);
lean_dec(v_x_3529_);
return v___x_3630_;
}
else
{
uint8_t v___x_3631_; 
v___x_3631_ = lean_nat_dec_eq(v_i_3619_, v_i_3625_);
lean_dec(v_i_3625_);
lean_dec(v_i_3619_);
if (v___x_3631_ == 0)
{
lean_dec(v_b_3629_);
lean_dec(v_ty_3628_);
lean_dec(v_y_3627_);
lean_dec(v_offset_3626_);
lean_dec(v_b_3623_);
lean_dec(v_ty_3622_);
lean_dec(v_y_3621_);
lean_dec(v_offset_3620_);
lean_dec(v_x_3529_);
return v___x_3631_;
}
else
{
uint8_t v___x_3632_; 
v___x_3632_ = lean_nat_dec_eq(v_offset_3620_, v_offset_3626_);
lean_dec(v_offset_3626_);
lean_dec(v_offset_3620_);
if (v___x_3632_ == 0)
{
lean_dec(v_b_3629_);
lean_dec(v_ty_3628_);
lean_dec(v_y_3627_);
lean_dec(v_b_3623_);
lean_dec(v_ty_3622_);
lean_dec(v_y_3621_);
lean_dec(v_x_3529_);
return v___x_3632_;
}
else
{
uint8_t v___x_3633_; 
v___x_3633_ = l_Lean_IR_VarId_alphaEqv(v_x_3529_, v_y_3621_, v_y_3627_);
lean_dec(v_y_3627_);
lean_dec(v_y_3621_);
if (v___x_3633_ == 0)
{
lean_dec(v_b_3629_);
lean_dec(v_ty_3628_);
lean_dec(v_b_3623_);
lean_dec(v_ty_3622_);
lean_dec(v_x_3529_);
return v___x_3633_;
}
else
{
uint8_t v___x_3634_; 
v___x_3634_ = l_Lean_IR_instBEqIRType_beq(v_ty_3622_, v_ty_3628_);
lean_dec(v_ty_3628_);
lean_dec(v_ty_3622_);
if (v___x_3634_ == 0)
{
lean_dec(v_b_3629_);
lean_dec(v_b_3623_);
lean_dec(v_x_3529_);
return v___x_3634_;
}
else
{
v_x_3530_ = v_b_3623_;
v_x_3531_ = v_b_3629_;
goto _start;
}
}
}
}
}
}
else
{
uint8_t v___x_3636_; 
lean_dec_ref_known(v_x_3530_, 6);
lean_dec(v_x_3531_);
lean_dec(v_x_3529_);
v___x_3636_ = 0;
return v___x_3636_;
}
}
case 6:
{
if (lean_obj_tag(v_x_3531_) == 6)
{
lean_object* v_x_3637_; lean_object* v_n_3638_; uint8_t v_c_3639_; uint8_t v_persistent_3640_; lean_object* v_b_3641_; lean_object* v_x_3642_; lean_object* v_n_3643_; uint8_t v_c_3644_; uint8_t v_persistent_3645_; lean_object* v_b_3646_; 
v_x_3637_ = lean_ctor_get(v_x_3530_, 0);
lean_inc(v_x_3637_);
v_n_3638_ = lean_ctor_get(v_x_3530_, 1);
lean_inc(v_n_3638_);
v_c_3639_ = lean_ctor_get_uint8(v_x_3530_, sizeof(void*)*3);
v_persistent_3640_ = lean_ctor_get_uint8(v_x_3530_, sizeof(void*)*3 + 1);
v_b_3641_ = lean_ctor_get(v_x_3530_, 2);
lean_inc(v_b_3641_);
lean_dec_ref_known(v_x_3530_, 3);
v_x_3642_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_x_3642_);
v_n_3643_ = lean_ctor_get(v_x_3531_, 1);
lean_inc(v_n_3643_);
v_c_3644_ = lean_ctor_get_uint8(v_x_3531_, sizeof(void*)*3);
v_persistent_3645_ = lean_ctor_get_uint8(v_x_3531_, sizeof(void*)*3 + 1);
v_b_3646_ = lean_ctor_get(v_x_3531_, 2);
lean_inc(v_b_3646_);
lean_dec_ref_known(v_x_3531_, 3);
v_00_u03c1_3541_ = v_x_3529_;
v_x_u2081_3542_ = v_x_3637_;
v_n_u2081_3543_ = v_n_3638_;
v_c_u2081_3544_ = v_c_3639_;
v_p_u2081_3545_ = v_persistent_3640_;
v_b_u2081_3546_ = v_b_3641_;
v_x_u2082_3547_ = v_x_3642_;
v_n_u2082_3548_ = v_n_3643_;
v_c_u2082_3549_ = v_c_3644_;
v_p_u2082_3550_ = v_persistent_3645_;
v_b_u2082_3551_ = v_b_3646_;
goto v___jp_3540_;
}
else
{
uint8_t v___x_3647_; 
lean_dec_ref_known(v_x_3530_, 3);
lean_dec(v_x_3531_);
lean_dec(v_x_3529_);
v___x_3647_ = 0;
return v___x_3647_;
}
}
case 7:
{
if (lean_obj_tag(v_x_3531_) == 7)
{
lean_object* v_x_3648_; lean_object* v_n_3649_; uint8_t v_c_3650_; uint8_t v_persistent_3651_; lean_object* v_b_3652_; lean_object* v_x_3653_; lean_object* v_n_3654_; uint8_t v_c_3655_; uint8_t v_persistent_3656_; lean_object* v_b_3657_; 
v_x_3648_ = lean_ctor_get(v_x_3530_, 0);
lean_inc(v_x_3648_);
v_n_3649_ = lean_ctor_get(v_x_3530_, 1);
lean_inc(v_n_3649_);
v_c_3650_ = lean_ctor_get_uint8(v_x_3530_, sizeof(void*)*3);
v_persistent_3651_ = lean_ctor_get_uint8(v_x_3530_, sizeof(void*)*3 + 1);
v_b_3652_ = lean_ctor_get(v_x_3530_, 2);
lean_inc(v_b_3652_);
lean_dec_ref_known(v_x_3530_, 3);
v_x_3653_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_x_3653_);
v_n_3654_ = lean_ctor_get(v_x_3531_, 1);
lean_inc(v_n_3654_);
v_c_3655_ = lean_ctor_get_uint8(v_x_3531_, sizeof(void*)*3);
v_persistent_3656_ = lean_ctor_get_uint8(v_x_3531_, sizeof(void*)*3 + 1);
v_b_3657_ = lean_ctor_get(v_x_3531_, 2);
lean_inc(v_b_3657_);
lean_dec_ref_known(v_x_3531_, 3);
v_00_u03c1_3541_ = v_x_3529_;
v_x_u2081_3542_ = v_x_3648_;
v_n_u2081_3543_ = v_n_3649_;
v_c_u2081_3544_ = v_c_3650_;
v_p_u2081_3545_ = v_persistent_3651_;
v_b_u2081_3546_ = v_b_3652_;
v_x_u2082_3547_ = v_x_3653_;
v_n_u2082_3548_ = v_n_3654_;
v_c_u2082_3549_ = v_c_3655_;
v_p_u2082_3550_ = v_persistent_3656_;
v_b_u2082_3551_ = v_b_3657_;
goto v___jp_3540_;
}
else
{
uint8_t v___x_3658_; 
lean_dec_ref_known(v_x_3530_, 3);
lean_dec(v_x_3531_);
lean_dec(v_x_3529_);
v___x_3658_ = 0;
return v___x_3658_;
}
}
case 8:
{
if (lean_obj_tag(v_x_3531_) == 8)
{
lean_object* v_x_3659_; lean_object* v_b_3660_; lean_object* v_x_3661_; lean_object* v_b_3662_; uint8_t v___x_3663_; 
v_x_3659_ = lean_ctor_get(v_x_3530_, 0);
lean_inc(v_x_3659_);
v_b_3660_ = lean_ctor_get(v_x_3530_, 1);
lean_inc(v_b_3660_);
lean_dec_ref_known(v_x_3530_, 2);
v_x_3661_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_x_3661_);
v_b_3662_ = lean_ctor_get(v_x_3531_, 1);
lean_inc(v_b_3662_);
lean_dec_ref_known(v_x_3531_, 2);
v___x_3663_ = l_Lean_IR_VarId_alphaEqv(v_x_3529_, v_x_3659_, v_x_3661_);
lean_dec(v_x_3661_);
lean_dec(v_x_3659_);
if (v___x_3663_ == 0)
{
lean_dec(v_b_3662_);
lean_dec(v_b_3660_);
lean_dec(v_x_3529_);
return v___x_3663_;
}
else
{
v_x_3530_ = v_b_3660_;
v_x_3531_ = v_b_3662_;
goto _start;
}
}
else
{
uint8_t v___x_3665_; 
lean_dec_ref_known(v_x_3530_, 2);
lean_dec(v_x_3531_);
lean_dec(v_x_3529_);
v___x_3665_ = 0;
return v___x_3665_;
}
}
case 9:
{
if (lean_obj_tag(v_x_3531_) == 9)
{
lean_object* v_tid_3666_; lean_object* v_x_3667_; lean_object* v_cs_3668_; lean_object* v_tid_3669_; lean_object* v_x_3670_; lean_object* v_cs_3671_; uint8_t v___x_3672_; 
v_tid_3666_ = lean_ctor_get(v_x_3530_, 0);
lean_inc(v_tid_3666_);
v_x_3667_ = lean_ctor_get(v_x_3530_, 1);
lean_inc(v_x_3667_);
v_cs_3668_ = lean_ctor_get(v_x_3530_, 3);
lean_inc_ref(v_cs_3668_);
lean_dec_ref_known(v_x_3530_, 4);
v_tid_3669_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_tid_3669_);
v_x_3670_ = lean_ctor_get(v_x_3531_, 1);
lean_inc(v_x_3670_);
v_cs_3671_ = lean_ctor_get(v_x_3531_, 3);
lean_inc_ref(v_cs_3671_);
lean_dec_ref_known(v_x_3531_, 4);
v___x_3672_ = lean_name_eq(v_tid_3666_, v_tid_3669_);
lean_dec(v_tid_3669_);
lean_dec(v_tid_3666_);
if (v___x_3672_ == 0)
{
lean_dec_ref(v_cs_3671_);
lean_dec(v_x_3670_);
lean_dec_ref(v_cs_3668_);
lean_dec(v_x_3667_);
lean_dec(v_x_3529_);
return v___x_3672_;
}
else
{
uint8_t v___x_3673_; 
v___x_3673_ = l_Lean_IR_VarId_alphaEqv(v_x_3529_, v_x_3667_, v_x_3670_);
lean_dec(v_x_3670_);
lean_dec(v_x_3667_);
if (v___x_3673_ == 0)
{
lean_dec_ref(v_cs_3671_);
lean_dec_ref(v_cs_3668_);
lean_dec(v_x_3529_);
return v___x_3673_;
}
else
{
lean_object* v___x_3674_; lean_object* v___x_3675_; uint8_t v___x_3676_; 
v___x_3674_ = lean_array_get_size(v_cs_3668_);
v___x_3675_ = lean_array_get_size(v_cs_3671_);
v___x_3676_ = lean_nat_dec_eq(v___x_3674_, v___x_3675_);
if (v___x_3676_ == 0)
{
lean_dec_ref(v_cs_3671_);
lean_dec_ref(v_cs_3668_);
lean_dec(v_x_3529_);
return v___x_3676_;
}
else
{
uint8_t v___x_3677_; 
v___x_3677_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(v_x_3529_, v_cs_3668_, v_cs_3671_, v___x_3674_);
lean_dec_ref(v_cs_3671_);
lean_dec_ref(v_cs_3668_);
return v___x_3677_;
}
}
}
}
else
{
uint8_t v___x_3678_; 
lean_dec_ref_known(v_x_3530_, 4);
lean_dec(v_x_3531_);
lean_dec(v_x_3529_);
v___x_3678_ = 0;
return v___x_3678_;
}
}
case 10:
{
if (lean_obj_tag(v_x_3531_) == 10)
{
lean_object* v_x_3679_; lean_object* v_x_3680_; uint8_t v___x_3681_; 
v_x_3679_ = lean_ctor_get(v_x_3530_, 0);
lean_inc(v_x_3679_);
lean_dec_ref_known(v_x_3530_, 1);
v_x_3680_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_x_3680_);
lean_dec_ref_known(v_x_3531_, 1);
v___x_3681_ = l_Lean_IR_Arg_alphaEqv(v_x_3529_, v_x_3679_, v_x_3680_);
lean_dec(v_x_3680_);
lean_dec(v_x_3679_);
lean_dec(v_x_3529_);
return v___x_3681_;
}
else
{
uint8_t v___x_3682_; 
lean_dec_ref_known(v_x_3530_, 1);
lean_dec(v_x_3531_);
lean_dec(v_x_3529_);
v___x_3682_ = 0;
return v___x_3682_;
}
}
case 11:
{
if (lean_obj_tag(v_x_3531_) == 11)
{
lean_object* v_j_3683_; lean_object* v_ys_3684_; lean_object* v_j_3685_; lean_object* v_ys_3686_; uint8_t v___x_3687_; 
v_j_3683_ = lean_ctor_get(v_x_3530_, 0);
lean_inc(v_j_3683_);
v_ys_3684_ = lean_ctor_get(v_x_3530_, 1);
lean_inc_ref(v_ys_3684_);
lean_dec_ref_known(v_x_3530_, 2);
v_j_3685_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_j_3685_);
v_ys_3686_ = lean_ctor_get(v_x_3531_, 1);
lean_inc_ref(v_ys_3686_);
lean_dec_ref_known(v_x_3531_, 2);
v___x_3687_ = lean_nat_dec_eq(v_j_3683_, v_j_3685_);
lean_dec(v_j_3685_);
lean_dec(v_j_3683_);
if (v___x_3687_ == 0)
{
lean_dec_ref(v_ys_3686_);
lean_dec_ref(v_ys_3684_);
lean_dec(v_x_3529_);
return v___x_3687_;
}
else
{
uint8_t v___x_3688_; 
v___x_3688_ = l_Lean_IR_args_alphaEqv(v_x_3529_, v_ys_3684_, v_ys_3686_);
lean_dec_ref(v_ys_3686_);
lean_dec_ref(v_ys_3684_);
lean_dec(v_x_3529_);
return v___x_3688_;
}
}
else
{
uint8_t v___x_3689_; 
lean_dec_ref_known(v_x_3530_, 2);
lean_dec(v_x_3531_);
lean_dec(v_x_3529_);
v___x_3689_ = 0;
return v___x_3689_;
}
}
case 12:
{
lean_dec(v_x_3529_);
if (lean_obj_tag(v_x_3531_) == 12)
{
uint8_t v___x_3690_; 
v___x_3690_ = 1;
return v___x_3690_;
}
else
{
uint8_t v___x_3691_; 
lean_dec(v_x_3531_);
v___x_3691_ = 0;
return v___x_3691_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_3532_:
{
if (v___y_3534_ == 0)
{
if (v___y_3533_ == 0)
{
v_x_3529_ = v___y_3536_;
v_x_3530_ = v___y_3537_;
v_x_3531_ = v___y_3535_;
goto _start;
}
else
{
lean_dec(v___y_3537_);
lean_dec(v___y_3536_);
lean_dec(v___y_3535_);
return v___y_3534_;
}
}
else
{
if (v___y_3533_ == 0)
{
lean_dec(v___y_3537_);
lean_dec(v___y_3536_);
lean_dec(v___y_3535_);
return v___y_3533_;
}
else
{
v_x_3529_ = v___y_3536_;
v_x_3530_ = v___y_3537_;
v_x_3531_ = v___y_3535_;
goto _start;
}
}
}
v___jp_3540_:
{
uint8_t v___x_3552_; 
v___x_3552_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3541_, v_x_u2081_3542_, v_x_u2082_3547_);
lean_dec(v_x_u2082_3547_);
lean_dec(v_x_u2081_3542_);
if (v___x_3552_ == 0)
{
lean_dec(v_b_u2082_3551_);
lean_dec(v_n_u2082_3548_);
lean_dec(v_b_u2081_3546_);
lean_dec(v_n_u2081_3543_);
lean_dec(v_00_u03c1_3541_);
return v___x_3552_;
}
else
{
uint8_t v___x_3553_; 
v___x_3553_ = lean_nat_dec_eq(v_n_u2081_3543_, v_n_u2082_3548_);
lean_dec(v_n_u2082_3548_);
lean_dec(v_n_u2081_3543_);
if (v___x_3553_ == 0)
{
lean_dec(v_b_u2082_3551_);
lean_dec(v_b_u2081_3546_);
lean_dec(v_00_u03c1_3541_);
return v___x_3553_;
}
else
{
if (v_c_u2082_3549_ == 0)
{
if (v_c_u2081_3544_ == 0)
{
v___y_3533_ = v_p_u2081_3545_;
v___y_3534_ = v_p_u2082_3550_;
v___y_3535_ = v_b_u2082_3551_;
v___y_3536_ = v_00_u03c1_3541_;
v___y_3537_ = v_b_u2081_3546_;
goto v___jp_3532_;
}
else
{
lean_dec(v_b_u2082_3551_);
lean_dec(v_b_u2081_3546_);
lean_dec(v_00_u03c1_3541_);
return v_c_u2082_3549_;
}
}
else
{
if (v_c_u2081_3544_ == 0)
{
lean_dec(v_b_u2082_3551_);
lean_dec(v_b_u2081_3546_);
lean_dec(v_00_u03c1_3541_);
return v_c_u2081_3544_;
}
else
{
v___y_3533_ = v_p_u2081_3545_;
v___y_3534_ = v_p_u2082_3550_;
v___y_3535_ = v_b_u2082_3551_;
v___y_3536_ = v_00_u03c1_3541_;
v___y_3537_ = v_b_u2081_3546_;
goto v___jp_3532_;
}
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(lean_object* v_x_3692_, lean_object* v_xs_3693_, lean_object* v_ys_3694_, lean_object* v_x_3695_){
_start:
{
lean_object* v_zero_3696_; uint8_t v_isZero_3697_; 
v_zero_3696_ = lean_unsigned_to_nat(0u);
v_isZero_3697_ = lean_nat_dec_eq(v_x_3695_, v_zero_3696_);
if (v_isZero_3697_ == 1)
{
lean_dec(v_x_3695_);
lean_dec(v_x_3692_);
return v_isZero_3697_;
}
else
{
lean_object* v_one_3698_; lean_object* v_n_3699_; uint8_t v___y_3701_; lean_object* v___x_3703_; lean_object* v___x_3704_; 
v_one_3698_ = lean_unsigned_to_nat(1u);
v_n_3699_ = lean_nat_sub(v_x_3695_, v_one_3698_);
lean_dec(v_x_3695_);
v___x_3703_ = lean_array_fget_borrowed(v_xs_3693_, v_n_3699_);
v___x_3704_ = lean_array_fget_borrowed(v_ys_3694_, v_n_3699_);
if (lean_obj_tag(v___x_3703_) == 0)
{
if (lean_obj_tag(v___x_3704_) == 0)
{
lean_object* v_info_3705_; lean_object* v_b_3706_; lean_object* v_info_3707_; lean_object* v_b_3708_; uint8_t v___x_3709_; 
v_info_3705_ = lean_ctor_get(v___x_3703_, 0);
v_b_3706_ = lean_ctor_get(v___x_3703_, 1);
v_info_3707_ = lean_ctor_get(v___x_3704_, 0);
v_b_3708_ = lean_ctor_get(v___x_3704_, 1);
v___x_3709_ = l_Lean_IR_instBEqCtorInfo_beq(v_info_3705_, v_info_3707_);
if (v___x_3709_ == 0)
{
lean_dec(v_n_3699_);
lean_dec(v_x_3692_);
return v___x_3709_;
}
else
{
uint8_t v___x_3710_; 
lean_inc(v_b_3708_);
lean_inc(v_b_3706_);
lean_inc(v_x_3692_);
v___x_3710_ = l_Lean_IR_FnBody_alphaEqv(v_x_3692_, v_b_3706_, v_b_3708_);
v___y_3701_ = v___x_3710_;
goto v___jp_3700_;
}
}
else
{
lean_dec(v_n_3699_);
lean_dec(v_x_3692_);
return v_isZero_3697_;
}
}
else
{
if (lean_obj_tag(v___x_3704_) == 1)
{
lean_object* v_b_3711_; lean_object* v_b_3712_; uint8_t v___x_3713_; 
v_b_3711_ = lean_ctor_get(v___x_3703_, 0);
v_b_3712_ = lean_ctor_get(v___x_3704_, 0);
lean_inc(v_b_3712_);
lean_inc(v_b_3711_);
lean_inc(v_x_3692_);
v___x_3713_ = l_Lean_IR_FnBody_alphaEqv(v_x_3692_, v_b_3711_, v_b_3712_);
v___y_3701_ = v___x_3713_;
goto v___jp_3700_;
}
else
{
lean_dec(v_n_3699_);
lean_dec(v_x_3692_);
return v_isZero_3697_;
}
}
v___jp_3700_:
{
if (v___y_3701_ == 0)
{
lean_dec(v_n_3699_);
lean_dec(v_x_3692_);
return v___y_3701_;
}
else
{
v_x_3695_ = v_n_3699_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg___boxed(lean_object* v_x_3714_, lean_object* v_xs_3715_, lean_object* v_ys_3716_, lean_object* v_x_3717_){
_start:
{
uint8_t v_res_3718_; lean_object* v_r_3719_; 
v_res_3718_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(v_x_3714_, v_xs_3715_, v_ys_3716_, v_x_3717_);
lean_dec_ref(v_ys_3716_);
lean_dec_ref(v_xs_3715_);
v_r_3719_ = lean_box(v_res_3718_);
return v_r_3719_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_alphaEqv___boxed(lean_object* v_x_3720_, lean_object* v_x_3721_, lean_object* v_x_3722_){
_start:
{
uint8_t v_res_3723_; lean_object* v_r_3724_; 
v_res_3723_ = l_Lean_IR_FnBody_alphaEqv(v_x_3720_, v_x_3721_, v_x_3722_);
v_r_3724_ = lean_box(v_res_3723_);
return v_r_3724_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0(lean_object* v_x_3725_, lean_object* v_xs_3726_, lean_object* v_ys_3727_, lean_object* v_hsz_3728_, lean_object* v_x_3729_, lean_object* v_x_3730_){
_start:
{
uint8_t v___x_3731_; 
v___x_3731_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(v_x_3725_, v_xs_3726_, v_ys_3727_, v_x_3729_);
return v___x_3731_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___boxed(lean_object* v_x_3732_, lean_object* v_xs_3733_, lean_object* v_ys_3734_, lean_object* v_hsz_3735_, lean_object* v_x_3736_, lean_object* v_x_3737_){
_start:
{
uint8_t v_res_3738_; lean_object* v_r_3739_; 
v_res_3738_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0(v_x_3732_, v_xs_3733_, v_ys_3734_, v_hsz_3735_, v_x_3736_, v_x_3737_);
lean_dec_ref(v_ys_3734_);
lean_dec_ref(v_xs_3733_);
v_r_3739_ = lean_box(v_res_3738_);
return v_r_3739_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_beq(lean_object* v_b_u2081_3740_, lean_object* v_b_u2082_3741_){
_start:
{
lean_object* v___x_3742_; uint8_t v___x_3743_; 
v___x_3742_ = lean_box(1);
v___x_3743_ = l_Lean_IR_FnBody_alphaEqv(v___x_3742_, v_b_u2081_3740_, v_b_u2082_3741_);
return v___x_3743_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_beq___boxed(lean_object* v_b_u2081_3744_, lean_object* v_b_u2082_3745_){
_start:
{
uint8_t v_res_3746_; lean_object* v_r_3747_; 
v_res_3746_ = l_Lean_IR_FnBody_beq(v_b_u2081_3744_, v_b_u2082_3745_);
v_r_3747_ = lean_box(v_res_3746_);
return v_r_3747_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkIf(lean_object* v_x_3768_, lean_object* v_t_3769_, lean_object* v_e_3770_){
_start:
{
lean_object* v___x_3771_; lean_object* v___x_3772_; lean_object* v___x_3773_; lean_object* v___x_3774_; lean_object* v___x_3775_; lean_object* v___x_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; lean_object* v___x_3779_; lean_object* v___x_3780_; lean_object* v___x_3781_; 
v___x_3771_ = ((lean_object*)(l_Lean_IR_mkIf___closed__1));
v___x_3772_ = lean_box(1);
v___x_3773_ = ((lean_object*)(l_Lean_IR_mkIf___closed__4));
v___x_3774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3774_, 0, v___x_3773_);
lean_ctor_set(v___x_3774_, 1, v_e_3770_);
v___x_3775_ = ((lean_object*)(l_Lean_IR_mkIf___closed__7));
v___x_3776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3776_, 0, v___x_3775_);
lean_ctor_set(v___x_3776_, 1, v_t_3769_);
v___x_3777_ = lean_unsigned_to_nat(2u);
v___x_3778_ = lean_mk_empty_array_with_capacity(v___x_3777_);
v___x_3779_ = lean_array_push(v___x_3778_, v___x_3774_);
v___x_3780_ = lean_array_push(v___x_3779_, v___x_3776_);
v___x_3781_ = lean_alloc_ctor(9, 4, 0);
lean_ctor_set(v___x_3781_, 0, v___x_3771_);
lean_ctor_set(v___x_3781_, 1, v_x_3768_);
lean_ctor_set(v___x_3781_, 2, v___x_3772_);
lean_ctor_set(v___x_3781_, 3, v___x_3780_);
return v___x_3781_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getUnboxOpName(lean_object* v_t_3788_){
_start:
{
switch(lean_obj_tag(v_t_3788_))
{
case 5:
{
lean_object* v___x_3789_; 
v___x_3789_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__0));
return v___x_3789_;
}
case 3:
{
lean_object* v___x_3790_; 
v___x_3790_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__1));
return v___x_3790_;
}
case 4:
{
lean_object* v___x_3791_; 
v___x_3791_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__2));
return v___x_3791_;
}
case 0:
{
lean_object* v___x_3792_; 
v___x_3792_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__3));
return v___x_3792_;
}
case 9:
{
lean_object* v___x_3793_; 
v___x_3793_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__4));
return v___x_3793_;
}
default: 
{
lean_object* v___x_3794_; 
v___x_3794_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__5));
return v___x_3794_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getUnboxOpName___boxed(lean_object* v_t_3795_){
_start:
{
lean_object* v_res_3796_; 
v_res_3796_ = l_Lean_IR_getUnboxOpName(v_t_3795_);
lean_dec(v_t_3795_);
return v_res_3796_;
}
}
lean_object* runtime_initialize_Lean_Compiler_ExternAttr(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_IR_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_ExternAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_IR_instInhabitedVarId_default = _init_l_Lean_IR_instInhabitedVarId_default();
lean_mark_persistent(l_Lean_IR_instInhabitedVarId_default);
l_Lean_IR_instInhabitedVarId = _init_l_Lean_IR_instInhabitedVarId();
lean_mark_persistent(l_Lean_IR_instInhabitedVarId);
l_Lean_IR_instInhabitedJoinPointId_default = _init_l_Lean_IR_instInhabitedJoinPointId_default();
lean_mark_persistent(l_Lean_IR_instInhabitedJoinPointId_default);
l_Lean_IR_instInhabitedJoinPointId = _init_l_Lean_IR_instInhabitedJoinPointId();
lean_mark_persistent(l_Lean_IR_instInhabitedJoinPointId);
l_Lean_IR_instInhabitedIRType_default = _init_l_Lean_IR_instInhabitedIRType_default();
lean_mark_persistent(l_Lean_IR_instInhabitedIRType_default);
l_Lean_IR_instInhabitedIRType = _init_l_Lean_IR_instInhabitedIRType();
lean_mark_persistent(l_Lean_IR_instInhabitedIRType);
l_Lean_IR_FnBody_nil = _init_l_Lean_IR_FnBody_nil();
lean_mark_persistent(l_Lean_IR_FnBody_nil);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_IR_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_ExternAttr(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_IR_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_ExternAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_IR_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_IR_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_IR_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
