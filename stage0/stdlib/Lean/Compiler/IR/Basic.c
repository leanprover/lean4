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
static const lean_string_object l_Lean_IR_getUnboxOpName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "lean_unbox_float"};
static const lean_object* l_Lean_IR_getUnboxOpName___closed__0 = (const lean_object*)&l_Lean_IR_getUnboxOpName___closed__0_value;
static const lean_string_object l_Lean_IR_getUnboxOpName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "lean_unbox"};
static const lean_object* l_Lean_IR_getUnboxOpName___closed__1 = (const lean_object*)&l_Lean_IR_getUnboxOpName___closed__1_value;
static const lean_string_object l_Lean_IR_getUnboxOpName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "lean_unbox_uint32"};
static const lean_object* l_Lean_IR_getUnboxOpName___closed__2 = (const lean_object*)&l_Lean_IR_getUnboxOpName___closed__2_value;
static const lean_string_object l_Lean_IR_getUnboxOpName___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "lean_unbox_uint64"};
static const lean_object* l_Lean_IR_getUnboxOpName___closed__3 = (const lean_object*)&l_Lean_IR_getUnboxOpName___closed__3_value;
static const lean_string_object l_Lean_IR_getUnboxOpName___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "lean_unbox_usize"};
static const lean_object* l_Lean_IR_getUnboxOpName___closed__4 = (const lean_object*)&l_Lean_IR_getUnboxOpName___closed__4_value;
static const lean_string_object l_Lean_IR_getUnboxOpName___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "lean_unbox_float32"};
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
if (lean_obj_tag(v_x_278_) == 0)
{
if (lean_obj_tag(v_x_279_) == 0)
{
uint8_t v___x_280_; 
v___x_280_ = 1;
return v___x_280_;
}
else
{
uint8_t v___x_281_; 
v___x_281_ = 0;
return v___x_281_;
}
}
else
{
if (lean_obj_tag(v_x_279_) == 0)
{
uint8_t v___x_282_; 
v___x_282_ = 0;
return v___x_282_;
}
else
{
lean_object* v_val_283_; lean_object* v_val_284_; uint8_t v___x_285_; 
v_val_283_ = lean_ctor_get(v_x_278_, 0);
v_val_284_ = lean_ctor_get(v_x_279_, 0);
v___x_285_ = lean_name_eq(v_val_283_, v_val_284_);
return v___x_285_;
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
if (lean_obj_tag(v_x_354_) == 0)
{
lean_object* v___x_356_; 
v___x_356_ = ((lean_object*)(l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__1));
return v___x_356_;
}
else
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
if (lean_obj_tag(v_x_420_) == 0)
{
lean_dec(v_x_418_);
return v_x_419_;
}
else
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
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1_spec__2(lean_object* v_x_434_, lean_object* v_x_435_, lean_object* v_x_436_){
_start:
{
if (lean_obj_tag(v_x_436_) == 0)
{
lean_dec(v_x_434_);
return v_x_435_;
}
else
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
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1(lean_object* v_x_450_, lean_object* v_x_451_){
_start:
{
if (lean_obj_tag(v_x_450_) == 0)
{
lean_object* v___x_452_; 
lean_dec(v_x_451_);
v___x_452_ = lean_box(0);
return v___x_452_;
}
else
{
lean_object* v_tail_453_; 
v_tail_453_ = lean_ctor_get(v_x_450_, 1);
if (lean_obj_tag(v_tail_453_) == 0)
{
lean_object* v_head_454_; lean_object* v___x_455_; 
lean_dec(v_x_451_);
v_head_454_ = lean_ctor_get(v_x_450_, 0);
lean_inc(v_head_454_);
lean_dec_ref_known(v_x_450_, 2);
v___x_455_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1___lam__0(v_head_454_);
return v___x_455_;
}
else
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
default: 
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
case 6:
{
uint8_t v___x_688_; 
v___x_688_ = 0;
return v___x_688_;
}
case 7:
{
uint8_t v___x_689_; 
v___x_689_ = 0;
return v___x_689_;
}
case 8:
{
uint8_t v___x_690_; 
v___x_690_ = 0;
return v___x_690_;
}
case 10:
{
uint8_t v___x_691_; 
v___x_691_ = 0;
return v___x_691_;
}
case 11:
{
uint8_t v___x_692_; 
v___x_692_ = 0;
return v___x_692_;
}
case 12:
{
uint8_t v___x_693_; 
v___x_693_ = 0;
return v___x_693_;
}
case 13:
{
uint8_t v___x_694_; 
v___x_694_ = 0;
return v___x_694_;
}
default: 
{
uint8_t v___x_695_; 
v___x_695_ = 1;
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
case 8:
{
uint8_t v___x_701_; 
v___x_701_ = 1;
return v___x_701_;
}
case 12:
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
case 1:
{
lean_object* v___x_734_; 
v___x_734_ = lean_box(12);
return v___x_734_;
}
case 2:
{
lean_object* v___x_735_; 
v___x_735_ = lean_box(12);
return v___x_735_;
}
case 3:
{
lean_object* v___x_736_; 
v___x_736_ = lean_box(8);
return v___x_736_;
}
case 4:
{
lean_object* v___x_737_; 
v___x_737_ = lean_box(8);
return v___x_737_;
}
case 5:
{
lean_object* v___x_738_; 
v___x_738_ = lean_box(8);
return v___x_738_;
}
case 6:
{
lean_object* v___x_739_; 
v___x_739_ = lean_box(8);
return v___x_739_;
}
case 7:
{
return v_x_733_;
}
case 8:
{
return v_x_733_;
}
case 10:
{
lean_object* v___x_740_; 
v___x_740_ = lean_box(8);
return v___x_740_;
}
case 11:
{
lean_object* v___x_741_; 
v___x_741_ = lean_box(8);
return v___x_741_;
}
case 12:
{
return v_x_733_;
}
case 13:
{
lean_object* v___x_742_; 
v___x_742_ = lean_box(12);
return v___x_742_;
}
default: 
{
lean_object* v___x_743_; 
v___x_743_ = lean_box(7);
return v___x_743_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_boxed___boxed(lean_object* v_x_744_){
_start:
{
lean_object* v_res_745_; 
v_res_745_ = l_Lean_IR_IRType_boxed(v_x_744_);
lean_dec(v_x_744_);
return v_res_745_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_ctorIdx___impl(lean_object* v_x_746_){
_start:
{
lean_object* v___x_747_; 
v___x_747_ = lean_obj_tag_nat(v_x_746_);
return v___x_747_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_ctorIdx___impl___boxed(lean_object* v_x_748_){
_start:
{
lean_object* v_res_749_; 
v_res_749_ = l_Lean_IR_Arg_ctorIdx___impl(v_x_748_);
lean_dec(v_x_748_);
return v_res_749_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_ctorElim___redArg(lean_object* v_t_750_, lean_object* v_k_751_){
_start:
{
if (lean_obj_tag(v_t_750_) == 0)
{
lean_object* v_id_752_; lean_object* v___x_753_; 
v_id_752_ = lean_ctor_get(v_t_750_, 0);
lean_inc(v_id_752_);
lean_dec_ref_known(v_t_750_, 1);
v___x_753_ = lean_apply_1(v_k_751_, v_id_752_);
return v___x_753_;
}
else
{
return v_k_751_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_ctorElim(lean_object* v_motive_754_, lean_object* v_ctorIdx_755_, lean_object* v_t_756_, lean_object* v_h_757_, lean_object* v_k_758_){
_start:
{
lean_object* v___x_759_; 
v___x_759_ = l_Lean_IR_Arg_ctorElim___redArg(v_t_756_, v_k_758_);
return v___x_759_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_ctorElim___boxed(lean_object* v_motive_760_, lean_object* v_ctorIdx_761_, lean_object* v_t_762_, lean_object* v_h_763_, lean_object* v_k_764_){
_start:
{
lean_object* v_res_765_; 
v_res_765_ = l_Lean_IR_Arg_ctorElim(v_motive_760_, v_ctorIdx_761_, v_t_762_, v_h_763_, v_k_764_);
lean_dec(v_ctorIdx_761_);
return v_res_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_var_elim___redArg(lean_object* v_t_766_, lean_object* v_var_767_){
_start:
{
lean_object* v___x_768_; 
v___x_768_ = l_Lean_IR_Arg_ctorElim___redArg(v_t_766_, v_var_767_);
return v___x_768_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_var_elim(lean_object* v_motive_769_, lean_object* v_t_770_, lean_object* v_h_771_, lean_object* v_var_772_){
_start:
{
lean_object* v___x_773_; 
v___x_773_ = l_Lean_IR_Arg_ctorElim___redArg(v_t_770_, v_var_772_);
return v___x_773_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_erased_elim___redArg(lean_object* v_t_774_, lean_object* v_erased_775_){
_start:
{
lean_object* v___x_776_; 
v___x_776_ = l_Lean_IR_Arg_ctorElim___redArg(v_t_774_, v_erased_775_);
return v___x_776_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_erased_elim(lean_object* v_motive_777_, lean_object* v_t_778_, lean_object* v_h_779_, lean_object* v_erased_780_){
_start:
{
lean_object* v___x_781_; 
v___x_781_ = l_Lean_IR_Arg_ctorElim___redArg(v_t_778_, v_erased_780_);
return v___x_781_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_instBEqArg_beq(lean_object* v_x_786_, lean_object* v_x_787_){
_start:
{
if (lean_obj_tag(v_x_786_) == 0)
{
if (lean_obj_tag(v_x_787_) == 0)
{
lean_object* v_id_788_; lean_object* v_id_789_; uint8_t v___x_790_; 
v_id_788_ = lean_ctor_get(v_x_786_, 0);
v_id_789_ = lean_ctor_get(v_x_787_, 0);
v___x_790_ = lean_nat_dec_eq(v_id_788_, v_id_789_);
return v___x_790_;
}
else
{
uint8_t v___x_791_; 
v___x_791_ = 0;
return v___x_791_;
}
}
else
{
if (lean_obj_tag(v_x_787_) == 0)
{
uint8_t v___x_792_; 
v___x_792_ = 0;
return v___x_792_;
}
else
{
uint8_t v___x_793_; 
v___x_793_ = 1;
return v___x_793_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instBEqArg_beq___boxed(lean_object* v_x_794_, lean_object* v_x_795_){
_start:
{
uint8_t v_res_796_; lean_object* v_r_797_; 
v_res_796_ = l_Lean_IR_instBEqArg_beq(v_x_794_, v_x_795_);
lean_dec(v_x_795_);
lean_dec(v_x_794_);
v_r_797_ = lean_box(v_res_796_);
return v_r_797_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprArg_repr(lean_object* v_x_809_, lean_object* v_prec_810_){
_start:
{
lean_object* v___y_812_; 
if (lean_obj_tag(v_x_809_) == 0)
{
lean_object* v_id_818_; lean_object* v___y_820_; lean_object* v___x_828_; uint8_t v___x_829_; 
v_id_818_ = lean_ctor_get(v_x_809_, 0);
v___x_828_ = lean_unsigned_to_nat(1024u);
v___x_829_ = lean_nat_dec_le(v___x_828_, v_prec_810_);
if (v___x_829_ == 0)
{
lean_object* v___x_830_; 
v___x_830_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_820_ = v___x_830_;
goto v___jp_819_;
}
else
{
lean_object* v___x_831_; 
v___x_831_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_820_ = v___x_831_;
goto v___jp_819_;
}
v___jp_819_:
{
lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; uint8_t v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; 
v___x_821_ = ((lean_object*)(l_Lean_IR_instReprArg_repr___closed__4));
v___x_822_ = l_Lean_IR_instReprVarId_repr___redArg(v_id_818_);
v___x_823_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_823_, 0, v___x_821_);
lean_ctor_set(v___x_823_, 1, v___x_822_);
lean_inc(v___y_820_);
v___x_824_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_824_, 0, v___y_820_);
lean_ctor_set(v___x_824_, 1, v___x_823_);
v___x_825_ = 0;
v___x_826_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_826_, 0, v___x_824_);
lean_ctor_set_uint8(v___x_826_, sizeof(void*)*1, v___x_825_);
v___x_827_ = l_Repr_addAppParen(v___x_826_, v_prec_810_);
return v___x_827_;
}
}
else
{
lean_object* v___x_832_; uint8_t v___x_833_; 
v___x_832_ = lean_unsigned_to_nat(1024u);
v___x_833_ = lean_nat_dec_le(v___x_832_, v_prec_810_);
if (v___x_833_ == 0)
{
lean_object* v___x_834_; 
v___x_834_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_812_ = v___x_834_;
goto v___jp_811_;
}
else
{
lean_object* v___x_835_; 
v___x_835_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_812_ = v___x_835_;
goto v___jp_811_;
}
}
v___jp_811_:
{
lean_object* v___x_813_; lean_object* v___x_814_; uint8_t v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; 
v___x_813_ = ((lean_object*)(l_Lean_IR_instReprArg_repr___closed__1));
lean_inc(v___y_812_);
v___x_814_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_814_, 0, v___y_812_);
lean_ctor_set(v___x_814_, 1, v___x_813_);
v___x_815_ = 0;
v___x_816_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_816_, 0, v___x_814_);
lean_ctor_set_uint8(v___x_816_, sizeof(void*)*1, v___x_815_);
v___x_817_ = l_Repr_addAppParen(v___x_816_, v_prec_810_);
return v___x_817_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprArg_repr___boxed(lean_object* v_x_836_, lean_object* v_prec_837_){
_start:
{
lean_object* v_res_838_; 
v_res_838_ = l_Lean_IR_instReprArg_repr(v_x_836_, v_prec_837_);
lean_dec(v_prec_837_);
lean_dec(v_x_836_);
return v_res_838_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Arg_beq(lean_object* v_x_841_, lean_object* v_x_842_){
_start:
{
if (lean_obj_tag(v_x_841_) == 0)
{
if (lean_obj_tag(v_x_842_) == 0)
{
lean_object* v_id_843_; lean_object* v_id_844_; uint8_t v___x_845_; 
v_id_843_ = lean_ctor_get(v_x_841_, 0);
v_id_844_ = lean_ctor_get(v_x_842_, 0);
v___x_845_ = lean_nat_dec_eq(v_id_843_, v_id_844_);
return v___x_845_;
}
else
{
uint8_t v___x_846_; 
v___x_846_ = 0;
return v___x_846_;
}
}
else
{
if (lean_obj_tag(v_x_842_) == 0)
{
uint8_t v___x_847_; 
v___x_847_ = 0;
return v___x_847_;
}
else
{
uint8_t v___x_848_; 
v___x_848_ = 1;
return v___x_848_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_beq___boxed(lean_object* v_x_849_, lean_object* v_x_850_){
_start:
{
uint8_t v_res_851_; lean_object* v_r_852_; 
v_res_851_ = l_Lean_IR_Arg_beq(v_x_849_, v_x_850_);
lean_dec(v_x_850_);
lean_dec(v_x_849_);
v_r_852_ = lean_box(v_res_851_);
return v_r_852_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_ctorIdx___impl(lean_object* v_x_853_){
_start:
{
lean_object* v___x_854_; 
v___x_854_ = lean_obj_tag_nat(v_x_853_);
return v___x_854_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_ctorIdx___impl___boxed(lean_object* v_x_855_){
_start:
{
lean_object* v_res_856_; 
v_res_856_ = l_Lean_IR_LitVal_ctorIdx___impl(v_x_855_);
lean_dec_ref(v_x_855_);
return v_res_856_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_ctorElim___redArg(lean_object* v_t_857_, lean_object* v_k_858_){
_start:
{
if (lean_obj_tag(v_t_857_) == 0)
{
lean_object* v_v_859_; lean_object* v___x_860_; 
v_v_859_ = lean_ctor_get(v_t_857_, 0);
lean_inc(v_v_859_);
lean_dec_ref_known(v_t_857_, 1);
v___x_860_ = lean_apply_1(v_k_858_, v_v_859_);
return v___x_860_;
}
else
{
lean_object* v_v_861_; lean_object* v___x_862_; 
v_v_861_ = lean_ctor_get(v_t_857_, 0);
lean_inc_ref(v_v_861_);
lean_dec_ref(v_t_857_);
v___x_862_ = lean_apply_1(v_k_858_, v_v_861_);
return v___x_862_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_ctorElim(lean_object* v_motive_863_, lean_object* v_ctorIdx_864_, lean_object* v_t_865_, lean_object* v_h_866_, lean_object* v_k_867_){
_start:
{
lean_object* v___x_868_; 
v___x_868_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_865_, v_k_867_);
return v___x_868_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_ctorElim___boxed(lean_object* v_motive_869_, lean_object* v_ctorIdx_870_, lean_object* v_t_871_, lean_object* v_h_872_, lean_object* v_k_873_){
_start:
{
lean_object* v_res_874_; 
v_res_874_ = l_Lean_IR_LitVal_ctorElim(v_motive_869_, v_ctorIdx_870_, v_t_871_, v_h_872_, v_k_873_);
lean_dec(v_ctorIdx_870_);
return v_res_874_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_num_elim___redArg(lean_object* v_t_875_, lean_object* v_num_876_){
_start:
{
lean_object* v___x_877_; 
v___x_877_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_875_, v_num_876_);
return v___x_877_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_num_elim(lean_object* v_motive_878_, lean_object* v_t_879_, lean_object* v_h_880_, lean_object* v_num_881_){
_start:
{
lean_object* v___x_882_; 
v___x_882_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_879_, v_num_881_);
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_str_elim___redArg(lean_object* v_t_883_, lean_object* v_str_884_){
_start:
{
lean_object* v___x_885_; 
v___x_885_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_883_, v_str_884_);
return v___x_885_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_str_elim(lean_object* v_motive_886_, lean_object* v_t_887_, lean_object* v_h_888_, lean_object* v_str_889_){
_start:
{
lean_object* v___x_890_; 
v___x_890_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_887_, v_str_889_);
return v___x_890_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_byteArray_elim___redArg(lean_object* v_t_891_, lean_object* v_byteArray_892_){
_start:
{
lean_object* v___x_893_; 
v___x_893_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_891_, v_byteArray_892_);
return v___x_893_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_byteArray_elim(lean_object* v_motive_894_, lean_object* v_t_895_, lean_object* v_h_896_, lean_object* v_byteArray_897_){
_start:
{
lean_object* v___x_898_; 
v___x_898_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_895_, v_byteArray_897_);
return v___x_898_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_instBEqLitVal_beq(lean_object* v_x_903_, lean_object* v_x_904_){
_start:
{
switch(lean_obj_tag(v_x_903_))
{
case 0:
{
if (lean_obj_tag(v_x_904_) == 0)
{
lean_object* v_v_905_; lean_object* v_v_906_; uint8_t v___x_907_; 
v_v_905_ = lean_ctor_get(v_x_903_, 0);
v_v_906_ = lean_ctor_get(v_x_904_, 0);
v___x_907_ = lean_nat_dec_eq(v_v_905_, v_v_906_);
return v___x_907_;
}
else
{
uint8_t v___x_908_; 
v___x_908_ = 0;
return v___x_908_;
}
}
case 1:
{
if (lean_obj_tag(v_x_904_) == 1)
{
lean_object* v_v_909_; lean_object* v_v_910_; uint8_t v___x_911_; 
v_v_909_ = lean_ctor_get(v_x_903_, 0);
v_v_910_ = lean_ctor_get(v_x_904_, 0);
v___x_911_ = lean_string_dec_eq(v_v_909_, v_v_910_);
return v___x_911_;
}
else
{
uint8_t v___x_912_; 
v___x_912_ = 0;
return v___x_912_;
}
}
default: 
{
if (lean_obj_tag(v_x_904_) == 2)
{
lean_object* v_v_913_; lean_object* v_v_914_; uint8_t v___x_915_; 
v_v_913_ = lean_ctor_get(v_x_903_, 0);
v_v_914_ = lean_ctor_get(v_x_904_, 0);
v___x_915_ = lean_sarray_dec_eq(v_v_913_, v_v_914_);
return v___x_915_;
}
else
{
uint8_t v___x_916_; 
v___x_916_ = 0;
return v___x_916_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instBEqLitVal_beq___boxed(lean_object* v_x_917_, lean_object* v_x_918_){
_start:
{
uint8_t v_res_919_; lean_object* v_r_920_; 
v_res_919_ = l_Lean_IR_instBEqLitVal_beq(v_x_917_, v_x_918_);
lean_dec_ref(v_x_918_);
lean_dec_ref(v_x_917_);
v_r_920_ = lean_box(v_res_919_);
return v_r_920_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_instBEqCtorInfo_beq(lean_object* v_x_928_, lean_object* v_x_929_){
_start:
{
lean_object* v_name_930_; lean_object* v_cidx_931_; lean_object* v_size_932_; lean_object* v_usize_933_; lean_object* v_ssize_934_; lean_object* v_name_935_; lean_object* v_cidx_936_; lean_object* v_size_937_; lean_object* v_usize_938_; lean_object* v_ssize_939_; uint8_t v___x_940_; 
v_name_930_ = lean_ctor_get(v_x_928_, 0);
v_cidx_931_ = lean_ctor_get(v_x_928_, 1);
v_size_932_ = lean_ctor_get(v_x_928_, 2);
v_usize_933_ = lean_ctor_get(v_x_928_, 3);
v_ssize_934_ = lean_ctor_get(v_x_928_, 4);
v_name_935_ = lean_ctor_get(v_x_929_, 0);
v_cidx_936_ = lean_ctor_get(v_x_929_, 1);
v_size_937_ = lean_ctor_get(v_x_929_, 2);
v_usize_938_ = lean_ctor_get(v_x_929_, 3);
v_ssize_939_ = lean_ctor_get(v_x_929_, 4);
v___x_940_ = lean_name_eq(v_name_930_, v_name_935_);
if (v___x_940_ == 0)
{
return v___x_940_;
}
else
{
uint8_t v___x_941_; 
v___x_941_ = lean_nat_dec_eq(v_cidx_931_, v_cidx_936_);
if (v___x_941_ == 0)
{
return v___x_941_;
}
else
{
uint8_t v___x_942_; 
v___x_942_ = lean_nat_dec_eq(v_size_932_, v_size_937_);
if (v___x_942_ == 0)
{
return v___x_942_;
}
else
{
uint8_t v___x_943_; 
v___x_943_ = lean_nat_dec_eq(v_usize_933_, v_usize_938_);
if (v___x_943_ == 0)
{
return v___x_943_;
}
else
{
uint8_t v___x_944_; 
v___x_944_ = lean_nat_dec_eq(v_ssize_934_, v_ssize_939_);
return v___x_944_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instBEqCtorInfo_beq___boxed(lean_object* v_x_945_, lean_object* v_x_946_){
_start:
{
uint8_t v_res_947_; lean_object* v_r_948_; 
v_res_947_ = l_Lean_IR_instBEqCtorInfo_beq(v_x_945_, v_x_946_);
lean_dec_ref(v_x_946_);
lean_dec_ref(v_x_945_);
v_r_948_ = lean_box(v_res_947_);
return v_r_948_;
}
}
static lean_object* _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_960_ = lean_unsigned_to_nat(8u);
v___x_961_ = lean_nat_to_int(v___x_960_);
return v___x_961_;
}
}
static lean_object* _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11(void){
_start:
{
lean_object* v___x_971_; lean_object* v___x_972_; 
v___x_971_ = lean_unsigned_to_nat(9u);
v___x_972_ = lean_nat_to_int(v___x_971_);
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg(lean_object* v_x_976_){
_start:
{
lean_object* v_name_977_; lean_object* v_cidx_978_; lean_object* v_size_979_; lean_object* v_usize_980_; lean_object* v_ssize_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; uint8_t v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; 
v_name_977_ = lean_ctor_get(v_x_976_, 0);
lean_inc(v_name_977_);
v_cidx_978_ = lean_ctor_get(v_x_976_, 1);
lean_inc(v_cidx_978_);
v_size_979_ = lean_ctor_get(v_x_976_, 2);
lean_inc(v_size_979_);
v_usize_980_ = lean_ctor_get(v_x_976_, 3);
lean_inc(v_usize_980_);
v_ssize_981_ = lean_ctor_get(v_x_976_, 4);
lean_inc(v_ssize_981_);
lean_dec_ref(v_x_976_);
v___x_982_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__5));
v___x_983_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__3));
v___x_984_ = lean_obj_once(&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4, &l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4_once, _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4);
v___x_985_ = lean_unsigned_to_nat(0u);
v___x_986_ = l_Lean_Name_reprPrec(v_name_977_, v___x_985_);
v___x_987_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_987_, 0, v___x_984_);
lean_ctor_set(v___x_987_, 1, v___x_986_);
v___x_988_ = 0;
v___x_989_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_989_, 0, v___x_987_);
lean_ctor_set_uint8(v___x_989_, sizeof(void*)*1, v___x_988_);
v___x_990_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_990_, 0, v___x_983_);
lean_ctor_set(v___x_990_, 1, v___x_989_);
v___x_991_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__2));
v___x_992_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_992_, 0, v___x_990_);
lean_ctor_set(v___x_992_, 1, v___x_991_);
v___x_993_ = lean_box(1);
v___x_994_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_994_, 0, v___x_992_);
lean_ctor_set(v___x_994_, 1, v___x_993_);
v___x_995_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__6));
v___x_996_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_996_, 0, v___x_994_);
lean_ctor_set(v___x_996_, 1, v___x_995_);
v___x_997_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_997_, 0, v___x_996_);
lean_ctor_set(v___x_997_, 1, v___x_982_);
v___x_998_ = l_Nat_reprFast(v_cidx_978_);
lean_dec(v_cidx_978_);
v___x_999_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_999_, 0, v___x_998_);
v___x_1000_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1000_, 0, v___x_984_);
lean_ctor_set(v___x_1000_, 1, v___x_999_);
v___x_1001_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1001_, 0, v___x_1000_);
lean_ctor_set_uint8(v___x_1001_, sizeof(void*)*1, v___x_988_);
v___x_1002_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1002_, 0, v___x_997_);
lean_ctor_set(v___x_1002_, 1, v___x_1001_);
v___x_1003_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1003_, 0, v___x_1002_);
lean_ctor_set(v___x_1003_, 1, v___x_991_);
v___x_1004_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1004_, 0, v___x_1003_);
lean_ctor_set(v___x_1004_, 1, v___x_993_);
v___x_1005_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__8));
v___x_1006_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1006_, 0, v___x_1004_);
lean_ctor_set(v___x_1006_, 1, v___x_1005_);
v___x_1007_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1007_, 0, v___x_1006_);
lean_ctor_set(v___x_1007_, 1, v___x_982_);
v___x_1008_ = l_Nat_reprFast(v_size_979_);
lean_dec(v_size_979_);
v___x_1009_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1009_, 0, v___x_1008_);
v___x_1010_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1010_, 0, v___x_984_);
lean_ctor_set(v___x_1010_, 1, v___x_1009_);
v___x_1011_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1011_, 0, v___x_1010_);
lean_ctor_set_uint8(v___x_1011_, sizeof(void*)*1, v___x_988_);
v___x_1012_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1012_, 0, v___x_1007_);
lean_ctor_set(v___x_1012_, 1, v___x_1011_);
v___x_1013_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1013_, 0, v___x_1012_);
lean_ctor_set(v___x_1013_, 1, v___x_991_);
v___x_1014_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1014_, 0, v___x_1013_);
lean_ctor_set(v___x_1014_, 1, v___x_993_);
v___x_1015_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__10));
v___x_1016_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1016_, 0, v___x_1014_);
lean_ctor_set(v___x_1016_, 1, v___x_1015_);
v___x_1017_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1017_, 0, v___x_1016_);
lean_ctor_set(v___x_1017_, 1, v___x_982_);
v___x_1018_ = lean_obj_once(&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11, &l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11_once, _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11);
v___x_1019_ = l_Nat_reprFast(v_usize_980_);
lean_dec(v_usize_980_);
v___x_1020_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1020_, 0, v___x_1019_);
v___x_1021_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1021_, 0, v___x_1018_);
lean_ctor_set(v___x_1021_, 1, v___x_1020_);
v___x_1022_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1022_, 0, v___x_1021_);
lean_ctor_set_uint8(v___x_1022_, sizeof(void*)*1, v___x_988_);
v___x_1023_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1023_, 0, v___x_1017_);
lean_ctor_set(v___x_1023_, 1, v___x_1022_);
v___x_1024_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1023_);
lean_ctor_set(v___x_1024_, 1, v___x_991_);
v___x_1025_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1025_, 0, v___x_1024_);
lean_ctor_set(v___x_1025_, 1, v___x_993_);
v___x_1026_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__13));
v___x_1027_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1027_, 0, v___x_1025_);
lean_ctor_set(v___x_1027_, 1, v___x_1026_);
v___x_1028_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1028_, 0, v___x_1027_);
lean_ctor_set(v___x_1028_, 1, v___x_982_);
v___x_1029_ = l_Nat_reprFast(v_ssize_981_);
lean_dec(v_ssize_981_);
v___x_1030_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1030_, 0, v___x_1029_);
v___x_1031_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1031_, 0, v___x_1018_);
lean_ctor_set(v___x_1031_, 1, v___x_1030_);
v___x_1032_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1032_, 0, v___x_1031_);
lean_ctor_set_uint8(v___x_1032_, sizeof(void*)*1, v___x_988_);
v___x_1033_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1033_, 0, v___x_1028_);
lean_ctor_set(v___x_1033_, 1, v___x_1032_);
v___x_1034_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__10, &l_Lean_IR_instReprVarId_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__10);
v___x_1035_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__11));
v___x_1036_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1036_, 0, v___x_1035_);
lean_ctor_set(v___x_1036_, 1, v___x_1033_);
v___x_1037_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__12));
v___x_1038_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1038_, 0, v___x_1036_);
lean_ctor_set(v___x_1038_, 1, v___x_1037_);
v___x_1039_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1039_, 0, v___x_1034_);
lean_ctor_set(v___x_1039_, 1, v___x_1038_);
v___x_1040_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1040_, 0, v___x_1039_);
lean_ctor_set_uint8(v___x_1040_, sizeof(void*)*1, v___x_988_);
return v___x_1040_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprCtorInfo_repr(lean_object* v_x_1041_, lean_object* v_prec_1042_){
_start:
{
lean_object* v___x_1043_; 
v___x_1043_ = l_Lean_IR_instReprCtorInfo_repr___redArg(v_x_1041_);
return v___x_1043_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprCtorInfo_repr___boxed(lean_object* v_x_1044_, lean_object* v_prec_1045_){
_start:
{
lean_object* v_res_1046_; 
v_res_1046_ = l_Lean_IR_instReprCtorInfo_repr(v_x_1044_, v_prec_1045_);
lean_dec(v_prec_1045_);
return v_res_1046_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_CtorInfo_isRef(lean_object* v_info_1049_){
_start:
{
lean_object* v_size_1050_; lean_object* v_usize_1051_; lean_object* v_ssize_1052_; lean_object* v___x_1053_; uint8_t v___x_1054_; 
v_size_1050_ = lean_ctor_get(v_info_1049_, 2);
v_usize_1051_ = lean_ctor_get(v_info_1049_, 3);
v_ssize_1052_ = lean_ctor_get(v_info_1049_, 4);
v___x_1053_ = lean_unsigned_to_nat(0u);
v___x_1054_ = lean_nat_dec_lt(v___x_1053_, v_size_1050_);
if (v___x_1054_ == 0)
{
uint8_t v___x_1055_; 
v___x_1055_ = lean_nat_dec_lt(v___x_1053_, v_usize_1051_);
if (v___x_1055_ == 0)
{
uint8_t v___x_1056_; 
v___x_1056_ = lean_nat_dec_lt(v___x_1053_, v_ssize_1052_);
return v___x_1056_;
}
else
{
return v___x_1055_;
}
}
else
{
return v___x_1054_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_isRef___boxed(lean_object* v_info_1057_){
_start:
{
uint8_t v_res_1058_; lean_object* v_r_1059_; 
v_res_1058_ = l_Lean_IR_CtorInfo_isRef(v_info_1057_);
lean_dec_ref(v_info_1057_);
v_r_1059_ = lean_box(v_res_1058_);
return v_r_1059_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_CtorInfo_isScalar(lean_object* v_info_1060_){
_start:
{
uint8_t v___x_1061_; 
v___x_1061_ = l_Lean_IR_CtorInfo_isRef(v_info_1060_);
if (v___x_1061_ == 0)
{
uint8_t v___x_1062_; 
v___x_1062_ = 1;
return v___x_1062_;
}
else
{
uint8_t v___x_1063_; 
v___x_1063_ = 0;
return v___x_1063_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_isScalar___boxed(lean_object* v_info_1064_){
_start:
{
uint8_t v_res_1065_; lean_object* v_r_1066_; 
v_res_1065_ = l_Lean_IR_CtorInfo_isScalar(v_info_1064_);
lean_dec_ref(v_info_1064_);
v_r_1066_ = lean_box(v_res_1065_);
return v_r_1066_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_type(lean_object* v_info_1067_){
_start:
{
uint8_t v___x_1068_; 
v___x_1068_ = l_Lean_IR_CtorInfo_isRef(v_info_1067_);
if (v___x_1068_ == 0)
{
lean_object* v___x_1069_; 
v___x_1069_ = lean_box(12);
return v___x_1069_;
}
else
{
lean_object* v___x_1070_; 
v___x_1070_ = lean_box(7);
return v___x_1070_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_type___boxed(lean_object* v_info_1071_){
_start:
{
lean_object* v_res_1072_; 
v_res_1072_ = l_Lean_IR_CtorInfo_type(v_info_1071_);
lean_dec_ref(v_info_1071_);
return v_res_1072_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorIdx___impl(lean_object* v_x_1073_){
_start:
{
lean_object* v___x_1074_; 
v___x_1074_ = lean_obj_tag_nat(v_x_1073_);
return v___x_1074_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorIdx___impl___boxed(lean_object* v_x_1075_){
_start:
{
lean_object* v_res_1076_; 
v_res_1076_ = l_Lean_IR_Expr_ctorIdx___impl(v_x_1075_);
lean_dec_ref(v_x_1075_);
return v_res_1076_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim___redArg(lean_object* v_t_1077_, lean_object* v_k_1078_){
_start:
{
switch(lean_obj_tag(v_t_1077_))
{
case 0:
{
lean_object* v_i_1079_; lean_object* v_ys_1080_; lean_object* v___x_1081_; 
v_i_1079_ = lean_ctor_get(v_t_1077_, 0);
lean_inc_ref(v_i_1079_);
v_ys_1080_ = lean_ctor_get(v_t_1077_, 1);
lean_inc_ref(v_ys_1080_);
lean_dec_ref_known(v_t_1077_, 2);
v___x_1081_ = lean_apply_2(v_k_1078_, v_i_1079_, v_ys_1080_);
return v___x_1081_;
}
case 2:
{
lean_object* v_x_1082_; lean_object* v_i_1083_; uint8_t v_updtHeader_1084_; lean_object* v_ys_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v_x_1082_ = lean_ctor_get(v_t_1077_, 0);
lean_inc(v_x_1082_);
v_i_1083_ = lean_ctor_get(v_t_1077_, 1);
lean_inc_ref(v_i_1083_);
v_updtHeader_1084_ = lean_ctor_get_uint8(v_t_1077_, sizeof(void*)*3);
v_ys_1085_ = lean_ctor_get(v_t_1077_, 2);
lean_inc_ref(v_ys_1085_);
lean_dec_ref_known(v_t_1077_, 3);
v___x_1086_ = lean_box(v_updtHeader_1084_);
v___x_1087_ = lean_apply_4(v_k_1078_, v_x_1082_, v_i_1083_, v___x_1086_, v_ys_1085_);
return v___x_1087_;
}
case 5:
{
lean_object* v_n_1088_; lean_object* v_offset_1089_; lean_object* v_x_1090_; lean_object* v___x_1091_; 
v_n_1088_ = lean_ctor_get(v_t_1077_, 0);
lean_inc(v_n_1088_);
v_offset_1089_ = lean_ctor_get(v_t_1077_, 1);
lean_inc(v_offset_1089_);
v_x_1090_ = lean_ctor_get(v_t_1077_, 2);
lean_inc(v_x_1090_);
lean_dec_ref_known(v_t_1077_, 3);
v___x_1091_ = lean_apply_3(v_k_1078_, v_n_1088_, v_offset_1089_, v_x_1090_);
return v___x_1091_;
}
case 6:
{
lean_object* v_c_1092_; lean_object* v_ys_1093_; lean_object* v___x_1094_; 
v_c_1092_ = lean_ctor_get(v_t_1077_, 0);
lean_inc(v_c_1092_);
v_ys_1093_ = lean_ctor_get(v_t_1077_, 1);
lean_inc_ref(v_ys_1093_);
lean_dec_ref_known(v_t_1077_, 2);
v___x_1094_ = lean_apply_2(v_k_1078_, v_c_1092_, v_ys_1093_);
return v___x_1094_;
}
case 7:
{
lean_object* v_c_1095_; lean_object* v_ys_1096_; lean_object* v___x_1097_; 
v_c_1095_ = lean_ctor_get(v_t_1077_, 0);
lean_inc(v_c_1095_);
v_ys_1096_ = lean_ctor_get(v_t_1077_, 1);
lean_inc_ref(v_ys_1096_);
lean_dec_ref_known(v_t_1077_, 2);
v___x_1097_ = lean_apply_2(v_k_1078_, v_c_1095_, v_ys_1096_);
return v___x_1097_;
}
case 8:
{
lean_object* v_x_1098_; lean_object* v_ys_1099_; lean_object* v___x_1100_; 
v_x_1098_ = lean_ctor_get(v_t_1077_, 0);
lean_inc(v_x_1098_);
v_ys_1099_ = lean_ctor_get(v_t_1077_, 1);
lean_inc_ref(v_ys_1099_);
lean_dec_ref_known(v_t_1077_, 2);
v___x_1100_ = lean_apply_2(v_k_1078_, v_x_1098_, v_ys_1099_);
return v___x_1100_;
}
case 10:
{
lean_object* v_x_1101_; lean_object* v___x_1102_; 
v_x_1101_ = lean_ctor_get(v_t_1077_, 0);
lean_inc(v_x_1101_);
lean_dec_ref_known(v_t_1077_, 1);
v___x_1102_ = lean_apply_1(v_k_1078_, v_x_1101_);
return v___x_1102_;
}
case 11:
{
lean_object* v_v_1103_; lean_object* v___x_1104_; 
v_v_1103_ = lean_ctor_get(v_t_1077_, 0);
lean_inc_ref(v_v_1103_);
lean_dec_ref_known(v_t_1077_, 1);
v___x_1104_ = lean_apply_1(v_k_1078_, v_v_1103_);
return v___x_1104_;
}
case 12:
{
lean_object* v_x_1105_; lean_object* v___x_1106_; 
v_x_1105_ = lean_ctor_get(v_t_1077_, 0);
lean_inc(v_x_1105_);
lean_dec_ref_known(v_t_1077_, 1);
v___x_1106_ = lean_apply_1(v_k_1078_, v_x_1105_);
return v___x_1106_;
}
default: 
{
lean_object* v_n_1107_; lean_object* v_x_1108_; lean_object* v___x_1109_; 
v_n_1107_ = lean_ctor_get(v_t_1077_, 0);
lean_inc(v_n_1107_);
v_x_1108_ = lean_ctor_get(v_t_1077_, 1);
lean_inc(v_x_1108_);
lean_dec_ref(v_t_1077_);
v___x_1109_ = lean_apply_2(v_k_1078_, v_n_1107_, v_x_1108_);
return v___x_1109_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim(lean_object* v_motive_1110_, lean_object* v_ctorIdx_1111_, lean_object* v_t_1112_, lean_object* v_h_1113_, lean_object* v_k_1114_){
_start:
{
lean_object* v___x_1115_; 
v___x_1115_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1112_, v_k_1114_);
return v___x_1115_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim___boxed(lean_object* v_motive_1116_, lean_object* v_ctorIdx_1117_, lean_object* v_t_1118_, lean_object* v_h_1119_, lean_object* v_k_1120_){
_start:
{
lean_object* v_res_1121_; 
v_res_1121_ = l_Lean_IR_Expr_ctorElim(v_motive_1116_, v_ctorIdx_1117_, v_t_1118_, v_h_1119_, v_k_1120_);
lean_dec(v_ctorIdx_1117_);
return v_res_1121_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctor_elim___redArg(lean_object* v_t_1122_, lean_object* v_ctor_1123_){
_start:
{
lean_object* v___x_1124_; 
v___x_1124_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1122_, v_ctor_1123_);
return v___x_1124_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctor_elim(lean_object* v_motive_1125_, lean_object* v_t_1126_, lean_object* v_h_1127_, lean_object* v_ctor_1128_){
_start:
{
lean_object* v___x_1129_; 
v___x_1129_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1126_, v_ctor_1128_);
return v___x_1129_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reset_elim___redArg(lean_object* v_t_1130_, lean_object* v_reset_1131_){
_start:
{
lean_object* v___x_1132_; 
v___x_1132_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1130_, v_reset_1131_);
return v___x_1132_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reset_elim(lean_object* v_motive_1133_, lean_object* v_t_1134_, lean_object* v_h_1135_, lean_object* v_reset_1136_){
_start:
{
lean_object* v___x_1137_; 
v___x_1137_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1134_, v_reset_1136_);
return v___x_1137_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reuse_elim___redArg(lean_object* v_t_1138_, lean_object* v_reuse_1139_){
_start:
{
lean_object* v___x_1140_; 
v___x_1140_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1138_, v_reuse_1139_);
return v___x_1140_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reuse_elim(lean_object* v_motive_1141_, lean_object* v_t_1142_, lean_object* v_h_1143_, lean_object* v_reuse_1144_){
_start:
{
lean_object* v___x_1145_; 
v___x_1145_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1142_, v_reuse_1144_);
return v___x_1145_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_proj_elim___redArg(lean_object* v_t_1146_, lean_object* v_proj_1147_){
_start:
{
lean_object* v___x_1148_; 
v___x_1148_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1146_, v_proj_1147_);
return v___x_1148_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_proj_elim(lean_object* v_motive_1149_, lean_object* v_t_1150_, lean_object* v_h_1151_, lean_object* v_proj_1152_){
_start:
{
lean_object* v___x_1153_; 
v___x_1153_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1150_, v_proj_1152_);
return v___x_1153_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_uproj_elim___redArg(lean_object* v_t_1154_, lean_object* v_uproj_1155_){
_start:
{
lean_object* v___x_1156_; 
v___x_1156_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1154_, v_uproj_1155_);
return v___x_1156_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_uproj_elim(lean_object* v_motive_1157_, lean_object* v_t_1158_, lean_object* v_h_1159_, lean_object* v_uproj_1160_){
_start:
{
lean_object* v___x_1161_; 
v___x_1161_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1158_, v_uproj_1160_);
return v___x_1161_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_sproj_elim___redArg(lean_object* v_t_1162_, lean_object* v_sproj_1163_){
_start:
{
lean_object* v___x_1164_; 
v___x_1164_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1162_, v_sproj_1163_);
return v___x_1164_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_sproj_elim(lean_object* v_motive_1165_, lean_object* v_t_1166_, lean_object* v_h_1167_, lean_object* v_sproj_1168_){
_start:
{
lean_object* v___x_1169_; 
v___x_1169_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1166_, v_sproj_1168_);
return v___x_1169_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_fap_elim___redArg(lean_object* v_t_1170_, lean_object* v_fap_1171_){
_start:
{
lean_object* v___x_1172_; 
v___x_1172_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1170_, v_fap_1171_);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_fap_elim(lean_object* v_motive_1173_, lean_object* v_t_1174_, lean_object* v_h_1175_, lean_object* v_fap_1176_){
_start:
{
lean_object* v___x_1177_; 
v___x_1177_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1174_, v_fap_1176_);
return v___x_1177_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_pap_elim___redArg(lean_object* v_t_1178_, lean_object* v_pap_1179_){
_start:
{
lean_object* v___x_1180_; 
v___x_1180_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1178_, v_pap_1179_);
return v___x_1180_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_pap_elim(lean_object* v_motive_1181_, lean_object* v_t_1182_, lean_object* v_h_1183_, lean_object* v_pap_1184_){
_start:
{
lean_object* v___x_1185_; 
v___x_1185_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1182_, v_pap_1184_);
return v___x_1185_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ap_elim___redArg(lean_object* v_t_1186_, lean_object* v_ap_1187_){
_start:
{
lean_object* v___x_1188_; 
v___x_1188_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1186_, v_ap_1187_);
return v___x_1188_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ap_elim(lean_object* v_motive_1189_, lean_object* v_t_1190_, lean_object* v_h_1191_, lean_object* v_ap_1192_){
_start:
{
lean_object* v___x_1193_; 
v___x_1193_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1190_, v_ap_1192_);
return v___x_1193_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_box_elim___redArg(lean_object* v_t_1194_, lean_object* v_box_1195_){
_start:
{
lean_object* v___x_1196_; 
v___x_1196_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1194_, v_box_1195_);
return v___x_1196_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_box_elim(lean_object* v_motive_1197_, lean_object* v_t_1198_, lean_object* v_h_1199_, lean_object* v_box_1200_){
_start:
{
lean_object* v___x_1201_; 
v___x_1201_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1198_, v_box_1200_);
return v___x_1201_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_unbox_elim___redArg(lean_object* v_t_1202_, lean_object* v_unbox_1203_){
_start:
{
lean_object* v___x_1204_; 
v___x_1204_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1202_, v_unbox_1203_);
return v___x_1204_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_unbox_elim(lean_object* v_motive_1205_, lean_object* v_t_1206_, lean_object* v_h_1207_, lean_object* v_unbox_1208_){
_start:
{
lean_object* v___x_1209_; 
v___x_1209_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1206_, v_unbox_1208_);
return v___x_1209_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_lit_elim___redArg(lean_object* v_t_1210_, lean_object* v_lit_1211_){
_start:
{
lean_object* v___x_1212_; 
v___x_1212_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1210_, v_lit_1211_);
return v___x_1212_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_lit_elim(lean_object* v_motive_1213_, lean_object* v_t_1214_, lean_object* v_h_1215_, lean_object* v_lit_1216_){
_start:
{
lean_object* v___x_1217_; 
v___x_1217_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1214_, v_lit_1216_);
return v___x_1217_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_isShared_elim___redArg(lean_object* v_t_1218_, lean_object* v_isShared_1219_){
_start:
{
lean_object* v___x_1220_; 
v___x_1220_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1218_, v_isShared_1219_);
return v___x_1220_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_isShared_elim(lean_object* v_motive_1221_, lean_object* v_t_1222_, lean_object* v_h_1223_, lean_object* v_isShared_1224_){
_start:
{
lean_object* v___x_1225_; 
v___x_1225_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1222_, v_isShared_1224_);
return v___x_1225_;
}
}
static lean_object* _init_l_Lean_IR_instReprParam_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; 
v___x_1248_ = lean_unsigned_to_nat(5u);
v___x_1249_ = lean_nat_to_int(v___x_1248_);
return v___x_1249_;
}
}
static lean_object* _init_l_Lean_IR_instReprParam_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_1253_; lean_object* v___x_1254_; 
v___x_1253_ = lean_unsigned_to_nat(10u);
v___x_1254_ = lean_nat_to_int(v___x_1253_);
return v___x_1254_;
}
}
static lean_object* _init_l_Lean_IR_instReprParam_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_1258_; lean_object* v___x_1259_; 
v___x_1258_ = lean_unsigned_to_nat(6u);
v___x_1259_ = lean_nat_to_int(v___x_1258_);
return v___x_1259_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr___redArg(lean_object* v_x_1260_){
_start:
{
lean_object* v_x_1261_; uint8_t v_borrow_1262_; lean_object* v_ty_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; uint8_t v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; 
v_x_1261_ = lean_ctor_get(v_x_1260_, 0);
lean_inc(v_x_1261_);
v_borrow_1262_ = lean_ctor_get_uint8(v_x_1260_, sizeof(void*)*2);
v_ty_1263_ = lean_ctor_get(v_x_1260_, 1);
lean_inc(v_ty_1263_);
lean_dec_ref(v_x_1260_);
v___x_1264_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__5));
v___x_1265_ = ((lean_object*)(l_Lean_IR_instReprParam_repr___redArg___closed__3));
v___x_1266_ = lean_obj_once(&l_Lean_IR_instReprParam_repr___redArg___closed__4, &l_Lean_IR_instReprParam_repr___redArg___closed__4_once, _init_l_Lean_IR_instReprParam_repr___redArg___closed__4);
v___x_1267_ = lean_unsigned_to_nat(0u);
v___x_1268_ = l_Lean_IR_instReprVarId_repr___redArg(v_x_1261_);
lean_dec(v_x_1261_);
v___x_1269_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1269_, 0, v___x_1266_);
lean_ctor_set(v___x_1269_, 1, v___x_1268_);
v___x_1270_ = 0;
v___x_1271_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1271_, 0, v___x_1269_);
lean_ctor_set_uint8(v___x_1271_, sizeof(void*)*1, v___x_1270_);
v___x_1272_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1272_, 0, v___x_1265_);
lean_ctor_set(v___x_1272_, 1, v___x_1271_);
v___x_1273_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__2));
v___x_1274_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1272_);
lean_ctor_set(v___x_1274_, 1, v___x_1273_);
v___x_1275_ = lean_box(1);
v___x_1276_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1276_, 0, v___x_1274_);
lean_ctor_set(v___x_1276_, 1, v___x_1275_);
v___x_1277_ = ((lean_object*)(l_Lean_IR_instReprParam_repr___redArg___closed__6));
v___x_1278_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1278_, 0, v___x_1276_);
lean_ctor_set(v___x_1278_, 1, v___x_1277_);
v___x_1279_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1279_, 0, v___x_1278_);
lean_ctor_set(v___x_1279_, 1, v___x_1264_);
v___x_1280_ = lean_obj_once(&l_Lean_IR_instReprParam_repr___redArg___closed__7, &l_Lean_IR_instReprParam_repr___redArg___closed__7_once, _init_l_Lean_IR_instReprParam_repr___redArg___closed__7);
v___x_1281_ = l_Bool_repr___redArg(v_borrow_1262_);
v___x_1282_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1282_, 0, v___x_1280_);
lean_ctor_set(v___x_1282_, 1, v___x_1281_);
v___x_1283_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1283_, 0, v___x_1282_);
lean_ctor_set_uint8(v___x_1283_, sizeof(void*)*1, v___x_1270_);
v___x_1284_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1284_, 0, v___x_1279_);
lean_ctor_set(v___x_1284_, 1, v___x_1283_);
v___x_1285_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1285_, 0, v___x_1284_);
lean_ctor_set(v___x_1285_, 1, v___x_1273_);
v___x_1286_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1286_, 0, v___x_1285_);
lean_ctor_set(v___x_1286_, 1, v___x_1275_);
v___x_1287_ = ((lean_object*)(l_Lean_IR_instReprParam_repr___redArg___closed__9));
v___x_1288_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1288_, 0, v___x_1286_);
lean_ctor_set(v___x_1288_, 1, v___x_1287_);
v___x_1289_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1289_, 0, v___x_1288_);
lean_ctor_set(v___x_1289_, 1, v___x_1264_);
v___x_1290_ = lean_obj_once(&l_Lean_IR_instReprParam_repr___redArg___closed__10, &l_Lean_IR_instReprParam_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprParam_repr___redArg___closed__10);
v___x_1291_ = l_Lean_IR_instReprIRType_repr(v_ty_1263_, v___x_1267_);
v___x_1292_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1292_, 0, v___x_1290_);
lean_ctor_set(v___x_1292_, 1, v___x_1291_);
v___x_1293_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1293_, 0, v___x_1292_);
lean_ctor_set_uint8(v___x_1293_, sizeof(void*)*1, v___x_1270_);
v___x_1294_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1294_, 0, v___x_1289_);
lean_ctor_set(v___x_1294_, 1, v___x_1293_);
v___x_1295_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__10, &l_Lean_IR_instReprVarId_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__10);
v___x_1296_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__11));
v___x_1297_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1297_, 0, v___x_1296_);
lean_ctor_set(v___x_1297_, 1, v___x_1294_);
v___x_1298_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__12));
v___x_1299_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1299_, 0, v___x_1297_);
lean_ctor_set(v___x_1299_, 1, v___x_1298_);
v___x_1300_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1300_, 0, v___x_1295_);
lean_ctor_set(v___x_1300_, 1, v___x_1299_);
v___x_1301_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1301_, 0, v___x_1300_);
lean_ctor_set_uint8(v___x_1301_, sizeof(void*)*1, v___x_1270_);
return v___x_1301_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr(lean_object* v_x_1302_, lean_object* v_prec_1303_){
_start:
{
lean_object* v___x_1304_; 
v___x_1304_ = l_Lean_IR_instReprParam_repr___redArg(v_x_1302_);
return v___x_1304_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr___boxed(lean_object* v_x_1305_, lean_object* v_prec_1306_){
_start:
{
lean_object* v_res_1307_; 
v_res_1307_ = l_Lean_IR_instReprParam_repr(v_x_1305_, v_prec_1306_);
lean_dec(v_prec_1306_);
return v_res_1307_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorIdx___impl(lean_object* v_x_1310_){
_start:
{
lean_object* v___x_1311_; 
v___x_1311_ = lean_obj_tag_nat(v_x_1310_);
return v___x_1311_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorIdx___impl___boxed(lean_object* v_x_1312_){
_start:
{
lean_object* v_res_1313_; 
v_res_1313_ = l_Lean_IR_Alt_ctorIdx___impl(v_x_1312_);
lean_dec_ref(v_x_1312_);
return v_res_1313_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim___redArg(lean_object* v_t_1314_, lean_object* v_k_1315_){
_start:
{
if (lean_obj_tag(v_t_1314_) == 0)
{
lean_object* v_info_1316_; lean_object* v_b_1317_; lean_object* v___x_1318_; 
v_info_1316_ = lean_ctor_get(v_t_1314_, 0);
lean_inc_ref(v_info_1316_);
v_b_1317_ = lean_ctor_get(v_t_1314_, 1);
lean_inc(v_b_1317_);
lean_dec_ref_known(v_t_1314_, 2);
v___x_1318_ = lean_apply_2(v_k_1315_, v_info_1316_, v_b_1317_);
return v___x_1318_;
}
else
{
lean_object* v_b_1319_; lean_object* v___x_1320_; 
v_b_1319_ = lean_ctor_get(v_t_1314_, 0);
lean_inc(v_b_1319_);
lean_dec_ref_known(v_t_1314_, 1);
v___x_1320_ = lean_apply_1(v_k_1315_, v_b_1319_);
return v___x_1320_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim(lean_object* v_motive__1_1321_, lean_object* v_ctorIdx_1322_, lean_object* v_t_1323_, lean_object* v_h_1324_, lean_object* v_k_1325_){
_start:
{
lean_object* v___x_1326_; 
v___x_1326_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1323_, v_k_1325_);
return v___x_1326_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim___boxed(lean_object* v_motive__1_1327_, lean_object* v_ctorIdx_1328_, lean_object* v_t_1329_, lean_object* v_h_1330_, lean_object* v_k_1331_){
_start:
{
lean_object* v_res_1332_; 
v_res_1332_ = l_Lean_IR_Alt_ctorElim(v_motive__1_1327_, v_ctorIdx_1328_, v_t_1329_, v_h_1330_, v_k_1331_);
lean_dec(v_ctorIdx_1328_);
return v_res_1332_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctor_elim___redArg(lean_object* v_t_1333_, lean_object* v_ctor_1334_){
_start:
{
lean_object* v___x_1335_; 
v___x_1335_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1333_, v_ctor_1334_);
return v___x_1335_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctor_elim(lean_object* v_motive__1_1336_, lean_object* v_t_1337_, lean_object* v_h_1338_, lean_object* v_ctor_1339_){
_start:
{
lean_object* v___x_1340_; 
v___x_1340_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1337_, v_ctor_1339_);
return v___x_1340_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_default_elim___redArg(lean_object* v_t_1341_, lean_object* v_default_1342_){
_start:
{
lean_object* v___x_1343_; 
v___x_1343_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1341_, v_default_1342_);
return v___x_1343_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_default_elim(lean_object* v_motive__1_1344_, lean_object* v_t_1345_, lean_object* v_h_1346_, lean_object* v_default_1347_){
_start:
{
lean_object* v___x_1348_; 
v___x_1348_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1345_, v_default_1347_);
return v___x_1348_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorIdx___impl(lean_object* v_x_1349_){
_start:
{
lean_object* v___x_1350_; 
v___x_1350_ = lean_obj_tag_nat(v_x_1349_);
return v___x_1350_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorIdx___impl___boxed(lean_object* v_x_1351_){
_start:
{
lean_object* v_res_1352_; 
v_res_1352_ = l_Lean_IR_FnBody_ctorIdx___impl(v_x_1351_);
lean_dec(v_x_1351_);
return v_res_1352_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim___redArg(lean_object* v_t_1353_, lean_object* v_k_1354_){
_start:
{
switch(lean_obj_tag(v_t_1353_))
{
case 0:
{
lean_object* v_x_1355_; lean_object* v_ty_1356_; lean_object* v_e_1357_; lean_object* v_b_1358_; lean_object* v___x_1359_; 
v_x_1355_ = lean_ctor_get(v_t_1353_, 0);
lean_inc(v_x_1355_);
v_ty_1356_ = lean_ctor_get(v_t_1353_, 1);
lean_inc(v_ty_1356_);
v_e_1357_ = lean_ctor_get(v_t_1353_, 2);
lean_inc_ref(v_e_1357_);
v_b_1358_ = lean_ctor_get(v_t_1353_, 3);
lean_inc(v_b_1358_);
lean_dec_ref_known(v_t_1353_, 4);
v___x_1359_ = lean_apply_4(v_k_1354_, v_x_1355_, v_ty_1356_, v_e_1357_, v_b_1358_);
return v___x_1359_;
}
case 1:
{
lean_object* v_j_1360_; lean_object* v_xs_1361_; lean_object* v_v_1362_; lean_object* v_b_1363_; lean_object* v___x_1364_; 
v_j_1360_ = lean_ctor_get(v_t_1353_, 0);
lean_inc(v_j_1360_);
v_xs_1361_ = lean_ctor_get(v_t_1353_, 1);
lean_inc_ref(v_xs_1361_);
v_v_1362_ = lean_ctor_get(v_t_1353_, 2);
lean_inc(v_v_1362_);
v_b_1363_ = lean_ctor_get(v_t_1353_, 3);
lean_inc(v_b_1363_);
lean_dec_ref_known(v_t_1353_, 4);
v___x_1364_ = lean_apply_4(v_k_1354_, v_j_1360_, v_xs_1361_, v_v_1362_, v_b_1363_);
return v___x_1364_;
}
case 3:
{
lean_object* v_x_1365_; lean_object* v_cidx_1366_; lean_object* v_b_1367_; lean_object* v___x_1368_; 
v_x_1365_ = lean_ctor_get(v_t_1353_, 0);
lean_inc(v_x_1365_);
v_cidx_1366_ = lean_ctor_get(v_t_1353_, 1);
lean_inc(v_cidx_1366_);
v_b_1367_ = lean_ctor_get(v_t_1353_, 2);
lean_inc(v_b_1367_);
lean_dec_ref_known(v_t_1353_, 3);
v___x_1368_ = lean_apply_3(v_k_1354_, v_x_1365_, v_cidx_1366_, v_b_1367_);
return v___x_1368_;
}
case 5:
{
lean_object* v_x_1369_; lean_object* v_i_1370_; lean_object* v_offset_1371_; lean_object* v_y_1372_; lean_object* v_ty_1373_; lean_object* v_b_1374_; lean_object* v___x_1375_; 
v_x_1369_ = lean_ctor_get(v_t_1353_, 0);
lean_inc(v_x_1369_);
v_i_1370_ = lean_ctor_get(v_t_1353_, 1);
lean_inc(v_i_1370_);
v_offset_1371_ = lean_ctor_get(v_t_1353_, 2);
lean_inc(v_offset_1371_);
v_y_1372_ = lean_ctor_get(v_t_1353_, 3);
lean_inc(v_y_1372_);
v_ty_1373_ = lean_ctor_get(v_t_1353_, 4);
lean_inc(v_ty_1373_);
v_b_1374_ = lean_ctor_get(v_t_1353_, 5);
lean_inc(v_b_1374_);
lean_dec_ref_known(v_t_1353_, 6);
v___x_1375_ = lean_apply_6(v_k_1354_, v_x_1369_, v_i_1370_, v_offset_1371_, v_y_1372_, v_ty_1373_, v_b_1374_);
return v___x_1375_;
}
case 6:
{
lean_object* v_x_1376_; lean_object* v_n_1377_; uint8_t v_c_1378_; uint8_t v_persistent_1379_; lean_object* v_b_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; 
v_x_1376_ = lean_ctor_get(v_t_1353_, 0);
lean_inc(v_x_1376_);
v_n_1377_ = lean_ctor_get(v_t_1353_, 1);
lean_inc(v_n_1377_);
v_c_1378_ = lean_ctor_get_uint8(v_t_1353_, sizeof(void*)*3);
v_persistent_1379_ = lean_ctor_get_uint8(v_t_1353_, sizeof(void*)*3 + 1);
v_b_1380_ = lean_ctor_get(v_t_1353_, 2);
lean_inc(v_b_1380_);
lean_dec_ref_known(v_t_1353_, 3);
v___x_1381_ = lean_box(v_c_1378_);
v___x_1382_ = lean_box(v_persistent_1379_);
v___x_1383_ = lean_apply_5(v_k_1354_, v_x_1376_, v_n_1377_, v___x_1381_, v___x_1382_, v_b_1380_);
return v___x_1383_;
}
case 7:
{
lean_object* v_x_1384_; lean_object* v_n_1385_; uint8_t v_c_1386_; uint8_t v_persistent_1387_; lean_object* v_b_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; 
v_x_1384_ = lean_ctor_get(v_t_1353_, 0);
lean_inc(v_x_1384_);
v_n_1385_ = lean_ctor_get(v_t_1353_, 1);
lean_inc(v_n_1385_);
v_c_1386_ = lean_ctor_get_uint8(v_t_1353_, sizeof(void*)*3);
v_persistent_1387_ = lean_ctor_get_uint8(v_t_1353_, sizeof(void*)*3 + 1);
v_b_1388_ = lean_ctor_get(v_t_1353_, 2);
lean_inc(v_b_1388_);
lean_dec_ref_known(v_t_1353_, 3);
v___x_1389_ = lean_box(v_c_1386_);
v___x_1390_ = lean_box(v_persistent_1387_);
v___x_1391_ = lean_apply_5(v_k_1354_, v_x_1384_, v_n_1385_, v___x_1389_, v___x_1390_, v_b_1388_);
return v___x_1391_;
}
case 8:
{
lean_object* v_x_1392_; lean_object* v_b_1393_; lean_object* v___x_1394_; 
v_x_1392_ = lean_ctor_get(v_t_1353_, 0);
lean_inc(v_x_1392_);
v_b_1393_ = lean_ctor_get(v_t_1353_, 1);
lean_inc(v_b_1393_);
lean_dec_ref_known(v_t_1353_, 2);
v___x_1394_ = lean_apply_2(v_k_1354_, v_x_1392_, v_b_1393_);
return v___x_1394_;
}
case 9:
{
lean_object* v_tid_1395_; lean_object* v_x_1396_; lean_object* v_xType_1397_; lean_object* v_cs_1398_; lean_object* v___x_1399_; 
v_tid_1395_ = lean_ctor_get(v_t_1353_, 0);
lean_inc(v_tid_1395_);
v_x_1396_ = lean_ctor_get(v_t_1353_, 1);
lean_inc(v_x_1396_);
v_xType_1397_ = lean_ctor_get(v_t_1353_, 2);
lean_inc(v_xType_1397_);
v_cs_1398_ = lean_ctor_get(v_t_1353_, 3);
lean_inc_ref(v_cs_1398_);
lean_dec_ref_known(v_t_1353_, 4);
v___x_1399_ = lean_apply_4(v_k_1354_, v_tid_1395_, v_x_1396_, v_xType_1397_, v_cs_1398_);
return v___x_1399_;
}
case 10:
{
lean_object* v_x_1400_; lean_object* v___x_1401_; 
v_x_1400_ = lean_ctor_get(v_t_1353_, 0);
lean_inc(v_x_1400_);
lean_dec_ref_known(v_t_1353_, 1);
v___x_1401_ = lean_apply_1(v_k_1354_, v_x_1400_);
return v___x_1401_;
}
case 11:
{
lean_object* v_j_1402_; lean_object* v_ys_1403_; lean_object* v___x_1404_; 
v_j_1402_ = lean_ctor_get(v_t_1353_, 0);
lean_inc(v_j_1402_);
v_ys_1403_ = lean_ctor_get(v_t_1353_, 1);
lean_inc_ref(v_ys_1403_);
lean_dec_ref_known(v_t_1353_, 2);
v___x_1404_ = lean_apply_2(v_k_1354_, v_j_1402_, v_ys_1403_);
return v___x_1404_;
}
case 12:
{
return v_k_1354_;
}
default: 
{
lean_object* v_x_1405_; lean_object* v_i_1406_; lean_object* v_y_1407_; lean_object* v_b_1408_; lean_object* v___x_1409_; 
v_x_1405_ = lean_ctor_get(v_t_1353_, 0);
lean_inc(v_x_1405_);
v_i_1406_ = lean_ctor_get(v_t_1353_, 1);
lean_inc(v_i_1406_);
v_y_1407_ = lean_ctor_get(v_t_1353_, 2);
lean_inc(v_y_1407_);
v_b_1408_ = lean_ctor_get(v_t_1353_, 3);
lean_inc(v_b_1408_);
lean_dec(v_t_1353_);
v___x_1409_ = lean_apply_4(v_k_1354_, v_x_1405_, v_i_1406_, v_y_1407_, v_b_1408_);
return v___x_1409_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim(lean_object* v_motive__2_1410_, lean_object* v_ctorIdx_1411_, lean_object* v_t_1412_, lean_object* v_h_1413_, lean_object* v_k_1414_){
_start:
{
lean_object* v___x_1415_; 
v___x_1415_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1412_, v_k_1414_);
return v___x_1415_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim___boxed(lean_object* v_motive__2_1416_, lean_object* v_ctorIdx_1417_, lean_object* v_t_1418_, lean_object* v_h_1419_, lean_object* v_k_1420_){
_start:
{
lean_object* v_res_1421_; 
v_res_1421_ = l_Lean_IR_FnBody_ctorElim(v_motive__2_1416_, v_ctorIdx_1417_, v_t_1418_, v_h_1419_, v_k_1420_);
lean_dec(v_ctorIdx_1417_);
return v_res_1421_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_vdecl_elim___redArg(lean_object* v_t_1422_, lean_object* v_vdecl_1423_){
_start:
{
lean_object* v___x_1424_; 
v___x_1424_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1422_, v_vdecl_1423_);
return v___x_1424_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_vdecl_elim(lean_object* v_motive__2_1425_, lean_object* v_t_1426_, lean_object* v_h_1427_, lean_object* v_vdecl_1428_){
_start:
{
lean_object* v___x_1429_; 
v___x_1429_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1426_, v_vdecl_1428_);
return v___x_1429_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jdecl_elim___redArg(lean_object* v_t_1430_, lean_object* v_jdecl_1431_){
_start:
{
lean_object* v___x_1432_; 
v___x_1432_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1430_, v_jdecl_1431_);
return v___x_1432_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jdecl_elim(lean_object* v_motive__2_1433_, lean_object* v_t_1434_, lean_object* v_h_1435_, lean_object* v_jdecl_1436_){
_start:
{
lean_object* v___x_1437_; 
v___x_1437_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1434_, v_jdecl_1436_);
return v___x_1437_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_set_elim___redArg(lean_object* v_t_1438_, lean_object* v_set_1439_){
_start:
{
lean_object* v___x_1440_; 
v___x_1440_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1438_, v_set_1439_);
return v___x_1440_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_set_elim(lean_object* v_motive__2_1441_, lean_object* v_t_1442_, lean_object* v_h_1443_, lean_object* v_set_1444_){
_start:
{
lean_object* v___x_1445_; 
v___x_1445_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1442_, v_set_1444_);
return v___x_1445_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setTag_elim___redArg(lean_object* v_t_1446_, lean_object* v_setTag_1447_){
_start:
{
lean_object* v___x_1448_; 
v___x_1448_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1446_, v_setTag_1447_);
return v___x_1448_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setTag_elim(lean_object* v_motive__2_1449_, lean_object* v_t_1450_, lean_object* v_h_1451_, lean_object* v_setTag_1452_){
_start:
{
lean_object* v___x_1453_; 
v___x_1453_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1450_, v_setTag_1452_);
return v___x_1453_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_uset_elim___redArg(lean_object* v_t_1454_, lean_object* v_uset_1455_){
_start:
{
lean_object* v___x_1456_; 
v___x_1456_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1454_, v_uset_1455_);
return v___x_1456_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_uset_elim(lean_object* v_motive__2_1457_, lean_object* v_t_1458_, lean_object* v_h_1459_, lean_object* v_uset_1460_){
_start:
{
lean_object* v___x_1461_; 
v___x_1461_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1458_, v_uset_1460_);
return v___x_1461_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_sset_elim___redArg(lean_object* v_t_1462_, lean_object* v_sset_1463_){
_start:
{
lean_object* v___x_1464_; 
v___x_1464_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1462_, v_sset_1463_);
return v___x_1464_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_sset_elim(lean_object* v_motive__2_1465_, lean_object* v_t_1466_, lean_object* v_h_1467_, lean_object* v_sset_1468_){
_start:
{
lean_object* v___x_1469_; 
v___x_1469_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1466_, v_sset_1468_);
return v___x_1469_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_inc_elim___redArg(lean_object* v_t_1470_, lean_object* v_inc_1471_){
_start:
{
lean_object* v___x_1472_; 
v___x_1472_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1470_, v_inc_1471_);
return v___x_1472_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_inc_elim(lean_object* v_motive__2_1473_, lean_object* v_t_1474_, lean_object* v_h_1475_, lean_object* v_inc_1476_){
_start:
{
lean_object* v___x_1477_; 
v___x_1477_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1474_, v_inc_1476_);
return v___x_1477_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_dec_elim___redArg(lean_object* v_t_1478_, lean_object* v_dec_1479_){
_start:
{
lean_object* v___x_1480_; 
v___x_1480_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1478_, v_dec_1479_);
return v___x_1480_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_dec_elim(lean_object* v_motive__2_1481_, lean_object* v_t_1482_, lean_object* v_h_1483_, lean_object* v_dec_1484_){
_start:
{
lean_object* v___x_1485_; 
v___x_1485_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1482_, v_dec_1484_);
return v___x_1485_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_del_elim___redArg(lean_object* v_t_1486_, lean_object* v_del_1487_){
_start:
{
lean_object* v___x_1488_; 
v___x_1488_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1486_, v_del_1487_);
return v___x_1488_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_del_elim(lean_object* v_motive__2_1489_, lean_object* v_t_1490_, lean_object* v_h_1491_, lean_object* v_del_1492_){
_start:
{
lean_object* v___x_1493_; 
v___x_1493_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1490_, v_del_1492_);
return v___x_1493_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_case_elim___redArg(lean_object* v_t_1494_, lean_object* v_case_1495_){
_start:
{
lean_object* v___x_1496_; 
v___x_1496_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1494_, v_case_1495_);
return v___x_1496_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_case_elim(lean_object* v_motive__2_1497_, lean_object* v_t_1498_, lean_object* v_h_1499_, lean_object* v_case_1500_){
_start:
{
lean_object* v___x_1501_; 
v___x_1501_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1498_, v_case_1500_);
return v___x_1501_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ret_elim___redArg(lean_object* v_t_1502_, lean_object* v_ret_1503_){
_start:
{
lean_object* v___x_1504_; 
v___x_1504_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1502_, v_ret_1503_);
return v___x_1504_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ret_elim(lean_object* v_motive__2_1505_, lean_object* v_t_1506_, lean_object* v_h_1507_, lean_object* v_ret_1508_){
_start:
{
lean_object* v___x_1509_; 
v___x_1509_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1506_, v_ret_1508_);
return v___x_1509_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jmp_elim___redArg(lean_object* v_t_1510_, lean_object* v_jmp_1511_){
_start:
{
lean_object* v___x_1512_; 
v___x_1512_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1510_, v_jmp_1511_);
return v___x_1512_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jmp_elim(lean_object* v_motive__2_1513_, lean_object* v_t_1514_, lean_object* v_h_1515_, lean_object* v_jmp_1516_){
_start:
{
lean_object* v___x_1517_; 
v___x_1517_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1514_, v_jmp_1516_);
return v___x_1517_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_unreachable_elim___redArg(lean_object* v_t_1518_, lean_object* v_unreachable_1519_){
_start:
{
lean_object* v___x_1520_; 
v___x_1520_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1518_, v_unreachable_1519_);
return v___x_1520_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_unreachable_elim(lean_object* v_motive__2_1521_, lean_object* v_t_1522_, lean_object* v_h_1523_, lean_object* v_unreachable_1524_){
_start:
{
lean_object* v___x_1525_; 
v___x_1525_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1522_, v_unreachable_1524_);
return v___x_1525_;
}
}
static lean_object* _init_l_Lean_IR_FnBody_nil(void){
_start:
{
lean_object* v___x_1540_; 
v___x_1540_ = lean_box(12);
return v___x_1540_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_isTerminal(lean_object* v_x_1541_){
_start:
{
switch(lean_obj_tag(v_x_1541_))
{
case 9:
{
uint8_t v___x_1542_; 
v___x_1542_ = 1;
return v___x_1542_;
}
case 10:
{
uint8_t v___x_1543_; 
v___x_1543_ = 1;
return v___x_1543_;
}
case 11:
{
uint8_t v___x_1544_; 
v___x_1544_ = 1;
return v___x_1544_;
}
case 12:
{
uint8_t v___x_1545_; 
v___x_1545_ = 1;
return v___x_1545_;
}
default: 
{
uint8_t v___x_1546_; 
v___x_1546_ = 0;
return v___x_1546_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_isTerminal___boxed(lean_object* v_x_1547_){
_start:
{
uint8_t v_res_1548_; lean_object* v_r_1549_; 
v_res_1548_ = l_Lean_IR_FnBody_isTerminal(v_x_1547_);
lean_dec(v_x_1547_);
v_r_1549_ = lean_box(v_res_1548_);
return v_r_1549_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_body(lean_object* v_x_1550_){
_start:
{
switch(lean_obj_tag(v_x_1550_))
{
case 0:
{
lean_object* v_b_1551_; 
v_b_1551_ = lean_ctor_get(v_x_1550_, 3);
lean_inc(v_b_1551_);
return v_b_1551_;
}
case 1:
{
lean_object* v_b_1552_; 
v_b_1552_ = lean_ctor_get(v_x_1550_, 3);
lean_inc(v_b_1552_);
return v_b_1552_;
}
case 2:
{
lean_object* v_b_1553_; 
v_b_1553_ = lean_ctor_get(v_x_1550_, 3);
lean_inc(v_b_1553_);
return v_b_1553_;
}
case 3:
{
lean_object* v_b_1554_; 
v_b_1554_ = lean_ctor_get(v_x_1550_, 2);
lean_inc(v_b_1554_);
return v_b_1554_;
}
case 4:
{
lean_object* v_b_1555_; 
v_b_1555_ = lean_ctor_get(v_x_1550_, 3);
lean_inc(v_b_1555_);
return v_b_1555_;
}
case 5:
{
lean_object* v_b_1556_; 
v_b_1556_ = lean_ctor_get(v_x_1550_, 5);
lean_inc(v_b_1556_);
return v_b_1556_;
}
case 6:
{
lean_object* v_b_1557_; 
v_b_1557_ = lean_ctor_get(v_x_1550_, 2);
lean_inc(v_b_1557_);
return v_b_1557_;
}
case 7:
{
lean_object* v_b_1558_; 
v_b_1558_ = lean_ctor_get(v_x_1550_, 2);
lean_inc(v_b_1558_);
return v_b_1558_;
}
case 8:
{
lean_object* v_b_1559_; 
v_b_1559_ = lean_ctor_get(v_x_1550_, 1);
lean_inc(v_b_1559_);
return v_b_1559_;
}
default: 
{
lean_inc(v_x_1550_);
return v_x_1550_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_body___boxed(lean_object* v_x_1560_){
_start:
{
lean_object* v_res_1561_; 
v_res_1561_ = l_Lean_IR_FnBody_body(v_x_1560_);
lean_dec(v_x_1560_);
return v_res_1561_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setBody(lean_object* v_x_1562_, lean_object* v_x_1563_){
_start:
{
switch(lean_obj_tag(v_x_1562_))
{
case 0:
{
lean_object* v_x_1564_; lean_object* v_ty_1565_; lean_object* v_e_1566_; lean_object* v___x_1568_; uint8_t v_isShared_1569_; uint8_t v_isSharedCheck_1573_; 
v_x_1564_ = lean_ctor_get(v_x_1562_, 0);
v_ty_1565_ = lean_ctor_get(v_x_1562_, 1);
v_e_1566_ = lean_ctor_get(v_x_1562_, 2);
v_isSharedCheck_1573_ = !lean_is_exclusive(v_x_1562_);
if (v_isSharedCheck_1573_ == 0)
{
lean_object* v_unused_1574_; 
v_unused_1574_ = lean_ctor_get(v_x_1562_, 3);
lean_dec(v_unused_1574_);
v___x_1568_ = v_x_1562_;
v_isShared_1569_ = v_isSharedCheck_1573_;
goto v_resetjp_1567_;
}
else
{
lean_inc(v_e_1566_);
lean_inc(v_ty_1565_);
lean_inc(v_x_1564_);
lean_dec(v_x_1562_);
v___x_1568_ = lean_box(0);
v_isShared_1569_ = v_isSharedCheck_1573_;
goto v_resetjp_1567_;
}
v_resetjp_1567_:
{
lean_object* v___x_1571_; 
if (v_isShared_1569_ == 0)
{
lean_ctor_set(v___x_1568_, 3, v_x_1563_);
v___x_1571_ = v___x_1568_;
goto v_reusejp_1570_;
}
else
{
lean_object* v_reuseFailAlloc_1572_; 
v_reuseFailAlloc_1572_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1572_, 0, v_x_1564_);
lean_ctor_set(v_reuseFailAlloc_1572_, 1, v_ty_1565_);
lean_ctor_set(v_reuseFailAlloc_1572_, 2, v_e_1566_);
lean_ctor_set(v_reuseFailAlloc_1572_, 3, v_x_1563_);
v___x_1571_ = v_reuseFailAlloc_1572_;
goto v_reusejp_1570_;
}
v_reusejp_1570_:
{
return v___x_1571_;
}
}
}
case 1:
{
lean_object* v_j_1575_; lean_object* v_xs_1576_; lean_object* v_v_1577_; lean_object* v___x_1579_; uint8_t v_isShared_1580_; uint8_t v_isSharedCheck_1584_; 
v_j_1575_ = lean_ctor_get(v_x_1562_, 0);
v_xs_1576_ = lean_ctor_get(v_x_1562_, 1);
v_v_1577_ = lean_ctor_get(v_x_1562_, 2);
v_isSharedCheck_1584_ = !lean_is_exclusive(v_x_1562_);
if (v_isSharedCheck_1584_ == 0)
{
lean_object* v_unused_1585_; 
v_unused_1585_ = lean_ctor_get(v_x_1562_, 3);
lean_dec(v_unused_1585_);
v___x_1579_ = v_x_1562_;
v_isShared_1580_ = v_isSharedCheck_1584_;
goto v_resetjp_1578_;
}
else
{
lean_inc(v_v_1577_);
lean_inc(v_xs_1576_);
lean_inc(v_j_1575_);
lean_dec(v_x_1562_);
v___x_1579_ = lean_box(0);
v_isShared_1580_ = v_isSharedCheck_1584_;
goto v_resetjp_1578_;
}
v_resetjp_1578_:
{
lean_object* v___x_1582_; 
if (v_isShared_1580_ == 0)
{
lean_ctor_set(v___x_1579_, 3, v_x_1563_);
v___x_1582_ = v___x_1579_;
goto v_reusejp_1581_;
}
else
{
lean_object* v_reuseFailAlloc_1583_; 
v_reuseFailAlloc_1583_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1583_, 0, v_j_1575_);
lean_ctor_set(v_reuseFailAlloc_1583_, 1, v_xs_1576_);
lean_ctor_set(v_reuseFailAlloc_1583_, 2, v_v_1577_);
lean_ctor_set(v_reuseFailAlloc_1583_, 3, v_x_1563_);
v___x_1582_ = v_reuseFailAlloc_1583_;
goto v_reusejp_1581_;
}
v_reusejp_1581_:
{
return v___x_1582_;
}
}
}
case 2:
{
lean_object* v_x_1586_; lean_object* v_i_1587_; lean_object* v_y_1588_; lean_object* v___x_1590_; uint8_t v_isShared_1591_; uint8_t v_isSharedCheck_1595_; 
v_x_1586_ = lean_ctor_get(v_x_1562_, 0);
v_i_1587_ = lean_ctor_get(v_x_1562_, 1);
v_y_1588_ = lean_ctor_get(v_x_1562_, 2);
v_isSharedCheck_1595_ = !lean_is_exclusive(v_x_1562_);
if (v_isSharedCheck_1595_ == 0)
{
lean_object* v_unused_1596_; 
v_unused_1596_ = lean_ctor_get(v_x_1562_, 3);
lean_dec(v_unused_1596_);
v___x_1590_ = v_x_1562_;
v_isShared_1591_ = v_isSharedCheck_1595_;
goto v_resetjp_1589_;
}
else
{
lean_inc(v_y_1588_);
lean_inc(v_i_1587_);
lean_inc(v_x_1586_);
lean_dec(v_x_1562_);
v___x_1590_ = lean_box(0);
v_isShared_1591_ = v_isSharedCheck_1595_;
goto v_resetjp_1589_;
}
v_resetjp_1589_:
{
lean_object* v___x_1593_; 
if (v_isShared_1591_ == 0)
{
lean_ctor_set(v___x_1590_, 3, v_x_1563_);
v___x_1593_ = v___x_1590_;
goto v_reusejp_1592_;
}
else
{
lean_object* v_reuseFailAlloc_1594_; 
v_reuseFailAlloc_1594_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1594_, 0, v_x_1586_);
lean_ctor_set(v_reuseFailAlloc_1594_, 1, v_i_1587_);
lean_ctor_set(v_reuseFailAlloc_1594_, 2, v_y_1588_);
lean_ctor_set(v_reuseFailAlloc_1594_, 3, v_x_1563_);
v___x_1593_ = v_reuseFailAlloc_1594_;
goto v_reusejp_1592_;
}
v_reusejp_1592_:
{
return v___x_1593_;
}
}
}
case 3:
{
lean_object* v_x_1597_; lean_object* v_cidx_1598_; lean_object* v___x_1600_; uint8_t v_isShared_1601_; uint8_t v_isSharedCheck_1605_; 
v_x_1597_ = lean_ctor_get(v_x_1562_, 0);
v_cidx_1598_ = lean_ctor_get(v_x_1562_, 1);
v_isSharedCheck_1605_ = !lean_is_exclusive(v_x_1562_);
if (v_isSharedCheck_1605_ == 0)
{
lean_object* v_unused_1606_; 
v_unused_1606_ = lean_ctor_get(v_x_1562_, 2);
lean_dec(v_unused_1606_);
v___x_1600_ = v_x_1562_;
v_isShared_1601_ = v_isSharedCheck_1605_;
goto v_resetjp_1599_;
}
else
{
lean_inc(v_cidx_1598_);
lean_inc(v_x_1597_);
lean_dec(v_x_1562_);
v___x_1600_ = lean_box(0);
v_isShared_1601_ = v_isSharedCheck_1605_;
goto v_resetjp_1599_;
}
v_resetjp_1599_:
{
lean_object* v___x_1603_; 
if (v_isShared_1601_ == 0)
{
lean_ctor_set(v___x_1600_, 2, v_x_1563_);
v___x_1603_ = v___x_1600_;
goto v_reusejp_1602_;
}
else
{
lean_object* v_reuseFailAlloc_1604_; 
v_reuseFailAlloc_1604_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1604_, 0, v_x_1597_);
lean_ctor_set(v_reuseFailAlloc_1604_, 1, v_cidx_1598_);
lean_ctor_set(v_reuseFailAlloc_1604_, 2, v_x_1563_);
v___x_1603_ = v_reuseFailAlloc_1604_;
goto v_reusejp_1602_;
}
v_reusejp_1602_:
{
return v___x_1603_;
}
}
}
case 4:
{
lean_object* v_x_1607_; lean_object* v_i_1608_; lean_object* v_y_1609_; lean_object* v___x_1611_; uint8_t v_isShared_1612_; uint8_t v_isSharedCheck_1616_; 
v_x_1607_ = lean_ctor_get(v_x_1562_, 0);
v_i_1608_ = lean_ctor_get(v_x_1562_, 1);
v_y_1609_ = lean_ctor_get(v_x_1562_, 2);
v_isSharedCheck_1616_ = !lean_is_exclusive(v_x_1562_);
if (v_isSharedCheck_1616_ == 0)
{
lean_object* v_unused_1617_; 
v_unused_1617_ = lean_ctor_get(v_x_1562_, 3);
lean_dec(v_unused_1617_);
v___x_1611_ = v_x_1562_;
v_isShared_1612_ = v_isSharedCheck_1616_;
goto v_resetjp_1610_;
}
else
{
lean_inc(v_y_1609_);
lean_inc(v_i_1608_);
lean_inc(v_x_1607_);
lean_dec(v_x_1562_);
v___x_1611_ = lean_box(0);
v_isShared_1612_ = v_isSharedCheck_1616_;
goto v_resetjp_1610_;
}
v_resetjp_1610_:
{
lean_object* v___x_1614_; 
if (v_isShared_1612_ == 0)
{
lean_ctor_set(v___x_1611_, 3, v_x_1563_);
v___x_1614_ = v___x_1611_;
goto v_reusejp_1613_;
}
else
{
lean_object* v_reuseFailAlloc_1615_; 
v_reuseFailAlloc_1615_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1615_, 0, v_x_1607_);
lean_ctor_set(v_reuseFailAlloc_1615_, 1, v_i_1608_);
lean_ctor_set(v_reuseFailAlloc_1615_, 2, v_y_1609_);
lean_ctor_set(v_reuseFailAlloc_1615_, 3, v_x_1563_);
v___x_1614_ = v_reuseFailAlloc_1615_;
goto v_reusejp_1613_;
}
v_reusejp_1613_:
{
return v___x_1614_;
}
}
}
case 5:
{
lean_object* v_x_1618_; lean_object* v_i_1619_; lean_object* v_offset_1620_; lean_object* v_y_1621_; lean_object* v_ty_1622_; lean_object* v___x_1624_; uint8_t v_isShared_1625_; uint8_t v_isSharedCheck_1629_; 
v_x_1618_ = lean_ctor_get(v_x_1562_, 0);
v_i_1619_ = lean_ctor_get(v_x_1562_, 1);
v_offset_1620_ = lean_ctor_get(v_x_1562_, 2);
v_y_1621_ = lean_ctor_get(v_x_1562_, 3);
v_ty_1622_ = lean_ctor_get(v_x_1562_, 4);
v_isSharedCheck_1629_ = !lean_is_exclusive(v_x_1562_);
if (v_isSharedCheck_1629_ == 0)
{
lean_object* v_unused_1630_; 
v_unused_1630_ = lean_ctor_get(v_x_1562_, 5);
lean_dec(v_unused_1630_);
v___x_1624_ = v_x_1562_;
v_isShared_1625_ = v_isSharedCheck_1629_;
goto v_resetjp_1623_;
}
else
{
lean_inc(v_ty_1622_);
lean_inc(v_y_1621_);
lean_inc(v_offset_1620_);
lean_inc(v_i_1619_);
lean_inc(v_x_1618_);
lean_dec(v_x_1562_);
v___x_1624_ = lean_box(0);
v_isShared_1625_ = v_isSharedCheck_1629_;
goto v_resetjp_1623_;
}
v_resetjp_1623_:
{
lean_object* v___x_1627_; 
if (v_isShared_1625_ == 0)
{
lean_ctor_set(v___x_1624_, 5, v_x_1563_);
v___x_1627_ = v___x_1624_;
goto v_reusejp_1626_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(5, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v_x_1618_);
lean_ctor_set(v_reuseFailAlloc_1628_, 1, v_i_1619_);
lean_ctor_set(v_reuseFailAlloc_1628_, 2, v_offset_1620_);
lean_ctor_set(v_reuseFailAlloc_1628_, 3, v_y_1621_);
lean_ctor_set(v_reuseFailAlloc_1628_, 4, v_ty_1622_);
lean_ctor_set(v_reuseFailAlloc_1628_, 5, v_x_1563_);
v___x_1627_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1626_;
}
v_reusejp_1626_:
{
return v___x_1627_;
}
}
}
case 6:
{
lean_object* v_x_1631_; lean_object* v_n_1632_; uint8_t v_c_1633_; uint8_t v_persistent_1634_; lean_object* v___x_1636_; uint8_t v_isShared_1637_; uint8_t v_isSharedCheck_1641_; 
v_x_1631_ = lean_ctor_get(v_x_1562_, 0);
v_n_1632_ = lean_ctor_get(v_x_1562_, 1);
v_c_1633_ = lean_ctor_get_uint8(v_x_1562_, sizeof(void*)*3);
v_persistent_1634_ = lean_ctor_get_uint8(v_x_1562_, sizeof(void*)*3 + 1);
v_isSharedCheck_1641_ = !lean_is_exclusive(v_x_1562_);
if (v_isSharedCheck_1641_ == 0)
{
lean_object* v_unused_1642_; 
v_unused_1642_ = lean_ctor_get(v_x_1562_, 2);
lean_dec(v_unused_1642_);
v___x_1636_ = v_x_1562_;
v_isShared_1637_ = v_isSharedCheck_1641_;
goto v_resetjp_1635_;
}
else
{
lean_inc(v_n_1632_);
lean_inc(v_x_1631_);
lean_dec(v_x_1562_);
v___x_1636_ = lean_box(0);
v_isShared_1637_ = v_isSharedCheck_1641_;
goto v_resetjp_1635_;
}
v_resetjp_1635_:
{
lean_object* v___x_1639_; 
if (v_isShared_1637_ == 0)
{
lean_ctor_set(v___x_1636_, 2, v_x_1563_);
v___x_1639_ = v___x_1636_;
goto v_reusejp_1638_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(6, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v_x_1631_);
lean_ctor_set(v_reuseFailAlloc_1640_, 1, v_n_1632_);
lean_ctor_set(v_reuseFailAlloc_1640_, 2, v_x_1563_);
lean_ctor_set_uint8(v_reuseFailAlloc_1640_, sizeof(void*)*3, v_c_1633_);
lean_ctor_set_uint8(v_reuseFailAlloc_1640_, sizeof(void*)*3 + 1, v_persistent_1634_);
v___x_1639_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1638_;
}
v_reusejp_1638_:
{
return v___x_1639_;
}
}
}
case 7:
{
lean_object* v_x_1643_; lean_object* v_n_1644_; uint8_t v_c_1645_; uint8_t v_persistent_1646_; lean_object* v___x_1648_; uint8_t v_isShared_1649_; uint8_t v_isSharedCheck_1653_; 
v_x_1643_ = lean_ctor_get(v_x_1562_, 0);
v_n_1644_ = lean_ctor_get(v_x_1562_, 1);
v_c_1645_ = lean_ctor_get_uint8(v_x_1562_, sizeof(void*)*3);
v_persistent_1646_ = lean_ctor_get_uint8(v_x_1562_, sizeof(void*)*3 + 1);
v_isSharedCheck_1653_ = !lean_is_exclusive(v_x_1562_);
if (v_isSharedCheck_1653_ == 0)
{
lean_object* v_unused_1654_; 
v_unused_1654_ = lean_ctor_get(v_x_1562_, 2);
lean_dec(v_unused_1654_);
v___x_1648_ = v_x_1562_;
v_isShared_1649_ = v_isSharedCheck_1653_;
goto v_resetjp_1647_;
}
else
{
lean_inc(v_n_1644_);
lean_inc(v_x_1643_);
lean_dec(v_x_1562_);
v___x_1648_ = lean_box(0);
v_isShared_1649_ = v_isSharedCheck_1653_;
goto v_resetjp_1647_;
}
v_resetjp_1647_:
{
lean_object* v___x_1651_; 
if (v_isShared_1649_ == 0)
{
lean_ctor_set(v___x_1648_, 2, v_x_1563_);
v___x_1651_ = v___x_1648_;
goto v_reusejp_1650_;
}
else
{
lean_object* v_reuseFailAlloc_1652_; 
v_reuseFailAlloc_1652_ = lean_alloc_ctor(7, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1652_, 0, v_x_1643_);
lean_ctor_set(v_reuseFailAlloc_1652_, 1, v_n_1644_);
lean_ctor_set(v_reuseFailAlloc_1652_, 2, v_x_1563_);
lean_ctor_set_uint8(v_reuseFailAlloc_1652_, sizeof(void*)*3, v_c_1645_);
lean_ctor_set_uint8(v_reuseFailAlloc_1652_, sizeof(void*)*3 + 1, v_persistent_1646_);
v___x_1651_ = v_reuseFailAlloc_1652_;
goto v_reusejp_1650_;
}
v_reusejp_1650_:
{
return v___x_1651_;
}
}
}
case 8:
{
lean_object* v_x_1655_; lean_object* v___x_1657_; uint8_t v_isShared_1658_; uint8_t v_isSharedCheck_1662_; 
v_x_1655_ = lean_ctor_get(v_x_1562_, 0);
v_isSharedCheck_1662_ = !lean_is_exclusive(v_x_1562_);
if (v_isSharedCheck_1662_ == 0)
{
lean_object* v_unused_1663_; 
v_unused_1663_ = lean_ctor_get(v_x_1562_, 1);
lean_dec(v_unused_1663_);
v___x_1657_ = v_x_1562_;
v_isShared_1658_ = v_isSharedCheck_1662_;
goto v_resetjp_1656_;
}
else
{
lean_inc(v_x_1655_);
lean_dec(v_x_1562_);
v___x_1657_ = lean_box(0);
v_isShared_1658_ = v_isSharedCheck_1662_;
goto v_resetjp_1656_;
}
v_resetjp_1656_:
{
lean_object* v___x_1660_; 
if (v_isShared_1658_ == 0)
{
lean_ctor_set(v___x_1657_, 1, v_x_1563_);
v___x_1660_ = v___x_1657_;
goto v_reusejp_1659_;
}
else
{
lean_object* v_reuseFailAlloc_1661_; 
v_reuseFailAlloc_1661_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1661_, 0, v_x_1655_);
lean_ctor_set(v_reuseFailAlloc_1661_, 1, v_x_1563_);
v___x_1660_ = v_reuseFailAlloc_1661_;
goto v_reusejp_1659_;
}
v_reusejp_1659_:
{
return v___x_1660_;
}
}
}
default: 
{
lean_dec(v_x_1563_);
return v_x_1562_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_resetBody(lean_object* v_b_1664_){
_start:
{
lean_object* v___x_1665_; lean_object* v___x_1666_; 
v___x_1665_ = lean_box(12);
v___x_1666_ = l_Lean_IR_FnBody_setBody(v_b_1664_, v___x_1665_);
return v___x_1666_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_split(lean_object* v_b_1667_){
_start:
{
lean_object* v___y_1669_; 
switch(lean_obj_tag(v_b_1667_))
{
case 0:
{
lean_object* v_b_1673_; 
v_b_1673_ = lean_ctor_get(v_b_1667_, 3);
lean_inc(v_b_1673_);
v___y_1669_ = v_b_1673_;
goto v___jp_1668_;
}
case 1:
{
lean_object* v_b_1674_; 
v_b_1674_ = lean_ctor_get(v_b_1667_, 3);
lean_inc(v_b_1674_);
v___y_1669_ = v_b_1674_;
goto v___jp_1668_;
}
case 2:
{
lean_object* v_b_1675_; 
v_b_1675_ = lean_ctor_get(v_b_1667_, 3);
lean_inc(v_b_1675_);
v___y_1669_ = v_b_1675_;
goto v___jp_1668_;
}
case 3:
{
lean_object* v_b_1676_; 
v_b_1676_ = lean_ctor_get(v_b_1667_, 2);
lean_inc(v_b_1676_);
v___y_1669_ = v_b_1676_;
goto v___jp_1668_;
}
case 4:
{
lean_object* v_b_1677_; 
v_b_1677_ = lean_ctor_get(v_b_1667_, 3);
lean_inc(v_b_1677_);
v___y_1669_ = v_b_1677_;
goto v___jp_1668_;
}
case 5:
{
lean_object* v_b_1678_; 
v_b_1678_ = lean_ctor_get(v_b_1667_, 5);
lean_inc(v_b_1678_);
v___y_1669_ = v_b_1678_;
goto v___jp_1668_;
}
case 6:
{
lean_object* v_b_1679_; 
v_b_1679_ = lean_ctor_get(v_b_1667_, 2);
lean_inc(v_b_1679_);
v___y_1669_ = v_b_1679_;
goto v___jp_1668_;
}
case 7:
{
lean_object* v_b_1680_; 
v_b_1680_ = lean_ctor_get(v_b_1667_, 2);
lean_inc(v_b_1680_);
v___y_1669_ = v_b_1680_;
goto v___jp_1668_;
}
case 8:
{
lean_object* v_b_1681_; 
v_b_1681_ = lean_ctor_get(v_b_1667_, 1);
lean_inc(v_b_1681_);
v___y_1669_ = v_b_1681_;
goto v___jp_1668_;
}
default: 
{
lean_inc(v_b_1667_);
v___y_1669_ = v_b_1667_;
goto v___jp_1668_;
}
}
v___jp_1668_:
{
lean_object* v___x_1670_; lean_object* v_c_1671_; lean_object* v___x_1672_; 
v___x_1670_ = lean_box(12);
v_c_1671_ = l_Lean_IR_FnBody_setBody(v_b_1667_, v___x_1670_);
v___x_1672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1672_, 0, v_c_1671_);
lean_ctor_set(v___x_1672_, 1, v___y_1669_);
return v___x_1672_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_body(lean_object* v_x_1682_){
_start:
{
if (lean_obj_tag(v_x_1682_) == 0)
{
lean_object* v_b_1683_; 
v_b_1683_ = lean_ctor_get(v_x_1682_, 1);
lean_inc(v_b_1683_);
return v_b_1683_;
}
else
{
lean_object* v_b_1684_; 
v_b_1684_ = lean_ctor_get(v_x_1682_, 0);
lean_inc(v_b_1684_);
return v_b_1684_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_body___boxed(lean_object* v_x_1685_){
_start:
{
lean_object* v_res_1686_; 
v_res_1686_ = l_Lean_IR_Alt_body(v_x_1685_);
lean_dec_ref(v_x_1685_);
return v_res_1686_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_setBody(lean_object* v_x_1687_, lean_object* v_x_1688_){
_start:
{
if (lean_obj_tag(v_x_1687_) == 0)
{
lean_object* v_info_1689_; lean_object* v___x_1691_; uint8_t v_isShared_1692_; uint8_t v_isSharedCheck_1696_; 
v_info_1689_ = lean_ctor_get(v_x_1687_, 0);
v_isSharedCheck_1696_ = !lean_is_exclusive(v_x_1687_);
if (v_isSharedCheck_1696_ == 0)
{
lean_object* v_unused_1697_; 
v_unused_1697_ = lean_ctor_get(v_x_1687_, 1);
lean_dec(v_unused_1697_);
v___x_1691_ = v_x_1687_;
v_isShared_1692_ = v_isSharedCheck_1696_;
goto v_resetjp_1690_;
}
else
{
lean_inc(v_info_1689_);
lean_dec(v_x_1687_);
v___x_1691_ = lean_box(0);
v_isShared_1692_ = v_isSharedCheck_1696_;
goto v_resetjp_1690_;
}
v_resetjp_1690_:
{
lean_object* v___x_1694_; 
if (v_isShared_1692_ == 0)
{
lean_ctor_set(v___x_1691_, 1, v_x_1688_);
v___x_1694_ = v___x_1691_;
goto v_reusejp_1693_;
}
else
{
lean_object* v_reuseFailAlloc_1695_; 
v_reuseFailAlloc_1695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1695_, 0, v_info_1689_);
lean_ctor_set(v_reuseFailAlloc_1695_, 1, v_x_1688_);
v___x_1694_ = v_reuseFailAlloc_1695_;
goto v_reusejp_1693_;
}
v_reusejp_1693_:
{
return v___x_1694_;
}
}
}
else
{
lean_object* v___x_1699_; uint8_t v_isShared_1700_; uint8_t v_isSharedCheck_1704_; 
v_isSharedCheck_1704_ = !lean_is_exclusive(v_x_1687_);
if (v_isSharedCheck_1704_ == 0)
{
lean_object* v_unused_1705_; 
v_unused_1705_ = lean_ctor_get(v_x_1687_, 0);
lean_dec(v_unused_1705_);
v___x_1699_ = v_x_1687_;
v_isShared_1700_ = v_isSharedCheck_1704_;
goto v_resetjp_1698_;
}
else
{
lean_dec(v_x_1687_);
v___x_1699_ = lean_box(0);
v_isShared_1700_ = v_isSharedCheck_1704_;
goto v_resetjp_1698_;
}
v_resetjp_1698_:
{
lean_object* v___x_1702_; 
if (v_isShared_1700_ == 0)
{
lean_ctor_set(v___x_1699_, 0, v_x_1688_);
v___x_1702_ = v___x_1699_;
goto v_reusejp_1701_;
}
else
{
lean_object* v_reuseFailAlloc_1703_; 
v_reuseFailAlloc_1703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1703_, 0, v_x_1688_);
v___x_1702_ = v_reuseFailAlloc_1703_;
goto v_reusejp_1701_;
}
v_reusejp_1701_:
{
return v___x_1702_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBody(lean_object* v_f_1706_, lean_object* v_x_1707_){
_start:
{
if (lean_obj_tag(v_x_1707_) == 0)
{
lean_object* v_info_1708_; lean_object* v_b_1709_; lean_object* v___x_1711_; uint8_t v_isShared_1712_; uint8_t v_isSharedCheck_1717_; 
v_info_1708_ = lean_ctor_get(v_x_1707_, 0);
v_b_1709_ = lean_ctor_get(v_x_1707_, 1);
v_isSharedCheck_1717_ = !lean_is_exclusive(v_x_1707_);
if (v_isSharedCheck_1717_ == 0)
{
v___x_1711_ = v_x_1707_;
v_isShared_1712_ = v_isSharedCheck_1717_;
goto v_resetjp_1710_;
}
else
{
lean_inc(v_b_1709_);
lean_inc(v_info_1708_);
lean_dec(v_x_1707_);
v___x_1711_ = lean_box(0);
v_isShared_1712_ = v_isSharedCheck_1717_;
goto v_resetjp_1710_;
}
v_resetjp_1710_:
{
lean_object* v___x_1713_; lean_object* v___x_1715_; 
v___x_1713_ = lean_apply_1(v_f_1706_, v_b_1709_);
if (v_isShared_1712_ == 0)
{
lean_ctor_set(v___x_1711_, 1, v___x_1713_);
v___x_1715_ = v___x_1711_;
goto v_reusejp_1714_;
}
else
{
lean_object* v_reuseFailAlloc_1716_; 
v_reuseFailAlloc_1716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1716_, 0, v_info_1708_);
lean_ctor_set(v_reuseFailAlloc_1716_, 1, v___x_1713_);
v___x_1715_ = v_reuseFailAlloc_1716_;
goto v_reusejp_1714_;
}
v_reusejp_1714_:
{
return v___x_1715_;
}
}
}
else
{
lean_object* v_b_1718_; lean_object* v___x_1720_; uint8_t v_isShared_1721_; uint8_t v_isSharedCheck_1726_; 
v_b_1718_ = lean_ctor_get(v_x_1707_, 0);
v_isSharedCheck_1726_ = !lean_is_exclusive(v_x_1707_);
if (v_isSharedCheck_1726_ == 0)
{
v___x_1720_ = v_x_1707_;
v_isShared_1721_ = v_isSharedCheck_1726_;
goto v_resetjp_1719_;
}
else
{
lean_inc(v_b_1718_);
lean_dec(v_x_1707_);
v___x_1720_ = lean_box(0);
v_isShared_1721_ = v_isSharedCheck_1726_;
goto v_resetjp_1719_;
}
v_resetjp_1719_:
{
lean_object* v___x_1722_; lean_object* v___x_1724_; 
v___x_1722_ = lean_apply_1(v_f_1706_, v_b_1718_);
if (v_isShared_1721_ == 0)
{
lean_ctor_set(v___x_1720_, 0, v___x_1722_);
v___x_1724_ = v___x_1720_;
goto v_reusejp_1723_;
}
else
{
lean_object* v_reuseFailAlloc_1725_; 
v_reuseFailAlloc_1725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1725_, 0, v___x_1722_);
v___x_1724_ = v_reuseFailAlloc_1725_;
goto v_reusejp_1723_;
}
v_reusejp_1723_:
{
return v___x_1724_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg___lam__0(lean_object* v_info_1727_, lean_object* v_b_1728_){
_start:
{
lean_object* v___x_1729_; 
v___x_1729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1729_, 0, v_info_1727_);
lean_ctor_set(v___x_1729_, 1, v_b_1728_);
return v___x_1729_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg___lam__1(lean_object* v_b_1730_){
_start:
{
lean_object* v___x_1731_; 
v___x_1731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1731_, 0, v_b_1730_);
return v___x_1731_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg(lean_object* v_inst_1733_, lean_object* v_f_1734_, lean_object* v_x_1735_){
_start:
{
lean_object* v_toApplicative_1736_; 
v_toApplicative_1736_ = lean_ctor_get(v_inst_1733_, 0);
lean_inc_ref(v_toApplicative_1736_);
lean_dec_ref(v_inst_1733_);
if (lean_obj_tag(v_x_1735_) == 0)
{
lean_object* v_toFunctor_1737_; lean_object* v_info_1738_; lean_object* v_b_1739_; lean_object* v_map_1740_; lean_object* v___f_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; 
v_toFunctor_1737_ = lean_ctor_get(v_toApplicative_1736_, 0);
lean_inc_ref(v_toFunctor_1737_);
lean_dec_ref(v_toApplicative_1736_);
v_info_1738_ = lean_ctor_get(v_x_1735_, 0);
lean_inc_ref(v_info_1738_);
v_b_1739_ = lean_ctor_get(v_x_1735_, 1);
lean_inc(v_b_1739_);
lean_dec_ref_known(v_x_1735_, 2);
v_map_1740_ = lean_ctor_get(v_toFunctor_1737_, 0);
lean_inc(v_map_1740_);
lean_dec_ref(v_toFunctor_1737_);
v___f_1741_ = lean_alloc_closure((void*)(l_Lean_IR_Alt_modifyBodyM___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1741_, 0, v_info_1738_);
v___x_1742_ = lean_apply_1(v_f_1734_, v_b_1739_);
v___x_1743_ = lean_apply_4(v_map_1740_, lean_box(0), lean_box(0), v___f_1741_, v___x_1742_);
return v___x_1743_;
}
else
{
lean_object* v_toFunctor_1744_; lean_object* v_b_1745_; lean_object* v_map_1746_; lean_object* v___f_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; 
v_toFunctor_1744_ = lean_ctor_get(v_toApplicative_1736_, 0);
lean_inc_ref(v_toFunctor_1744_);
lean_dec_ref(v_toApplicative_1736_);
v_b_1745_ = lean_ctor_get(v_x_1735_, 0);
lean_inc(v_b_1745_);
lean_dec_ref_known(v_x_1735_, 1);
v_map_1746_ = lean_ctor_get(v_toFunctor_1744_, 0);
lean_inc(v_map_1746_);
lean_dec_ref(v_toFunctor_1744_);
v___f_1747_ = ((lean_object*)(l_Lean_IR_Alt_modifyBodyM___redArg___closed__0));
v___x_1748_ = lean_apply_1(v_f_1734_, v_b_1745_);
v___x_1749_ = lean_apply_4(v_map_1746_, lean_box(0), lean_box(0), v___f_1747_, v___x_1748_);
return v___x_1749_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM(lean_object* v_m_1750_, lean_object* v_inst_1751_, lean_object* v_f_1752_, lean_object* v_x_1753_){
_start:
{
lean_object* v_toApplicative_1754_; 
v_toApplicative_1754_ = lean_ctor_get(v_inst_1751_, 0);
lean_inc_ref(v_toApplicative_1754_);
lean_dec_ref(v_inst_1751_);
if (lean_obj_tag(v_x_1753_) == 0)
{
lean_object* v_toFunctor_1755_; lean_object* v_info_1756_; lean_object* v_b_1757_; lean_object* v_map_1758_; lean_object* v___f_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; 
v_toFunctor_1755_ = lean_ctor_get(v_toApplicative_1754_, 0);
lean_inc_ref(v_toFunctor_1755_);
lean_dec_ref(v_toApplicative_1754_);
v_info_1756_ = lean_ctor_get(v_x_1753_, 0);
lean_inc_ref(v_info_1756_);
v_b_1757_ = lean_ctor_get(v_x_1753_, 1);
lean_inc(v_b_1757_);
lean_dec_ref_known(v_x_1753_, 2);
v_map_1758_ = lean_ctor_get(v_toFunctor_1755_, 0);
lean_inc(v_map_1758_);
lean_dec_ref(v_toFunctor_1755_);
v___f_1759_ = lean_alloc_closure((void*)(l_Lean_IR_Alt_modifyBodyM___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1759_, 0, v_info_1756_);
v___x_1760_ = lean_apply_1(v_f_1752_, v_b_1757_);
v___x_1761_ = lean_apply_4(v_map_1758_, lean_box(0), lean_box(0), v___f_1759_, v___x_1760_);
return v___x_1761_;
}
else
{
lean_object* v_toFunctor_1762_; lean_object* v_b_1763_; lean_object* v_map_1764_; lean_object* v___f_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; 
v_toFunctor_1762_ = lean_ctor_get(v_toApplicative_1754_, 0);
lean_inc_ref(v_toFunctor_1762_);
lean_dec_ref(v_toApplicative_1754_);
v_b_1763_ = lean_ctor_get(v_x_1753_, 0);
lean_inc(v_b_1763_);
lean_dec_ref_known(v_x_1753_, 1);
v_map_1764_ = lean_ctor_get(v_toFunctor_1762_, 0);
lean_inc(v_map_1764_);
lean_dec_ref(v_toFunctor_1762_);
v___f_1765_ = ((lean_object*)(l_Lean_IR_Alt_modifyBodyM___redArg___closed__0));
v___x_1766_ = lean_apply_1(v_f_1752_, v_b_1763_);
v___x_1767_ = lean_apply_4(v_map_1764_, lean_box(0), lean_box(0), v___f_1765_, v___x_1766_);
return v___x_1767_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Alt_isDefault(lean_object* v_x_1768_){
_start:
{
if (lean_obj_tag(v_x_1768_) == 0)
{
uint8_t v___x_1769_; 
v___x_1769_ = 0;
return v___x_1769_;
}
else
{
uint8_t v___x_1770_; 
v___x_1770_ = 1;
return v___x_1770_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_isDefault___boxed(lean_object* v_x_1771_){
_start:
{
uint8_t v_res_1772_; lean_object* v_r_1773_; 
v_res_1772_ = l_Lean_IR_Alt_isDefault(v_x_1771_);
lean_dec_ref(v_x_1771_);
v_r_1773_ = lean_box(v_res_1772_);
return v_r_1773_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_push(lean_object* v_bs_1774_, lean_object* v_b_1775_){
_start:
{
lean_object* v___x_1776_; lean_object* v_b_1777_; lean_object* v___x_1778_; 
v___x_1776_ = lean_box(12);
v_b_1777_ = l_Lean_IR_FnBody_setBody(v_b_1775_, v___x_1776_);
v___x_1778_ = lean_array_push(v_bs_1774_, v_b_1777_);
return v___x_1778_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_flattenAux(lean_object* v_b_1779_, lean_object* v_r_1780_){
_start:
{
lean_object* v___y_1782_; uint8_t v___x_1785_; 
v___x_1785_ = l_Lean_IR_FnBody_isTerminal(v_b_1779_);
if (v___x_1785_ == 0)
{
switch(lean_obj_tag(v_b_1779_))
{
case 0:
{
lean_object* v_b_1786_; 
v_b_1786_ = lean_ctor_get(v_b_1779_, 3);
lean_inc(v_b_1786_);
v___y_1782_ = v_b_1786_;
goto v___jp_1781_;
}
case 1:
{
lean_object* v_b_1787_; 
v_b_1787_ = lean_ctor_get(v_b_1779_, 3);
lean_inc(v_b_1787_);
v___y_1782_ = v_b_1787_;
goto v___jp_1781_;
}
case 2:
{
lean_object* v_b_1788_; 
v_b_1788_ = lean_ctor_get(v_b_1779_, 3);
lean_inc(v_b_1788_);
v___y_1782_ = v_b_1788_;
goto v___jp_1781_;
}
case 3:
{
lean_object* v_b_1789_; 
v_b_1789_ = lean_ctor_get(v_b_1779_, 2);
lean_inc(v_b_1789_);
v___y_1782_ = v_b_1789_;
goto v___jp_1781_;
}
case 4:
{
lean_object* v_b_1790_; 
v_b_1790_ = lean_ctor_get(v_b_1779_, 3);
lean_inc(v_b_1790_);
v___y_1782_ = v_b_1790_;
goto v___jp_1781_;
}
case 5:
{
lean_object* v_b_1791_; 
v_b_1791_ = lean_ctor_get(v_b_1779_, 5);
lean_inc(v_b_1791_);
v___y_1782_ = v_b_1791_;
goto v___jp_1781_;
}
case 6:
{
lean_object* v_b_1792_; 
v_b_1792_ = lean_ctor_get(v_b_1779_, 2);
lean_inc(v_b_1792_);
v___y_1782_ = v_b_1792_;
goto v___jp_1781_;
}
case 7:
{
lean_object* v_b_1793_; 
v_b_1793_ = lean_ctor_get(v_b_1779_, 2);
lean_inc(v_b_1793_);
v___y_1782_ = v_b_1793_;
goto v___jp_1781_;
}
case 8:
{
lean_object* v_b_1794_; 
v_b_1794_ = lean_ctor_get(v_b_1779_, 1);
lean_inc(v_b_1794_);
v___y_1782_ = v_b_1794_;
goto v___jp_1781_;
}
default: 
{
lean_inc(v_b_1779_);
v___y_1782_ = v_b_1779_;
goto v___jp_1781_;
}
}
}
else
{
lean_object* v___x_1795_; 
v___x_1795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1795_, 0, v_r_1780_);
lean_ctor_set(v___x_1795_, 1, v_b_1779_);
return v___x_1795_;
}
v___jp_1781_:
{
lean_object* v___x_1783_; 
v___x_1783_ = l_Lean_IR_push(v_r_1780_, v_b_1779_);
v_b_1779_ = v___y_1782_;
v_r_1780_ = v___x_1783_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_flatten(lean_object* v_b_1798_){
_start:
{
lean_object* v___x_1799_; lean_object* v___x_1800_; 
v___x_1799_ = ((lean_object*)(l_Lean_IR_FnBody_flatten___closed__0));
v___x_1800_ = l_Lean_IR_flattenAux(v_b_1798_, v___x_1799_);
return v___x_1800_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_reshapeAux_spec__0(lean_object* v___x_1801_, lean_object* v_msg_1802_){
_start:
{
lean_object* v___x_1803_; 
v___x_1803_ = lean_panic_fn_borrowed(v___x_1801_, v_msg_1802_);
return v___x_1803_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_reshapeAux_spec__0___boxed(lean_object* v___x_1804_, lean_object* v_msg_1805_){
_start:
{
lean_object* v_res_1806_; 
v_res_1806_ = l_panic___at___00Lean_IR_reshapeAux_spec__0(v___x_1804_, v_msg_1805_);
lean_dec_ref(v___x_1804_);
return v_res_1806_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_reshapeAux(lean_object* v_a_1811_, lean_object* v_i_1812_, lean_object* v_b_1813_){
_start:
{
lean_object* v___x_1814_; uint8_t v___x_1815_; 
v___x_1814_ = lean_unsigned_to_nat(0u);
v___x_1815_ = lean_nat_dec_eq(v_i_1812_, v___x_1814_);
if (v___x_1815_ == 0)
{
lean_object* v___x_1816_; lean_object* v_i_1817_; lean_object* v_fst_1819_; lean_object* v_snd_1820_; lean_object* v___x_1823_; lean_object* v___x_1824_; uint8_t v___x_1825_; 
v___x_1816_ = lean_unsigned_to_nat(1u);
v_i_1817_ = lean_nat_sub(v_i_1812_, v___x_1816_);
lean_dec(v_i_1812_);
v___x_1823_ = ((lean_object*)(l_Lean_IR_instInhabitedFnBody_default__1));
v___x_1824_ = lean_array_get_size(v_a_1811_);
v___x_1825_ = lean_nat_dec_lt(v_i_1817_, v___x_1824_);
if (v___x_1825_ == 0)
{
lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v_fst_1838_; lean_object* v_snd_1839_; 
v___x_1826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1826_, 0, v___x_1823_);
lean_ctor_set(v___x_1826_, 1, v_a_1811_);
v___x_1827_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__0));
v___x_1828_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__1));
v___x_1829_ = lean_unsigned_to_nat(463u);
v___x_1830_ = lean_unsigned_to_nat(4u);
v___x_1831_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__2));
v___x_1832_ = l_Nat_reprFast(v_i_1817_);
v___x_1833_ = lean_string_append(v___x_1831_, v___x_1832_);
lean_dec_ref(v___x_1832_);
v___x_1834_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__3));
v___x_1835_ = lean_string_append(v___x_1833_, v___x_1834_);
v___x_1836_ = l_mkPanicMessageWithDecl(v___x_1827_, v___x_1828_, v___x_1829_, v___x_1830_, v___x_1835_);
lean_dec_ref(v___x_1835_);
v___x_1837_ = lean_panic_fn_borrowed(v___x_1826_, v___x_1836_);
lean_dec_ref_known(v___x_1826_, 2);
v_fst_1838_ = lean_ctor_get(v___x_1837_, 0);
lean_inc(v_fst_1838_);
v_snd_1839_ = lean_ctor_get(v___x_1837_, 1);
lean_inc(v_snd_1839_);
lean_dec(v___x_1837_);
v_fst_1819_ = v_fst_1838_;
v_snd_1820_ = v_snd_1839_;
goto v___jp_1818_;
}
else
{
lean_object* v_e_1840_; lean_object* v_xs_x27_1841_; 
v_e_1840_ = lean_array_fget(v_a_1811_, v_i_1817_);
v_xs_x27_1841_ = lean_array_fset(v_a_1811_, v_i_1817_, v___x_1823_);
v_fst_1819_ = v_e_1840_;
v_snd_1820_ = v_xs_x27_1841_;
goto v___jp_1818_;
}
v___jp_1818_:
{
lean_object* v_b_1821_; 
v_b_1821_ = l_Lean_IR_FnBody_setBody(v_fst_1819_, v_b_1813_);
v_a_1811_ = v_snd_1820_;
v_i_1812_ = v_i_1817_;
v_b_1813_ = v_b_1821_;
goto _start;
}
}
else
{
lean_dec(v_i_1812_);
lean_dec_ref(v_a_1811_);
return v_b_1813_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_reshape(lean_object* v_bs_1842_, lean_object* v_term_1843_){
_start:
{
lean_object* v___x_1844_; lean_object* v___x_1845_; 
v___x_1844_ = lean_array_get_size(v_bs_1842_);
v___x_1845_ = l_Lean_IR_reshapeAux(v_bs_1842_, v___x_1844_, v_term_1843_);
return v___x_1845_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPs___lam__0(lean_object* v_f_1846_, lean_object* v_x_1847_){
_start:
{
if (lean_obj_tag(v_x_1847_) == 1)
{
lean_object* v_j_1848_; lean_object* v_xs_1849_; lean_object* v_v_1850_; lean_object* v_b_1851_; lean_object* v___x_1853_; uint8_t v_isShared_1854_; uint8_t v_isSharedCheck_1859_; 
v_j_1848_ = lean_ctor_get(v_x_1847_, 0);
v_xs_1849_ = lean_ctor_get(v_x_1847_, 1);
v_v_1850_ = lean_ctor_get(v_x_1847_, 2);
v_b_1851_ = lean_ctor_get(v_x_1847_, 3);
v_isSharedCheck_1859_ = !lean_is_exclusive(v_x_1847_);
if (v_isSharedCheck_1859_ == 0)
{
v___x_1853_ = v_x_1847_;
v_isShared_1854_ = v_isSharedCheck_1859_;
goto v_resetjp_1852_;
}
else
{
lean_inc(v_b_1851_);
lean_inc(v_v_1850_);
lean_inc(v_xs_1849_);
lean_inc(v_j_1848_);
lean_dec(v_x_1847_);
v___x_1853_ = lean_box(0);
v_isShared_1854_ = v_isSharedCheck_1859_;
goto v_resetjp_1852_;
}
v_resetjp_1852_:
{
lean_object* v___x_1855_; lean_object* v___x_1857_; 
v___x_1855_ = lean_apply_1(v_f_1846_, v_v_1850_);
if (v_isShared_1854_ == 0)
{
lean_ctor_set(v___x_1853_, 2, v___x_1855_);
v___x_1857_ = v___x_1853_;
goto v_reusejp_1856_;
}
else
{
lean_object* v_reuseFailAlloc_1858_; 
v_reuseFailAlloc_1858_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1858_, 0, v_j_1848_);
lean_ctor_set(v_reuseFailAlloc_1858_, 1, v_xs_1849_);
lean_ctor_set(v_reuseFailAlloc_1858_, 2, v___x_1855_);
lean_ctor_set(v_reuseFailAlloc_1858_, 3, v_b_1851_);
v___x_1857_ = v_reuseFailAlloc_1858_;
goto v_reusejp_1856_;
}
v_reusejp_1856_:
{
return v___x_1857_;
}
}
}
else
{
lean_dec_ref(v_f_1846_);
return v_x_1847_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPs(lean_object* v_bs_1879_, lean_object* v_f_1880_){
_start:
{
lean_object* v___f_1881_; lean_object* v___x_1882_; size_t v_sz_1883_; size_t v___x_1884_; lean_object* v___x_1885_; 
v___f_1881_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPs___lam__0), 2, 1);
lean_closure_set(v___f_1881_, 0, v_f_1880_);
v___x_1882_ = ((lean_object*)(l_Lean_IR_modifyJPs___closed__9));
v_sz_1883_ = lean_array_size(v_bs_1879_);
v___x_1884_ = ((size_t)0ULL);
v___x_1885_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1882_, v___f_1881_, v_sz_1883_, v___x_1884_, v_bs_1879_);
return v___x_1885_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg___lam__0(lean_object* v_j_1886_, lean_object* v_xs_1887_, lean_object* v_b_1888_, lean_object* v_toPure_1889_, lean_object* v_____do__lift_1890_){
_start:
{
lean_object* v___x_1891_; lean_object* v___x_1892_; 
v___x_1891_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1891_, 0, v_j_1886_);
lean_ctor_set(v___x_1891_, 1, v_xs_1887_);
lean_ctor_set(v___x_1891_, 2, v_____do__lift_1890_);
lean_ctor_set(v___x_1891_, 3, v_b_1888_);
v___x_1892_ = lean_apply_2(v_toPure_1889_, lean_box(0), v___x_1891_);
return v___x_1892_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg___lam__1(lean_object* v_toPure_1893_, lean_object* v_f_1894_, lean_object* v_toBind_1895_, lean_object* v_b_1896_){
_start:
{
if (lean_obj_tag(v_b_1896_) == 1)
{
lean_object* v_j_1897_; lean_object* v_xs_1898_; lean_object* v_v_1899_; lean_object* v_b_1900_; lean_object* v___f_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; 
v_j_1897_ = lean_ctor_get(v_b_1896_, 0);
lean_inc(v_j_1897_);
v_xs_1898_ = lean_ctor_get(v_b_1896_, 1);
lean_inc_ref(v_xs_1898_);
v_v_1899_ = lean_ctor_get(v_b_1896_, 2);
lean_inc(v_v_1899_);
v_b_1900_ = lean_ctor_get(v_b_1896_, 3);
lean_inc(v_b_1900_);
lean_dec_ref_known(v_b_1896_, 4);
v___f_1901_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPsM___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1901_, 0, v_j_1897_);
lean_closure_set(v___f_1901_, 1, v_xs_1898_);
lean_closure_set(v___f_1901_, 2, v_b_1900_);
lean_closure_set(v___f_1901_, 3, v_toPure_1893_);
v___x_1902_ = lean_apply_1(v_f_1894_, v_v_1899_);
v___x_1903_ = lean_apply_4(v_toBind_1895_, lean_box(0), lean_box(0), v___x_1902_, v___f_1901_);
return v___x_1903_;
}
else
{
lean_object* v___x_1904_; 
lean_dec(v_toBind_1895_);
lean_dec(v_f_1894_);
v___x_1904_ = lean_apply_2(v_toPure_1893_, lean_box(0), v_b_1896_);
return v___x_1904_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg(lean_object* v_inst_1905_, lean_object* v_bs_1906_, lean_object* v_f_1907_){
_start:
{
lean_object* v_toApplicative_1908_; lean_object* v_toBind_1909_; lean_object* v_toPure_1910_; lean_object* v___f_1911_; size_t v_sz_1912_; size_t v___x_1913_; lean_object* v___x_1914_; 
v_toApplicative_1908_ = lean_ctor_get(v_inst_1905_, 0);
v_toBind_1909_ = lean_ctor_get(v_inst_1905_, 1);
v_toPure_1910_ = lean_ctor_get(v_toApplicative_1908_, 1);
lean_inc(v_toBind_1909_);
lean_inc(v_toPure_1910_);
v___f_1911_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPsM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1911_, 0, v_toPure_1910_);
lean_closure_set(v___f_1911_, 1, v_f_1907_);
lean_closure_set(v___f_1911_, 2, v_toBind_1909_);
v_sz_1912_ = lean_array_size(v_bs_1906_);
v___x_1913_ = ((size_t)0ULL);
v___x_1914_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1905_, v___f_1911_, v_sz_1912_, v___x_1913_, v_bs_1906_);
return v___x_1914_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM(lean_object* v_m_1915_, lean_object* v_inst_1916_, lean_object* v_bs_1917_, lean_object* v_f_1918_){
_start:
{
lean_object* v_toApplicative_1919_; lean_object* v_toBind_1920_; lean_object* v_toPure_1921_; lean_object* v___f_1922_; size_t v_sz_1923_; size_t v___x_1924_; lean_object* v___x_1925_; 
v_toApplicative_1919_ = lean_ctor_get(v_inst_1916_, 0);
v_toBind_1920_ = lean_ctor_get(v_inst_1916_, 1);
v_toPure_1921_ = lean_ctor_get(v_toApplicative_1919_, 1);
lean_inc(v_toBind_1920_);
lean_inc(v_toPure_1921_);
v___f_1922_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPsM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1922_, 0, v_toPure_1921_);
lean_closure_set(v___f_1922_, 1, v_f_1918_);
lean_closure_set(v___f_1922_, 2, v_toBind_1920_);
v_sz_1923_ = lean_array_size(v_bs_1917_);
v___x_1924_ = ((size_t)0ULL);
v___x_1925_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1916_, v___f_1922_, v_sz_1923_, v___x_1924_, v_bs_1917_);
return v___x_1925_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorIdx___impl(lean_object* v_x_1926_){
_start:
{
lean_object* v___x_1927_; 
v___x_1927_ = lean_obj_tag_nat(v_x_1926_);
return v___x_1927_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorIdx___impl___boxed(lean_object* v_x_1928_){
_start:
{
lean_object* v_res_1929_; 
v_res_1929_ = l_Lean_IR_Decl_ctorIdx___impl(v_x_1928_);
lean_dec_ref(v_x_1928_);
return v_res_1929_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim___redArg(lean_object* v_t_1930_, lean_object* v_k_1931_){
_start:
{
if (lean_obj_tag(v_t_1930_) == 0)
{
lean_object* v_f_1932_; lean_object* v_xs_1933_; lean_object* v_type_1934_; lean_object* v_body_1935_; lean_object* v_info_1936_; lean_object* v___x_1937_; 
v_f_1932_ = lean_ctor_get(v_t_1930_, 0);
lean_inc(v_f_1932_);
v_xs_1933_ = lean_ctor_get(v_t_1930_, 1);
lean_inc_ref(v_xs_1933_);
v_type_1934_ = lean_ctor_get(v_t_1930_, 2);
lean_inc(v_type_1934_);
v_body_1935_ = lean_ctor_get(v_t_1930_, 3);
lean_inc(v_body_1935_);
v_info_1936_ = lean_ctor_get(v_t_1930_, 4);
lean_inc_ref(v_info_1936_);
lean_dec_ref_known(v_t_1930_, 5);
v___x_1937_ = lean_apply_5(v_k_1931_, v_f_1932_, v_xs_1933_, v_type_1934_, v_body_1935_, v_info_1936_);
return v___x_1937_;
}
else
{
lean_object* v_f_1938_; lean_object* v_xs_1939_; lean_object* v_type_1940_; lean_object* v_ext_1941_; lean_object* v___x_1942_; 
v_f_1938_ = lean_ctor_get(v_t_1930_, 0);
lean_inc(v_f_1938_);
v_xs_1939_ = lean_ctor_get(v_t_1930_, 1);
lean_inc_ref(v_xs_1939_);
v_type_1940_ = lean_ctor_get(v_t_1930_, 2);
lean_inc(v_type_1940_);
v_ext_1941_ = lean_ctor_get(v_t_1930_, 3);
lean_inc(v_ext_1941_);
lean_dec_ref_known(v_t_1930_, 4);
v___x_1942_ = lean_apply_4(v_k_1931_, v_f_1938_, v_xs_1939_, v_type_1940_, v_ext_1941_);
return v___x_1942_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim(lean_object* v_motive_1943_, lean_object* v_ctorIdx_1944_, lean_object* v_t_1945_, lean_object* v_h_1946_, lean_object* v_k_1947_){
_start:
{
lean_object* v___x_1948_; 
v___x_1948_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1945_, v_k_1947_);
return v___x_1948_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim___boxed(lean_object* v_motive_1949_, lean_object* v_ctorIdx_1950_, lean_object* v_t_1951_, lean_object* v_h_1952_, lean_object* v_k_1953_){
_start:
{
lean_object* v_res_1954_; 
v_res_1954_ = l_Lean_IR_Decl_ctorElim(v_motive_1949_, v_ctorIdx_1950_, v_t_1951_, v_h_1952_, v_k_1953_);
lean_dec(v_ctorIdx_1950_);
return v_res_1954_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_fdecl_elim___redArg(lean_object* v_t_1955_, lean_object* v_fdecl_1956_){
_start:
{
lean_object* v___x_1957_; 
v___x_1957_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1955_, v_fdecl_1956_);
return v___x_1957_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_fdecl_elim(lean_object* v_motive_1958_, lean_object* v_t_1959_, lean_object* v_h_1960_, lean_object* v_fdecl_1961_){
_start:
{
lean_object* v___x_1962_; 
v___x_1962_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1959_, v_fdecl_1961_);
return v___x_1962_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_extern_elim___redArg(lean_object* v_t_1963_, lean_object* v_extern_1964_){
_start:
{
lean_object* v___x_1965_; 
v___x_1965_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1963_, v_extern_1964_);
return v___x_1965_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_extern_elim(lean_object* v_motive_1966_, lean_object* v_t_1967_, lean_object* v_h_1968_, lean_object* v_extern_1969_){
_start:
{
lean_object* v___x_1970_; 
v___x_1970_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1967_, v_extern_1969_);
return v___x_1970_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_name(lean_object* v_x_1980_){
_start:
{
lean_object* v_f_1981_; 
v_f_1981_ = lean_ctor_get(v_x_1980_, 0);
lean_inc(v_f_1981_);
return v_f_1981_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_name___boxed(lean_object* v_x_1982_){
_start:
{
lean_object* v_res_1983_; 
v_res_1983_ = l_Lean_IR_Decl_name(v_x_1982_);
lean_dec_ref(v_x_1982_);
return v_res_1983_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_params(lean_object* v_x_1984_){
_start:
{
lean_object* v_xs_1985_; 
v_xs_1985_ = lean_ctor_get(v_x_1984_, 1);
lean_inc_ref(v_xs_1985_);
return v_xs_1985_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_params___boxed(lean_object* v_x_1986_){
_start:
{
lean_object* v_res_1987_; 
v_res_1987_ = l_Lean_IR_Decl_params(v_x_1986_);
lean_dec_ref(v_x_1986_);
return v_res_1987_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_resultType(lean_object* v_x_1988_){
_start:
{
lean_object* v_type_1989_; 
v_type_1989_ = lean_ctor_get(v_x_1988_, 2);
lean_inc(v_type_1989_);
return v_type_1989_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_resultType___boxed(lean_object* v_x_1990_){
_start:
{
lean_object* v_res_1991_; 
v_res_1991_ = l_Lean_IR_Decl_resultType(v_x_1990_);
lean_dec_ref(v_x_1990_);
return v_res_1991_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Decl_isExtern(lean_object* v_x_1992_){
_start:
{
if (lean_obj_tag(v_x_1992_) == 0)
{
uint8_t v___x_1993_; 
v___x_1993_ = 0;
return v___x_1993_;
}
else
{
uint8_t v___x_1994_; 
v___x_1994_ = 1;
return v___x_1994_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_isExtern___boxed(lean_object* v_x_1995_){
_start:
{
uint8_t v_res_1996_; lean_object* v_r_1997_; 
v_res_1996_ = l_Lean_IR_Decl_isExtern(v_x_1995_);
lean_dec_ref(v_x_1995_);
v_r_1997_ = lean_box(v_res_1996_);
return v_r_1997_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_getInfo(lean_object* v_x_2001_){
_start:
{
if (lean_obj_tag(v_x_2001_) == 0)
{
lean_object* v_info_2002_; 
v_info_2002_ = lean_ctor_get(v_x_2001_, 4);
lean_inc_ref(v_info_2002_);
return v_info_2002_;
}
else
{
lean_object* v___x_2003_; 
v___x_2003_ = ((lean_object*)(l_Lean_IR_Decl_getInfo___closed__0));
return v___x_2003_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_getInfo___boxed(lean_object* v_x_2004_){
_start:
{
lean_object* v_res_2005_; 
v_res_2005_ = l_Lean_IR_Decl_getInfo(v_x_2004_);
lean_dec_ref(v_x_2004_);
return v_res_2005_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_Decl_updateBody_x21_spec__0(lean_object* v_msg_2006_){
_start:
{
lean_object* v___x_2007_; lean_object* v___x_2008_; 
v___x_2007_ = ((lean_object*)(l_Lean_IR_instInhabitedDecl_default));
v___x_2008_ = lean_panic_fn_borrowed(v___x_2007_, v_msg_2006_);
return v___x_2008_;
}
}
static lean_object* _init_l_Lean_IR_Decl_updateBody_x21___closed__3(void){
_start:
{
lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; 
v___x_2012_ = ((lean_object*)(l_Lean_IR_Decl_updateBody_x21___closed__2));
v___x_2013_ = lean_unsigned_to_nat(9u);
v___x_2014_ = lean_unsigned_to_nat(385u);
v___x_2015_ = ((lean_object*)(l_Lean_IR_Decl_updateBody_x21___closed__1));
v___x_2016_ = ((lean_object*)(l_Lean_IR_Decl_updateBody_x21___closed__0));
v___x_2017_ = l_mkPanicMessageWithDecl(v___x_2016_, v___x_2015_, v___x_2014_, v___x_2013_, v___x_2012_);
return v___x_2017_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_updateBody_x21(lean_object* v_d_2018_, lean_object* v_bNew_2019_){
_start:
{
if (lean_obj_tag(v_d_2018_) == 0)
{
lean_object* v_f_2020_; lean_object* v_xs_2021_; lean_object* v_type_2022_; lean_object* v_info_2023_; lean_object* v___x_2025_; uint8_t v_isShared_2026_; uint8_t v_isSharedCheck_2030_; 
v_f_2020_ = lean_ctor_get(v_d_2018_, 0);
v_xs_2021_ = lean_ctor_get(v_d_2018_, 1);
v_type_2022_ = lean_ctor_get(v_d_2018_, 2);
v_info_2023_ = lean_ctor_get(v_d_2018_, 4);
v_isSharedCheck_2030_ = !lean_is_exclusive(v_d_2018_);
if (v_isSharedCheck_2030_ == 0)
{
lean_object* v_unused_2031_; 
v_unused_2031_ = lean_ctor_get(v_d_2018_, 3);
lean_dec(v_unused_2031_);
v___x_2025_ = v_d_2018_;
v_isShared_2026_ = v_isSharedCheck_2030_;
goto v_resetjp_2024_;
}
else
{
lean_inc(v_info_2023_);
lean_inc(v_type_2022_);
lean_inc(v_xs_2021_);
lean_inc(v_f_2020_);
lean_dec(v_d_2018_);
v___x_2025_ = lean_box(0);
v_isShared_2026_ = v_isSharedCheck_2030_;
goto v_resetjp_2024_;
}
v_resetjp_2024_:
{
lean_object* v___x_2028_; 
if (v_isShared_2026_ == 0)
{
lean_ctor_set(v___x_2025_, 3, v_bNew_2019_);
v___x_2028_ = v___x_2025_;
goto v_reusejp_2027_;
}
else
{
lean_object* v_reuseFailAlloc_2029_; 
v_reuseFailAlloc_2029_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2029_, 0, v_f_2020_);
lean_ctor_set(v_reuseFailAlloc_2029_, 1, v_xs_2021_);
lean_ctor_set(v_reuseFailAlloc_2029_, 2, v_type_2022_);
lean_ctor_set(v_reuseFailAlloc_2029_, 3, v_bNew_2019_);
lean_ctor_set(v_reuseFailAlloc_2029_, 4, v_info_2023_);
v___x_2028_ = v_reuseFailAlloc_2029_;
goto v_reusejp_2027_;
}
v_reusejp_2027_:
{
return v___x_2028_;
}
}
}
else
{
lean_object* v___x_2032_; lean_object* v___x_2033_; 
lean_dec_ref_known(v_d_2018_, 4);
lean_dec(v_bNew_2019_);
v___x_2032_ = lean_obj_once(&l_Lean_IR_Decl_updateBody_x21___closed__3, &l_Lean_IR_Decl_updateBody_x21___closed__3_once, _init_l_Lean_IR_Decl_updateBody_x21___closed__3);
v___x_2033_ = l_panic___at___00Lean_IR_Decl_updateBody_x21_spec__0(v___x_2032_);
return v___x_2033_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkDummyExternDecl(lean_object* v_f_2034_, lean_object* v_xs_2035_, lean_object* v_ty_2036_){
_start:
{
lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; 
v___x_2037_ = lean_box(12);
v___x_2038_ = ((lean_object*)(l_Lean_IR_Decl_getInfo___closed__0));
v___x_2039_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2039_, 0, v_f_2034_);
lean_ctor_set(v___x_2039_, 1, v_xs_2035_);
lean_ctor_set(v___x_2039_, 2, v_ty_2036_);
lean_ctor_set(v___x_2039_, 3, v___x_2037_);
lean_ctor_set(v___x_2039_, 4, v___x_2038_);
return v___x_2039_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(lean_object* v_k_2040_, lean_object* v_v_2041_, lean_object* v_t_2042_){
_start:
{
if (lean_obj_tag(v_t_2042_) == 0)
{
lean_object* v_size_2043_; lean_object* v_k_2044_; lean_object* v_v_2045_; lean_object* v_l_2046_; lean_object* v_r_2047_; lean_object* v___x_2049_; uint8_t v_isShared_2050_; uint8_t v_isSharedCheck_2328_; 
v_size_2043_ = lean_ctor_get(v_t_2042_, 0);
v_k_2044_ = lean_ctor_get(v_t_2042_, 1);
v_v_2045_ = lean_ctor_get(v_t_2042_, 2);
v_l_2046_ = lean_ctor_get(v_t_2042_, 3);
v_r_2047_ = lean_ctor_get(v_t_2042_, 4);
v_isSharedCheck_2328_ = !lean_is_exclusive(v_t_2042_);
if (v_isSharedCheck_2328_ == 0)
{
v___x_2049_ = v_t_2042_;
v_isShared_2050_ = v_isSharedCheck_2328_;
goto v_resetjp_2048_;
}
else
{
lean_inc(v_r_2047_);
lean_inc(v_l_2046_);
lean_inc(v_v_2045_);
lean_inc(v_k_2044_);
lean_inc(v_size_2043_);
lean_dec(v_t_2042_);
v___x_2049_ = lean_box(0);
v_isShared_2050_ = v_isSharedCheck_2328_;
goto v_resetjp_2048_;
}
v_resetjp_2048_:
{
uint8_t v___x_2051_; 
v___x_2051_ = lean_nat_dec_lt(v_k_2040_, v_k_2044_);
if (v___x_2051_ == 0)
{
uint8_t v___x_2052_; 
v___x_2052_ = lean_nat_dec_eq(v_k_2040_, v_k_2044_);
if (v___x_2052_ == 0)
{
lean_object* v_impl_2053_; lean_object* v___x_2054_; 
lean_dec(v_size_2043_);
v_impl_2053_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_k_2040_, v_v_2041_, v_r_2047_);
v___x_2054_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_2046_) == 0)
{
lean_object* v_size_2055_; lean_object* v_size_2056_; lean_object* v_k_2057_; lean_object* v_v_2058_; lean_object* v_l_2059_; lean_object* v_r_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; uint8_t v___x_2063_; 
v_size_2055_ = lean_ctor_get(v_l_2046_, 0);
v_size_2056_ = lean_ctor_get(v_impl_2053_, 0);
v_k_2057_ = lean_ctor_get(v_impl_2053_, 1);
v_v_2058_ = lean_ctor_get(v_impl_2053_, 2);
v_l_2059_ = lean_ctor_get(v_impl_2053_, 3);
lean_inc(v_l_2059_);
v_r_2060_ = lean_ctor_get(v_impl_2053_, 4);
v___x_2061_ = lean_unsigned_to_nat(3u);
v___x_2062_ = lean_nat_mul(v___x_2061_, v_size_2055_);
v___x_2063_ = lean_nat_dec_lt(v___x_2062_, v_size_2056_);
lean_dec(v___x_2062_);
if (v___x_2063_ == 0)
{
lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2067_; 
lean_dec(v_l_2059_);
v___x_2064_ = lean_nat_add(v___x_2054_, v_size_2055_);
v___x_2065_ = lean_nat_add(v___x_2064_, v_size_2056_);
lean_dec(v___x_2064_);
if (v_isShared_2050_ == 0)
{
lean_ctor_set(v___x_2049_, 4, v_impl_2053_);
lean_ctor_set(v___x_2049_, 0, v___x_2065_);
v___x_2067_ = v___x_2049_;
goto v_reusejp_2066_;
}
else
{
lean_object* v_reuseFailAlloc_2068_; 
v_reuseFailAlloc_2068_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2068_, 0, v___x_2065_);
lean_ctor_set(v_reuseFailAlloc_2068_, 1, v_k_2044_);
lean_ctor_set(v_reuseFailAlloc_2068_, 2, v_v_2045_);
lean_ctor_set(v_reuseFailAlloc_2068_, 3, v_l_2046_);
lean_ctor_set(v_reuseFailAlloc_2068_, 4, v_impl_2053_);
v___x_2067_ = v_reuseFailAlloc_2068_;
goto v_reusejp_2066_;
}
v_reusejp_2066_:
{
return v___x_2067_;
}
}
else
{
lean_object* v___x_2070_; uint8_t v_isShared_2071_; uint8_t v_isSharedCheck_2132_; 
lean_inc(v_r_2060_);
lean_inc(v_v_2058_);
lean_inc(v_k_2057_);
lean_inc(v_size_2056_);
v_isSharedCheck_2132_ = !lean_is_exclusive(v_impl_2053_);
if (v_isSharedCheck_2132_ == 0)
{
lean_object* v_unused_2133_; lean_object* v_unused_2134_; lean_object* v_unused_2135_; lean_object* v_unused_2136_; lean_object* v_unused_2137_; 
v_unused_2133_ = lean_ctor_get(v_impl_2053_, 4);
lean_dec(v_unused_2133_);
v_unused_2134_ = lean_ctor_get(v_impl_2053_, 3);
lean_dec(v_unused_2134_);
v_unused_2135_ = lean_ctor_get(v_impl_2053_, 2);
lean_dec(v_unused_2135_);
v_unused_2136_ = lean_ctor_get(v_impl_2053_, 1);
lean_dec(v_unused_2136_);
v_unused_2137_ = lean_ctor_get(v_impl_2053_, 0);
lean_dec(v_unused_2137_);
v___x_2070_ = v_impl_2053_;
v_isShared_2071_ = v_isSharedCheck_2132_;
goto v_resetjp_2069_;
}
else
{
lean_dec(v_impl_2053_);
v___x_2070_ = lean_box(0);
v_isShared_2071_ = v_isSharedCheck_2132_;
goto v_resetjp_2069_;
}
v_resetjp_2069_:
{
lean_object* v_size_2072_; lean_object* v_k_2073_; lean_object* v_v_2074_; lean_object* v_l_2075_; lean_object* v_r_2076_; lean_object* v_size_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; uint8_t v___x_2080_; 
v_size_2072_ = lean_ctor_get(v_l_2059_, 0);
v_k_2073_ = lean_ctor_get(v_l_2059_, 1);
v_v_2074_ = lean_ctor_get(v_l_2059_, 2);
v_l_2075_ = lean_ctor_get(v_l_2059_, 3);
v_r_2076_ = lean_ctor_get(v_l_2059_, 4);
v_size_2077_ = lean_ctor_get(v_r_2060_, 0);
v___x_2078_ = lean_unsigned_to_nat(2u);
v___x_2079_ = lean_nat_mul(v___x_2078_, v_size_2077_);
v___x_2080_ = lean_nat_dec_lt(v_size_2072_, v___x_2079_);
lean_dec(v___x_2079_);
if (v___x_2080_ == 0)
{
lean_object* v___x_2082_; uint8_t v_isShared_2083_; uint8_t v_isSharedCheck_2108_; 
lean_inc(v_r_2076_);
lean_inc(v_l_2075_);
lean_inc(v_v_2074_);
lean_inc(v_k_2073_);
v_isSharedCheck_2108_ = !lean_is_exclusive(v_l_2059_);
if (v_isSharedCheck_2108_ == 0)
{
lean_object* v_unused_2109_; lean_object* v_unused_2110_; lean_object* v_unused_2111_; lean_object* v_unused_2112_; lean_object* v_unused_2113_; 
v_unused_2109_ = lean_ctor_get(v_l_2059_, 4);
lean_dec(v_unused_2109_);
v_unused_2110_ = lean_ctor_get(v_l_2059_, 3);
lean_dec(v_unused_2110_);
v_unused_2111_ = lean_ctor_get(v_l_2059_, 2);
lean_dec(v_unused_2111_);
v_unused_2112_ = lean_ctor_get(v_l_2059_, 1);
lean_dec(v_unused_2112_);
v_unused_2113_ = lean_ctor_get(v_l_2059_, 0);
lean_dec(v_unused_2113_);
v___x_2082_ = v_l_2059_;
v_isShared_2083_ = v_isSharedCheck_2108_;
goto v_resetjp_2081_;
}
else
{
lean_dec(v_l_2059_);
v___x_2082_ = lean_box(0);
v_isShared_2083_ = v_isSharedCheck_2108_;
goto v_resetjp_2081_;
}
v_resetjp_2081_:
{
lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___y_2087_; lean_object* v___y_2088_; lean_object* v___y_2089_; lean_object* v___y_2098_; 
v___x_2084_ = lean_nat_add(v___x_2054_, v_size_2055_);
v___x_2085_ = lean_nat_add(v___x_2084_, v_size_2056_);
lean_dec(v_size_2056_);
if (lean_obj_tag(v_l_2075_) == 0)
{
lean_object* v_size_2106_; 
v_size_2106_ = lean_ctor_get(v_l_2075_, 0);
lean_inc(v_size_2106_);
v___y_2098_ = v_size_2106_;
goto v___jp_2097_;
}
else
{
lean_object* v___x_2107_; 
v___x_2107_ = lean_unsigned_to_nat(0u);
v___y_2098_ = v___x_2107_;
goto v___jp_2097_;
}
v___jp_2086_:
{
lean_object* v___x_2090_; lean_object* v___x_2092_; 
v___x_2090_ = lean_nat_add(v___y_2087_, v___y_2089_);
lean_dec(v___y_2089_);
lean_dec(v___y_2087_);
if (v_isShared_2083_ == 0)
{
lean_ctor_set(v___x_2082_, 4, v_r_2060_);
lean_ctor_set(v___x_2082_, 3, v_r_2076_);
lean_ctor_set(v___x_2082_, 2, v_v_2058_);
lean_ctor_set(v___x_2082_, 1, v_k_2057_);
lean_ctor_set(v___x_2082_, 0, v___x_2090_);
v___x_2092_ = v___x_2082_;
goto v_reusejp_2091_;
}
else
{
lean_object* v_reuseFailAlloc_2096_; 
v_reuseFailAlloc_2096_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2096_, 0, v___x_2090_);
lean_ctor_set(v_reuseFailAlloc_2096_, 1, v_k_2057_);
lean_ctor_set(v_reuseFailAlloc_2096_, 2, v_v_2058_);
lean_ctor_set(v_reuseFailAlloc_2096_, 3, v_r_2076_);
lean_ctor_set(v_reuseFailAlloc_2096_, 4, v_r_2060_);
v___x_2092_ = v_reuseFailAlloc_2096_;
goto v_reusejp_2091_;
}
v_reusejp_2091_:
{
lean_object* v___x_2094_; 
if (v_isShared_2071_ == 0)
{
lean_ctor_set(v___x_2070_, 4, v___x_2092_);
lean_ctor_set(v___x_2070_, 3, v___y_2088_);
lean_ctor_set(v___x_2070_, 2, v_v_2074_);
lean_ctor_set(v___x_2070_, 1, v_k_2073_);
lean_ctor_set(v___x_2070_, 0, v___x_2085_);
v___x_2094_ = v___x_2070_;
goto v_reusejp_2093_;
}
else
{
lean_object* v_reuseFailAlloc_2095_; 
v_reuseFailAlloc_2095_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2095_, 0, v___x_2085_);
lean_ctor_set(v_reuseFailAlloc_2095_, 1, v_k_2073_);
lean_ctor_set(v_reuseFailAlloc_2095_, 2, v_v_2074_);
lean_ctor_set(v_reuseFailAlloc_2095_, 3, v___y_2088_);
lean_ctor_set(v_reuseFailAlloc_2095_, 4, v___x_2092_);
v___x_2094_ = v_reuseFailAlloc_2095_;
goto v_reusejp_2093_;
}
v_reusejp_2093_:
{
return v___x_2094_;
}
}
}
v___jp_2097_:
{
lean_object* v___x_2099_; lean_object* v___x_2101_; 
v___x_2099_ = lean_nat_add(v___x_2084_, v___y_2098_);
lean_dec(v___y_2098_);
lean_dec(v___x_2084_);
if (v_isShared_2050_ == 0)
{
lean_ctor_set(v___x_2049_, 4, v_l_2075_);
lean_ctor_set(v___x_2049_, 0, v___x_2099_);
v___x_2101_ = v___x_2049_;
goto v_reusejp_2100_;
}
else
{
lean_object* v_reuseFailAlloc_2105_; 
v_reuseFailAlloc_2105_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2105_, 0, v___x_2099_);
lean_ctor_set(v_reuseFailAlloc_2105_, 1, v_k_2044_);
lean_ctor_set(v_reuseFailAlloc_2105_, 2, v_v_2045_);
lean_ctor_set(v_reuseFailAlloc_2105_, 3, v_l_2046_);
lean_ctor_set(v_reuseFailAlloc_2105_, 4, v_l_2075_);
v___x_2101_ = v_reuseFailAlloc_2105_;
goto v_reusejp_2100_;
}
v_reusejp_2100_:
{
lean_object* v___x_2102_; 
v___x_2102_ = lean_nat_add(v___x_2054_, v_size_2077_);
if (lean_obj_tag(v_r_2076_) == 0)
{
lean_object* v_size_2103_; 
v_size_2103_ = lean_ctor_get(v_r_2076_, 0);
lean_inc(v_size_2103_);
v___y_2087_ = v___x_2102_;
v___y_2088_ = v___x_2101_;
v___y_2089_ = v_size_2103_;
goto v___jp_2086_;
}
else
{
lean_object* v___x_2104_; 
v___x_2104_ = lean_unsigned_to_nat(0u);
v___y_2087_ = v___x_2102_;
v___y_2088_ = v___x_2101_;
v___y_2089_ = v___x_2104_;
goto v___jp_2086_;
}
}
}
}
}
else
{
lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2118_; 
lean_del_object(v___x_2049_);
v___x_2114_ = lean_nat_add(v___x_2054_, v_size_2055_);
v___x_2115_ = lean_nat_add(v___x_2114_, v_size_2056_);
lean_dec(v_size_2056_);
v___x_2116_ = lean_nat_add(v___x_2114_, v_size_2072_);
lean_dec(v___x_2114_);
lean_inc_ref(v_l_2046_);
if (v_isShared_2071_ == 0)
{
lean_ctor_set(v___x_2070_, 4, v_l_2059_);
lean_ctor_set(v___x_2070_, 3, v_l_2046_);
lean_ctor_set(v___x_2070_, 2, v_v_2045_);
lean_ctor_set(v___x_2070_, 1, v_k_2044_);
lean_ctor_set(v___x_2070_, 0, v___x_2116_);
v___x_2118_ = v___x_2070_;
goto v_reusejp_2117_;
}
else
{
lean_object* v_reuseFailAlloc_2131_; 
v_reuseFailAlloc_2131_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2131_, 0, v___x_2116_);
lean_ctor_set(v_reuseFailAlloc_2131_, 1, v_k_2044_);
lean_ctor_set(v_reuseFailAlloc_2131_, 2, v_v_2045_);
lean_ctor_set(v_reuseFailAlloc_2131_, 3, v_l_2046_);
lean_ctor_set(v_reuseFailAlloc_2131_, 4, v_l_2059_);
v___x_2118_ = v_reuseFailAlloc_2131_;
goto v_reusejp_2117_;
}
v_reusejp_2117_:
{
lean_object* v___x_2120_; uint8_t v_isShared_2121_; uint8_t v_isSharedCheck_2125_; 
v_isSharedCheck_2125_ = !lean_is_exclusive(v_l_2046_);
if (v_isSharedCheck_2125_ == 0)
{
lean_object* v_unused_2126_; lean_object* v_unused_2127_; lean_object* v_unused_2128_; lean_object* v_unused_2129_; lean_object* v_unused_2130_; 
v_unused_2126_ = lean_ctor_get(v_l_2046_, 4);
lean_dec(v_unused_2126_);
v_unused_2127_ = lean_ctor_get(v_l_2046_, 3);
lean_dec(v_unused_2127_);
v_unused_2128_ = lean_ctor_get(v_l_2046_, 2);
lean_dec(v_unused_2128_);
v_unused_2129_ = lean_ctor_get(v_l_2046_, 1);
lean_dec(v_unused_2129_);
v_unused_2130_ = lean_ctor_get(v_l_2046_, 0);
lean_dec(v_unused_2130_);
v___x_2120_ = v_l_2046_;
v_isShared_2121_ = v_isSharedCheck_2125_;
goto v_resetjp_2119_;
}
else
{
lean_dec(v_l_2046_);
v___x_2120_ = lean_box(0);
v_isShared_2121_ = v_isSharedCheck_2125_;
goto v_resetjp_2119_;
}
v_resetjp_2119_:
{
lean_object* v___x_2123_; 
if (v_isShared_2121_ == 0)
{
lean_ctor_set(v___x_2120_, 4, v_r_2060_);
lean_ctor_set(v___x_2120_, 3, v___x_2118_);
lean_ctor_set(v___x_2120_, 2, v_v_2058_);
lean_ctor_set(v___x_2120_, 1, v_k_2057_);
lean_ctor_set(v___x_2120_, 0, v___x_2115_);
v___x_2123_ = v___x_2120_;
goto v_reusejp_2122_;
}
else
{
lean_object* v_reuseFailAlloc_2124_; 
v_reuseFailAlloc_2124_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2124_, 0, v___x_2115_);
lean_ctor_set(v_reuseFailAlloc_2124_, 1, v_k_2057_);
lean_ctor_set(v_reuseFailAlloc_2124_, 2, v_v_2058_);
lean_ctor_set(v_reuseFailAlloc_2124_, 3, v___x_2118_);
lean_ctor_set(v_reuseFailAlloc_2124_, 4, v_r_2060_);
v___x_2123_ = v_reuseFailAlloc_2124_;
goto v_reusejp_2122_;
}
v_reusejp_2122_:
{
return v___x_2123_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2138_; 
v_l_2138_ = lean_ctor_get(v_impl_2053_, 3);
lean_inc(v_l_2138_);
if (lean_obj_tag(v_l_2138_) == 0)
{
lean_object* v_r_2139_; lean_object* v_k_2140_; lean_object* v_v_2141_; lean_object* v___x_2143_; uint8_t v_isShared_2144_; uint8_t v_isSharedCheck_2164_; 
v_r_2139_ = lean_ctor_get(v_impl_2053_, 4);
v_k_2140_ = lean_ctor_get(v_impl_2053_, 1);
v_v_2141_ = lean_ctor_get(v_impl_2053_, 2);
v_isSharedCheck_2164_ = !lean_is_exclusive(v_impl_2053_);
if (v_isSharedCheck_2164_ == 0)
{
lean_object* v_unused_2165_; lean_object* v_unused_2166_; 
v_unused_2165_ = lean_ctor_get(v_impl_2053_, 3);
lean_dec(v_unused_2165_);
v_unused_2166_ = lean_ctor_get(v_impl_2053_, 0);
lean_dec(v_unused_2166_);
v___x_2143_ = v_impl_2053_;
v_isShared_2144_ = v_isSharedCheck_2164_;
goto v_resetjp_2142_;
}
else
{
lean_inc(v_r_2139_);
lean_inc(v_v_2141_);
lean_inc(v_k_2140_);
lean_dec(v_impl_2053_);
v___x_2143_ = lean_box(0);
v_isShared_2144_ = v_isSharedCheck_2164_;
goto v_resetjp_2142_;
}
v_resetjp_2142_:
{
lean_object* v_k_2145_; lean_object* v_v_2146_; lean_object* v___x_2148_; uint8_t v_isShared_2149_; uint8_t v_isSharedCheck_2160_; 
v_k_2145_ = lean_ctor_get(v_l_2138_, 1);
v_v_2146_ = lean_ctor_get(v_l_2138_, 2);
v_isSharedCheck_2160_ = !lean_is_exclusive(v_l_2138_);
if (v_isSharedCheck_2160_ == 0)
{
lean_object* v_unused_2161_; lean_object* v_unused_2162_; lean_object* v_unused_2163_; 
v_unused_2161_ = lean_ctor_get(v_l_2138_, 4);
lean_dec(v_unused_2161_);
v_unused_2162_ = lean_ctor_get(v_l_2138_, 3);
lean_dec(v_unused_2162_);
v_unused_2163_ = lean_ctor_get(v_l_2138_, 0);
lean_dec(v_unused_2163_);
v___x_2148_ = v_l_2138_;
v_isShared_2149_ = v_isSharedCheck_2160_;
goto v_resetjp_2147_;
}
else
{
lean_inc(v_v_2146_);
lean_inc(v_k_2145_);
lean_dec(v_l_2138_);
v___x_2148_ = lean_box(0);
v_isShared_2149_ = v_isSharedCheck_2160_;
goto v_resetjp_2147_;
}
v_resetjp_2147_:
{
lean_object* v___x_2150_; lean_object* v___x_2152_; 
v___x_2150_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2139_, 2);
if (v_isShared_2149_ == 0)
{
lean_ctor_set(v___x_2148_, 4, v_r_2139_);
lean_ctor_set(v___x_2148_, 3, v_r_2139_);
lean_ctor_set(v___x_2148_, 2, v_v_2045_);
lean_ctor_set(v___x_2148_, 1, v_k_2044_);
lean_ctor_set(v___x_2148_, 0, v___x_2054_);
v___x_2152_ = v___x_2148_;
goto v_reusejp_2151_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v___x_2054_);
lean_ctor_set(v_reuseFailAlloc_2159_, 1, v_k_2044_);
lean_ctor_set(v_reuseFailAlloc_2159_, 2, v_v_2045_);
lean_ctor_set(v_reuseFailAlloc_2159_, 3, v_r_2139_);
lean_ctor_set(v_reuseFailAlloc_2159_, 4, v_r_2139_);
v___x_2152_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2151_;
}
v_reusejp_2151_:
{
lean_object* v___x_2154_; 
lean_inc(v_r_2139_);
if (v_isShared_2144_ == 0)
{
lean_ctor_set(v___x_2143_, 3, v_r_2139_);
lean_ctor_set(v___x_2143_, 0, v___x_2054_);
v___x_2154_ = v___x_2143_;
goto v_reusejp_2153_;
}
else
{
lean_object* v_reuseFailAlloc_2158_; 
v_reuseFailAlloc_2158_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2158_, 0, v___x_2054_);
lean_ctor_set(v_reuseFailAlloc_2158_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2158_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2158_, 3, v_r_2139_);
lean_ctor_set(v_reuseFailAlloc_2158_, 4, v_r_2139_);
v___x_2154_ = v_reuseFailAlloc_2158_;
goto v_reusejp_2153_;
}
v_reusejp_2153_:
{
lean_object* v___x_2156_; 
if (v_isShared_2050_ == 0)
{
lean_ctor_set(v___x_2049_, 4, v___x_2154_);
lean_ctor_set(v___x_2049_, 3, v___x_2152_);
lean_ctor_set(v___x_2049_, 2, v_v_2146_);
lean_ctor_set(v___x_2049_, 1, v_k_2145_);
lean_ctor_set(v___x_2049_, 0, v___x_2150_);
v___x_2156_ = v___x_2049_;
goto v_reusejp_2155_;
}
else
{
lean_object* v_reuseFailAlloc_2157_; 
v_reuseFailAlloc_2157_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2157_, 0, v___x_2150_);
lean_ctor_set(v_reuseFailAlloc_2157_, 1, v_k_2145_);
lean_ctor_set(v_reuseFailAlloc_2157_, 2, v_v_2146_);
lean_ctor_set(v_reuseFailAlloc_2157_, 3, v___x_2152_);
lean_ctor_set(v_reuseFailAlloc_2157_, 4, v___x_2154_);
v___x_2156_ = v_reuseFailAlloc_2157_;
goto v_reusejp_2155_;
}
v_reusejp_2155_:
{
return v___x_2156_;
}
}
}
}
}
}
else
{
lean_object* v_r_2167_; 
v_r_2167_ = lean_ctor_get(v_impl_2053_, 4);
lean_inc(v_r_2167_);
if (lean_obj_tag(v_r_2167_) == 0)
{
lean_object* v_k_2168_; lean_object* v_v_2169_; lean_object* v___x_2171_; uint8_t v_isShared_2172_; uint8_t v_isSharedCheck_2180_; 
v_k_2168_ = lean_ctor_get(v_impl_2053_, 1);
v_v_2169_ = lean_ctor_get(v_impl_2053_, 2);
v_isSharedCheck_2180_ = !lean_is_exclusive(v_impl_2053_);
if (v_isSharedCheck_2180_ == 0)
{
lean_object* v_unused_2181_; lean_object* v_unused_2182_; lean_object* v_unused_2183_; 
v_unused_2181_ = lean_ctor_get(v_impl_2053_, 4);
lean_dec(v_unused_2181_);
v_unused_2182_ = lean_ctor_get(v_impl_2053_, 3);
lean_dec(v_unused_2182_);
v_unused_2183_ = lean_ctor_get(v_impl_2053_, 0);
lean_dec(v_unused_2183_);
v___x_2171_ = v_impl_2053_;
v_isShared_2172_ = v_isSharedCheck_2180_;
goto v_resetjp_2170_;
}
else
{
lean_inc(v_v_2169_);
lean_inc(v_k_2168_);
lean_dec(v_impl_2053_);
v___x_2171_ = lean_box(0);
v_isShared_2172_ = v_isSharedCheck_2180_;
goto v_resetjp_2170_;
}
v_resetjp_2170_:
{
lean_object* v___x_2173_; lean_object* v___x_2175_; 
v___x_2173_ = lean_unsigned_to_nat(3u);
if (v_isShared_2172_ == 0)
{
lean_ctor_set(v___x_2171_, 4, v_l_2138_);
lean_ctor_set(v___x_2171_, 2, v_v_2045_);
lean_ctor_set(v___x_2171_, 1, v_k_2044_);
lean_ctor_set(v___x_2171_, 0, v___x_2054_);
v___x_2175_ = v___x_2171_;
goto v_reusejp_2174_;
}
else
{
lean_object* v_reuseFailAlloc_2179_; 
v_reuseFailAlloc_2179_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2179_, 0, v___x_2054_);
lean_ctor_set(v_reuseFailAlloc_2179_, 1, v_k_2044_);
lean_ctor_set(v_reuseFailAlloc_2179_, 2, v_v_2045_);
lean_ctor_set(v_reuseFailAlloc_2179_, 3, v_l_2138_);
lean_ctor_set(v_reuseFailAlloc_2179_, 4, v_l_2138_);
v___x_2175_ = v_reuseFailAlloc_2179_;
goto v_reusejp_2174_;
}
v_reusejp_2174_:
{
lean_object* v___x_2177_; 
if (v_isShared_2050_ == 0)
{
lean_ctor_set(v___x_2049_, 4, v_r_2167_);
lean_ctor_set(v___x_2049_, 3, v___x_2175_);
lean_ctor_set(v___x_2049_, 2, v_v_2169_);
lean_ctor_set(v___x_2049_, 1, v_k_2168_);
lean_ctor_set(v___x_2049_, 0, v___x_2173_);
v___x_2177_ = v___x_2049_;
goto v_reusejp_2176_;
}
else
{
lean_object* v_reuseFailAlloc_2178_; 
v_reuseFailAlloc_2178_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2178_, 0, v___x_2173_);
lean_ctor_set(v_reuseFailAlloc_2178_, 1, v_k_2168_);
lean_ctor_set(v_reuseFailAlloc_2178_, 2, v_v_2169_);
lean_ctor_set(v_reuseFailAlloc_2178_, 3, v___x_2175_);
lean_ctor_set(v_reuseFailAlloc_2178_, 4, v_r_2167_);
v___x_2177_ = v_reuseFailAlloc_2178_;
goto v_reusejp_2176_;
}
v_reusejp_2176_:
{
return v___x_2177_;
}
}
}
}
else
{
lean_object* v___x_2184_; lean_object* v___x_2186_; 
v___x_2184_ = lean_unsigned_to_nat(2u);
if (v_isShared_2050_ == 0)
{
lean_ctor_set(v___x_2049_, 4, v_impl_2053_);
lean_ctor_set(v___x_2049_, 3, v_r_2167_);
lean_ctor_set(v___x_2049_, 0, v___x_2184_);
v___x_2186_ = v___x_2049_;
goto v_reusejp_2185_;
}
else
{
lean_object* v_reuseFailAlloc_2187_; 
v_reuseFailAlloc_2187_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2187_, 0, v___x_2184_);
lean_ctor_set(v_reuseFailAlloc_2187_, 1, v_k_2044_);
lean_ctor_set(v_reuseFailAlloc_2187_, 2, v_v_2045_);
lean_ctor_set(v_reuseFailAlloc_2187_, 3, v_r_2167_);
lean_ctor_set(v_reuseFailAlloc_2187_, 4, v_impl_2053_);
v___x_2186_ = v_reuseFailAlloc_2187_;
goto v_reusejp_2185_;
}
v_reusejp_2185_:
{
return v___x_2186_;
}
}
}
}
}
else
{
lean_object* v___x_2189_; 
lean_dec(v_v_2045_);
lean_dec(v_k_2044_);
if (v_isShared_2050_ == 0)
{
lean_ctor_set(v___x_2049_, 2, v_v_2041_);
lean_ctor_set(v___x_2049_, 1, v_k_2040_);
v___x_2189_ = v___x_2049_;
goto v_reusejp_2188_;
}
else
{
lean_object* v_reuseFailAlloc_2190_; 
v_reuseFailAlloc_2190_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2190_, 0, v_size_2043_);
lean_ctor_set(v_reuseFailAlloc_2190_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2190_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2190_, 3, v_l_2046_);
lean_ctor_set(v_reuseFailAlloc_2190_, 4, v_r_2047_);
v___x_2189_ = v_reuseFailAlloc_2190_;
goto v_reusejp_2188_;
}
v_reusejp_2188_:
{
return v___x_2189_;
}
}
}
else
{
lean_object* v_impl_2191_; lean_object* v___x_2192_; 
lean_dec(v_size_2043_);
v_impl_2191_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_k_2040_, v_v_2041_, v_l_2046_);
v___x_2192_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_2047_) == 0)
{
lean_object* v_size_2193_; lean_object* v_size_2194_; lean_object* v_k_2195_; lean_object* v_v_2196_; lean_object* v_l_2197_; lean_object* v_r_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; uint8_t v___x_2201_; 
v_size_2193_ = lean_ctor_get(v_r_2047_, 0);
v_size_2194_ = lean_ctor_get(v_impl_2191_, 0);
v_k_2195_ = lean_ctor_get(v_impl_2191_, 1);
v_v_2196_ = lean_ctor_get(v_impl_2191_, 2);
v_l_2197_ = lean_ctor_get(v_impl_2191_, 3);
v_r_2198_ = lean_ctor_get(v_impl_2191_, 4);
lean_inc(v_r_2198_);
v___x_2199_ = lean_unsigned_to_nat(3u);
v___x_2200_ = lean_nat_mul(v___x_2199_, v_size_2193_);
v___x_2201_ = lean_nat_dec_lt(v___x_2200_, v_size_2194_);
lean_dec(v___x_2200_);
if (v___x_2201_ == 0)
{
lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2205_; 
lean_dec(v_r_2198_);
v___x_2202_ = lean_nat_add(v___x_2192_, v_size_2194_);
v___x_2203_ = lean_nat_add(v___x_2202_, v_size_2193_);
lean_dec(v___x_2202_);
if (v_isShared_2050_ == 0)
{
lean_ctor_set(v___x_2049_, 3, v_impl_2191_);
lean_ctor_set(v___x_2049_, 0, v___x_2203_);
v___x_2205_ = v___x_2049_;
goto v_reusejp_2204_;
}
else
{
lean_object* v_reuseFailAlloc_2206_; 
v_reuseFailAlloc_2206_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2206_, 0, v___x_2203_);
lean_ctor_set(v_reuseFailAlloc_2206_, 1, v_k_2044_);
lean_ctor_set(v_reuseFailAlloc_2206_, 2, v_v_2045_);
lean_ctor_set(v_reuseFailAlloc_2206_, 3, v_impl_2191_);
lean_ctor_set(v_reuseFailAlloc_2206_, 4, v_r_2047_);
v___x_2205_ = v_reuseFailAlloc_2206_;
goto v_reusejp_2204_;
}
v_reusejp_2204_:
{
return v___x_2205_;
}
}
else
{
lean_object* v___x_2208_; uint8_t v_isShared_2209_; uint8_t v_isSharedCheck_2272_; 
lean_inc(v_l_2197_);
lean_inc(v_v_2196_);
lean_inc(v_k_2195_);
lean_inc(v_size_2194_);
v_isSharedCheck_2272_ = !lean_is_exclusive(v_impl_2191_);
if (v_isSharedCheck_2272_ == 0)
{
lean_object* v_unused_2273_; lean_object* v_unused_2274_; lean_object* v_unused_2275_; lean_object* v_unused_2276_; lean_object* v_unused_2277_; 
v_unused_2273_ = lean_ctor_get(v_impl_2191_, 4);
lean_dec(v_unused_2273_);
v_unused_2274_ = lean_ctor_get(v_impl_2191_, 3);
lean_dec(v_unused_2274_);
v_unused_2275_ = lean_ctor_get(v_impl_2191_, 2);
lean_dec(v_unused_2275_);
v_unused_2276_ = lean_ctor_get(v_impl_2191_, 1);
lean_dec(v_unused_2276_);
v_unused_2277_ = lean_ctor_get(v_impl_2191_, 0);
lean_dec(v_unused_2277_);
v___x_2208_ = v_impl_2191_;
v_isShared_2209_ = v_isSharedCheck_2272_;
goto v_resetjp_2207_;
}
else
{
lean_dec(v_impl_2191_);
v___x_2208_ = lean_box(0);
v_isShared_2209_ = v_isSharedCheck_2272_;
goto v_resetjp_2207_;
}
v_resetjp_2207_:
{
lean_object* v_size_2210_; lean_object* v_size_2211_; lean_object* v_k_2212_; lean_object* v_v_2213_; lean_object* v_l_2214_; lean_object* v_r_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; uint8_t v___x_2218_; 
v_size_2210_ = lean_ctor_get(v_l_2197_, 0);
v_size_2211_ = lean_ctor_get(v_r_2198_, 0);
v_k_2212_ = lean_ctor_get(v_r_2198_, 1);
v_v_2213_ = lean_ctor_get(v_r_2198_, 2);
v_l_2214_ = lean_ctor_get(v_r_2198_, 3);
v_r_2215_ = lean_ctor_get(v_r_2198_, 4);
v___x_2216_ = lean_unsigned_to_nat(2u);
v___x_2217_ = lean_nat_mul(v___x_2216_, v_size_2210_);
v___x_2218_ = lean_nat_dec_lt(v_size_2211_, v___x_2217_);
lean_dec(v___x_2217_);
if (v___x_2218_ == 0)
{
lean_object* v___x_2220_; uint8_t v_isShared_2221_; uint8_t v_isSharedCheck_2247_; 
lean_inc(v_r_2215_);
lean_inc(v_l_2214_);
lean_inc(v_v_2213_);
lean_inc(v_k_2212_);
v_isSharedCheck_2247_ = !lean_is_exclusive(v_r_2198_);
if (v_isSharedCheck_2247_ == 0)
{
lean_object* v_unused_2248_; lean_object* v_unused_2249_; lean_object* v_unused_2250_; lean_object* v_unused_2251_; lean_object* v_unused_2252_; 
v_unused_2248_ = lean_ctor_get(v_r_2198_, 4);
lean_dec(v_unused_2248_);
v_unused_2249_ = lean_ctor_get(v_r_2198_, 3);
lean_dec(v_unused_2249_);
v_unused_2250_ = lean_ctor_get(v_r_2198_, 2);
lean_dec(v_unused_2250_);
v_unused_2251_ = lean_ctor_get(v_r_2198_, 1);
lean_dec(v_unused_2251_);
v_unused_2252_ = lean_ctor_get(v_r_2198_, 0);
lean_dec(v_unused_2252_);
v___x_2220_ = v_r_2198_;
v_isShared_2221_ = v_isSharedCheck_2247_;
goto v_resetjp_2219_;
}
else
{
lean_dec(v_r_2198_);
v___x_2220_ = lean_box(0);
v_isShared_2221_ = v_isSharedCheck_2247_;
goto v_resetjp_2219_;
}
v_resetjp_2219_:
{
lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___y_2225_; lean_object* v___y_2226_; lean_object* v___y_2227_; lean_object* v___x_2235_; lean_object* v___y_2237_; 
v___x_2222_ = lean_nat_add(v___x_2192_, v_size_2194_);
lean_dec(v_size_2194_);
v___x_2223_ = lean_nat_add(v___x_2222_, v_size_2193_);
lean_dec(v___x_2222_);
v___x_2235_ = lean_nat_add(v___x_2192_, v_size_2210_);
if (lean_obj_tag(v_l_2214_) == 0)
{
lean_object* v_size_2245_; 
v_size_2245_ = lean_ctor_get(v_l_2214_, 0);
lean_inc(v_size_2245_);
v___y_2237_ = v_size_2245_;
goto v___jp_2236_;
}
else
{
lean_object* v___x_2246_; 
v___x_2246_ = lean_unsigned_to_nat(0u);
v___y_2237_ = v___x_2246_;
goto v___jp_2236_;
}
v___jp_2224_:
{
lean_object* v___x_2228_; lean_object* v___x_2230_; 
v___x_2228_ = lean_nat_add(v___y_2225_, v___y_2227_);
lean_dec(v___y_2227_);
lean_dec(v___y_2225_);
if (v_isShared_2221_ == 0)
{
lean_ctor_set(v___x_2220_, 4, v_r_2047_);
lean_ctor_set(v___x_2220_, 3, v_r_2215_);
lean_ctor_set(v___x_2220_, 2, v_v_2045_);
lean_ctor_set(v___x_2220_, 1, v_k_2044_);
lean_ctor_set(v___x_2220_, 0, v___x_2228_);
v___x_2230_ = v___x_2220_;
goto v_reusejp_2229_;
}
else
{
lean_object* v_reuseFailAlloc_2234_; 
v_reuseFailAlloc_2234_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2234_, 0, v___x_2228_);
lean_ctor_set(v_reuseFailAlloc_2234_, 1, v_k_2044_);
lean_ctor_set(v_reuseFailAlloc_2234_, 2, v_v_2045_);
lean_ctor_set(v_reuseFailAlloc_2234_, 3, v_r_2215_);
lean_ctor_set(v_reuseFailAlloc_2234_, 4, v_r_2047_);
v___x_2230_ = v_reuseFailAlloc_2234_;
goto v_reusejp_2229_;
}
v_reusejp_2229_:
{
lean_object* v___x_2232_; 
if (v_isShared_2209_ == 0)
{
lean_ctor_set(v___x_2208_, 4, v___x_2230_);
lean_ctor_set(v___x_2208_, 3, v___y_2226_);
lean_ctor_set(v___x_2208_, 2, v_v_2213_);
lean_ctor_set(v___x_2208_, 1, v_k_2212_);
lean_ctor_set(v___x_2208_, 0, v___x_2223_);
v___x_2232_ = v___x_2208_;
goto v_reusejp_2231_;
}
else
{
lean_object* v_reuseFailAlloc_2233_; 
v_reuseFailAlloc_2233_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2233_, 0, v___x_2223_);
lean_ctor_set(v_reuseFailAlloc_2233_, 1, v_k_2212_);
lean_ctor_set(v_reuseFailAlloc_2233_, 2, v_v_2213_);
lean_ctor_set(v_reuseFailAlloc_2233_, 3, v___y_2226_);
lean_ctor_set(v_reuseFailAlloc_2233_, 4, v___x_2230_);
v___x_2232_ = v_reuseFailAlloc_2233_;
goto v_reusejp_2231_;
}
v_reusejp_2231_:
{
return v___x_2232_;
}
}
}
v___jp_2236_:
{
lean_object* v___x_2238_; lean_object* v___x_2240_; 
v___x_2238_ = lean_nat_add(v___x_2235_, v___y_2237_);
lean_dec(v___y_2237_);
lean_dec(v___x_2235_);
if (v_isShared_2050_ == 0)
{
lean_ctor_set(v___x_2049_, 4, v_l_2214_);
lean_ctor_set(v___x_2049_, 3, v_l_2197_);
lean_ctor_set(v___x_2049_, 2, v_v_2196_);
lean_ctor_set(v___x_2049_, 1, v_k_2195_);
lean_ctor_set(v___x_2049_, 0, v___x_2238_);
v___x_2240_ = v___x_2049_;
goto v_reusejp_2239_;
}
else
{
lean_object* v_reuseFailAlloc_2244_; 
v_reuseFailAlloc_2244_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2244_, 0, v___x_2238_);
lean_ctor_set(v_reuseFailAlloc_2244_, 1, v_k_2195_);
lean_ctor_set(v_reuseFailAlloc_2244_, 2, v_v_2196_);
lean_ctor_set(v_reuseFailAlloc_2244_, 3, v_l_2197_);
lean_ctor_set(v_reuseFailAlloc_2244_, 4, v_l_2214_);
v___x_2240_ = v_reuseFailAlloc_2244_;
goto v_reusejp_2239_;
}
v_reusejp_2239_:
{
lean_object* v___x_2241_; 
v___x_2241_ = lean_nat_add(v___x_2192_, v_size_2193_);
if (lean_obj_tag(v_r_2215_) == 0)
{
lean_object* v_size_2242_; 
v_size_2242_ = lean_ctor_get(v_r_2215_, 0);
lean_inc(v_size_2242_);
v___y_2225_ = v___x_2241_;
v___y_2226_ = v___x_2240_;
v___y_2227_ = v_size_2242_;
goto v___jp_2224_;
}
else
{
lean_object* v___x_2243_; 
v___x_2243_ = lean_unsigned_to_nat(0u);
v___y_2225_ = v___x_2241_;
v___y_2226_ = v___x_2240_;
v___y_2227_ = v___x_2243_;
goto v___jp_2224_;
}
}
}
}
}
else
{
lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2258_; 
lean_del_object(v___x_2049_);
v___x_2253_ = lean_nat_add(v___x_2192_, v_size_2194_);
lean_dec(v_size_2194_);
v___x_2254_ = lean_nat_add(v___x_2253_, v_size_2193_);
lean_dec(v___x_2253_);
v___x_2255_ = lean_nat_add(v___x_2192_, v_size_2193_);
v___x_2256_ = lean_nat_add(v___x_2255_, v_size_2211_);
lean_dec(v___x_2255_);
lean_inc_ref(v_r_2047_);
if (v_isShared_2209_ == 0)
{
lean_ctor_set(v___x_2208_, 4, v_r_2047_);
lean_ctor_set(v___x_2208_, 3, v_r_2198_);
lean_ctor_set(v___x_2208_, 2, v_v_2045_);
lean_ctor_set(v___x_2208_, 1, v_k_2044_);
lean_ctor_set(v___x_2208_, 0, v___x_2256_);
v___x_2258_ = v___x_2208_;
goto v_reusejp_2257_;
}
else
{
lean_object* v_reuseFailAlloc_2271_; 
v_reuseFailAlloc_2271_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2271_, 0, v___x_2256_);
lean_ctor_set(v_reuseFailAlloc_2271_, 1, v_k_2044_);
lean_ctor_set(v_reuseFailAlloc_2271_, 2, v_v_2045_);
lean_ctor_set(v_reuseFailAlloc_2271_, 3, v_r_2198_);
lean_ctor_set(v_reuseFailAlloc_2271_, 4, v_r_2047_);
v___x_2258_ = v_reuseFailAlloc_2271_;
goto v_reusejp_2257_;
}
v_reusejp_2257_:
{
lean_object* v___x_2260_; uint8_t v_isShared_2261_; uint8_t v_isSharedCheck_2265_; 
v_isSharedCheck_2265_ = !lean_is_exclusive(v_r_2047_);
if (v_isSharedCheck_2265_ == 0)
{
lean_object* v_unused_2266_; lean_object* v_unused_2267_; lean_object* v_unused_2268_; lean_object* v_unused_2269_; lean_object* v_unused_2270_; 
v_unused_2266_ = lean_ctor_get(v_r_2047_, 4);
lean_dec(v_unused_2266_);
v_unused_2267_ = lean_ctor_get(v_r_2047_, 3);
lean_dec(v_unused_2267_);
v_unused_2268_ = lean_ctor_get(v_r_2047_, 2);
lean_dec(v_unused_2268_);
v_unused_2269_ = lean_ctor_get(v_r_2047_, 1);
lean_dec(v_unused_2269_);
v_unused_2270_ = lean_ctor_get(v_r_2047_, 0);
lean_dec(v_unused_2270_);
v___x_2260_ = v_r_2047_;
v_isShared_2261_ = v_isSharedCheck_2265_;
goto v_resetjp_2259_;
}
else
{
lean_dec(v_r_2047_);
v___x_2260_ = lean_box(0);
v_isShared_2261_ = v_isSharedCheck_2265_;
goto v_resetjp_2259_;
}
v_resetjp_2259_:
{
lean_object* v___x_2263_; 
if (v_isShared_2261_ == 0)
{
lean_ctor_set(v___x_2260_, 4, v___x_2258_);
lean_ctor_set(v___x_2260_, 3, v_l_2197_);
lean_ctor_set(v___x_2260_, 2, v_v_2196_);
lean_ctor_set(v___x_2260_, 1, v_k_2195_);
lean_ctor_set(v___x_2260_, 0, v___x_2254_);
v___x_2263_ = v___x_2260_;
goto v_reusejp_2262_;
}
else
{
lean_object* v_reuseFailAlloc_2264_; 
v_reuseFailAlloc_2264_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2264_, 0, v___x_2254_);
lean_ctor_set(v_reuseFailAlloc_2264_, 1, v_k_2195_);
lean_ctor_set(v_reuseFailAlloc_2264_, 2, v_v_2196_);
lean_ctor_set(v_reuseFailAlloc_2264_, 3, v_l_2197_);
lean_ctor_set(v_reuseFailAlloc_2264_, 4, v___x_2258_);
v___x_2263_ = v_reuseFailAlloc_2264_;
goto v_reusejp_2262_;
}
v_reusejp_2262_:
{
return v___x_2263_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2278_; 
v_l_2278_ = lean_ctor_get(v_impl_2191_, 3);
if (lean_obj_tag(v_l_2278_) == 0)
{
lean_object* v_r_2279_; lean_object* v_k_2280_; lean_object* v_v_2281_; lean_object* v___x_2283_; uint8_t v_isShared_2284_; uint8_t v_isSharedCheck_2292_; 
lean_inc_ref(v_l_2278_);
v_r_2279_ = lean_ctor_get(v_impl_2191_, 4);
v_k_2280_ = lean_ctor_get(v_impl_2191_, 1);
v_v_2281_ = lean_ctor_get(v_impl_2191_, 2);
v_isSharedCheck_2292_ = !lean_is_exclusive(v_impl_2191_);
if (v_isSharedCheck_2292_ == 0)
{
lean_object* v_unused_2293_; lean_object* v_unused_2294_; 
v_unused_2293_ = lean_ctor_get(v_impl_2191_, 3);
lean_dec(v_unused_2293_);
v_unused_2294_ = lean_ctor_get(v_impl_2191_, 0);
lean_dec(v_unused_2294_);
v___x_2283_ = v_impl_2191_;
v_isShared_2284_ = v_isSharedCheck_2292_;
goto v_resetjp_2282_;
}
else
{
lean_inc(v_r_2279_);
lean_inc(v_v_2281_);
lean_inc(v_k_2280_);
lean_dec(v_impl_2191_);
v___x_2283_ = lean_box(0);
v_isShared_2284_ = v_isSharedCheck_2292_;
goto v_resetjp_2282_;
}
v_resetjp_2282_:
{
lean_object* v___x_2285_; lean_object* v___x_2287_; 
v___x_2285_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2279_);
if (v_isShared_2284_ == 0)
{
lean_ctor_set(v___x_2283_, 3, v_r_2279_);
lean_ctor_set(v___x_2283_, 2, v_v_2045_);
lean_ctor_set(v___x_2283_, 1, v_k_2044_);
lean_ctor_set(v___x_2283_, 0, v___x_2192_);
v___x_2287_ = v___x_2283_;
goto v_reusejp_2286_;
}
else
{
lean_object* v_reuseFailAlloc_2291_; 
v_reuseFailAlloc_2291_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2291_, 0, v___x_2192_);
lean_ctor_set(v_reuseFailAlloc_2291_, 1, v_k_2044_);
lean_ctor_set(v_reuseFailAlloc_2291_, 2, v_v_2045_);
lean_ctor_set(v_reuseFailAlloc_2291_, 3, v_r_2279_);
lean_ctor_set(v_reuseFailAlloc_2291_, 4, v_r_2279_);
v___x_2287_ = v_reuseFailAlloc_2291_;
goto v_reusejp_2286_;
}
v_reusejp_2286_:
{
lean_object* v___x_2289_; 
if (v_isShared_2050_ == 0)
{
lean_ctor_set(v___x_2049_, 4, v___x_2287_);
lean_ctor_set(v___x_2049_, 3, v_l_2278_);
lean_ctor_set(v___x_2049_, 2, v_v_2281_);
lean_ctor_set(v___x_2049_, 1, v_k_2280_);
lean_ctor_set(v___x_2049_, 0, v___x_2285_);
v___x_2289_ = v___x_2049_;
goto v_reusejp_2288_;
}
else
{
lean_object* v_reuseFailAlloc_2290_; 
v_reuseFailAlloc_2290_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2290_, 0, v___x_2285_);
lean_ctor_set(v_reuseFailAlloc_2290_, 1, v_k_2280_);
lean_ctor_set(v_reuseFailAlloc_2290_, 2, v_v_2281_);
lean_ctor_set(v_reuseFailAlloc_2290_, 3, v_l_2278_);
lean_ctor_set(v_reuseFailAlloc_2290_, 4, v___x_2287_);
v___x_2289_ = v_reuseFailAlloc_2290_;
goto v_reusejp_2288_;
}
v_reusejp_2288_:
{
return v___x_2289_;
}
}
}
}
else
{
lean_object* v_r_2295_; 
v_r_2295_ = lean_ctor_get(v_impl_2191_, 4);
lean_inc(v_r_2295_);
if (lean_obj_tag(v_r_2295_) == 0)
{
lean_object* v_k_2296_; lean_object* v_v_2297_; lean_object* v___x_2299_; uint8_t v_isShared_2300_; uint8_t v_isSharedCheck_2320_; 
lean_inc(v_l_2278_);
v_k_2296_ = lean_ctor_get(v_impl_2191_, 1);
v_v_2297_ = lean_ctor_get(v_impl_2191_, 2);
v_isSharedCheck_2320_ = !lean_is_exclusive(v_impl_2191_);
if (v_isSharedCheck_2320_ == 0)
{
lean_object* v_unused_2321_; lean_object* v_unused_2322_; lean_object* v_unused_2323_; 
v_unused_2321_ = lean_ctor_get(v_impl_2191_, 4);
lean_dec(v_unused_2321_);
v_unused_2322_ = lean_ctor_get(v_impl_2191_, 3);
lean_dec(v_unused_2322_);
v_unused_2323_ = lean_ctor_get(v_impl_2191_, 0);
lean_dec(v_unused_2323_);
v___x_2299_ = v_impl_2191_;
v_isShared_2300_ = v_isSharedCheck_2320_;
goto v_resetjp_2298_;
}
else
{
lean_inc(v_v_2297_);
lean_inc(v_k_2296_);
lean_dec(v_impl_2191_);
v___x_2299_ = lean_box(0);
v_isShared_2300_ = v_isSharedCheck_2320_;
goto v_resetjp_2298_;
}
v_resetjp_2298_:
{
lean_object* v_k_2301_; lean_object* v_v_2302_; lean_object* v___x_2304_; uint8_t v_isShared_2305_; uint8_t v_isSharedCheck_2316_; 
v_k_2301_ = lean_ctor_get(v_r_2295_, 1);
v_v_2302_ = lean_ctor_get(v_r_2295_, 2);
v_isSharedCheck_2316_ = !lean_is_exclusive(v_r_2295_);
if (v_isSharedCheck_2316_ == 0)
{
lean_object* v_unused_2317_; lean_object* v_unused_2318_; lean_object* v_unused_2319_; 
v_unused_2317_ = lean_ctor_get(v_r_2295_, 4);
lean_dec(v_unused_2317_);
v_unused_2318_ = lean_ctor_get(v_r_2295_, 3);
lean_dec(v_unused_2318_);
v_unused_2319_ = lean_ctor_get(v_r_2295_, 0);
lean_dec(v_unused_2319_);
v___x_2304_ = v_r_2295_;
v_isShared_2305_ = v_isSharedCheck_2316_;
goto v_resetjp_2303_;
}
else
{
lean_inc(v_v_2302_);
lean_inc(v_k_2301_);
lean_dec(v_r_2295_);
v___x_2304_ = lean_box(0);
v_isShared_2305_ = v_isSharedCheck_2316_;
goto v_resetjp_2303_;
}
v_resetjp_2303_:
{
lean_object* v___x_2306_; lean_object* v___x_2308_; 
v___x_2306_ = lean_unsigned_to_nat(3u);
if (v_isShared_2305_ == 0)
{
lean_ctor_set(v___x_2304_, 4, v_l_2278_);
lean_ctor_set(v___x_2304_, 3, v_l_2278_);
lean_ctor_set(v___x_2304_, 2, v_v_2297_);
lean_ctor_set(v___x_2304_, 1, v_k_2296_);
lean_ctor_set(v___x_2304_, 0, v___x_2192_);
v___x_2308_ = v___x_2304_;
goto v_reusejp_2307_;
}
else
{
lean_object* v_reuseFailAlloc_2315_; 
v_reuseFailAlloc_2315_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2315_, 0, v___x_2192_);
lean_ctor_set(v_reuseFailAlloc_2315_, 1, v_k_2296_);
lean_ctor_set(v_reuseFailAlloc_2315_, 2, v_v_2297_);
lean_ctor_set(v_reuseFailAlloc_2315_, 3, v_l_2278_);
lean_ctor_set(v_reuseFailAlloc_2315_, 4, v_l_2278_);
v___x_2308_ = v_reuseFailAlloc_2315_;
goto v_reusejp_2307_;
}
v_reusejp_2307_:
{
lean_object* v___x_2310_; 
if (v_isShared_2300_ == 0)
{
lean_ctor_set(v___x_2299_, 4, v_l_2278_);
lean_ctor_set(v___x_2299_, 2, v_v_2045_);
lean_ctor_set(v___x_2299_, 1, v_k_2044_);
lean_ctor_set(v___x_2299_, 0, v___x_2192_);
v___x_2310_ = v___x_2299_;
goto v_reusejp_2309_;
}
else
{
lean_object* v_reuseFailAlloc_2314_; 
v_reuseFailAlloc_2314_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2314_, 0, v___x_2192_);
lean_ctor_set(v_reuseFailAlloc_2314_, 1, v_k_2044_);
lean_ctor_set(v_reuseFailAlloc_2314_, 2, v_v_2045_);
lean_ctor_set(v_reuseFailAlloc_2314_, 3, v_l_2278_);
lean_ctor_set(v_reuseFailAlloc_2314_, 4, v_l_2278_);
v___x_2310_ = v_reuseFailAlloc_2314_;
goto v_reusejp_2309_;
}
v_reusejp_2309_:
{
lean_object* v___x_2312_; 
if (v_isShared_2050_ == 0)
{
lean_ctor_set(v___x_2049_, 4, v___x_2310_);
lean_ctor_set(v___x_2049_, 3, v___x_2308_);
lean_ctor_set(v___x_2049_, 2, v_v_2302_);
lean_ctor_set(v___x_2049_, 1, v_k_2301_);
lean_ctor_set(v___x_2049_, 0, v___x_2306_);
v___x_2312_ = v___x_2049_;
goto v_reusejp_2311_;
}
else
{
lean_object* v_reuseFailAlloc_2313_; 
v_reuseFailAlloc_2313_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2313_, 0, v___x_2306_);
lean_ctor_set(v_reuseFailAlloc_2313_, 1, v_k_2301_);
lean_ctor_set(v_reuseFailAlloc_2313_, 2, v_v_2302_);
lean_ctor_set(v_reuseFailAlloc_2313_, 3, v___x_2308_);
lean_ctor_set(v_reuseFailAlloc_2313_, 4, v___x_2310_);
v___x_2312_ = v_reuseFailAlloc_2313_;
goto v_reusejp_2311_;
}
v_reusejp_2311_:
{
return v___x_2312_;
}
}
}
}
}
}
else
{
lean_object* v___x_2324_; lean_object* v___x_2326_; 
v___x_2324_ = lean_unsigned_to_nat(2u);
if (v_isShared_2050_ == 0)
{
lean_ctor_set(v___x_2049_, 4, v_r_2295_);
lean_ctor_set(v___x_2049_, 3, v_impl_2191_);
lean_ctor_set(v___x_2049_, 0, v___x_2324_);
v___x_2326_ = v___x_2049_;
goto v_reusejp_2325_;
}
else
{
lean_object* v_reuseFailAlloc_2327_; 
v_reuseFailAlloc_2327_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2327_, 0, v___x_2324_);
lean_ctor_set(v_reuseFailAlloc_2327_, 1, v_k_2044_);
lean_ctor_set(v_reuseFailAlloc_2327_, 2, v_v_2045_);
lean_ctor_set(v_reuseFailAlloc_2327_, 3, v_impl_2191_);
lean_ctor_set(v_reuseFailAlloc_2327_, 4, v_r_2295_);
v___x_2326_ = v_reuseFailAlloc_2327_;
goto v_reusejp_2325_;
}
v_reusejp_2325_:
{
return v___x_2326_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2329_; lean_object* v___x_2330_; 
v___x_2329_ = lean_unsigned_to_nat(1u);
v___x_2330_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2330_, 0, v___x_2329_);
lean_ctor_set(v___x_2330_, 1, v_k_2040_);
lean_ctor_set(v___x_2330_, 2, v_v_2041_);
lean_ctor_set(v___x_2330_, 3, v_t_2042_);
lean_ctor_set(v___x_2330_, 4, v_t_2042_);
return v___x_2330_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(lean_object* v_k_2331_, lean_object* v_t_2332_){
_start:
{
if (lean_obj_tag(v_t_2332_) == 0)
{
lean_object* v_k_2333_; lean_object* v_l_2334_; lean_object* v_r_2335_; uint8_t v___x_2336_; 
v_k_2333_ = lean_ctor_get(v_t_2332_, 1);
v_l_2334_ = lean_ctor_get(v_t_2332_, 3);
v_r_2335_ = lean_ctor_get(v_t_2332_, 4);
v___x_2336_ = lean_nat_dec_lt(v_k_2331_, v_k_2333_);
if (v___x_2336_ == 0)
{
uint8_t v___x_2337_; 
v___x_2337_ = lean_nat_dec_eq(v_k_2331_, v_k_2333_);
if (v___x_2337_ == 0)
{
v_t_2332_ = v_r_2335_;
goto _start;
}
else
{
return v___x_2337_;
}
}
else
{
v_t_2332_ = v_l_2334_;
goto _start;
}
}
else
{
uint8_t v___x_2340_; 
v___x_2340_ = 0;
return v___x_2340_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg___boxed(lean_object* v_k_2341_, lean_object* v_t_2342_){
_start:
{
uint8_t v_res_2343_; lean_object* v_r_2344_; 
v_res_2343_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_k_2341_, v_t_2342_);
lean_dec(v_t_2342_);
lean_dec(v_k_2341_);
v_r_2344_ = lean_box(v_res_2343_);
return v_r_2344_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkIndexSet(lean_object* v_idx_2345_){
_start:
{
lean_object* v___x_2346_; uint8_t v___x_2347_; 
v___x_2346_ = lean_box(1);
v___x_2347_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_idx_2345_, v___x_2346_);
if (v___x_2347_ == 0)
{
lean_object* v___x_2348_; lean_object* v___x_2349_; 
v___x_2348_ = lean_box(0);
v___x_2349_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_idx_2345_, v___x_2348_, v___x_2346_);
return v___x_2349_;
}
else
{
lean_dec(v_idx_2345_);
return v___x_2346_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0(lean_object* v_00_u03b2_2350_, lean_object* v_k_2351_, lean_object* v_t_2352_){
_start:
{
uint8_t v___x_2353_; 
v___x_2353_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_k_2351_, v_t_2352_);
return v___x_2353_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___boxed(lean_object* v_00_u03b2_2354_, lean_object* v_k_2355_, lean_object* v_t_2356_){
_start:
{
uint8_t v_res_2357_; lean_object* v_r_2358_; 
v_res_2357_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0(v_00_u03b2_2354_, v_k_2355_, v_t_2356_);
lean_dec(v_t_2356_);
lean_dec(v_k_2355_);
v_r_2358_ = lean_box(v_res_2357_);
return v_r_2358_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1(lean_object* v_00_u03b2_2359_, lean_object* v_k_2360_, lean_object* v_v_2361_, lean_object* v_t_2362_, lean_object* v_hl_2363_){
_start:
{
lean_object* v___x_2364_; 
v___x_2364_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_k_2360_, v_v_2361_, v_t_2362_);
return v___x_2364_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorIdx___impl(lean_object* v_x_2365_){
_start:
{
lean_object* v___x_2366_; 
v___x_2366_ = lean_obj_tag_nat(v_x_2365_);
return v___x_2366_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorIdx___impl___boxed(lean_object* v_x_2367_){
_start:
{
lean_object* v_res_2368_; 
v_res_2368_ = l_Lean_IR_LocalContextEntry_ctorIdx___impl(v_x_2367_);
lean_dec_ref(v_x_2367_);
return v_res_2368_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim___redArg(lean_object* v_t_2369_, lean_object* v_k_2370_){
_start:
{
if (lean_obj_tag(v_t_2369_) == 0)
{
lean_object* v_a_2371_; lean_object* v___x_2372_; 
v_a_2371_ = lean_ctor_get(v_t_2369_, 0);
lean_inc(v_a_2371_);
lean_dec_ref_known(v_t_2369_, 1);
v___x_2372_ = lean_apply_1(v_k_2370_, v_a_2371_);
return v___x_2372_;
}
else
{
lean_object* v_a_2373_; lean_object* v_a_2374_; lean_object* v___x_2375_; 
v_a_2373_ = lean_ctor_get(v_t_2369_, 0);
lean_inc(v_a_2373_);
v_a_2374_ = lean_ctor_get(v_t_2369_, 1);
lean_inc_ref(v_a_2374_);
lean_dec_ref_known(v_t_2369_, 2);
v___x_2375_ = lean_apply_2(v_k_2370_, v_a_2373_, v_a_2374_);
return v___x_2375_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim(lean_object* v_motive_2376_, lean_object* v_ctorIdx_2377_, lean_object* v_t_2378_, lean_object* v_h_2379_, lean_object* v_k_2380_){
_start:
{
lean_object* v___x_2381_; 
v___x_2381_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2378_, v_k_2380_);
return v___x_2381_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim___boxed(lean_object* v_motive_2382_, lean_object* v_ctorIdx_2383_, lean_object* v_t_2384_, lean_object* v_h_2385_, lean_object* v_k_2386_){
_start:
{
lean_object* v_res_2387_; 
v_res_2387_ = l_Lean_IR_LocalContextEntry_ctorElim(v_motive_2382_, v_ctorIdx_2383_, v_t_2384_, v_h_2385_, v_k_2386_);
lean_dec(v_ctorIdx_2383_);
return v_res_2387_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_param_elim___redArg(lean_object* v_t_2388_, lean_object* v_param_2389_){
_start:
{
lean_object* v___x_2390_; 
v___x_2390_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2388_, v_param_2389_);
return v___x_2390_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_param_elim(lean_object* v_motive_2391_, lean_object* v_t_2392_, lean_object* v_h_2393_, lean_object* v_param_2394_){
_start:
{
lean_object* v___x_2395_; 
v___x_2395_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2392_, v_param_2394_);
return v___x_2395_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_localVar_elim___redArg(lean_object* v_t_2396_, lean_object* v_localVar_2397_){
_start:
{
lean_object* v___x_2398_; 
v___x_2398_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2396_, v_localVar_2397_);
return v___x_2398_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_localVar_elim(lean_object* v_motive_2399_, lean_object* v_t_2400_, lean_object* v_h_2401_, lean_object* v_localVar_2402_){
_start:
{
lean_object* v___x_2403_; 
v___x_2403_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2400_, v_localVar_2402_);
return v___x_2403_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addLocal(lean_object* v_ctx_2404_, lean_object* v_x_2405_, lean_object* v_t_2406_, lean_object* v_v_2407_){
_start:
{
lean_object* v_vars_2408_; lean_object* v_jps_2409_; lean_object* v___x_2411_; uint8_t v_isShared_2412_; uint8_t v_isSharedCheck_2418_; 
v_vars_2408_ = lean_ctor_get(v_ctx_2404_, 0);
v_jps_2409_ = lean_ctor_get(v_ctx_2404_, 1);
v_isSharedCheck_2418_ = !lean_is_exclusive(v_ctx_2404_);
if (v_isSharedCheck_2418_ == 0)
{
v___x_2411_ = v_ctx_2404_;
v_isShared_2412_ = v_isSharedCheck_2418_;
goto v_resetjp_2410_;
}
else
{
lean_inc(v_jps_2409_);
lean_inc(v_vars_2408_);
lean_dec(v_ctx_2404_);
v___x_2411_ = lean_box(0);
v_isShared_2412_ = v_isSharedCheck_2418_;
goto v_resetjp_2410_;
}
v_resetjp_2410_:
{
lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2416_; 
v___x_2413_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2413_, 0, v_t_2406_);
lean_ctor_set(v___x_2413_, 1, v_v_2407_);
v___x_2414_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_x_2405_, v___x_2413_, v_vars_2408_);
if (v_isShared_2412_ == 0)
{
lean_ctor_set(v___x_2411_, 0, v___x_2414_);
v___x_2416_ = v___x_2411_;
goto v_reusejp_2415_;
}
else
{
lean_object* v_reuseFailAlloc_2417_; 
v_reuseFailAlloc_2417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2417_, 0, v___x_2414_);
lean_ctor_set(v_reuseFailAlloc_2417_, 1, v_jps_2409_);
v___x_2416_ = v_reuseFailAlloc_2417_;
goto v_reusejp_2415_;
}
v_reusejp_2415_:
{
return v___x_2416_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addJP(lean_object* v_ctx_2419_, lean_object* v_j_2420_, lean_object* v_xs_2421_, lean_object* v_b_2422_){
_start:
{
lean_object* v_vars_2423_; lean_object* v_jps_2424_; lean_object* v___x_2426_; uint8_t v_isShared_2427_; uint8_t v_isSharedCheck_2433_; 
v_vars_2423_ = lean_ctor_get(v_ctx_2419_, 0);
v_jps_2424_ = lean_ctor_get(v_ctx_2419_, 1);
v_isSharedCheck_2433_ = !lean_is_exclusive(v_ctx_2419_);
if (v_isSharedCheck_2433_ == 0)
{
v___x_2426_ = v_ctx_2419_;
v_isShared_2427_ = v_isSharedCheck_2433_;
goto v_resetjp_2425_;
}
else
{
lean_inc(v_jps_2424_);
lean_inc(v_vars_2423_);
lean_dec(v_ctx_2419_);
v___x_2426_ = lean_box(0);
v_isShared_2427_ = v_isSharedCheck_2433_;
goto v_resetjp_2425_;
}
v_resetjp_2425_:
{
lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2431_; 
v___x_2428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2428_, 0, v_xs_2421_);
lean_ctor_set(v___x_2428_, 1, v_b_2422_);
v___x_2429_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_j_2420_, v___x_2428_, v_jps_2424_);
if (v_isShared_2427_ == 0)
{
lean_ctor_set(v___x_2426_, 1, v___x_2429_);
v___x_2431_ = v___x_2426_;
goto v_reusejp_2430_;
}
else
{
lean_object* v_reuseFailAlloc_2432_; 
v_reuseFailAlloc_2432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2432_, 0, v_vars_2423_);
lean_ctor_set(v_reuseFailAlloc_2432_, 1, v___x_2429_);
v___x_2431_ = v_reuseFailAlloc_2432_;
goto v_reusejp_2430_;
}
v_reusejp_2430_:
{
return v___x_2431_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParam(lean_object* v_ctx_2434_, lean_object* v_p_2435_){
_start:
{
lean_object* v_vars_2436_; lean_object* v_jps_2437_; lean_object* v___x_2439_; uint8_t v_isShared_2440_; uint8_t v_isSharedCheck_2448_; 
v_vars_2436_ = lean_ctor_get(v_ctx_2434_, 0);
v_jps_2437_ = lean_ctor_get(v_ctx_2434_, 1);
v_isSharedCheck_2448_ = !lean_is_exclusive(v_ctx_2434_);
if (v_isSharedCheck_2448_ == 0)
{
v___x_2439_ = v_ctx_2434_;
v_isShared_2440_ = v_isSharedCheck_2448_;
goto v_resetjp_2438_;
}
else
{
lean_inc(v_jps_2437_);
lean_inc(v_vars_2436_);
lean_dec(v_ctx_2434_);
v___x_2439_ = lean_box(0);
v_isShared_2440_ = v_isSharedCheck_2448_;
goto v_resetjp_2438_;
}
v_resetjp_2438_:
{
lean_object* v_x_2441_; lean_object* v_ty_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2446_; 
v_x_2441_ = lean_ctor_get(v_p_2435_, 0);
lean_inc(v_x_2441_);
v_ty_2442_ = lean_ctor_get(v_p_2435_, 1);
lean_inc(v_ty_2442_);
lean_dec_ref(v_p_2435_);
v___x_2443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2443_, 0, v_ty_2442_);
v___x_2444_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_x_2441_, v___x_2443_, v_vars_2436_);
if (v_isShared_2440_ == 0)
{
lean_ctor_set(v___x_2439_, 0, v___x_2444_);
v___x_2446_ = v___x_2439_;
goto v_reusejp_2445_;
}
else
{
lean_object* v_reuseFailAlloc_2447_; 
v_reuseFailAlloc_2447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2447_, 0, v___x_2444_);
lean_ctor_set(v_reuseFailAlloc_2447_, 1, v_jps_2437_);
v___x_2446_ = v_reuseFailAlloc_2447_;
goto v_reusejp_2445_;
}
v_reusejp_2445_:
{
return v___x_2446_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(lean_object* v_as_2449_, size_t v_i_2450_, size_t v_stop_2451_, lean_object* v_b_2452_){
_start:
{
uint8_t v___x_2453_; 
v___x_2453_ = lean_usize_dec_eq(v_i_2450_, v_stop_2451_);
if (v___x_2453_ == 0)
{
lean_object* v___x_2454_; lean_object* v___x_2455_; size_t v___x_2456_; size_t v___x_2457_; 
v___x_2454_ = lean_array_uget_borrowed(v_as_2449_, v_i_2450_);
lean_inc(v___x_2454_);
v___x_2455_ = l_Lean_IR_LocalContext_addParam(v_b_2452_, v___x_2454_);
v___x_2456_ = ((size_t)1ULL);
v___x_2457_ = lean_usize_add(v_i_2450_, v___x_2456_);
v_i_2450_ = v___x_2457_;
v_b_2452_ = v___x_2455_;
goto _start;
}
else
{
return v_b_2452_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0___boxed(lean_object* v_as_2459_, lean_object* v_i_2460_, lean_object* v_stop_2461_, lean_object* v_b_2462_){
_start:
{
size_t v_i_boxed_2463_; size_t v_stop_boxed_2464_; lean_object* v_res_2465_; 
v_i_boxed_2463_ = lean_unbox_usize(v_i_2460_);
lean_dec(v_i_2460_);
v_stop_boxed_2464_ = lean_unbox_usize(v_stop_2461_);
lean_dec(v_stop_2461_);
v_res_2465_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(v_as_2459_, v_i_boxed_2463_, v_stop_boxed_2464_, v_b_2462_);
lean_dec_ref(v_as_2459_);
return v_res_2465_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParams(lean_object* v_ctx_2466_, lean_object* v_ps_2467_){
_start:
{
lean_object* v___x_2468_; lean_object* v___x_2469_; uint8_t v___x_2470_; 
v___x_2468_ = lean_unsigned_to_nat(0u);
v___x_2469_ = lean_array_get_size(v_ps_2467_);
v___x_2470_ = lean_nat_dec_lt(v___x_2468_, v___x_2469_);
if (v___x_2470_ == 0)
{
return v_ctx_2466_;
}
else
{
size_t v___x_2471_; size_t v___x_2472_; lean_object* v___x_2473_; 
v___x_2471_ = ((size_t)0ULL);
v___x_2472_ = lean_usize_of_nat(v___x_2469_);
v___x_2473_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(v_ps_2467_, v___x_2471_, v___x_2472_, v_ctx_2466_);
return v___x_2473_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParams___boxed(lean_object* v_ctx_2474_, lean_object* v_ps_2475_){
_start:
{
lean_object* v_res_2476_; 
v_res_2476_ = l_Lean_IR_LocalContext_addParams(v_ctx_2474_, v_ps_2475_);
lean_dec_ref(v_ps_2475_);
return v_res_2476_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isJP(lean_object* v_ctx_2477_, lean_object* v_j_2478_){
_start:
{
lean_object* v_jps_2479_; uint8_t v___x_2480_; 
v_jps_2479_ = lean_ctor_get(v_ctx_2477_, 1);
v___x_2480_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_j_2478_, v_jps_2479_);
return v___x_2480_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isJP___boxed(lean_object* v_ctx_2481_, lean_object* v_j_2482_){
_start:
{
uint8_t v_res_2483_; lean_object* v_r_2484_; 
v_res_2483_ = l_Lean_IR_LocalContext_isJP(v_ctx_2481_, v_j_2482_);
lean_dec(v_j_2482_);
lean_dec_ref(v_ctx_2481_);
v_r_2484_ = lean_box(v_res_2483_);
return v_r_2484_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(lean_object* v_t_2485_, lean_object* v_k_2486_){
_start:
{
if (lean_obj_tag(v_t_2485_) == 0)
{
lean_object* v_k_2487_; lean_object* v_v_2488_; lean_object* v_l_2489_; lean_object* v_r_2490_; uint8_t v___x_2491_; 
v_k_2487_ = lean_ctor_get(v_t_2485_, 1);
v_v_2488_ = lean_ctor_get(v_t_2485_, 2);
v_l_2489_ = lean_ctor_get(v_t_2485_, 3);
v_r_2490_ = lean_ctor_get(v_t_2485_, 4);
v___x_2491_ = lean_nat_dec_lt(v_k_2486_, v_k_2487_);
if (v___x_2491_ == 0)
{
uint8_t v___x_2492_; 
v___x_2492_ = lean_nat_dec_eq(v_k_2486_, v_k_2487_);
if (v___x_2492_ == 0)
{
v_t_2485_ = v_r_2490_;
goto _start;
}
else
{
lean_object* v___x_2494_; 
lean_inc(v_v_2488_);
v___x_2494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2494_, 0, v_v_2488_);
return v___x_2494_;
}
}
else
{
v_t_2485_ = v_l_2489_;
goto _start;
}
}
else
{
lean_object* v___x_2496_; 
v___x_2496_ = lean_box(0);
return v___x_2496_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg___boxed(lean_object* v_t_2497_, lean_object* v_k_2498_){
_start:
{
lean_object* v_res_2499_; 
v_res_2499_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_t_2497_, v_k_2498_);
lean_dec(v_k_2498_);
lean_dec(v_t_2497_);
return v_res_2499_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPBody(lean_object* v_ctx_2500_, lean_object* v_j_2501_){
_start:
{
lean_object* v_jps_2502_; lean_object* v___x_2503_; 
v_jps_2502_ = lean_ctor_get(v_ctx_2500_, 1);
v___x_2503_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_jps_2502_, v_j_2501_);
if (lean_obj_tag(v___x_2503_) == 0)
{
lean_object* v___x_2504_; 
v___x_2504_ = lean_box(0);
return v___x_2504_;
}
else
{
lean_object* v_val_2505_; lean_object* v___x_2507_; uint8_t v_isShared_2508_; uint8_t v_isSharedCheck_2513_; 
v_val_2505_ = lean_ctor_get(v___x_2503_, 0);
v_isSharedCheck_2513_ = !lean_is_exclusive(v___x_2503_);
if (v_isSharedCheck_2513_ == 0)
{
v___x_2507_ = v___x_2503_;
v_isShared_2508_ = v_isSharedCheck_2513_;
goto v_resetjp_2506_;
}
else
{
lean_inc(v_val_2505_);
lean_dec(v___x_2503_);
v___x_2507_ = lean_box(0);
v_isShared_2508_ = v_isSharedCheck_2513_;
goto v_resetjp_2506_;
}
v_resetjp_2506_:
{
lean_object* v_snd_2509_; lean_object* v___x_2511_; 
v_snd_2509_ = lean_ctor_get(v_val_2505_, 1);
lean_inc(v_snd_2509_);
lean_dec(v_val_2505_);
if (v_isShared_2508_ == 0)
{
lean_ctor_set(v___x_2507_, 0, v_snd_2509_);
v___x_2511_ = v___x_2507_;
goto v_reusejp_2510_;
}
else
{
lean_object* v_reuseFailAlloc_2512_; 
v_reuseFailAlloc_2512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2512_, 0, v_snd_2509_);
v___x_2511_ = v_reuseFailAlloc_2512_;
goto v_reusejp_2510_;
}
v_reusejp_2510_:
{
return v___x_2511_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPBody___boxed(lean_object* v_ctx_2514_, lean_object* v_j_2515_){
_start:
{
lean_object* v_res_2516_; 
v_res_2516_ = l_Lean_IR_LocalContext_getJPBody(v_ctx_2514_, v_j_2515_);
lean_dec(v_j_2515_);
lean_dec_ref(v_ctx_2514_);
return v_res_2516_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0(lean_object* v_00_u03b4_2517_, lean_object* v_t_2518_, lean_object* v_k_2519_){
_start:
{
lean_object* v___x_2520_; 
v___x_2520_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_t_2518_, v_k_2519_);
return v___x_2520_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___boxed(lean_object* v_00_u03b4_2521_, lean_object* v_t_2522_, lean_object* v_k_2523_){
_start:
{
lean_object* v_res_2524_; 
v_res_2524_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0(v_00_u03b4_2521_, v_t_2522_, v_k_2523_);
lean_dec(v_k_2523_);
lean_dec(v_t_2522_);
return v_res_2524_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPParams(lean_object* v_ctx_2525_, lean_object* v_j_2526_){
_start:
{
lean_object* v_jps_2527_; lean_object* v___x_2528_; 
v_jps_2527_ = lean_ctor_get(v_ctx_2525_, 1);
v___x_2528_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_jps_2527_, v_j_2526_);
if (lean_obj_tag(v___x_2528_) == 0)
{
lean_object* v___x_2529_; 
v___x_2529_ = lean_box(0);
return v___x_2529_;
}
else
{
lean_object* v_val_2530_; lean_object* v___x_2532_; uint8_t v_isShared_2533_; uint8_t v_isSharedCheck_2538_; 
v_val_2530_ = lean_ctor_get(v___x_2528_, 0);
v_isSharedCheck_2538_ = !lean_is_exclusive(v___x_2528_);
if (v_isSharedCheck_2538_ == 0)
{
v___x_2532_ = v___x_2528_;
v_isShared_2533_ = v_isSharedCheck_2538_;
goto v_resetjp_2531_;
}
else
{
lean_inc(v_val_2530_);
lean_dec(v___x_2528_);
v___x_2532_ = lean_box(0);
v_isShared_2533_ = v_isSharedCheck_2538_;
goto v_resetjp_2531_;
}
v_resetjp_2531_:
{
lean_object* v_fst_2534_; lean_object* v___x_2536_; 
v_fst_2534_ = lean_ctor_get(v_val_2530_, 0);
lean_inc(v_fst_2534_);
lean_dec(v_val_2530_);
if (v_isShared_2533_ == 0)
{
lean_ctor_set(v___x_2532_, 0, v_fst_2534_);
v___x_2536_ = v___x_2532_;
goto v_reusejp_2535_;
}
else
{
lean_object* v_reuseFailAlloc_2537_; 
v_reuseFailAlloc_2537_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2537_, 0, v_fst_2534_);
v___x_2536_ = v_reuseFailAlloc_2537_;
goto v_reusejp_2535_;
}
v_reusejp_2535_:
{
return v___x_2536_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPParams___boxed(lean_object* v_ctx_2539_, lean_object* v_j_2540_){
_start:
{
lean_object* v_res_2541_; 
v_res_2541_ = l_Lean_IR_LocalContext_getJPParams(v_ctx_2539_, v_j_2540_);
lean_dec(v_j_2540_);
lean_dec_ref(v_ctx_2539_);
return v_res_2541_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isParam(lean_object* v_ctx_2542_, lean_object* v_x_2543_){
_start:
{
lean_object* v_vars_2544_; lean_object* v___x_2545_; 
v_vars_2544_ = lean_ctor_get(v_ctx_2542_, 0);
v___x_2545_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_2544_, v_x_2543_);
if (lean_obj_tag(v___x_2545_) == 0)
{
uint8_t v___x_2546_; 
v___x_2546_ = 0;
return v___x_2546_;
}
else
{
lean_object* v_val_2547_; 
v_val_2547_ = lean_ctor_get(v___x_2545_, 0);
lean_inc(v_val_2547_);
lean_dec_ref_known(v___x_2545_, 1);
if (lean_obj_tag(v_val_2547_) == 0)
{
uint8_t v___x_2548_; 
lean_dec_ref_known(v_val_2547_, 1);
v___x_2548_ = 1;
return v___x_2548_;
}
else
{
uint8_t v___x_2549_; 
lean_dec_ref_known(v_val_2547_, 2);
v___x_2549_ = 0;
return v___x_2549_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isParam___boxed(lean_object* v_ctx_2550_, lean_object* v_x_2551_){
_start:
{
uint8_t v_res_2552_; lean_object* v_r_2553_; 
v_res_2552_ = l_Lean_IR_LocalContext_isParam(v_ctx_2550_, v_x_2551_);
lean_dec(v_x_2551_);
lean_dec_ref(v_ctx_2550_);
v_r_2553_ = lean_box(v_res_2552_);
return v_r_2553_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isLocalVar(lean_object* v_ctx_2554_, lean_object* v_x_2555_){
_start:
{
lean_object* v_vars_2556_; lean_object* v___x_2557_; 
v_vars_2556_ = lean_ctor_get(v_ctx_2554_, 0);
v___x_2557_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_2556_, v_x_2555_);
if (lean_obj_tag(v___x_2557_) == 0)
{
uint8_t v___x_2558_; 
v___x_2558_ = 0;
return v___x_2558_;
}
else
{
lean_object* v_val_2559_; 
v_val_2559_ = lean_ctor_get(v___x_2557_, 0);
lean_inc(v_val_2559_);
lean_dec_ref_known(v___x_2557_, 1);
if (lean_obj_tag(v_val_2559_) == 0)
{
uint8_t v___x_2560_; 
lean_dec_ref_known(v_val_2559_, 1);
v___x_2560_ = 0;
return v___x_2560_;
}
else
{
uint8_t v___x_2561_; 
lean_dec_ref_known(v_val_2559_, 2);
v___x_2561_ = 1;
return v___x_2561_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isLocalVar___boxed(lean_object* v_ctx_2562_, lean_object* v_x_2563_){
_start:
{
uint8_t v_res_2564_; lean_object* v_r_2565_; 
v_res_2564_ = l_Lean_IR_LocalContext_isLocalVar(v_ctx_2562_, v_x_2563_);
lean_dec(v_x_2563_);
lean_dec_ref(v_ctx_2562_);
v_r_2565_ = lean_box(v_res_2564_);
return v_r_2565_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(lean_object* v_k_2566_, lean_object* v_t_2567_){
_start:
{
if (lean_obj_tag(v_t_2567_) == 0)
{
lean_object* v_k_2568_; lean_object* v_v_2569_; lean_object* v_l_2570_; lean_object* v_r_2571_; lean_object* v___x_2573_; uint8_t v_isShared_2574_; uint8_t v_isSharedCheck_3226_; 
v_k_2568_ = lean_ctor_get(v_t_2567_, 1);
v_v_2569_ = lean_ctor_get(v_t_2567_, 2);
v_l_2570_ = lean_ctor_get(v_t_2567_, 3);
v_r_2571_ = lean_ctor_get(v_t_2567_, 4);
v_isSharedCheck_3226_ = !lean_is_exclusive(v_t_2567_);
if (v_isSharedCheck_3226_ == 0)
{
lean_object* v_unused_3227_; 
v_unused_3227_ = lean_ctor_get(v_t_2567_, 0);
lean_dec(v_unused_3227_);
v___x_2573_ = v_t_2567_;
v_isShared_2574_ = v_isSharedCheck_3226_;
goto v_resetjp_2572_;
}
else
{
lean_inc(v_r_2571_);
lean_inc(v_l_2570_);
lean_inc(v_v_2569_);
lean_inc(v_k_2568_);
lean_dec(v_t_2567_);
v___x_2573_ = lean_box(0);
v_isShared_2574_ = v_isSharedCheck_3226_;
goto v_resetjp_2572_;
}
v_resetjp_2572_:
{
uint8_t v___x_2575_; 
v___x_2575_ = lean_nat_dec_lt(v_k_2566_, v_k_2568_);
if (v___x_2575_ == 0)
{
uint8_t v___x_2576_; 
v___x_2576_ = lean_nat_dec_eq(v_k_2566_, v_k_2568_);
if (v___x_2576_ == 0)
{
lean_object* v_impl_2577_; lean_object* v___x_2578_; 
v_impl_2577_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_2566_, v_r_2571_);
v___x_2578_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_2577_) == 0)
{
if (lean_obj_tag(v_l_2570_) == 0)
{
lean_object* v_size_2579_; lean_object* v_size_2580_; lean_object* v_k_2581_; lean_object* v_v_2582_; lean_object* v_l_2583_; lean_object* v_r_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; uint8_t v___x_2587_; 
v_size_2579_ = lean_ctor_get(v_impl_2577_, 0);
v_size_2580_ = lean_ctor_get(v_l_2570_, 0);
v_k_2581_ = lean_ctor_get(v_l_2570_, 1);
v_v_2582_ = lean_ctor_get(v_l_2570_, 2);
v_l_2583_ = lean_ctor_get(v_l_2570_, 3);
v_r_2584_ = lean_ctor_get(v_l_2570_, 4);
lean_inc(v_r_2584_);
v___x_2585_ = lean_unsigned_to_nat(3u);
v___x_2586_ = lean_nat_mul(v___x_2585_, v_size_2579_);
v___x_2587_ = lean_nat_dec_lt(v___x_2586_, v_size_2580_);
lean_dec(v___x_2586_);
if (v___x_2587_ == 0)
{
lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2591_; 
lean_dec(v_r_2584_);
v___x_2588_ = lean_nat_add(v___x_2578_, v_size_2580_);
v___x_2589_ = lean_nat_add(v___x_2588_, v_size_2579_);
lean_dec(v___x_2588_);
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 4, v_impl_2577_);
lean_ctor_set(v___x_2573_, 0, v___x_2589_);
v___x_2591_ = v___x_2573_;
goto v_reusejp_2590_;
}
else
{
lean_object* v_reuseFailAlloc_2592_; 
v_reuseFailAlloc_2592_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2592_, 0, v___x_2589_);
lean_ctor_set(v_reuseFailAlloc_2592_, 1, v_k_2568_);
lean_ctor_set(v_reuseFailAlloc_2592_, 2, v_v_2569_);
lean_ctor_set(v_reuseFailAlloc_2592_, 3, v_l_2570_);
lean_ctor_set(v_reuseFailAlloc_2592_, 4, v_impl_2577_);
v___x_2591_ = v_reuseFailAlloc_2592_;
goto v_reusejp_2590_;
}
v_reusejp_2590_:
{
return v___x_2591_;
}
}
else
{
lean_object* v___x_2594_; uint8_t v_isShared_2595_; uint8_t v_isSharedCheck_2658_; 
lean_inc(v_l_2583_);
lean_inc(v_v_2582_);
lean_inc(v_k_2581_);
lean_inc(v_size_2580_);
v_isSharedCheck_2658_ = !lean_is_exclusive(v_l_2570_);
if (v_isSharedCheck_2658_ == 0)
{
lean_object* v_unused_2659_; lean_object* v_unused_2660_; lean_object* v_unused_2661_; lean_object* v_unused_2662_; lean_object* v_unused_2663_; 
v_unused_2659_ = lean_ctor_get(v_l_2570_, 4);
lean_dec(v_unused_2659_);
v_unused_2660_ = lean_ctor_get(v_l_2570_, 3);
lean_dec(v_unused_2660_);
v_unused_2661_ = lean_ctor_get(v_l_2570_, 2);
lean_dec(v_unused_2661_);
v_unused_2662_ = lean_ctor_get(v_l_2570_, 1);
lean_dec(v_unused_2662_);
v_unused_2663_ = lean_ctor_get(v_l_2570_, 0);
lean_dec(v_unused_2663_);
v___x_2594_ = v_l_2570_;
v_isShared_2595_ = v_isSharedCheck_2658_;
goto v_resetjp_2593_;
}
else
{
lean_dec(v_l_2570_);
v___x_2594_ = lean_box(0);
v_isShared_2595_ = v_isSharedCheck_2658_;
goto v_resetjp_2593_;
}
v_resetjp_2593_:
{
lean_object* v_size_2596_; lean_object* v_size_2597_; lean_object* v_k_2598_; lean_object* v_v_2599_; lean_object* v_l_2600_; lean_object* v_r_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; uint8_t v___x_2604_; 
v_size_2596_ = lean_ctor_get(v_l_2583_, 0);
v_size_2597_ = lean_ctor_get(v_r_2584_, 0);
v_k_2598_ = lean_ctor_get(v_r_2584_, 1);
v_v_2599_ = lean_ctor_get(v_r_2584_, 2);
v_l_2600_ = lean_ctor_get(v_r_2584_, 3);
v_r_2601_ = lean_ctor_get(v_r_2584_, 4);
v___x_2602_ = lean_unsigned_to_nat(2u);
v___x_2603_ = lean_nat_mul(v___x_2602_, v_size_2596_);
v___x_2604_ = lean_nat_dec_lt(v_size_2597_, v___x_2603_);
lean_dec(v___x_2603_);
if (v___x_2604_ == 0)
{
lean_object* v___x_2606_; uint8_t v_isShared_2607_; uint8_t v_isSharedCheck_2633_; 
lean_inc(v_r_2601_);
lean_inc(v_l_2600_);
lean_inc(v_v_2599_);
lean_inc(v_k_2598_);
v_isSharedCheck_2633_ = !lean_is_exclusive(v_r_2584_);
if (v_isSharedCheck_2633_ == 0)
{
lean_object* v_unused_2634_; lean_object* v_unused_2635_; lean_object* v_unused_2636_; lean_object* v_unused_2637_; lean_object* v_unused_2638_; 
v_unused_2634_ = lean_ctor_get(v_r_2584_, 4);
lean_dec(v_unused_2634_);
v_unused_2635_ = lean_ctor_get(v_r_2584_, 3);
lean_dec(v_unused_2635_);
v_unused_2636_ = lean_ctor_get(v_r_2584_, 2);
lean_dec(v_unused_2636_);
v_unused_2637_ = lean_ctor_get(v_r_2584_, 1);
lean_dec(v_unused_2637_);
v_unused_2638_ = lean_ctor_get(v_r_2584_, 0);
lean_dec(v_unused_2638_);
v___x_2606_ = v_r_2584_;
v_isShared_2607_ = v_isSharedCheck_2633_;
goto v_resetjp_2605_;
}
else
{
lean_dec(v_r_2584_);
v___x_2606_ = lean_box(0);
v_isShared_2607_ = v_isSharedCheck_2633_;
goto v_resetjp_2605_;
}
v_resetjp_2605_:
{
lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___y_2611_; lean_object* v___y_2612_; lean_object* v___y_2613_; lean_object* v___x_2621_; lean_object* v___y_2623_; 
v___x_2608_ = lean_nat_add(v___x_2578_, v_size_2580_);
lean_dec(v_size_2580_);
v___x_2609_ = lean_nat_add(v___x_2608_, v_size_2579_);
lean_dec(v___x_2608_);
v___x_2621_ = lean_nat_add(v___x_2578_, v_size_2596_);
if (lean_obj_tag(v_l_2600_) == 0)
{
lean_object* v_size_2631_; 
v_size_2631_ = lean_ctor_get(v_l_2600_, 0);
lean_inc(v_size_2631_);
v___y_2623_ = v_size_2631_;
goto v___jp_2622_;
}
else
{
lean_object* v___x_2632_; 
v___x_2632_ = lean_unsigned_to_nat(0u);
v___y_2623_ = v___x_2632_;
goto v___jp_2622_;
}
v___jp_2610_:
{
lean_object* v___x_2614_; lean_object* v___x_2616_; 
v___x_2614_ = lean_nat_add(v___y_2611_, v___y_2613_);
lean_dec(v___y_2613_);
lean_dec(v___y_2611_);
if (v_isShared_2607_ == 0)
{
lean_ctor_set(v___x_2606_, 4, v_impl_2577_);
lean_ctor_set(v___x_2606_, 3, v_r_2601_);
lean_ctor_set(v___x_2606_, 2, v_v_2569_);
lean_ctor_set(v___x_2606_, 1, v_k_2568_);
lean_ctor_set(v___x_2606_, 0, v___x_2614_);
v___x_2616_ = v___x_2606_;
goto v_reusejp_2615_;
}
else
{
lean_object* v_reuseFailAlloc_2620_; 
v_reuseFailAlloc_2620_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2620_, 0, v___x_2614_);
lean_ctor_set(v_reuseFailAlloc_2620_, 1, v_k_2568_);
lean_ctor_set(v_reuseFailAlloc_2620_, 2, v_v_2569_);
lean_ctor_set(v_reuseFailAlloc_2620_, 3, v_r_2601_);
lean_ctor_set(v_reuseFailAlloc_2620_, 4, v_impl_2577_);
v___x_2616_ = v_reuseFailAlloc_2620_;
goto v_reusejp_2615_;
}
v_reusejp_2615_:
{
lean_object* v___x_2618_; 
if (v_isShared_2595_ == 0)
{
lean_ctor_set(v___x_2594_, 4, v___x_2616_);
lean_ctor_set(v___x_2594_, 3, v___y_2612_);
lean_ctor_set(v___x_2594_, 2, v_v_2599_);
lean_ctor_set(v___x_2594_, 1, v_k_2598_);
lean_ctor_set(v___x_2594_, 0, v___x_2609_);
v___x_2618_ = v___x_2594_;
goto v_reusejp_2617_;
}
else
{
lean_object* v_reuseFailAlloc_2619_; 
v_reuseFailAlloc_2619_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2619_, 0, v___x_2609_);
lean_ctor_set(v_reuseFailAlloc_2619_, 1, v_k_2598_);
lean_ctor_set(v_reuseFailAlloc_2619_, 2, v_v_2599_);
lean_ctor_set(v_reuseFailAlloc_2619_, 3, v___y_2612_);
lean_ctor_set(v_reuseFailAlloc_2619_, 4, v___x_2616_);
v___x_2618_ = v_reuseFailAlloc_2619_;
goto v_reusejp_2617_;
}
v_reusejp_2617_:
{
return v___x_2618_;
}
}
}
v___jp_2622_:
{
lean_object* v___x_2624_; lean_object* v___x_2626_; 
v___x_2624_ = lean_nat_add(v___x_2621_, v___y_2623_);
lean_dec(v___y_2623_);
lean_dec(v___x_2621_);
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 4, v_l_2600_);
lean_ctor_set(v___x_2573_, 3, v_l_2583_);
lean_ctor_set(v___x_2573_, 2, v_v_2582_);
lean_ctor_set(v___x_2573_, 1, v_k_2581_);
lean_ctor_set(v___x_2573_, 0, v___x_2624_);
v___x_2626_ = v___x_2573_;
goto v_reusejp_2625_;
}
else
{
lean_object* v_reuseFailAlloc_2630_; 
v_reuseFailAlloc_2630_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2630_, 0, v___x_2624_);
lean_ctor_set(v_reuseFailAlloc_2630_, 1, v_k_2581_);
lean_ctor_set(v_reuseFailAlloc_2630_, 2, v_v_2582_);
lean_ctor_set(v_reuseFailAlloc_2630_, 3, v_l_2583_);
lean_ctor_set(v_reuseFailAlloc_2630_, 4, v_l_2600_);
v___x_2626_ = v_reuseFailAlloc_2630_;
goto v_reusejp_2625_;
}
v_reusejp_2625_:
{
lean_object* v___x_2627_; 
v___x_2627_ = lean_nat_add(v___x_2578_, v_size_2579_);
if (lean_obj_tag(v_r_2601_) == 0)
{
lean_object* v_size_2628_; 
v_size_2628_ = lean_ctor_get(v_r_2601_, 0);
lean_inc(v_size_2628_);
v___y_2611_ = v___x_2627_;
v___y_2612_ = v___x_2626_;
v___y_2613_ = v_size_2628_;
goto v___jp_2610_;
}
else
{
lean_object* v___x_2629_; 
v___x_2629_ = lean_unsigned_to_nat(0u);
v___y_2611_ = v___x_2627_;
v___y_2612_ = v___x_2626_;
v___y_2613_ = v___x_2629_;
goto v___jp_2610_;
}
}
}
}
}
else
{
lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2644_; 
lean_del_object(v___x_2573_);
v___x_2639_ = lean_nat_add(v___x_2578_, v_size_2580_);
lean_dec(v_size_2580_);
v___x_2640_ = lean_nat_add(v___x_2639_, v_size_2579_);
lean_dec(v___x_2639_);
v___x_2641_ = lean_nat_add(v___x_2578_, v_size_2579_);
v___x_2642_ = lean_nat_add(v___x_2641_, v_size_2597_);
lean_dec(v___x_2641_);
lean_inc_ref(v_impl_2577_);
if (v_isShared_2595_ == 0)
{
lean_ctor_set(v___x_2594_, 4, v_impl_2577_);
lean_ctor_set(v___x_2594_, 3, v_r_2584_);
lean_ctor_set(v___x_2594_, 2, v_v_2569_);
lean_ctor_set(v___x_2594_, 1, v_k_2568_);
lean_ctor_set(v___x_2594_, 0, v___x_2642_);
v___x_2644_ = v___x_2594_;
goto v_reusejp_2643_;
}
else
{
lean_object* v_reuseFailAlloc_2657_; 
v_reuseFailAlloc_2657_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2657_, 0, v___x_2642_);
lean_ctor_set(v_reuseFailAlloc_2657_, 1, v_k_2568_);
lean_ctor_set(v_reuseFailAlloc_2657_, 2, v_v_2569_);
lean_ctor_set(v_reuseFailAlloc_2657_, 3, v_r_2584_);
lean_ctor_set(v_reuseFailAlloc_2657_, 4, v_impl_2577_);
v___x_2644_ = v_reuseFailAlloc_2657_;
goto v_reusejp_2643_;
}
v_reusejp_2643_:
{
lean_object* v___x_2646_; uint8_t v_isShared_2647_; uint8_t v_isSharedCheck_2651_; 
v_isSharedCheck_2651_ = !lean_is_exclusive(v_impl_2577_);
if (v_isSharedCheck_2651_ == 0)
{
lean_object* v_unused_2652_; lean_object* v_unused_2653_; lean_object* v_unused_2654_; lean_object* v_unused_2655_; lean_object* v_unused_2656_; 
v_unused_2652_ = lean_ctor_get(v_impl_2577_, 4);
lean_dec(v_unused_2652_);
v_unused_2653_ = lean_ctor_get(v_impl_2577_, 3);
lean_dec(v_unused_2653_);
v_unused_2654_ = lean_ctor_get(v_impl_2577_, 2);
lean_dec(v_unused_2654_);
v_unused_2655_ = lean_ctor_get(v_impl_2577_, 1);
lean_dec(v_unused_2655_);
v_unused_2656_ = lean_ctor_get(v_impl_2577_, 0);
lean_dec(v_unused_2656_);
v___x_2646_ = v_impl_2577_;
v_isShared_2647_ = v_isSharedCheck_2651_;
goto v_resetjp_2645_;
}
else
{
lean_dec(v_impl_2577_);
v___x_2646_ = lean_box(0);
v_isShared_2647_ = v_isSharedCheck_2651_;
goto v_resetjp_2645_;
}
v_resetjp_2645_:
{
lean_object* v___x_2649_; 
if (v_isShared_2647_ == 0)
{
lean_ctor_set(v___x_2646_, 4, v___x_2644_);
lean_ctor_set(v___x_2646_, 3, v_l_2583_);
lean_ctor_set(v___x_2646_, 2, v_v_2582_);
lean_ctor_set(v___x_2646_, 1, v_k_2581_);
lean_ctor_set(v___x_2646_, 0, v___x_2640_);
v___x_2649_ = v___x_2646_;
goto v_reusejp_2648_;
}
else
{
lean_object* v_reuseFailAlloc_2650_; 
v_reuseFailAlloc_2650_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2650_, 0, v___x_2640_);
lean_ctor_set(v_reuseFailAlloc_2650_, 1, v_k_2581_);
lean_ctor_set(v_reuseFailAlloc_2650_, 2, v_v_2582_);
lean_ctor_set(v_reuseFailAlloc_2650_, 3, v_l_2583_);
lean_ctor_set(v_reuseFailAlloc_2650_, 4, v___x_2644_);
v___x_2649_ = v_reuseFailAlloc_2650_;
goto v_reusejp_2648_;
}
v_reusejp_2648_:
{
return v___x_2649_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_2664_; lean_object* v___x_2665_; lean_object* v___x_2667_; 
v_size_2664_ = lean_ctor_get(v_impl_2577_, 0);
v___x_2665_ = lean_nat_add(v___x_2578_, v_size_2664_);
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 4, v_impl_2577_);
lean_ctor_set(v___x_2573_, 0, v___x_2665_);
v___x_2667_ = v___x_2573_;
goto v_reusejp_2666_;
}
else
{
lean_object* v_reuseFailAlloc_2668_; 
v_reuseFailAlloc_2668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2668_, 0, v___x_2665_);
lean_ctor_set(v_reuseFailAlloc_2668_, 1, v_k_2568_);
lean_ctor_set(v_reuseFailAlloc_2668_, 2, v_v_2569_);
lean_ctor_set(v_reuseFailAlloc_2668_, 3, v_l_2570_);
lean_ctor_set(v_reuseFailAlloc_2668_, 4, v_impl_2577_);
v___x_2667_ = v_reuseFailAlloc_2668_;
goto v_reusejp_2666_;
}
v_reusejp_2666_:
{
return v___x_2667_;
}
}
}
else
{
if (lean_obj_tag(v_l_2570_) == 0)
{
lean_object* v_l_2669_; 
v_l_2669_ = lean_ctor_get(v_l_2570_, 3);
if (lean_obj_tag(v_l_2669_) == 0)
{
lean_object* v_r_2670_; 
lean_inc_ref(v_l_2669_);
v_r_2670_ = lean_ctor_get(v_l_2570_, 4);
lean_inc(v_r_2670_);
if (lean_obj_tag(v_r_2670_) == 0)
{
lean_object* v_size_2671_; lean_object* v_k_2672_; lean_object* v_v_2673_; lean_object* v___x_2675_; uint8_t v_isShared_2676_; uint8_t v_isSharedCheck_2686_; 
v_size_2671_ = lean_ctor_get(v_l_2570_, 0);
v_k_2672_ = lean_ctor_get(v_l_2570_, 1);
v_v_2673_ = lean_ctor_get(v_l_2570_, 2);
v_isSharedCheck_2686_ = !lean_is_exclusive(v_l_2570_);
if (v_isSharedCheck_2686_ == 0)
{
lean_object* v_unused_2687_; lean_object* v_unused_2688_; 
v_unused_2687_ = lean_ctor_get(v_l_2570_, 4);
lean_dec(v_unused_2687_);
v_unused_2688_ = lean_ctor_get(v_l_2570_, 3);
lean_dec(v_unused_2688_);
v___x_2675_ = v_l_2570_;
v_isShared_2676_ = v_isSharedCheck_2686_;
goto v_resetjp_2674_;
}
else
{
lean_inc(v_v_2673_);
lean_inc(v_k_2672_);
lean_inc(v_size_2671_);
lean_dec(v_l_2570_);
v___x_2675_ = lean_box(0);
v_isShared_2676_ = v_isSharedCheck_2686_;
goto v_resetjp_2674_;
}
v_resetjp_2674_:
{
lean_object* v_size_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2681_; 
v_size_2677_ = lean_ctor_get(v_r_2670_, 0);
v___x_2678_ = lean_nat_add(v___x_2578_, v_size_2671_);
lean_dec(v_size_2671_);
v___x_2679_ = lean_nat_add(v___x_2578_, v_size_2677_);
if (v_isShared_2676_ == 0)
{
lean_ctor_set(v___x_2675_, 4, v_impl_2577_);
lean_ctor_set(v___x_2675_, 3, v_r_2670_);
lean_ctor_set(v___x_2675_, 2, v_v_2569_);
lean_ctor_set(v___x_2675_, 1, v_k_2568_);
lean_ctor_set(v___x_2675_, 0, v___x_2679_);
v___x_2681_ = v___x_2675_;
goto v_reusejp_2680_;
}
else
{
lean_object* v_reuseFailAlloc_2685_; 
v_reuseFailAlloc_2685_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2685_, 0, v___x_2679_);
lean_ctor_set(v_reuseFailAlloc_2685_, 1, v_k_2568_);
lean_ctor_set(v_reuseFailAlloc_2685_, 2, v_v_2569_);
lean_ctor_set(v_reuseFailAlloc_2685_, 3, v_r_2670_);
lean_ctor_set(v_reuseFailAlloc_2685_, 4, v_impl_2577_);
v___x_2681_ = v_reuseFailAlloc_2685_;
goto v_reusejp_2680_;
}
v_reusejp_2680_:
{
lean_object* v___x_2683_; 
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 4, v___x_2681_);
lean_ctor_set(v___x_2573_, 3, v_l_2669_);
lean_ctor_set(v___x_2573_, 2, v_v_2673_);
lean_ctor_set(v___x_2573_, 1, v_k_2672_);
lean_ctor_set(v___x_2573_, 0, v___x_2678_);
v___x_2683_ = v___x_2573_;
goto v_reusejp_2682_;
}
else
{
lean_object* v_reuseFailAlloc_2684_; 
v_reuseFailAlloc_2684_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2684_, 0, v___x_2678_);
lean_ctor_set(v_reuseFailAlloc_2684_, 1, v_k_2672_);
lean_ctor_set(v_reuseFailAlloc_2684_, 2, v_v_2673_);
lean_ctor_set(v_reuseFailAlloc_2684_, 3, v_l_2669_);
lean_ctor_set(v_reuseFailAlloc_2684_, 4, v___x_2681_);
v___x_2683_ = v_reuseFailAlloc_2684_;
goto v_reusejp_2682_;
}
v_reusejp_2682_:
{
return v___x_2683_;
}
}
}
}
else
{
lean_object* v_k_2689_; lean_object* v_v_2690_; lean_object* v___x_2692_; uint8_t v_isShared_2693_; uint8_t v_isSharedCheck_2701_; 
v_k_2689_ = lean_ctor_get(v_l_2570_, 1);
v_v_2690_ = lean_ctor_get(v_l_2570_, 2);
v_isSharedCheck_2701_ = !lean_is_exclusive(v_l_2570_);
if (v_isSharedCheck_2701_ == 0)
{
lean_object* v_unused_2702_; lean_object* v_unused_2703_; lean_object* v_unused_2704_; 
v_unused_2702_ = lean_ctor_get(v_l_2570_, 4);
lean_dec(v_unused_2702_);
v_unused_2703_ = lean_ctor_get(v_l_2570_, 3);
lean_dec(v_unused_2703_);
v_unused_2704_ = lean_ctor_get(v_l_2570_, 0);
lean_dec(v_unused_2704_);
v___x_2692_ = v_l_2570_;
v_isShared_2693_ = v_isSharedCheck_2701_;
goto v_resetjp_2691_;
}
else
{
lean_inc(v_v_2690_);
lean_inc(v_k_2689_);
lean_dec(v_l_2570_);
v___x_2692_ = lean_box(0);
v_isShared_2693_ = v_isSharedCheck_2701_;
goto v_resetjp_2691_;
}
v_resetjp_2691_:
{
lean_object* v___x_2694_; lean_object* v___x_2696_; 
v___x_2694_ = lean_unsigned_to_nat(3u);
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 3, v_r_2670_);
lean_ctor_set(v___x_2692_, 2, v_v_2569_);
lean_ctor_set(v___x_2692_, 1, v_k_2568_);
lean_ctor_set(v___x_2692_, 0, v___x_2578_);
v___x_2696_ = v___x_2692_;
goto v_reusejp_2695_;
}
else
{
lean_object* v_reuseFailAlloc_2700_; 
v_reuseFailAlloc_2700_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2700_, 0, v___x_2578_);
lean_ctor_set(v_reuseFailAlloc_2700_, 1, v_k_2568_);
lean_ctor_set(v_reuseFailAlloc_2700_, 2, v_v_2569_);
lean_ctor_set(v_reuseFailAlloc_2700_, 3, v_r_2670_);
lean_ctor_set(v_reuseFailAlloc_2700_, 4, v_r_2670_);
v___x_2696_ = v_reuseFailAlloc_2700_;
goto v_reusejp_2695_;
}
v_reusejp_2695_:
{
lean_object* v___x_2698_; 
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 4, v___x_2696_);
lean_ctor_set(v___x_2573_, 3, v_l_2669_);
lean_ctor_set(v___x_2573_, 2, v_v_2690_);
lean_ctor_set(v___x_2573_, 1, v_k_2689_);
lean_ctor_set(v___x_2573_, 0, v___x_2694_);
v___x_2698_ = v___x_2573_;
goto v_reusejp_2697_;
}
else
{
lean_object* v_reuseFailAlloc_2699_; 
v_reuseFailAlloc_2699_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2699_, 0, v___x_2694_);
lean_ctor_set(v_reuseFailAlloc_2699_, 1, v_k_2689_);
lean_ctor_set(v_reuseFailAlloc_2699_, 2, v_v_2690_);
lean_ctor_set(v_reuseFailAlloc_2699_, 3, v_l_2669_);
lean_ctor_set(v_reuseFailAlloc_2699_, 4, v___x_2696_);
v___x_2698_ = v_reuseFailAlloc_2699_;
goto v_reusejp_2697_;
}
v_reusejp_2697_:
{
return v___x_2698_;
}
}
}
}
}
else
{
lean_object* v_r_2705_; 
v_r_2705_ = lean_ctor_get(v_l_2570_, 4);
lean_inc(v_r_2705_);
if (lean_obj_tag(v_r_2705_) == 0)
{
lean_object* v_k_2706_; lean_object* v_v_2707_; lean_object* v___x_2709_; uint8_t v_isShared_2710_; uint8_t v_isSharedCheck_2730_; 
lean_inc(v_l_2669_);
v_k_2706_ = lean_ctor_get(v_l_2570_, 1);
v_v_2707_ = lean_ctor_get(v_l_2570_, 2);
v_isSharedCheck_2730_ = !lean_is_exclusive(v_l_2570_);
if (v_isSharedCheck_2730_ == 0)
{
lean_object* v_unused_2731_; lean_object* v_unused_2732_; lean_object* v_unused_2733_; 
v_unused_2731_ = lean_ctor_get(v_l_2570_, 4);
lean_dec(v_unused_2731_);
v_unused_2732_ = lean_ctor_get(v_l_2570_, 3);
lean_dec(v_unused_2732_);
v_unused_2733_ = lean_ctor_get(v_l_2570_, 0);
lean_dec(v_unused_2733_);
v___x_2709_ = v_l_2570_;
v_isShared_2710_ = v_isSharedCheck_2730_;
goto v_resetjp_2708_;
}
else
{
lean_inc(v_v_2707_);
lean_inc(v_k_2706_);
lean_dec(v_l_2570_);
v___x_2709_ = lean_box(0);
v_isShared_2710_ = v_isSharedCheck_2730_;
goto v_resetjp_2708_;
}
v_resetjp_2708_:
{
lean_object* v_k_2711_; lean_object* v_v_2712_; lean_object* v___x_2714_; uint8_t v_isShared_2715_; uint8_t v_isSharedCheck_2726_; 
v_k_2711_ = lean_ctor_get(v_r_2705_, 1);
v_v_2712_ = lean_ctor_get(v_r_2705_, 2);
v_isSharedCheck_2726_ = !lean_is_exclusive(v_r_2705_);
if (v_isSharedCheck_2726_ == 0)
{
lean_object* v_unused_2727_; lean_object* v_unused_2728_; lean_object* v_unused_2729_; 
v_unused_2727_ = lean_ctor_get(v_r_2705_, 4);
lean_dec(v_unused_2727_);
v_unused_2728_ = lean_ctor_get(v_r_2705_, 3);
lean_dec(v_unused_2728_);
v_unused_2729_ = lean_ctor_get(v_r_2705_, 0);
lean_dec(v_unused_2729_);
v___x_2714_ = v_r_2705_;
v_isShared_2715_ = v_isSharedCheck_2726_;
goto v_resetjp_2713_;
}
else
{
lean_inc(v_v_2712_);
lean_inc(v_k_2711_);
lean_dec(v_r_2705_);
v___x_2714_ = lean_box(0);
v_isShared_2715_ = v_isSharedCheck_2726_;
goto v_resetjp_2713_;
}
v_resetjp_2713_:
{
lean_object* v___x_2716_; lean_object* v___x_2718_; 
v___x_2716_ = lean_unsigned_to_nat(3u);
if (v_isShared_2715_ == 0)
{
lean_ctor_set(v___x_2714_, 4, v_l_2669_);
lean_ctor_set(v___x_2714_, 3, v_l_2669_);
lean_ctor_set(v___x_2714_, 2, v_v_2707_);
lean_ctor_set(v___x_2714_, 1, v_k_2706_);
lean_ctor_set(v___x_2714_, 0, v___x_2578_);
v___x_2718_ = v___x_2714_;
goto v_reusejp_2717_;
}
else
{
lean_object* v_reuseFailAlloc_2725_; 
v_reuseFailAlloc_2725_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2725_, 0, v___x_2578_);
lean_ctor_set(v_reuseFailAlloc_2725_, 1, v_k_2706_);
lean_ctor_set(v_reuseFailAlloc_2725_, 2, v_v_2707_);
lean_ctor_set(v_reuseFailAlloc_2725_, 3, v_l_2669_);
lean_ctor_set(v_reuseFailAlloc_2725_, 4, v_l_2669_);
v___x_2718_ = v_reuseFailAlloc_2725_;
goto v_reusejp_2717_;
}
v_reusejp_2717_:
{
lean_object* v___x_2720_; 
if (v_isShared_2710_ == 0)
{
lean_ctor_set(v___x_2709_, 4, v_l_2669_);
lean_ctor_set(v___x_2709_, 2, v_v_2569_);
lean_ctor_set(v___x_2709_, 1, v_k_2568_);
lean_ctor_set(v___x_2709_, 0, v___x_2578_);
v___x_2720_ = v___x_2709_;
goto v_reusejp_2719_;
}
else
{
lean_object* v_reuseFailAlloc_2724_; 
v_reuseFailAlloc_2724_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2724_, 0, v___x_2578_);
lean_ctor_set(v_reuseFailAlloc_2724_, 1, v_k_2568_);
lean_ctor_set(v_reuseFailAlloc_2724_, 2, v_v_2569_);
lean_ctor_set(v_reuseFailAlloc_2724_, 3, v_l_2669_);
lean_ctor_set(v_reuseFailAlloc_2724_, 4, v_l_2669_);
v___x_2720_ = v_reuseFailAlloc_2724_;
goto v_reusejp_2719_;
}
v_reusejp_2719_:
{
lean_object* v___x_2722_; 
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 4, v___x_2720_);
lean_ctor_set(v___x_2573_, 3, v___x_2718_);
lean_ctor_set(v___x_2573_, 2, v_v_2712_);
lean_ctor_set(v___x_2573_, 1, v_k_2711_);
lean_ctor_set(v___x_2573_, 0, v___x_2716_);
v___x_2722_ = v___x_2573_;
goto v_reusejp_2721_;
}
else
{
lean_object* v_reuseFailAlloc_2723_; 
v_reuseFailAlloc_2723_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2723_, 0, v___x_2716_);
lean_ctor_set(v_reuseFailAlloc_2723_, 1, v_k_2711_);
lean_ctor_set(v_reuseFailAlloc_2723_, 2, v_v_2712_);
lean_ctor_set(v_reuseFailAlloc_2723_, 3, v___x_2718_);
lean_ctor_set(v_reuseFailAlloc_2723_, 4, v___x_2720_);
v___x_2722_ = v_reuseFailAlloc_2723_;
goto v_reusejp_2721_;
}
v_reusejp_2721_:
{
return v___x_2722_;
}
}
}
}
}
}
else
{
lean_object* v___x_2734_; lean_object* v___x_2736_; 
v___x_2734_ = lean_unsigned_to_nat(2u);
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 4, v_r_2705_);
lean_ctor_set(v___x_2573_, 0, v___x_2734_);
v___x_2736_ = v___x_2573_;
goto v_reusejp_2735_;
}
else
{
lean_object* v_reuseFailAlloc_2737_; 
v_reuseFailAlloc_2737_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2737_, 0, v___x_2734_);
lean_ctor_set(v_reuseFailAlloc_2737_, 1, v_k_2568_);
lean_ctor_set(v_reuseFailAlloc_2737_, 2, v_v_2569_);
lean_ctor_set(v_reuseFailAlloc_2737_, 3, v_l_2570_);
lean_ctor_set(v_reuseFailAlloc_2737_, 4, v_r_2705_);
v___x_2736_ = v_reuseFailAlloc_2737_;
goto v_reusejp_2735_;
}
v_reusejp_2735_:
{
return v___x_2736_;
}
}
}
}
else
{
lean_object* v___x_2739_; 
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 4, v_l_2570_);
lean_ctor_set(v___x_2573_, 0, v___x_2578_);
v___x_2739_ = v___x_2573_;
goto v_reusejp_2738_;
}
else
{
lean_object* v_reuseFailAlloc_2740_; 
v_reuseFailAlloc_2740_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2740_, 0, v___x_2578_);
lean_ctor_set(v_reuseFailAlloc_2740_, 1, v_k_2568_);
lean_ctor_set(v_reuseFailAlloc_2740_, 2, v_v_2569_);
lean_ctor_set(v_reuseFailAlloc_2740_, 3, v_l_2570_);
lean_ctor_set(v_reuseFailAlloc_2740_, 4, v_l_2570_);
v___x_2739_ = v_reuseFailAlloc_2740_;
goto v_reusejp_2738_;
}
v_reusejp_2738_:
{
return v___x_2739_;
}
}
}
}
else
{
lean_del_object(v___x_2573_);
lean_dec(v_v_2569_);
lean_dec(v_k_2568_);
if (lean_obj_tag(v_l_2570_) == 0)
{
if (lean_obj_tag(v_r_2571_) == 0)
{
lean_object* v_size_2741_; lean_object* v_k_2742_; lean_object* v_v_2743_; lean_object* v_l_2744_; lean_object* v_r_2745_; lean_object* v_size_2746_; lean_object* v_k_2747_; lean_object* v_v_2748_; lean_object* v_l_2749_; lean_object* v_r_2750_; lean_object* v___x_2751_; uint8_t v___x_2752_; 
v_size_2741_ = lean_ctor_get(v_l_2570_, 0);
v_k_2742_ = lean_ctor_get(v_l_2570_, 1);
v_v_2743_ = lean_ctor_get(v_l_2570_, 2);
v_l_2744_ = lean_ctor_get(v_l_2570_, 3);
v_r_2745_ = lean_ctor_get(v_l_2570_, 4);
lean_inc(v_r_2745_);
v_size_2746_ = lean_ctor_get(v_r_2571_, 0);
v_k_2747_ = lean_ctor_get(v_r_2571_, 1);
v_v_2748_ = lean_ctor_get(v_r_2571_, 2);
v_l_2749_ = lean_ctor_get(v_r_2571_, 3);
lean_inc(v_l_2749_);
v_r_2750_ = lean_ctor_get(v_r_2571_, 4);
v___x_2751_ = lean_unsigned_to_nat(1u);
v___x_2752_ = lean_nat_dec_lt(v_size_2741_, v_size_2746_);
if (v___x_2752_ == 0)
{
lean_object* v___x_2754_; uint8_t v_isShared_2755_; uint8_t v_isSharedCheck_2888_; 
lean_inc(v_l_2744_);
lean_inc(v_v_2743_);
lean_inc(v_k_2742_);
v_isSharedCheck_2888_ = !lean_is_exclusive(v_l_2570_);
if (v_isSharedCheck_2888_ == 0)
{
lean_object* v_unused_2889_; lean_object* v_unused_2890_; lean_object* v_unused_2891_; lean_object* v_unused_2892_; lean_object* v_unused_2893_; 
v_unused_2889_ = lean_ctor_get(v_l_2570_, 4);
lean_dec(v_unused_2889_);
v_unused_2890_ = lean_ctor_get(v_l_2570_, 3);
lean_dec(v_unused_2890_);
v_unused_2891_ = lean_ctor_get(v_l_2570_, 2);
lean_dec(v_unused_2891_);
v_unused_2892_ = lean_ctor_get(v_l_2570_, 1);
lean_dec(v_unused_2892_);
v_unused_2893_ = lean_ctor_get(v_l_2570_, 0);
lean_dec(v_unused_2893_);
v___x_2754_ = v_l_2570_;
v_isShared_2755_ = v_isSharedCheck_2888_;
goto v_resetjp_2753_;
}
else
{
lean_dec(v_l_2570_);
v___x_2754_ = lean_box(0);
v_isShared_2755_ = v_isSharedCheck_2888_;
goto v_resetjp_2753_;
}
v_resetjp_2753_:
{
lean_object* v___x_2756_; lean_object* v_tree_2757_; 
v___x_2756_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_2742_, v_v_2743_, v_l_2744_, v_r_2745_);
v_tree_2757_ = lean_ctor_get(v___x_2756_, 2);
if (lean_obj_tag(v_tree_2757_) == 0)
{
lean_object* v_k_2758_; lean_object* v_v_2759_; lean_object* v_size_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; uint8_t v___x_2763_; 
lean_inc_ref(v_tree_2757_);
v_k_2758_ = lean_ctor_get(v___x_2756_, 0);
lean_inc(v_k_2758_);
v_v_2759_ = lean_ctor_get(v___x_2756_, 1);
lean_inc(v_v_2759_);
lean_dec_ref(v___x_2756_);
v_size_2760_ = lean_ctor_get(v_tree_2757_, 0);
v___x_2761_ = lean_unsigned_to_nat(3u);
v___x_2762_ = lean_nat_mul(v___x_2761_, v_size_2760_);
v___x_2763_ = lean_nat_dec_lt(v___x_2762_, v_size_2746_);
lean_dec(v___x_2762_);
if (v___x_2763_ == 0)
{
lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2767_; 
lean_dec(v_l_2749_);
v___x_2764_ = lean_nat_add(v___x_2751_, v_size_2760_);
v___x_2765_ = lean_nat_add(v___x_2764_, v_size_2746_);
lean_dec(v___x_2764_);
if (v_isShared_2755_ == 0)
{
lean_ctor_set(v___x_2754_, 4, v_r_2571_);
lean_ctor_set(v___x_2754_, 3, v_tree_2757_);
lean_ctor_set(v___x_2754_, 2, v_v_2759_);
lean_ctor_set(v___x_2754_, 1, v_k_2758_);
lean_ctor_set(v___x_2754_, 0, v___x_2765_);
v___x_2767_ = v___x_2754_;
goto v_reusejp_2766_;
}
else
{
lean_object* v_reuseFailAlloc_2768_; 
v_reuseFailAlloc_2768_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2768_, 0, v___x_2765_);
lean_ctor_set(v_reuseFailAlloc_2768_, 1, v_k_2758_);
lean_ctor_set(v_reuseFailAlloc_2768_, 2, v_v_2759_);
lean_ctor_set(v_reuseFailAlloc_2768_, 3, v_tree_2757_);
lean_ctor_set(v_reuseFailAlloc_2768_, 4, v_r_2571_);
v___x_2767_ = v_reuseFailAlloc_2768_;
goto v_reusejp_2766_;
}
v_reusejp_2766_:
{
return v___x_2767_;
}
}
else
{
lean_object* v___x_2770_; uint8_t v_isShared_2771_; uint8_t v_isSharedCheck_2823_; 
lean_inc(v_r_2750_);
lean_inc(v_v_2748_);
lean_inc(v_k_2747_);
lean_inc(v_size_2746_);
v_isSharedCheck_2823_ = !lean_is_exclusive(v_r_2571_);
if (v_isSharedCheck_2823_ == 0)
{
lean_object* v_unused_2824_; lean_object* v_unused_2825_; lean_object* v_unused_2826_; lean_object* v_unused_2827_; lean_object* v_unused_2828_; 
v_unused_2824_ = lean_ctor_get(v_r_2571_, 4);
lean_dec(v_unused_2824_);
v_unused_2825_ = lean_ctor_get(v_r_2571_, 3);
lean_dec(v_unused_2825_);
v_unused_2826_ = lean_ctor_get(v_r_2571_, 2);
lean_dec(v_unused_2826_);
v_unused_2827_ = lean_ctor_get(v_r_2571_, 1);
lean_dec(v_unused_2827_);
v_unused_2828_ = lean_ctor_get(v_r_2571_, 0);
lean_dec(v_unused_2828_);
v___x_2770_ = v_r_2571_;
v_isShared_2771_ = v_isSharedCheck_2823_;
goto v_resetjp_2769_;
}
else
{
lean_dec(v_r_2571_);
v___x_2770_ = lean_box(0);
v_isShared_2771_ = v_isSharedCheck_2823_;
goto v_resetjp_2769_;
}
v_resetjp_2769_:
{
lean_object* v_size_2772_; lean_object* v_k_2773_; lean_object* v_v_2774_; lean_object* v_l_2775_; lean_object* v_r_2776_; lean_object* v_size_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; uint8_t v___x_2780_; 
v_size_2772_ = lean_ctor_get(v_l_2749_, 0);
v_k_2773_ = lean_ctor_get(v_l_2749_, 1);
v_v_2774_ = lean_ctor_get(v_l_2749_, 2);
v_l_2775_ = lean_ctor_get(v_l_2749_, 3);
v_r_2776_ = lean_ctor_get(v_l_2749_, 4);
v_size_2777_ = lean_ctor_get(v_r_2750_, 0);
v___x_2778_ = lean_unsigned_to_nat(2u);
v___x_2779_ = lean_nat_mul(v___x_2778_, v_size_2777_);
v___x_2780_ = lean_nat_dec_lt(v_size_2772_, v___x_2779_);
lean_dec(v___x_2779_);
if (v___x_2780_ == 0)
{
lean_object* v___x_2782_; uint8_t v_isShared_2783_; uint8_t v_isSharedCheck_2808_; 
lean_inc(v_r_2776_);
lean_inc(v_l_2775_);
lean_inc(v_v_2774_);
lean_inc(v_k_2773_);
v_isSharedCheck_2808_ = !lean_is_exclusive(v_l_2749_);
if (v_isSharedCheck_2808_ == 0)
{
lean_object* v_unused_2809_; lean_object* v_unused_2810_; lean_object* v_unused_2811_; lean_object* v_unused_2812_; lean_object* v_unused_2813_; 
v_unused_2809_ = lean_ctor_get(v_l_2749_, 4);
lean_dec(v_unused_2809_);
v_unused_2810_ = lean_ctor_get(v_l_2749_, 3);
lean_dec(v_unused_2810_);
v_unused_2811_ = lean_ctor_get(v_l_2749_, 2);
lean_dec(v_unused_2811_);
v_unused_2812_ = lean_ctor_get(v_l_2749_, 1);
lean_dec(v_unused_2812_);
v_unused_2813_ = lean_ctor_get(v_l_2749_, 0);
lean_dec(v_unused_2813_);
v___x_2782_ = v_l_2749_;
v_isShared_2783_ = v_isSharedCheck_2808_;
goto v_resetjp_2781_;
}
else
{
lean_dec(v_l_2749_);
v___x_2782_ = lean_box(0);
v_isShared_2783_ = v_isSharedCheck_2808_;
goto v_resetjp_2781_;
}
v_resetjp_2781_:
{
lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___y_2787_; lean_object* v___y_2788_; lean_object* v___y_2789_; lean_object* v___y_2798_; 
v___x_2784_ = lean_nat_add(v___x_2751_, v_size_2760_);
v___x_2785_ = lean_nat_add(v___x_2784_, v_size_2746_);
lean_dec(v_size_2746_);
if (lean_obj_tag(v_l_2775_) == 0)
{
lean_object* v_size_2806_; 
v_size_2806_ = lean_ctor_get(v_l_2775_, 0);
lean_inc(v_size_2806_);
v___y_2798_ = v_size_2806_;
goto v___jp_2797_;
}
else
{
lean_object* v___x_2807_; 
v___x_2807_ = lean_unsigned_to_nat(0u);
v___y_2798_ = v___x_2807_;
goto v___jp_2797_;
}
v___jp_2786_:
{
lean_object* v___x_2790_; lean_object* v___x_2792_; 
v___x_2790_ = lean_nat_add(v___y_2787_, v___y_2789_);
lean_dec(v___y_2789_);
lean_dec(v___y_2787_);
if (v_isShared_2783_ == 0)
{
lean_ctor_set(v___x_2782_, 4, v_r_2750_);
lean_ctor_set(v___x_2782_, 3, v_r_2776_);
lean_ctor_set(v___x_2782_, 2, v_v_2748_);
lean_ctor_set(v___x_2782_, 1, v_k_2747_);
lean_ctor_set(v___x_2782_, 0, v___x_2790_);
v___x_2792_ = v___x_2782_;
goto v_reusejp_2791_;
}
else
{
lean_object* v_reuseFailAlloc_2796_; 
v_reuseFailAlloc_2796_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2796_, 0, v___x_2790_);
lean_ctor_set(v_reuseFailAlloc_2796_, 1, v_k_2747_);
lean_ctor_set(v_reuseFailAlloc_2796_, 2, v_v_2748_);
lean_ctor_set(v_reuseFailAlloc_2796_, 3, v_r_2776_);
lean_ctor_set(v_reuseFailAlloc_2796_, 4, v_r_2750_);
v___x_2792_ = v_reuseFailAlloc_2796_;
goto v_reusejp_2791_;
}
v_reusejp_2791_:
{
lean_object* v___x_2794_; 
if (v_isShared_2771_ == 0)
{
lean_ctor_set(v___x_2770_, 4, v___x_2792_);
lean_ctor_set(v___x_2770_, 3, v___y_2788_);
lean_ctor_set(v___x_2770_, 2, v_v_2774_);
lean_ctor_set(v___x_2770_, 1, v_k_2773_);
lean_ctor_set(v___x_2770_, 0, v___x_2785_);
v___x_2794_ = v___x_2770_;
goto v_reusejp_2793_;
}
else
{
lean_object* v_reuseFailAlloc_2795_; 
v_reuseFailAlloc_2795_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2795_, 0, v___x_2785_);
lean_ctor_set(v_reuseFailAlloc_2795_, 1, v_k_2773_);
lean_ctor_set(v_reuseFailAlloc_2795_, 2, v_v_2774_);
lean_ctor_set(v_reuseFailAlloc_2795_, 3, v___y_2788_);
lean_ctor_set(v_reuseFailAlloc_2795_, 4, v___x_2792_);
v___x_2794_ = v_reuseFailAlloc_2795_;
goto v_reusejp_2793_;
}
v_reusejp_2793_:
{
return v___x_2794_;
}
}
}
v___jp_2797_:
{
lean_object* v___x_2799_; lean_object* v___x_2801_; 
v___x_2799_ = lean_nat_add(v___x_2784_, v___y_2798_);
lean_dec(v___y_2798_);
lean_dec(v___x_2784_);
if (v_isShared_2755_ == 0)
{
lean_ctor_set(v___x_2754_, 4, v_l_2775_);
lean_ctor_set(v___x_2754_, 3, v_tree_2757_);
lean_ctor_set(v___x_2754_, 2, v_v_2759_);
lean_ctor_set(v___x_2754_, 1, v_k_2758_);
lean_ctor_set(v___x_2754_, 0, v___x_2799_);
v___x_2801_ = v___x_2754_;
goto v_reusejp_2800_;
}
else
{
lean_object* v_reuseFailAlloc_2805_; 
v_reuseFailAlloc_2805_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2805_, 0, v___x_2799_);
lean_ctor_set(v_reuseFailAlloc_2805_, 1, v_k_2758_);
lean_ctor_set(v_reuseFailAlloc_2805_, 2, v_v_2759_);
lean_ctor_set(v_reuseFailAlloc_2805_, 3, v_tree_2757_);
lean_ctor_set(v_reuseFailAlloc_2805_, 4, v_l_2775_);
v___x_2801_ = v_reuseFailAlloc_2805_;
goto v_reusejp_2800_;
}
v_reusejp_2800_:
{
lean_object* v___x_2802_; 
v___x_2802_ = lean_nat_add(v___x_2751_, v_size_2777_);
if (lean_obj_tag(v_r_2776_) == 0)
{
lean_object* v_size_2803_; 
v_size_2803_ = lean_ctor_get(v_r_2776_, 0);
lean_inc(v_size_2803_);
v___y_2787_ = v___x_2802_;
v___y_2788_ = v___x_2801_;
v___y_2789_ = v_size_2803_;
goto v___jp_2786_;
}
else
{
lean_object* v___x_2804_; 
v___x_2804_ = lean_unsigned_to_nat(0u);
v___y_2787_ = v___x_2802_;
v___y_2788_ = v___x_2801_;
v___y_2789_ = v___x_2804_;
goto v___jp_2786_;
}
}
}
}
}
else
{
lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2818_; 
v___x_2814_ = lean_nat_add(v___x_2751_, v_size_2760_);
v___x_2815_ = lean_nat_add(v___x_2814_, v_size_2746_);
lean_dec(v_size_2746_);
v___x_2816_ = lean_nat_add(v___x_2814_, v_size_2772_);
lean_dec(v___x_2814_);
if (v_isShared_2771_ == 0)
{
lean_ctor_set(v___x_2770_, 4, v_l_2749_);
lean_ctor_set(v___x_2770_, 3, v_tree_2757_);
lean_ctor_set(v___x_2770_, 2, v_v_2759_);
lean_ctor_set(v___x_2770_, 1, v_k_2758_);
lean_ctor_set(v___x_2770_, 0, v___x_2816_);
v___x_2818_ = v___x_2770_;
goto v_reusejp_2817_;
}
else
{
lean_object* v_reuseFailAlloc_2822_; 
v_reuseFailAlloc_2822_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2822_, 0, v___x_2816_);
lean_ctor_set(v_reuseFailAlloc_2822_, 1, v_k_2758_);
lean_ctor_set(v_reuseFailAlloc_2822_, 2, v_v_2759_);
lean_ctor_set(v_reuseFailAlloc_2822_, 3, v_tree_2757_);
lean_ctor_set(v_reuseFailAlloc_2822_, 4, v_l_2749_);
v___x_2818_ = v_reuseFailAlloc_2822_;
goto v_reusejp_2817_;
}
v_reusejp_2817_:
{
lean_object* v___x_2820_; 
if (v_isShared_2755_ == 0)
{
lean_ctor_set(v___x_2754_, 4, v_r_2750_);
lean_ctor_set(v___x_2754_, 3, v___x_2818_);
lean_ctor_set(v___x_2754_, 2, v_v_2748_);
lean_ctor_set(v___x_2754_, 1, v_k_2747_);
lean_ctor_set(v___x_2754_, 0, v___x_2815_);
v___x_2820_ = v___x_2754_;
goto v_reusejp_2819_;
}
else
{
lean_object* v_reuseFailAlloc_2821_; 
v_reuseFailAlloc_2821_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2821_, 0, v___x_2815_);
lean_ctor_set(v_reuseFailAlloc_2821_, 1, v_k_2747_);
lean_ctor_set(v_reuseFailAlloc_2821_, 2, v_v_2748_);
lean_ctor_set(v_reuseFailAlloc_2821_, 3, v___x_2818_);
lean_ctor_set(v_reuseFailAlloc_2821_, 4, v_r_2750_);
v___x_2820_ = v_reuseFailAlloc_2821_;
goto v_reusejp_2819_;
}
v_reusejp_2819_:
{
return v___x_2820_;
}
}
}
}
}
}
else
{
lean_object* v___x_2830_; uint8_t v_isShared_2831_; uint8_t v_isSharedCheck_2882_; 
lean_inc(v_r_2750_);
lean_inc(v_v_2748_);
lean_inc(v_k_2747_);
lean_inc(v_size_2746_);
v_isSharedCheck_2882_ = !lean_is_exclusive(v_r_2571_);
if (v_isSharedCheck_2882_ == 0)
{
lean_object* v_unused_2883_; lean_object* v_unused_2884_; lean_object* v_unused_2885_; lean_object* v_unused_2886_; lean_object* v_unused_2887_; 
v_unused_2883_ = lean_ctor_get(v_r_2571_, 4);
lean_dec(v_unused_2883_);
v_unused_2884_ = lean_ctor_get(v_r_2571_, 3);
lean_dec(v_unused_2884_);
v_unused_2885_ = lean_ctor_get(v_r_2571_, 2);
lean_dec(v_unused_2885_);
v_unused_2886_ = lean_ctor_get(v_r_2571_, 1);
lean_dec(v_unused_2886_);
v_unused_2887_ = lean_ctor_get(v_r_2571_, 0);
lean_dec(v_unused_2887_);
v___x_2830_ = v_r_2571_;
v_isShared_2831_ = v_isSharedCheck_2882_;
goto v_resetjp_2829_;
}
else
{
lean_dec(v_r_2571_);
v___x_2830_ = lean_box(0);
v_isShared_2831_ = v_isSharedCheck_2882_;
goto v_resetjp_2829_;
}
v_resetjp_2829_:
{
if (lean_obj_tag(v_l_2749_) == 0)
{
if (lean_obj_tag(v_r_2750_) == 0)
{
lean_object* v_k_2832_; lean_object* v_v_2833_; lean_object* v_size_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2838_; 
lean_inc(v_tree_2757_);
v_k_2832_ = lean_ctor_get(v___x_2756_, 0);
lean_inc(v_k_2832_);
v_v_2833_ = lean_ctor_get(v___x_2756_, 1);
lean_inc(v_v_2833_);
lean_dec_ref(v___x_2756_);
v_size_2834_ = lean_ctor_get(v_l_2749_, 0);
v___x_2835_ = lean_nat_add(v___x_2751_, v_size_2746_);
lean_dec(v_size_2746_);
v___x_2836_ = lean_nat_add(v___x_2751_, v_size_2834_);
if (v_isShared_2831_ == 0)
{
lean_ctor_set(v___x_2830_, 4, v_l_2749_);
lean_ctor_set(v___x_2830_, 3, v_tree_2757_);
lean_ctor_set(v___x_2830_, 2, v_v_2833_);
lean_ctor_set(v___x_2830_, 1, v_k_2832_);
lean_ctor_set(v___x_2830_, 0, v___x_2836_);
v___x_2838_ = v___x_2830_;
goto v_reusejp_2837_;
}
else
{
lean_object* v_reuseFailAlloc_2842_; 
v_reuseFailAlloc_2842_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2842_, 0, v___x_2836_);
lean_ctor_set(v_reuseFailAlloc_2842_, 1, v_k_2832_);
lean_ctor_set(v_reuseFailAlloc_2842_, 2, v_v_2833_);
lean_ctor_set(v_reuseFailAlloc_2842_, 3, v_tree_2757_);
lean_ctor_set(v_reuseFailAlloc_2842_, 4, v_l_2749_);
v___x_2838_ = v_reuseFailAlloc_2842_;
goto v_reusejp_2837_;
}
v_reusejp_2837_:
{
lean_object* v___x_2840_; 
if (v_isShared_2755_ == 0)
{
lean_ctor_set(v___x_2754_, 4, v_r_2750_);
lean_ctor_set(v___x_2754_, 3, v___x_2838_);
lean_ctor_set(v___x_2754_, 2, v_v_2748_);
lean_ctor_set(v___x_2754_, 1, v_k_2747_);
lean_ctor_set(v___x_2754_, 0, v___x_2835_);
v___x_2840_ = v___x_2754_;
goto v_reusejp_2839_;
}
else
{
lean_object* v_reuseFailAlloc_2841_; 
v_reuseFailAlloc_2841_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2841_, 0, v___x_2835_);
lean_ctor_set(v_reuseFailAlloc_2841_, 1, v_k_2747_);
lean_ctor_set(v_reuseFailAlloc_2841_, 2, v_v_2748_);
lean_ctor_set(v_reuseFailAlloc_2841_, 3, v___x_2838_);
lean_ctor_set(v_reuseFailAlloc_2841_, 4, v_r_2750_);
v___x_2840_ = v_reuseFailAlloc_2841_;
goto v_reusejp_2839_;
}
v_reusejp_2839_:
{
return v___x_2840_;
}
}
}
else
{
lean_object* v_k_2843_; lean_object* v_v_2844_; lean_object* v_k_2845_; lean_object* v_v_2846_; lean_object* v___x_2848_; uint8_t v_isShared_2849_; uint8_t v_isSharedCheck_2860_; 
lean_dec(v_size_2746_);
v_k_2843_ = lean_ctor_get(v___x_2756_, 0);
lean_inc(v_k_2843_);
v_v_2844_ = lean_ctor_get(v___x_2756_, 1);
lean_inc(v_v_2844_);
lean_dec_ref(v___x_2756_);
v_k_2845_ = lean_ctor_get(v_l_2749_, 1);
v_v_2846_ = lean_ctor_get(v_l_2749_, 2);
v_isSharedCheck_2860_ = !lean_is_exclusive(v_l_2749_);
if (v_isSharedCheck_2860_ == 0)
{
lean_object* v_unused_2861_; lean_object* v_unused_2862_; lean_object* v_unused_2863_; 
v_unused_2861_ = lean_ctor_get(v_l_2749_, 4);
lean_dec(v_unused_2861_);
v_unused_2862_ = lean_ctor_get(v_l_2749_, 3);
lean_dec(v_unused_2862_);
v_unused_2863_ = lean_ctor_get(v_l_2749_, 0);
lean_dec(v_unused_2863_);
v___x_2848_ = v_l_2749_;
v_isShared_2849_ = v_isSharedCheck_2860_;
goto v_resetjp_2847_;
}
else
{
lean_inc(v_v_2846_);
lean_inc(v_k_2845_);
lean_dec(v_l_2749_);
v___x_2848_ = lean_box(0);
v_isShared_2849_ = v_isSharedCheck_2860_;
goto v_resetjp_2847_;
}
v_resetjp_2847_:
{
lean_object* v___x_2850_; lean_object* v___x_2852_; 
v___x_2850_ = lean_unsigned_to_nat(3u);
if (v_isShared_2849_ == 0)
{
lean_ctor_set(v___x_2848_, 4, v_r_2750_);
lean_ctor_set(v___x_2848_, 3, v_r_2750_);
lean_ctor_set(v___x_2848_, 2, v_v_2844_);
lean_ctor_set(v___x_2848_, 1, v_k_2843_);
lean_ctor_set(v___x_2848_, 0, v___x_2751_);
v___x_2852_ = v___x_2848_;
goto v_reusejp_2851_;
}
else
{
lean_object* v_reuseFailAlloc_2859_; 
v_reuseFailAlloc_2859_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2859_, 0, v___x_2751_);
lean_ctor_set(v_reuseFailAlloc_2859_, 1, v_k_2843_);
lean_ctor_set(v_reuseFailAlloc_2859_, 2, v_v_2844_);
lean_ctor_set(v_reuseFailAlloc_2859_, 3, v_r_2750_);
lean_ctor_set(v_reuseFailAlloc_2859_, 4, v_r_2750_);
v___x_2852_ = v_reuseFailAlloc_2859_;
goto v_reusejp_2851_;
}
v_reusejp_2851_:
{
lean_object* v___x_2854_; 
if (v_isShared_2831_ == 0)
{
lean_ctor_set(v___x_2830_, 3, v_r_2750_);
lean_ctor_set(v___x_2830_, 0, v___x_2751_);
v___x_2854_ = v___x_2830_;
goto v_reusejp_2853_;
}
else
{
lean_object* v_reuseFailAlloc_2858_; 
v_reuseFailAlloc_2858_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2858_, 0, v___x_2751_);
lean_ctor_set(v_reuseFailAlloc_2858_, 1, v_k_2747_);
lean_ctor_set(v_reuseFailAlloc_2858_, 2, v_v_2748_);
lean_ctor_set(v_reuseFailAlloc_2858_, 3, v_r_2750_);
lean_ctor_set(v_reuseFailAlloc_2858_, 4, v_r_2750_);
v___x_2854_ = v_reuseFailAlloc_2858_;
goto v_reusejp_2853_;
}
v_reusejp_2853_:
{
lean_object* v___x_2856_; 
if (v_isShared_2755_ == 0)
{
lean_ctor_set(v___x_2754_, 4, v___x_2854_);
lean_ctor_set(v___x_2754_, 3, v___x_2852_);
lean_ctor_set(v___x_2754_, 2, v_v_2846_);
lean_ctor_set(v___x_2754_, 1, v_k_2845_);
lean_ctor_set(v___x_2754_, 0, v___x_2850_);
v___x_2856_ = v___x_2754_;
goto v_reusejp_2855_;
}
else
{
lean_object* v_reuseFailAlloc_2857_; 
v_reuseFailAlloc_2857_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2857_, 0, v___x_2850_);
lean_ctor_set(v_reuseFailAlloc_2857_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_2857_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_2857_, 3, v___x_2852_);
lean_ctor_set(v_reuseFailAlloc_2857_, 4, v___x_2854_);
v___x_2856_ = v_reuseFailAlloc_2857_;
goto v_reusejp_2855_;
}
v_reusejp_2855_:
{
return v___x_2856_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2750_) == 0)
{
lean_object* v_k_2864_; lean_object* v_v_2865_; lean_object* v___x_2866_; lean_object* v___x_2868_; 
lean_dec(v_size_2746_);
v_k_2864_ = lean_ctor_get(v___x_2756_, 0);
lean_inc(v_k_2864_);
v_v_2865_ = lean_ctor_get(v___x_2756_, 1);
lean_inc(v_v_2865_);
lean_dec_ref(v___x_2756_);
v___x_2866_ = lean_unsigned_to_nat(3u);
if (v_isShared_2831_ == 0)
{
lean_ctor_set(v___x_2830_, 4, v_l_2749_);
lean_ctor_set(v___x_2830_, 2, v_v_2865_);
lean_ctor_set(v___x_2830_, 1, v_k_2864_);
lean_ctor_set(v___x_2830_, 0, v___x_2751_);
v___x_2868_ = v___x_2830_;
goto v_reusejp_2867_;
}
else
{
lean_object* v_reuseFailAlloc_2872_; 
v_reuseFailAlloc_2872_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2872_, 0, v___x_2751_);
lean_ctor_set(v_reuseFailAlloc_2872_, 1, v_k_2864_);
lean_ctor_set(v_reuseFailAlloc_2872_, 2, v_v_2865_);
lean_ctor_set(v_reuseFailAlloc_2872_, 3, v_l_2749_);
lean_ctor_set(v_reuseFailAlloc_2872_, 4, v_l_2749_);
v___x_2868_ = v_reuseFailAlloc_2872_;
goto v_reusejp_2867_;
}
v_reusejp_2867_:
{
lean_object* v___x_2870_; 
if (v_isShared_2755_ == 0)
{
lean_ctor_set(v___x_2754_, 4, v_r_2750_);
lean_ctor_set(v___x_2754_, 3, v___x_2868_);
lean_ctor_set(v___x_2754_, 2, v_v_2748_);
lean_ctor_set(v___x_2754_, 1, v_k_2747_);
lean_ctor_set(v___x_2754_, 0, v___x_2866_);
v___x_2870_ = v___x_2754_;
goto v_reusejp_2869_;
}
else
{
lean_object* v_reuseFailAlloc_2871_; 
v_reuseFailAlloc_2871_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2871_, 0, v___x_2866_);
lean_ctor_set(v_reuseFailAlloc_2871_, 1, v_k_2747_);
lean_ctor_set(v_reuseFailAlloc_2871_, 2, v_v_2748_);
lean_ctor_set(v_reuseFailAlloc_2871_, 3, v___x_2868_);
lean_ctor_set(v_reuseFailAlloc_2871_, 4, v_r_2750_);
v___x_2870_ = v_reuseFailAlloc_2871_;
goto v_reusejp_2869_;
}
v_reusejp_2869_:
{
return v___x_2870_;
}
}
}
else
{
lean_object* v_k_2873_; lean_object* v_v_2874_; lean_object* v___x_2876_; 
v_k_2873_ = lean_ctor_get(v___x_2756_, 0);
lean_inc(v_k_2873_);
v_v_2874_ = lean_ctor_get(v___x_2756_, 1);
lean_inc(v_v_2874_);
lean_dec_ref(v___x_2756_);
if (v_isShared_2831_ == 0)
{
lean_ctor_set(v___x_2830_, 3, v_r_2750_);
v___x_2876_ = v___x_2830_;
goto v_reusejp_2875_;
}
else
{
lean_object* v_reuseFailAlloc_2881_; 
v_reuseFailAlloc_2881_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2881_, 0, v_size_2746_);
lean_ctor_set(v_reuseFailAlloc_2881_, 1, v_k_2747_);
lean_ctor_set(v_reuseFailAlloc_2881_, 2, v_v_2748_);
lean_ctor_set(v_reuseFailAlloc_2881_, 3, v_r_2750_);
lean_ctor_set(v_reuseFailAlloc_2881_, 4, v_r_2750_);
v___x_2876_ = v_reuseFailAlloc_2881_;
goto v_reusejp_2875_;
}
v_reusejp_2875_:
{
lean_object* v___x_2877_; lean_object* v___x_2879_; 
v___x_2877_ = lean_unsigned_to_nat(2u);
if (v_isShared_2755_ == 0)
{
lean_ctor_set(v___x_2754_, 4, v___x_2876_);
lean_ctor_set(v___x_2754_, 3, v_r_2750_);
lean_ctor_set(v___x_2754_, 2, v_v_2874_);
lean_ctor_set(v___x_2754_, 1, v_k_2873_);
lean_ctor_set(v___x_2754_, 0, v___x_2877_);
v___x_2879_ = v___x_2754_;
goto v_reusejp_2878_;
}
else
{
lean_object* v_reuseFailAlloc_2880_; 
v_reuseFailAlloc_2880_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2880_, 0, v___x_2877_);
lean_ctor_set(v_reuseFailAlloc_2880_, 1, v_k_2873_);
lean_ctor_set(v_reuseFailAlloc_2880_, 2, v_v_2874_);
lean_ctor_set(v_reuseFailAlloc_2880_, 3, v_r_2750_);
lean_ctor_set(v_reuseFailAlloc_2880_, 4, v___x_2876_);
v___x_2879_ = v_reuseFailAlloc_2880_;
goto v_reusejp_2878_;
}
v_reusejp_2878_:
{
return v___x_2879_;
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
lean_object* v___x_2895_; uint8_t v_isShared_2896_; uint8_t v_isSharedCheck_3046_; 
lean_inc(v_r_2750_);
lean_inc(v_v_2748_);
lean_inc(v_k_2747_);
v_isSharedCheck_3046_ = !lean_is_exclusive(v_r_2571_);
if (v_isSharedCheck_3046_ == 0)
{
lean_object* v_unused_3047_; lean_object* v_unused_3048_; lean_object* v_unused_3049_; lean_object* v_unused_3050_; lean_object* v_unused_3051_; 
v_unused_3047_ = lean_ctor_get(v_r_2571_, 4);
lean_dec(v_unused_3047_);
v_unused_3048_ = lean_ctor_get(v_r_2571_, 3);
lean_dec(v_unused_3048_);
v_unused_3049_ = lean_ctor_get(v_r_2571_, 2);
lean_dec(v_unused_3049_);
v_unused_3050_ = lean_ctor_get(v_r_2571_, 1);
lean_dec(v_unused_3050_);
v_unused_3051_ = lean_ctor_get(v_r_2571_, 0);
lean_dec(v_unused_3051_);
v___x_2895_ = v_r_2571_;
v_isShared_2896_ = v_isSharedCheck_3046_;
goto v_resetjp_2894_;
}
else
{
lean_dec(v_r_2571_);
v___x_2895_ = lean_box(0);
v_isShared_2896_ = v_isSharedCheck_3046_;
goto v_resetjp_2894_;
}
v_resetjp_2894_:
{
lean_object* v___x_2897_; lean_object* v_tree_2898_; 
v___x_2897_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_2747_, v_v_2748_, v_l_2749_, v_r_2750_);
v_tree_2898_ = lean_ctor_get(v___x_2897_, 2);
lean_inc(v_tree_2898_);
if (lean_obj_tag(v_tree_2898_) == 0)
{
lean_object* v_k_2899_; lean_object* v_v_2900_; lean_object* v_size_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; uint8_t v___x_2904_; 
v_k_2899_ = lean_ctor_get(v___x_2897_, 0);
lean_inc(v_k_2899_);
v_v_2900_ = lean_ctor_get(v___x_2897_, 1);
lean_inc(v_v_2900_);
lean_dec_ref(v___x_2897_);
v_size_2901_ = lean_ctor_get(v_tree_2898_, 0);
v___x_2902_ = lean_unsigned_to_nat(3u);
v___x_2903_ = lean_nat_mul(v___x_2902_, v_size_2901_);
v___x_2904_ = lean_nat_dec_lt(v___x_2903_, v_size_2741_);
lean_dec(v___x_2903_);
if (v___x_2904_ == 0)
{
lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2908_; 
lean_dec(v_r_2745_);
v___x_2905_ = lean_nat_add(v___x_2751_, v_size_2741_);
v___x_2906_ = lean_nat_add(v___x_2905_, v_size_2901_);
lean_dec(v___x_2905_);
if (v_isShared_2896_ == 0)
{
lean_ctor_set(v___x_2895_, 4, v_tree_2898_);
lean_ctor_set(v___x_2895_, 3, v_l_2570_);
lean_ctor_set(v___x_2895_, 2, v_v_2900_);
lean_ctor_set(v___x_2895_, 1, v_k_2899_);
lean_ctor_set(v___x_2895_, 0, v___x_2906_);
v___x_2908_ = v___x_2895_;
goto v_reusejp_2907_;
}
else
{
lean_object* v_reuseFailAlloc_2909_; 
v_reuseFailAlloc_2909_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2909_, 0, v___x_2906_);
lean_ctor_set(v_reuseFailAlloc_2909_, 1, v_k_2899_);
lean_ctor_set(v_reuseFailAlloc_2909_, 2, v_v_2900_);
lean_ctor_set(v_reuseFailAlloc_2909_, 3, v_l_2570_);
lean_ctor_set(v_reuseFailAlloc_2909_, 4, v_tree_2898_);
v___x_2908_ = v_reuseFailAlloc_2909_;
goto v_reusejp_2907_;
}
v_reusejp_2907_:
{
return v___x_2908_;
}
}
else
{
lean_object* v___x_2911_; uint8_t v_isShared_2912_; uint8_t v_isSharedCheck_2975_; 
lean_inc(v_l_2744_);
lean_inc(v_v_2743_);
lean_inc(v_k_2742_);
lean_inc(v_size_2741_);
v_isSharedCheck_2975_ = !lean_is_exclusive(v_l_2570_);
if (v_isSharedCheck_2975_ == 0)
{
lean_object* v_unused_2976_; lean_object* v_unused_2977_; lean_object* v_unused_2978_; lean_object* v_unused_2979_; lean_object* v_unused_2980_; 
v_unused_2976_ = lean_ctor_get(v_l_2570_, 4);
lean_dec(v_unused_2976_);
v_unused_2977_ = lean_ctor_get(v_l_2570_, 3);
lean_dec(v_unused_2977_);
v_unused_2978_ = lean_ctor_get(v_l_2570_, 2);
lean_dec(v_unused_2978_);
v_unused_2979_ = lean_ctor_get(v_l_2570_, 1);
lean_dec(v_unused_2979_);
v_unused_2980_ = lean_ctor_get(v_l_2570_, 0);
lean_dec(v_unused_2980_);
v___x_2911_ = v_l_2570_;
v_isShared_2912_ = v_isSharedCheck_2975_;
goto v_resetjp_2910_;
}
else
{
lean_dec(v_l_2570_);
v___x_2911_ = lean_box(0);
v_isShared_2912_ = v_isSharedCheck_2975_;
goto v_resetjp_2910_;
}
v_resetjp_2910_:
{
lean_object* v_size_2913_; lean_object* v_size_2914_; lean_object* v_k_2915_; lean_object* v_v_2916_; lean_object* v_l_2917_; lean_object* v_r_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; uint8_t v___x_2921_; 
v_size_2913_ = lean_ctor_get(v_l_2744_, 0);
v_size_2914_ = lean_ctor_get(v_r_2745_, 0);
v_k_2915_ = lean_ctor_get(v_r_2745_, 1);
v_v_2916_ = lean_ctor_get(v_r_2745_, 2);
v_l_2917_ = lean_ctor_get(v_r_2745_, 3);
v_r_2918_ = lean_ctor_get(v_r_2745_, 4);
v___x_2919_ = lean_unsigned_to_nat(2u);
v___x_2920_ = lean_nat_mul(v___x_2919_, v_size_2913_);
v___x_2921_ = lean_nat_dec_lt(v_size_2914_, v___x_2920_);
lean_dec(v___x_2920_);
if (v___x_2921_ == 0)
{
lean_object* v___x_2923_; uint8_t v_isShared_2924_; uint8_t v_isSharedCheck_2959_; 
lean_inc(v_r_2918_);
lean_inc(v_l_2917_);
lean_inc(v_v_2916_);
lean_inc(v_k_2915_);
lean_del_object(v___x_2911_);
v_isSharedCheck_2959_ = !lean_is_exclusive(v_r_2745_);
if (v_isSharedCheck_2959_ == 0)
{
lean_object* v_unused_2960_; lean_object* v_unused_2961_; lean_object* v_unused_2962_; lean_object* v_unused_2963_; lean_object* v_unused_2964_; 
v_unused_2960_ = lean_ctor_get(v_r_2745_, 4);
lean_dec(v_unused_2960_);
v_unused_2961_ = lean_ctor_get(v_r_2745_, 3);
lean_dec(v_unused_2961_);
v_unused_2962_ = lean_ctor_get(v_r_2745_, 2);
lean_dec(v_unused_2962_);
v_unused_2963_ = lean_ctor_get(v_r_2745_, 1);
lean_dec(v_unused_2963_);
v_unused_2964_ = lean_ctor_get(v_r_2745_, 0);
lean_dec(v_unused_2964_);
v___x_2923_ = v_r_2745_;
v_isShared_2924_ = v_isSharedCheck_2959_;
goto v_resetjp_2922_;
}
else
{
lean_dec(v_r_2745_);
v___x_2923_ = lean_box(0);
v_isShared_2924_ = v_isSharedCheck_2959_;
goto v_resetjp_2922_;
}
v_resetjp_2922_:
{
lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___y_2928_; lean_object* v___y_2929_; lean_object* v___y_2930_; lean_object* v___x_2947_; lean_object* v___y_2949_; 
v___x_2925_ = lean_nat_add(v___x_2751_, v_size_2741_);
lean_dec(v_size_2741_);
v___x_2926_ = lean_nat_add(v___x_2925_, v_size_2901_);
lean_dec(v___x_2925_);
v___x_2947_ = lean_nat_add(v___x_2751_, v_size_2913_);
if (lean_obj_tag(v_l_2917_) == 0)
{
lean_object* v_size_2957_; 
v_size_2957_ = lean_ctor_get(v_l_2917_, 0);
lean_inc(v_size_2957_);
v___y_2949_ = v_size_2957_;
goto v___jp_2948_;
}
else
{
lean_object* v___x_2958_; 
v___x_2958_ = lean_unsigned_to_nat(0u);
v___y_2949_ = v___x_2958_;
goto v___jp_2948_;
}
v___jp_2927_:
{
lean_object* v___x_2931_; lean_object* v___x_2933_; 
v___x_2931_ = lean_nat_add(v___y_2928_, v___y_2930_);
lean_dec(v___y_2930_);
lean_dec(v___y_2928_);
lean_inc_ref(v_tree_2898_);
if (v_isShared_2924_ == 0)
{
lean_ctor_set(v___x_2923_, 4, v_tree_2898_);
lean_ctor_set(v___x_2923_, 3, v_r_2918_);
lean_ctor_set(v___x_2923_, 2, v_v_2900_);
lean_ctor_set(v___x_2923_, 1, v_k_2899_);
lean_ctor_set(v___x_2923_, 0, v___x_2931_);
v___x_2933_ = v___x_2923_;
goto v_reusejp_2932_;
}
else
{
lean_object* v_reuseFailAlloc_2946_; 
v_reuseFailAlloc_2946_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2946_, 0, v___x_2931_);
lean_ctor_set(v_reuseFailAlloc_2946_, 1, v_k_2899_);
lean_ctor_set(v_reuseFailAlloc_2946_, 2, v_v_2900_);
lean_ctor_set(v_reuseFailAlloc_2946_, 3, v_r_2918_);
lean_ctor_set(v_reuseFailAlloc_2946_, 4, v_tree_2898_);
v___x_2933_ = v_reuseFailAlloc_2946_;
goto v_reusejp_2932_;
}
v_reusejp_2932_:
{
lean_object* v___x_2935_; uint8_t v_isShared_2936_; uint8_t v_isSharedCheck_2940_; 
v_isSharedCheck_2940_ = !lean_is_exclusive(v_tree_2898_);
if (v_isSharedCheck_2940_ == 0)
{
lean_object* v_unused_2941_; lean_object* v_unused_2942_; lean_object* v_unused_2943_; lean_object* v_unused_2944_; lean_object* v_unused_2945_; 
v_unused_2941_ = lean_ctor_get(v_tree_2898_, 4);
lean_dec(v_unused_2941_);
v_unused_2942_ = lean_ctor_get(v_tree_2898_, 3);
lean_dec(v_unused_2942_);
v_unused_2943_ = lean_ctor_get(v_tree_2898_, 2);
lean_dec(v_unused_2943_);
v_unused_2944_ = lean_ctor_get(v_tree_2898_, 1);
lean_dec(v_unused_2944_);
v_unused_2945_ = lean_ctor_get(v_tree_2898_, 0);
lean_dec(v_unused_2945_);
v___x_2935_ = v_tree_2898_;
v_isShared_2936_ = v_isSharedCheck_2940_;
goto v_resetjp_2934_;
}
else
{
lean_dec(v_tree_2898_);
v___x_2935_ = lean_box(0);
v_isShared_2936_ = v_isSharedCheck_2940_;
goto v_resetjp_2934_;
}
v_resetjp_2934_:
{
lean_object* v___x_2938_; 
if (v_isShared_2936_ == 0)
{
lean_ctor_set(v___x_2935_, 4, v___x_2933_);
lean_ctor_set(v___x_2935_, 3, v___y_2929_);
lean_ctor_set(v___x_2935_, 2, v_v_2916_);
lean_ctor_set(v___x_2935_, 1, v_k_2915_);
lean_ctor_set(v___x_2935_, 0, v___x_2926_);
v___x_2938_ = v___x_2935_;
goto v_reusejp_2937_;
}
else
{
lean_object* v_reuseFailAlloc_2939_; 
v_reuseFailAlloc_2939_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2939_, 0, v___x_2926_);
lean_ctor_set(v_reuseFailAlloc_2939_, 1, v_k_2915_);
lean_ctor_set(v_reuseFailAlloc_2939_, 2, v_v_2916_);
lean_ctor_set(v_reuseFailAlloc_2939_, 3, v___y_2929_);
lean_ctor_set(v_reuseFailAlloc_2939_, 4, v___x_2933_);
v___x_2938_ = v_reuseFailAlloc_2939_;
goto v_reusejp_2937_;
}
v_reusejp_2937_:
{
return v___x_2938_;
}
}
}
}
v___jp_2948_:
{
lean_object* v___x_2950_; lean_object* v___x_2952_; 
v___x_2950_ = lean_nat_add(v___x_2947_, v___y_2949_);
lean_dec(v___y_2949_);
lean_dec(v___x_2947_);
if (v_isShared_2896_ == 0)
{
lean_ctor_set(v___x_2895_, 4, v_l_2917_);
lean_ctor_set(v___x_2895_, 3, v_l_2744_);
lean_ctor_set(v___x_2895_, 2, v_v_2743_);
lean_ctor_set(v___x_2895_, 1, v_k_2742_);
lean_ctor_set(v___x_2895_, 0, v___x_2950_);
v___x_2952_ = v___x_2895_;
goto v_reusejp_2951_;
}
else
{
lean_object* v_reuseFailAlloc_2956_; 
v_reuseFailAlloc_2956_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2956_, 0, v___x_2950_);
lean_ctor_set(v_reuseFailAlloc_2956_, 1, v_k_2742_);
lean_ctor_set(v_reuseFailAlloc_2956_, 2, v_v_2743_);
lean_ctor_set(v_reuseFailAlloc_2956_, 3, v_l_2744_);
lean_ctor_set(v_reuseFailAlloc_2956_, 4, v_l_2917_);
v___x_2952_ = v_reuseFailAlloc_2956_;
goto v_reusejp_2951_;
}
v_reusejp_2951_:
{
lean_object* v___x_2953_; 
v___x_2953_ = lean_nat_add(v___x_2751_, v_size_2901_);
if (lean_obj_tag(v_r_2918_) == 0)
{
lean_object* v_size_2954_; 
v_size_2954_ = lean_ctor_get(v_r_2918_, 0);
lean_inc(v_size_2954_);
v___y_2928_ = v___x_2953_;
v___y_2929_ = v___x_2952_;
v___y_2930_ = v_size_2954_;
goto v___jp_2927_;
}
else
{
lean_object* v___x_2955_; 
v___x_2955_ = lean_unsigned_to_nat(0u);
v___y_2928_ = v___x_2953_;
v___y_2929_ = v___x_2952_;
v___y_2930_ = v___x_2955_;
goto v___jp_2927_;
}
}
}
}
}
else
{
lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2970_; 
v___x_2965_ = lean_nat_add(v___x_2751_, v_size_2741_);
lean_dec(v_size_2741_);
v___x_2966_ = lean_nat_add(v___x_2965_, v_size_2901_);
lean_dec(v___x_2965_);
v___x_2967_ = lean_nat_add(v___x_2751_, v_size_2901_);
v___x_2968_ = lean_nat_add(v___x_2967_, v_size_2914_);
lean_dec(v___x_2967_);
if (v_isShared_2896_ == 0)
{
lean_ctor_set(v___x_2895_, 4, v_tree_2898_);
lean_ctor_set(v___x_2895_, 3, v_r_2745_);
lean_ctor_set(v___x_2895_, 2, v_v_2900_);
lean_ctor_set(v___x_2895_, 1, v_k_2899_);
lean_ctor_set(v___x_2895_, 0, v___x_2968_);
v___x_2970_ = v___x_2895_;
goto v_reusejp_2969_;
}
else
{
lean_object* v_reuseFailAlloc_2974_; 
v_reuseFailAlloc_2974_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2974_, 0, v___x_2968_);
lean_ctor_set(v_reuseFailAlloc_2974_, 1, v_k_2899_);
lean_ctor_set(v_reuseFailAlloc_2974_, 2, v_v_2900_);
lean_ctor_set(v_reuseFailAlloc_2974_, 3, v_r_2745_);
lean_ctor_set(v_reuseFailAlloc_2974_, 4, v_tree_2898_);
v___x_2970_ = v_reuseFailAlloc_2974_;
goto v_reusejp_2969_;
}
v_reusejp_2969_:
{
lean_object* v___x_2972_; 
if (v_isShared_2912_ == 0)
{
lean_ctor_set(v___x_2911_, 4, v___x_2970_);
lean_ctor_set(v___x_2911_, 0, v___x_2966_);
v___x_2972_ = v___x_2911_;
goto v_reusejp_2971_;
}
else
{
lean_object* v_reuseFailAlloc_2973_; 
v_reuseFailAlloc_2973_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2973_, 0, v___x_2966_);
lean_ctor_set(v_reuseFailAlloc_2973_, 1, v_k_2742_);
lean_ctor_set(v_reuseFailAlloc_2973_, 2, v_v_2743_);
lean_ctor_set(v_reuseFailAlloc_2973_, 3, v_l_2744_);
lean_ctor_set(v_reuseFailAlloc_2973_, 4, v___x_2970_);
v___x_2972_ = v_reuseFailAlloc_2973_;
goto v_reusejp_2971_;
}
v_reusejp_2971_:
{
return v___x_2972_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_2744_) == 0)
{
lean_object* v___x_2982_; uint8_t v_isShared_2983_; uint8_t v_isSharedCheck_3004_; 
lean_inc_ref(v_l_2744_);
lean_inc(v_v_2743_);
lean_inc(v_k_2742_);
lean_inc(v_size_2741_);
v_isSharedCheck_3004_ = !lean_is_exclusive(v_l_2570_);
if (v_isSharedCheck_3004_ == 0)
{
lean_object* v_unused_3005_; lean_object* v_unused_3006_; lean_object* v_unused_3007_; lean_object* v_unused_3008_; lean_object* v_unused_3009_; 
v_unused_3005_ = lean_ctor_get(v_l_2570_, 4);
lean_dec(v_unused_3005_);
v_unused_3006_ = lean_ctor_get(v_l_2570_, 3);
lean_dec(v_unused_3006_);
v_unused_3007_ = lean_ctor_get(v_l_2570_, 2);
lean_dec(v_unused_3007_);
v_unused_3008_ = lean_ctor_get(v_l_2570_, 1);
lean_dec(v_unused_3008_);
v_unused_3009_ = lean_ctor_get(v_l_2570_, 0);
lean_dec(v_unused_3009_);
v___x_2982_ = v_l_2570_;
v_isShared_2983_ = v_isSharedCheck_3004_;
goto v_resetjp_2981_;
}
else
{
lean_dec(v_l_2570_);
v___x_2982_ = lean_box(0);
v_isShared_2983_ = v_isSharedCheck_3004_;
goto v_resetjp_2981_;
}
v_resetjp_2981_:
{
if (lean_obj_tag(v_r_2745_) == 0)
{
lean_object* v_k_2984_; lean_object* v_v_2985_; lean_object* v_size_2986_; lean_object* v___x_2987_; lean_object* v___x_2988_; lean_object* v___x_2990_; 
v_k_2984_ = lean_ctor_get(v___x_2897_, 0);
lean_inc(v_k_2984_);
v_v_2985_ = lean_ctor_get(v___x_2897_, 1);
lean_inc(v_v_2985_);
lean_dec_ref(v___x_2897_);
v_size_2986_ = lean_ctor_get(v_r_2745_, 0);
v___x_2987_ = lean_nat_add(v___x_2751_, v_size_2741_);
lean_dec(v_size_2741_);
v___x_2988_ = lean_nat_add(v___x_2751_, v_size_2986_);
if (v_isShared_2896_ == 0)
{
lean_ctor_set(v___x_2895_, 4, v_tree_2898_);
lean_ctor_set(v___x_2895_, 3, v_r_2745_);
lean_ctor_set(v___x_2895_, 2, v_v_2985_);
lean_ctor_set(v___x_2895_, 1, v_k_2984_);
lean_ctor_set(v___x_2895_, 0, v___x_2988_);
v___x_2990_ = v___x_2895_;
goto v_reusejp_2989_;
}
else
{
lean_object* v_reuseFailAlloc_2994_; 
v_reuseFailAlloc_2994_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2994_, 0, v___x_2988_);
lean_ctor_set(v_reuseFailAlloc_2994_, 1, v_k_2984_);
lean_ctor_set(v_reuseFailAlloc_2994_, 2, v_v_2985_);
lean_ctor_set(v_reuseFailAlloc_2994_, 3, v_r_2745_);
lean_ctor_set(v_reuseFailAlloc_2994_, 4, v_tree_2898_);
v___x_2990_ = v_reuseFailAlloc_2994_;
goto v_reusejp_2989_;
}
v_reusejp_2989_:
{
lean_object* v___x_2992_; 
if (v_isShared_2983_ == 0)
{
lean_ctor_set(v___x_2982_, 4, v___x_2990_);
lean_ctor_set(v___x_2982_, 0, v___x_2987_);
v___x_2992_ = v___x_2982_;
goto v_reusejp_2991_;
}
else
{
lean_object* v_reuseFailAlloc_2993_; 
v_reuseFailAlloc_2993_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2993_, 0, v___x_2987_);
lean_ctor_set(v_reuseFailAlloc_2993_, 1, v_k_2742_);
lean_ctor_set(v_reuseFailAlloc_2993_, 2, v_v_2743_);
lean_ctor_set(v_reuseFailAlloc_2993_, 3, v_l_2744_);
lean_ctor_set(v_reuseFailAlloc_2993_, 4, v___x_2990_);
v___x_2992_ = v_reuseFailAlloc_2993_;
goto v_reusejp_2991_;
}
v_reusejp_2991_:
{
return v___x_2992_;
}
}
}
else
{
lean_object* v_k_2995_; lean_object* v_v_2996_; lean_object* v___x_2997_; lean_object* v___x_2999_; 
lean_dec(v_size_2741_);
v_k_2995_ = lean_ctor_get(v___x_2897_, 0);
lean_inc(v_k_2995_);
v_v_2996_ = lean_ctor_get(v___x_2897_, 1);
lean_inc(v_v_2996_);
lean_dec_ref(v___x_2897_);
v___x_2997_ = lean_unsigned_to_nat(3u);
if (v_isShared_2896_ == 0)
{
lean_ctor_set(v___x_2895_, 4, v_r_2745_);
lean_ctor_set(v___x_2895_, 3, v_r_2745_);
lean_ctor_set(v___x_2895_, 2, v_v_2996_);
lean_ctor_set(v___x_2895_, 1, v_k_2995_);
lean_ctor_set(v___x_2895_, 0, v___x_2751_);
v___x_2999_ = v___x_2895_;
goto v_reusejp_2998_;
}
else
{
lean_object* v_reuseFailAlloc_3003_; 
v_reuseFailAlloc_3003_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3003_, 0, v___x_2751_);
lean_ctor_set(v_reuseFailAlloc_3003_, 1, v_k_2995_);
lean_ctor_set(v_reuseFailAlloc_3003_, 2, v_v_2996_);
lean_ctor_set(v_reuseFailAlloc_3003_, 3, v_r_2745_);
lean_ctor_set(v_reuseFailAlloc_3003_, 4, v_r_2745_);
v___x_2999_ = v_reuseFailAlloc_3003_;
goto v_reusejp_2998_;
}
v_reusejp_2998_:
{
lean_object* v___x_3001_; 
if (v_isShared_2983_ == 0)
{
lean_ctor_set(v___x_2982_, 4, v___x_2999_);
lean_ctor_set(v___x_2982_, 0, v___x_2997_);
v___x_3001_ = v___x_2982_;
goto v_reusejp_3000_;
}
else
{
lean_object* v_reuseFailAlloc_3002_; 
v_reuseFailAlloc_3002_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3002_, 0, v___x_2997_);
lean_ctor_set(v_reuseFailAlloc_3002_, 1, v_k_2742_);
lean_ctor_set(v_reuseFailAlloc_3002_, 2, v_v_2743_);
lean_ctor_set(v_reuseFailAlloc_3002_, 3, v_l_2744_);
lean_ctor_set(v_reuseFailAlloc_3002_, 4, v___x_2999_);
v___x_3001_ = v_reuseFailAlloc_3002_;
goto v_reusejp_3000_;
}
v_reusejp_3000_:
{
return v___x_3001_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2745_) == 0)
{
lean_object* v___x_3011_; uint8_t v_isShared_3012_; uint8_t v_isSharedCheck_3034_; 
lean_inc(v_l_2744_);
lean_inc(v_v_2743_);
lean_inc(v_k_2742_);
v_isSharedCheck_3034_ = !lean_is_exclusive(v_l_2570_);
if (v_isSharedCheck_3034_ == 0)
{
lean_object* v_unused_3035_; lean_object* v_unused_3036_; lean_object* v_unused_3037_; lean_object* v_unused_3038_; lean_object* v_unused_3039_; 
v_unused_3035_ = lean_ctor_get(v_l_2570_, 4);
lean_dec(v_unused_3035_);
v_unused_3036_ = lean_ctor_get(v_l_2570_, 3);
lean_dec(v_unused_3036_);
v_unused_3037_ = lean_ctor_get(v_l_2570_, 2);
lean_dec(v_unused_3037_);
v_unused_3038_ = lean_ctor_get(v_l_2570_, 1);
lean_dec(v_unused_3038_);
v_unused_3039_ = lean_ctor_get(v_l_2570_, 0);
lean_dec(v_unused_3039_);
v___x_3011_ = v_l_2570_;
v_isShared_3012_ = v_isSharedCheck_3034_;
goto v_resetjp_3010_;
}
else
{
lean_dec(v_l_2570_);
v___x_3011_ = lean_box(0);
v_isShared_3012_ = v_isSharedCheck_3034_;
goto v_resetjp_3010_;
}
v_resetjp_3010_:
{
lean_object* v_k_3013_; lean_object* v_v_3014_; lean_object* v_k_3015_; lean_object* v_v_3016_; lean_object* v___x_3018_; uint8_t v_isShared_3019_; uint8_t v_isSharedCheck_3030_; 
v_k_3013_ = lean_ctor_get(v___x_2897_, 0);
lean_inc(v_k_3013_);
v_v_3014_ = lean_ctor_get(v___x_2897_, 1);
lean_inc(v_v_3014_);
lean_dec_ref(v___x_2897_);
v_k_3015_ = lean_ctor_get(v_r_2745_, 1);
v_v_3016_ = lean_ctor_get(v_r_2745_, 2);
v_isSharedCheck_3030_ = !lean_is_exclusive(v_r_2745_);
if (v_isSharedCheck_3030_ == 0)
{
lean_object* v_unused_3031_; lean_object* v_unused_3032_; lean_object* v_unused_3033_; 
v_unused_3031_ = lean_ctor_get(v_r_2745_, 4);
lean_dec(v_unused_3031_);
v_unused_3032_ = lean_ctor_get(v_r_2745_, 3);
lean_dec(v_unused_3032_);
v_unused_3033_ = lean_ctor_get(v_r_2745_, 0);
lean_dec(v_unused_3033_);
v___x_3018_ = v_r_2745_;
v_isShared_3019_ = v_isSharedCheck_3030_;
goto v_resetjp_3017_;
}
else
{
lean_inc(v_v_3016_);
lean_inc(v_k_3015_);
lean_dec(v_r_2745_);
v___x_3018_ = lean_box(0);
v_isShared_3019_ = v_isSharedCheck_3030_;
goto v_resetjp_3017_;
}
v_resetjp_3017_:
{
lean_object* v___x_3020_; lean_object* v___x_3022_; 
v___x_3020_ = lean_unsigned_to_nat(3u);
if (v_isShared_3019_ == 0)
{
lean_ctor_set(v___x_3018_, 4, v_l_2744_);
lean_ctor_set(v___x_3018_, 3, v_l_2744_);
lean_ctor_set(v___x_3018_, 2, v_v_2743_);
lean_ctor_set(v___x_3018_, 1, v_k_2742_);
lean_ctor_set(v___x_3018_, 0, v___x_2751_);
v___x_3022_ = v___x_3018_;
goto v_reusejp_3021_;
}
else
{
lean_object* v_reuseFailAlloc_3029_; 
v_reuseFailAlloc_3029_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3029_, 0, v___x_2751_);
lean_ctor_set(v_reuseFailAlloc_3029_, 1, v_k_2742_);
lean_ctor_set(v_reuseFailAlloc_3029_, 2, v_v_2743_);
lean_ctor_set(v_reuseFailAlloc_3029_, 3, v_l_2744_);
lean_ctor_set(v_reuseFailAlloc_3029_, 4, v_l_2744_);
v___x_3022_ = v_reuseFailAlloc_3029_;
goto v_reusejp_3021_;
}
v_reusejp_3021_:
{
lean_object* v___x_3024_; 
if (v_isShared_2896_ == 0)
{
lean_ctor_set(v___x_2895_, 4, v_l_2744_);
lean_ctor_set(v___x_2895_, 3, v_l_2744_);
lean_ctor_set(v___x_2895_, 2, v_v_3014_);
lean_ctor_set(v___x_2895_, 1, v_k_3013_);
lean_ctor_set(v___x_2895_, 0, v___x_2751_);
v___x_3024_ = v___x_2895_;
goto v_reusejp_3023_;
}
else
{
lean_object* v_reuseFailAlloc_3028_; 
v_reuseFailAlloc_3028_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3028_, 0, v___x_2751_);
lean_ctor_set(v_reuseFailAlloc_3028_, 1, v_k_3013_);
lean_ctor_set(v_reuseFailAlloc_3028_, 2, v_v_3014_);
lean_ctor_set(v_reuseFailAlloc_3028_, 3, v_l_2744_);
lean_ctor_set(v_reuseFailAlloc_3028_, 4, v_l_2744_);
v___x_3024_ = v_reuseFailAlloc_3028_;
goto v_reusejp_3023_;
}
v_reusejp_3023_:
{
lean_object* v___x_3026_; 
if (v_isShared_3012_ == 0)
{
lean_ctor_set(v___x_3011_, 4, v___x_3024_);
lean_ctor_set(v___x_3011_, 3, v___x_3022_);
lean_ctor_set(v___x_3011_, 2, v_v_3016_);
lean_ctor_set(v___x_3011_, 1, v_k_3015_);
lean_ctor_set(v___x_3011_, 0, v___x_3020_);
v___x_3026_ = v___x_3011_;
goto v_reusejp_3025_;
}
else
{
lean_object* v_reuseFailAlloc_3027_; 
v_reuseFailAlloc_3027_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3027_, 0, v___x_3020_);
lean_ctor_set(v_reuseFailAlloc_3027_, 1, v_k_3015_);
lean_ctor_set(v_reuseFailAlloc_3027_, 2, v_v_3016_);
lean_ctor_set(v_reuseFailAlloc_3027_, 3, v___x_3022_);
lean_ctor_set(v_reuseFailAlloc_3027_, 4, v___x_3024_);
v___x_3026_ = v_reuseFailAlloc_3027_;
goto v_reusejp_3025_;
}
v_reusejp_3025_:
{
return v___x_3026_;
}
}
}
}
}
}
else
{
lean_object* v_k_3040_; lean_object* v_v_3041_; lean_object* v___x_3042_; lean_object* v___x_3044_; 
v_k_3040_ = lean_ctor_get(v___x_2897_, 0);
lean_inc(v_k_3040_);
v_v_3041_ = lean_ctor_get(v___x_2897_, 1);
lean_inc(v_v_3041_);
lean_dec_ref(v___x_2897_);
v___x_3042_ = lean_unsigned_to_nat(2u);
if (v_isShared_2896_ == 0)
{
lean_ctor_set(v___x_2895_, 4, v_r_2745_);
lean_ctor_set(v___x_2895_, 3, v_l_2570_);
lean_ctor_set(v___x_2895_, 2, v_v_3041_);
lean_ctor_set(v___x_2895_, 1, v_k_3040_);
lean_ctor_set(v___x_2895_, 0, v___x_3042_);
v___x_3044_ = v___x_2895_;
goto v_reusejp_3043_;
}
else
{
lean_object* v_reuseFailAlloc_3045_; 
v_reuseFailAlloc_3045_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3045_, 0, v___x_3042_);
lean_ctor_set(v_reuseFailAlloc_3045_, 1, v_k_3040_);
lean_ctor_set(v_reuseFailAlloc_3045_, 2, v_v_3041_);
lean_ctor_set(v_reuseFailAlloc_3045_, 3, v_l_2570_);
lean_ctor_set(v_reuseFailAlloc_3045_, 4, v_r_2745_);
v___x_3044_ = v_reuseFailAlloc_3045_;
goto v_reusejp_3043_;
}
v_reusejp_3043_:
{
return v___x_3044_;
}
}
}
}
}
}
}
else
{
return v_l_2570_;
}
}
else
{
return v_r_2571_;
}
}
}
else
{
lean_object* v_impl_3052_; lean_object* v___x_3053_; 
v_impl_3052_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_2566_, v_l_2570_);
v___x_3053_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_3052_) == 0)
{
if (lean_obj_tag(v_r_2571_) == 0)
{
lean_object* v_size_3054_; lean_object* v_size_3055_; lean_object* v_k_3056_; lean_object* v_v_3057_; lean_object* v_l_3058_; lean_object* v_r_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; uint8_t v___x_3062_; 
v_size_3054_ = lean_ctor_get(v_impl_3052_, 0);
v_size_3055_ = lean_ctor_get(v_r_2571_, 0);
v_k_3056_ = lean_ctor_get(v_r_2571_, 1);
v_v_3057_ = lean_ctor_get(v_r_2571_, 2);
v_l_3058_ = lean_ctor_get(v_r_2571_, 3);
lean_inc(v_l_3058_);
v_r_3059_ = lean_ctor_get(v_r_2571_, 4);
v___x_3060_ = lean_unsigned_to_nat(3u);
v___x_3061_ = lean_nat_mul(v___x_3060_, v_size_3054_);
v___x_3062_ = lean_nat_dec_lt(v___x_3061_, v_size_3055_);
lean_dec(v___x_3061_);
if (v___x_3062_ == 0)
{
lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___x_3066_; 
lean_dec(v_l_3058_);
v___x_3063_ = lean_nat_add(v___x_3053_, v_size_3054_);
v___x_3064_ = lean_nat_add(v___x_3063_, v_size_3055_);
lean_dec(v___x_3063_);
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 3, v_impl_3052_);
lean_ctor_set(v___x_2573_, 0, v___x_3064_);
v___x_3066_ = v___x_2573_;
goto v_reusejp_3065_;
}
else
{
lean_object* v_reuseFailAlloc_3067_; 
v_reuseFailAlloc_3067_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3067_, 0, v___x_3064_);
lean_ctor_set(v_reuseFailAlloc_3067_, 1, v_k_2568_);
lean_ctor_set(v_reuseFailAlloc_3067_, 2, v_v_2569_);
lean_ctor_set(v_reuseFailAlloc_3067_, 3, v_impl_3052_);
lean_ctor_set(v_reuseFailAlloc_3067_, 4, v_r_2571_);
v___x_3066_ = v_reuseFailAlloc_3067_;
goto v_reusejp_3065_;
}
v_reusejp_3065_:
{
return v___x_3066_;
}
}
else
{
lean_object* v___x_3069_; uint8_t v_isShared_3070_; uint8_t v_isSharedCheck_3131_; 
lean_inc(v_r_3059_);
lean_inc(v_v_3057_);
lean_inc(v_k_3056_);
lean_inc(v_size_3055_);
v_isSharedCheck_3131_ = !lean_is_exclusive(v_r_2571_);
if (v_isSharedCheck_3131_ == 0)
{
lean_object* v_unused_3132_; lean_object* v_unused_3133_; lean_object* v_unused_3134_; lean_object* v_unused_3135_; lean_object* v_unused_3136_; 
v_unused_3132_ = lean_ctor_get(v_r_2571_, 4);
lean_dec(v_unused_3132_);
v_unused_3133_ = lean_ctor_get(v_r_2571_, 3);
lean_dec(v_unused_3133_);
v_unused_3134_ = lean_ctor_get(v_r_2571_, 2);
lean_dec(v_unused_3134_);
v_unused_3135_ = lean_ctor_get(v_r_2571_, 1);
lean_dec(v_unused_3135_);
v_unused_3136_ = lean_ctor_get(v_r_2571_, 0);
lean_dec(v_unused_3136_);
v___x_3069_ = v_r_2571_;
v_isShared_3070_ = v_isSharedCheck_3131_;
goto v_resetjp_3068_;
}
else
{
lean_dec(v_r_2571_);
v___x_3069_ = lean_box(0);
v_isShared_3070_ = v_isSharedCheck_3131_;
goto v_resetjp_3068_;
}
v_resetjp_3068_:
{
lean_object* v_size_3071_; lean_object* v_k_3072_; lean_object* v_v_3073_; lean_object* v_l_3074_; lean_object* v_r_3075_; lean_object* v_size_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; uint8_t v___x_3079_; 
v_size_3071_ = lean_ctor_get(v_l_3058_, 0);
v_k_3072_ = lean_ctor_get(v_l_3058_, 1);
v_v_3073_ = lean_ctor_get(v_l_3058_, 2);
v_l_3074_ = lean_ctor_get(v_l_3058_, 3);
v_r_3075_ = lean_ctor_get(v_l_3058_, 4);
v_size_3076_ = lean_ctor_get(v_r_3059_, 0);
v___x_3077_ = lean_unsigned_to_nat(2u);
v___x_3078_ = lean_nat_mul(v___x_3077_, v_size_3076_);
v___x_3079_ = lean_nat_dec_lt(v_size_3071_, v___x_3078_);
lean_dec(v___x_3078_);
if (v___x_3079_ == 0)
{
lean_object* v___x_3081_; uint8_t v_isShared_3082_; uint8_t v_isSharedCheck_3107_; 
lean_inc(v_r_3075_);
lean_inc(v_l_3074_);
lean_inc(v_v_3073_);
lean_inc(v_k_3072_);
v_isSharedCheck_3107_ = !lean_is_exclusive(v_l_3058_);
if (v_isSharedCheck_3107_ == 0)
{
lean_object* v_unused_3108_; lean_object* v_unused_3109_; lean_object* v_unused_3110_; lean_object* v_unused_3111_; lean_object* v_unused_3112_; 
v_unused_3108_ = lean_ctor_get(v_l_3058_, 4);
lean_dec(v_unused_3108_);
v_unused_3109_ = lean_ctor_get(v_l_3058_, 3);
lean_dec(v_unused_3109_);
v_unused_3110_ = lean_ctor_get(v_l_3058_, 2);
lean_dec(v_unused_3110_);
v_unused_3111_ = lean_ctor_get(v_l_3058_, 1);
lean_dec(v_unused_3111_);
v_unused_3112_ = lean_ctor_get(v_l_3058_, 0);
lean_dec(v_unused_3112_);
v___x_3081_ = v_l_3058_;
v_isShared_3082_ = v_isSharedCheck_3107_;
goto v_resetjp_3080_;
}
else
{
lean_dec(v_l_3058_);
v___x_3081_ = lean_box(0);
v_isShared_3082_ = v_isSharedCheck_3107_;
goto v_resetjp_3080_;
}
v_resetjp_3080_:
{
lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v___y_3086_; lean_object* v___y_3087_; lean_object* v___y_3088_; lean_object* v___y_3097_; 
v___x_3083_ = lean_nat_add(v___x_3053_, v_size_3054_);
v___x_3084_ = lean_nat_add(v___x_3083_, v_size_3055_);
lean_dec(v_size_3055_);
if (lean_obj_tag(v_l_3074_) == 0)
{
lean_object* v_size_3105_; 
v_size_3105_ = lean_ctor_get(v_l_3074_, 0);
lean_inc(v_size_3105_);
v___y_3097_ = v_size_3105_;
goto v___jp_3096_;
}
else
{
lean_object* v___x_3106_; 
v___x_3106_ = lean_unsigned_to_nat(0u);
v___y_3097_ = v___x_3106_;
goto v___jp_3096_;
}
v___jp_3085_:
{
lean_object* v___x_3089_; lean_object* v___x_3091_; 
v___x_3089_ = lean_nat_add(v___y_3086_, v___y_3088_);
lean_dec(v___y_3088_);
lean_dec(v___y_3086_);
if (v_isShared_3082_ == 0)
{
lean_ctor_set(v___x_3081_, 4, v_r_3059_);
lean_ctor_set(v___x_3081_, 3, v_r_3075_);
lean_ctor_set(v___x_3081_, 2, v_v_3057_);
lean_ctor_set(v___x_3081_, 1, v_k_3056_);
lean_ctor_set(v___x_3081_, 0, v___x_3089_);
v___x_3091_ = v___x_3081_;
goto v_reusejp_3090_;
}
else
{
lean_object* v_reuseFailAlloc_3095_; 
v_reuseFailAlloc_3095_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3095_, 0, v___x_3089_);
lean_ctor_set(v_reuseFailAlloc_3095_, 1, v_k_3056_);
lean_ctor_set(v_reuseFailAlloc_3095_, 2, v_v_3057_);
lean_ctor_set(v_reuseFailAlloc_3095_, 3, v_r_3075_);
lean_ctor_set(v_reuseFailAlloc_3095_, 4, v_r_3059_);
v___x_3091_ = v_reuseFailAlloc_3095_;
goto v_reusejp_3090_;
}
v_reusejp_3090_:
{
lean_object* v___x_3093_; 
if (v_isShared_3070_ == 0)
{
lean_ctor_set(v___x_3069_, 4, v___x_3091_);
lean_ctor_set(v___x_3069_, 3, v___y_3087_);
lean_ctor_set(v___x_3069_, 2, v_v_3073_);
lean_ctor_set(v___x_3069_, 1, v_k_3072_);
lean_ctor_set(v___x_3069_, 0, v___x_3084_);
v___x_3093_ = v___x_3069_;
goto v_reusejp_3092_;
}
else
{
lean_object* v_reuseFailAlloc_3094_; 
v_reuseFailAlloc_3094_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3094_, 0, v___x_3084_);
lean_ctor_set(v_reuseFailAlloc_3094_, 1, v_k_3072_);
lean_ctor_set(v_reuseFailAlloc_3094_, 2, v_v_3073_);
lean_ctor_set(v_reuseFailAlloc_3094_, 3, v___y_3087_);
lean_ctor_set(v_reuseFailAlloc_3094_, 4, v___x_3091_);
v___x_3093_ = v_reuseFailAlloc_3094_;
goto v_reusejp_3092_;
}
v_reusejp_3092_:
{
return v___x_3093_;
}
}
}
v___jp_3096_:
{
lean_object* v___x_3098_; lean_object* v___x_3100_; 
v___x_3098_ = lean_nat_add(v___x_3083_, v___y_3097_);
lean_dec(v___y_3097_);
lean_dec(v___x_3083_);
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 4, v_l_3074_);
lean_ctor_set(v___x_2573_, 3, v_impl_3052_);
lean_ctor_set(v___x_2573_, 0, v___x_3098_);
v___x_3100_ = v___x_2573_;
goto v_reusejp_3099_;
}
else
{
lean_object* v_reuseFailAlloc_3104_; 
v_reuseFailAlloc_3104_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3104_, 0, v___x_3098_);
lean_ctor_set(v_reuseFailAlloc_3104_, 1, v_k_2568_);
lean_ctor_set(v_reuseFailAlloc_3104_, 2, v_v_2569_);
lean_ctor_set(v_reuseFailAlloc_3104_, 3, v_impl_3052_);
lean_ctor_set(v_reuseFailAlloc_3104_, 4, v_l_3074_);
v___x_3100_ = v_reuseFailAlloc_3104_;
goto v_reusejp_3099_;
}
v_reusejp_3099_:
{
lean_object* v___x_3101_; 
v___x_3101_ = lean_nat_add(v___x_3053_, v_size_3076_);
if (lean_obj_tag(v_r_3075_) == 0)
{
lean_object* v_size_3102_; 
v_size_3102_ = lean_ctor_get(v_r_3075_, 0);
lean_inc(v_size_3102_);
v___y_3086_ = v___x_3101_;
v___y_3087_ = v___x_3100_;
v___y_3088_ = v_size_3102_;
goto v___jp_3085_;
}
else
{
lean_object* v___x_3103_; 
v___x_3103_ = lean_unsigned_to_nat(0u);
v___y_3086_ = v___x_3101_;
v___y_3087_ = v___x_3100_;
v___y_3088_ = v___x_3103_;
goto v___jp_3085_;
}
}
}
}
}
else
{
lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3117_; 
lean_del_object(v___x_2573_);
v___x_3113_ = lean_nat_add(v___x_3053_, v_size_3054_);
v___x_3114_ = lean_nat_add(v___x_3113_, v_size_3055_);
lean_dec(v_size_3055_);
v___x_3115_ = lean_nat_add(v___x_3113_, v_size_3071_);
lean_dec(v___x_3113_);
lean_inc_ref(v_impl_3052_);
if (v_isShared_3070_ == 0)
{
lean_ctor_set(v___x_3069_, 4, v_l_3058_);
lean_ctor_set(v___x_3069_, 3, v_impl_3052_);
lean_ctor_set(v___x_3069_, 2, v_v_2569_);
lean_ctor_set(v___x_3069_, 1, v_k_2568_);
lean_ctor_set(v___x_3069_, 0, v___x_3115_);
v___x_3117_ = v___x_3069_;
goto v_reusejp_3116_;
}
else
{
lean_object* v_reuseFailAlloc_3130_; 
v_reuseFailAlloc_3130_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3130_, 0, v___x_3115_);
lean_ctor_set(v_reuseFailAlloc_3130_, 1, v_k_2568_);
lean_ctor_set(v_reuseFailAlloc_3130_, 2, v_v_2569_);
lean_ctor_set(v_reuseFailAlloc_3130_, 3, v_impl_3052_);
lean_ctor_set(v_reuseFailAlloc_3130_, 4, v_l_3058_);
v___x_3117_ = v_reuseFailAlloc_3130_;
goto v_reusejp_3116_;
}
v_reusejp_3116_:
{
lean_object* v___x_3119_; uint8_t v_isShared_3120_; uint8_t v_isSharedCheck_3124_; 
v_isSharedCheck_3124_ = !lean_is_exclusive(v_impl_3052_);
if (v_isSharedCheck_3124_ == 0)
{
lean_object* v_unused_3125_; lean_object* v_unused_3126_; lean_object* v_unused_3127_; lean_object* v_unused_3128_; lean_object* v_unused_3129_; 
v_unused_3125_ = lean_ctor_get(v_impl_3052_, 4);
lean_dec(v_unused_3125_);
v_unused_3126_ = lean_ctor_get(v_impl_3052_, 3);
lean_dec(v_unused_3126_);
v_unused_3127_ = lean_ctor_get(v_impl_3052_, 2);
lean_dec(v_unused_3127_);
v_unused_3128_ = lean_ctor_get(v_impl_3052_, 1);
lean_dec(v_unused_3128_);
v_unused_3129_ = lean_ctor_get(v_impl_3052_, 0);
lean_dec(v_unused_3129_);
v___x_3119_ = v_impl_3052_;
v_isShared_3120_ = v_isSharedCheck_3124_;
goto v_resetjp_3118_;
}
else
{
lean_dec(v_impl_3052_);
v___x_3119_ = lean_box(0);
v_isShared_3120_ = v_isSharedCheck_3124_;
goto v_resetjp_3118_;
}
v_resetjp_3118_:
{
lean_object* v___x_3122_; 
if (v_isShared_3120_ == 0)
{
lean_ctor_set(v___x_3119_, 4, v_r_3059_);
lean_ctor_set(v___x_3119_, 3, v___x_3117_);
lean_ctor_set(v___x_3119_, 2, v_v_3057_);
lean_ctor_set(v___x_3119_, 1, v_k_3056_);
lean_ctor_set(v___x_3119_, 0, v___x_3114_);
v___x_3122_ = v___x_3119_;
goto v_reusejp_3121_;
}
else
{
lean_object* v_reuseFailAlloc_3123_; 
v_reuseFailAlloc_3123_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3123_, 0, v___x_3114_);
lean_ctor_set(v_reuseFailAlloc_3123_, 1, v_k_3056_);
lean_ctor_set(v_reuseFailAlloc_3123_, 2, v_v_3057_);
lean_ctor_set(v_reuseFailAlloc_3123_, 3, v___x_3117_);
lean_ctor_set(v_reuseFailAlloc_3123_, 4, v_r_3059_);
v___x_3122_ = v_reuseFailAlloc_3123_;
goto v_reusejp_3121_;
}
v_reusejp_3121_:
{
return v___x_3122_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_3137_; lean_object* v___x_3138_; lean_object* v___x_3140_; 
v_size_3137_ = lean_ctor_get(v_impl_3052_, 0);
v___x_3138_ = lean_nat_add(v___x_3053_, v_size_3137_);
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 3, v_impl_3052_);
lean_ctor_set(v___x_2573_, 0, v___x_3138_);
v___x_3140_ = v___x_2573_;
goto v_reusejp_3139_;
}
else
{
lean_object* v_reuseFailAlloc_3141_; 
v_reuseFailAlloc_3141_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3141_, 0, v___x_3138_);
lean_ctor_set(v_reuseFailAlloc_3141_, 1, v_k_2568_);
lean_ctor_set(v_reuseFailAlloc_3141_, 2, v_v_2569_);
lean_ctor_set(v_reuseFailAlloc_3141_, 3, v_impl_3052_);
lean_ctor_set(v_reuseFailAlloc_3141_, 4, v_r_2571_);
v___x_3140_ = v_reuseFailAlloc_3141_;
goto v_reusejp_3139_;
}
v_reusejp_3139_:
{
return v___x_3140_;
}
}
}
else
{
if (lean_obj_tag(v_r_2571_) == 0)
{
lean_object* v_l_3142_; 
v_l_3142_ = lean_ctor_get(v_r_2571_, 3);
lean_inc(v_l_3142_);
if (lean_obj_tag(v_l_3142_) == 0)
{
lean_object* v_r_3143_; 
v_r_3143_ = lean_ctor_get(v_r_2571_, 4);
lean_inc(v_r_3143_);
if (lean_obj_tag(v_r_3143_) == 0)
{
lean_object* v_size_3144_; lean_object* v_k_3145_; lean_object* v_v_3146_; lean_object* v___x_3148_; uint8_t v_isShared_3149_; uint8_t v_isSharedCheck_3159_; 
v_size_3144_ = lean_ctor_get(v_r_2571_, 0);
v_k_3145_ = lean_ctor_get(v_r_2571_, 1);
v_v_3146_ = lean_ctor_get(v_r_2571_, 2);
v_isSharedCheck_3159_ = !lean_is_exclusive(v_r_2571_);
if (v_isSharedCheck_3159_ == 0)
{
lean_object* v_unused_3160_; lean_object* v_unused_3161_; 
v_unused_3160_ = lean_ctor_get(v_r_2571_, 4);
lean_dec(v_unused_3160_);
v_unused_3161_ = lean_ctor_get(v_r_2571_, 3);
lean_dec(v_unused_3161_);
v___x_3148_ = v_r_2571_;
v_isShared_3149_ = v_isSharedCheck_3159_;
goto v_resetjp_3147_;
}
else
{
lean_inc(v_v_3146_);
lean_inc(v_k_3145_);
lean_inc(v_size_3144_);
lean_dec(v_r_2571_);
v___x_3148_ = lean_box(0);
v_isShared_3149_ = v_isSharedCheck_3159_;
goto v_resetjp_3147_;
}
v_resetjp_3147_:
{
lean_object* v_size_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___x_3154_; 
v_size_3150_ = lean_ctor_get(v_l_3142_, 0);
v___x_3151_ = lean_nat_add(v___x_3053_, v_size_3144_);
lean_dec(v_size_3144_);
v___x_3152_ = lean_nat_add(v___x_3053_, v_size_3150_);
if (v_isShared_3149_ == 0)
{
lean_ctor_set(v___x_3148_, 4, v_l_3142_);
lean_ctor_set(v___x_3148_, 3, v_impl_3052_);
lean_ctor_set(v___x_3148_, 2, v_v_2569_);
lean_ctor_set(v___x_3148_, 1, v_k_2568_);
lean_ctor_set(v___x_3148_, 0, v___x_3152_);
v___x_3154_ = v___x_3148_;
goto v_reusejp_3153_;
}
else
{
lean_object* v_reuseFailAlloc_3158_; 
v_reuseFailAlloc_3158_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3158_, 0, v___x_3152_);
lean_ctor_set(v_reuseFailAlloc_3158_, 1, v_k_2568_);
lean_ctor_set(v_reuseFailAlloc_3158_, 2, v_v_2569_);
lean_ctor_set(v_reuseFailAlloc_3158_, 3, v_impl_3052_);
lean_ctor_set(v_reuseFailAlloc_3158_, 4, v_l_3142_);
v___x_3154_ = v_reuseFailAlloc_3158_;
goto v_reusejp_3153_;
}
v_reusejp_3153_:
{
lean_object* v___x_3156_; 
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 4, v_r_3143_);
lean_ctor_set(v___x_2573_, 3, v___x_3154_);
lean_ctor_set(v___x_2573_, 2, v_v_3146_);
lean_ctor_set(v___x_2573_, 1, v_k_3145_);
lean_ctor_set(v___x_2573_, 0, v___x_3151_);
v___x_3156_ = v___x_2573_;
goto v_reusejp_3155_;
}
else
{
lean_object* v_reuseFailAlloc_3157_; 
v_reuseFailAlloc_3157_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3157_, 0, v___x_3151_);
lean_ctor_set(v_reuseFailAlloc_3157_, 1, v_k_3145_);
lean_ctor_set(v_reuseFailAlloc_3157_, 2, v_v_3146_);
lean_ctor_set(v_reuseFailAlloc_3157_, 3, v___x_3154_);
lean_ctor_set(v_reuseFailAlloc_3157_, 4, v_r_3143_);
v___x_3156_ = v_reuseFailAlloc_3157_;
goto v_reusejp_3155_;
}
v_reusejp_3155_:
{
return v___x_3156_;
}
}
}
}
else
{
lean_object* v_k_3162_; lean_object* v_v_3163_; lean_object* v___x_3165_; uint8_t v_isShared_3166_; uint8_t v_isSharedCheck_3186_; 
v_k_3162_ = lean_ctor_get(v_r_2571_, 1);
v_v_3163_ = lean_ctor_get(v_r_2571_, 2);
v_isSharedCheck_3186_ = !lean_is_exclusive(v_r_2571_);
if (v_isSharedCheck_3186_ == 0)
{
lean_object* v_unused_3187_; lean_object* v_unused_3188_; lean_object* v_unused_3189_; 
v_unused_3187_ = lean_ctor_get(v_r_2571_, 4);
lean_dec(v_unused_3187_);
v_unused_3188_ = lean_ctor_get(v_r_2571_, 3);
lean_dec(v_unused_3188_);
v_unused_3189_ = lean_ctor_get(v_r_2571_, 0);
lean_dec(v_unused_3189_);
v___x_3165_ = v_r_2571_;
v_isShared_3166_ = v_isSharedCheck_3186_;
goto v_resetjp_3164_;
}
else
{
lean_inc(v_v_3163_);
lean_inc(v_k_3162_);
lean_dec(v_r_2571_);
v___x_3165_ = lean_box(0);
v_isShared_3166_ = v_isSharedCheck_3186_;
goto v_resetjp_3164_;
}
v_resetjp_3164_:
{
lean_object* v_k_3167_; lean_object* v_v_3168_; lean_object* v___x_3170_; uint8_t v_isShared_3171_; uint8_t v_isSharedCheck_3182_; 
v_k_3167_ = lean_ctor_get(v_l_3142_, 1);
v_v_3168_ = lean_ctor_get(v_l_3142_, 2);
v_isSharedCheck_3182_ = !lean_is_exclusive(v_l_3142_);
if (v_isSharedCheck_3182_ == 0)
{
lean_object* v_unused_3183_; lean_object* v_unused_3184_; lean_object* v_unused_3185_; 
v_unused_3183_ = lean_ctor_get(v_l_3142_, 4);
lean_dec(v_unused_3183_);
v_unused_3184_ = lean_ctor_get(v_l_3142_, 3);
lean_dec(v_unused_3184_);
v_unused_3185_ = lean_ctor_get(v_l_3142_, 0);
lean_dec(v_unused_3185_);
v___x_3170_ = v_l_3142_;
v_isShared_3171_ = v_isSharedCheck_3182_;
goto v_resetjp_3169_;
}
else
{
lean_inc(v_v_3168_);
lean_inc(v_k_3167_);
lean_dec(v_l_3142_);
v___x_3170_ = lean_box(0);
v_isShared_3171_ = v_isSharedCheck_3182_;
goto v_resetjp_3169_;
}
v_resetjp_3169_:
{
lean_object* v___x_3172_; lean_object* v___x_3174_; 
v___x_3172_ = lean_unsigned_to_nat(3u);
if (v_isShared_3171_ == 0)
{
lean_ctor_set(v___x_3170_, 4, v_r_3143_);
lean_ctor_set(v___x_3170_, 3, v_r_3143_);
lean_ctor_set(v___x_3170_, 2, v_v_2569_);
lean_ctor_set(v___x_3170_, 1, v_k_2568_);
lean_ctor_set(v___x_3170_, 0, v___x_3053_);
v___x_3174_ = v___x_3170_;
goto v_reusejp_3173_;
}
else
{
lean_object* v_reuseFailAlloc_3181_; 
v_reuseFailAlloc_3181_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3181_, 0, v___x_3053_);
lean_ctor_set(v_reuseFailAlloc_3181_, 1, v_k_2568_);
lean_ctor_set(v_reuseFailAlloc_3181_, 2, v_v_2569_);
lean_ctor_set(v_reuseFailAlloc_3181_, 3, v_r_3143_);
lean_ctor_set(v_reuseFailAlloc_3181_, 4, v_r_3143_);
v___x_3174_ = v_reuseFailAlloc_3181_;
goto v_reusejp_3173_;
}
v_reusejp_3173_:
{
lean_object* v___x_3176_; 
if (v_isShared_3166_ == 0)
{
lean_ctor_set(v___x_3165_, 3, v_r_3143_);
lean_ctor_set(v___x_3165_, 0, v___x_3053_);
v___x_3176_ = v___x_3165_;
goto v_reusejp_3175_;
}
else
{
lean_object* v_reuseFailAlloc_3180_; 
v_reuseFailAlloc_3180_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3180_, 0, v___x_3053_);
lean_ctor_set(v_reuseFailAlloc_3180_, 1, v_k_3162_);
lean_ctor_set(v_reuseFailAlloc_3180_, 2, v_v_3163_);
lean_ctor_set(v_reuseFailAlloc_3180_, 3, v_r_3143_);
lean_ctor_set(v_reuseFailAlloc_3180_, 4, v_r_3143_);
v___x_3176_ = v_reuseFailAlloc_3180_;
goto v_reusejp_3175_;
}
v_reusejp_3175_:
{
lean_object* v___x_3178_; 
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 4, v___x_3176_);
lean_ctor_set(v___x_2573_, 3, v___x_3174_);
lean_ctor_set(v___x_2573_, 2, v_v_3168_);
lean_ctor_set(v___x_2573_, 1, v_k_3167_);
lean_ctor_set(v___x_2573_, 0, v___x_3172_);
v___x_3178_ = v___x_2573_;
goto v_reusejp_3177_;
}
else
{
lean_object* v_reuseFailAlloc_3179_; 
v_reuseFailAlloc_3179_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3179_, 0, v___x_3172_);
lean_ctor_set(v_reuseFailAlloc_3179_, 1, v_k_3167_);
lean_ctor_set(v_reuseFailAlloc_3179_, 2, v_v_3168_);
lean_ctor_set(v_reuseFailAlloc_3179_, 3, v___x_3174_);
lean_ctor_set(v_reuseFailAlloc_3179_, 4, v___x_3176_);
v___x_3178_ = v_reuseFailAlloc_3179_;
goto v_reusejp_3177_;
}
v_reusejp_3177_:
{
return v___x_3178_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_3190_; 
v_r_3190_ = lean_ctor_get(v_r_2571_, 4);
lean_inc(v_r_3190_);
if (lean_obj_tag(v_r_3190_) == 0)
{
lean_object* v_k_3191_; lean_object* v_v_3192_; lean_object* v___x_3194_; uint8_t v_isShared_3195_; uint8_t v_isSharedCheck_3203_; 
v_k_3191_ = lean_ctor_get(v_r_2571_, 1);
v_v_3192_ = lean_ctor_get(v_r_2571_, 2);
v_isSharedCheck_3203_ = !lean_is_exclusive(v_r_2571_);
if (v_isSharedCheck_3203_ == 0)
{
lean_object* v_unused_3204_; lean_object* v_unused_3205_; lean_object* v_unused_3206_; 
v_unused_3204_ = lean_ctor_get(v_r_2571_, 4);
lean_dec(v_unused_3204_);
v_unused_3205_ = lean_ctor_get(v_r_2571_, 3);
lean_dec(v_unused_3205_);
v_unused_3206_ = lean_ctor_get(v_r_2571_, 0);
lean_dec(v_unused_3206_);
v___x_3194_ = v_r_2571_;
v_isShared_3195_ = v_isSharedCheck_3203_;
goto v_resetjp_3193_;
}
else
{
lean_inc(v_v_3192_);
lean_inc(v_k_3191_);
lean_dec(v_r_2571_);
v___x_3194_ = lean_box(0);
v_isShared_3195_ = v_isSharedCheck_3203_;
goto v_resetjp_3193_;
}
v_resetjp_3193_:
{
lean_object* v___x_3196_; lean_object* v___x_3198_; 
v___x_3196_ = lean_unsigned_to_nat(3u);
if (v_isShared_3195_ == 0)
{
lean_ctor_set(v___x_3194_, 4, v_l_3142_);
lean_ctor_set(v___x_3194_, 2, v_v_2569_);
lean_ctor_set(v___x_3194_, 1, v_k_2568_);
lean_ctor_set(v___x_3194_, 0, v___x_3053_);
v___x_3198_ = v___x_3194_;
goto v_reusejp_3197_;
}
else
{
lean_object* v_reuseFailAlloc_3202_; 
v_reuseFailAlloc_3202_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3202_, 0, v___x_3053_);
lean_ctor_set(v_reuseFailAlloc_3202_, 1, v_k_2568_);
lean_ctor_set(v_reuseFailAlloc_3202_, 2, v_v_2569_);
lean_ctor_set(v_reuseFailAlloc_3202_, 3, v_l_3142_);
lean_ctor_set(v_reuseFailAlloc_3202_, 4, v_l_3142_);
v___x_3198_ = v_reuseFailAlloc_3202_;
goto v_reusejp_3197_;
}
v_reusejp_3197_:
{
lean_object* v___x_3200_; 
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 4, v_r_3190_);
lean_ctor_set(v___x_2573_, 3, v___x_3198_);
lean_ctor_set(v___x_2573_, 2, v_v_3192_);
lean_ctor_set(v___x_2573_, 1, v_k_3191_);
lean_ctor_set(v___x_2573_, 0, v___x_3196_);
v___x_3200_ = v___x_2573_;
goto v_reusejp_3199_;
}
else
{
lean_object* v_reuseFailAlloc_3201_; 
v_reuseFailAlloc_3201_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3201_, 0, v___x_3196_);
lean_ctor_set(v_reuseFailAlloc_3201_, 1, v_k_3191_);
lean_ctor_set(v_reuseFailAlloc_3201_, 2, v_v_3192_);
lean_ctor_set(v_reuseFailAlloc_3201_, 3, v___x_3198_);
lean_ctor_set(v_reuseFailAlloc_3201_, 4, v_r_3190_);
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
else
{
lean_object* v_size_3207_; lean_object* v_k_3208_; lean_object* v_v_3209_; lean_object* v___x_3211_; uint8_t v_isShared_3212_; uint8_t v_isSharedCheck_3220_; 
v_size_3207_ = lean_ctor_get(v_r_2571_, 0);
v_k_3208_ = lean_ctor_get(v_r_2571_, 1);
v_v_3209_ = lean_ctor_get(v_r_2571_, 2);
v_isSharedCheck_3220_ = !lean_is_exclusive(v_r_2571_);
if (v_isSharedCheck_3220_ == 0)
{
lean_object* v_unused_3221_; lean_object* v_unused_3222_; 
v_unused_3221_ = lean_ctor_get(v_r_2571_, 4);
lean_dec(v_unused_3221_);
v_unused_3222_ = lean_ctor_get(v_r_2571_, 3);
lean_dec(v_unused_3222_);
v___x_3211_ = v_r_2571_;
v_isShared_3212_ = v_isSharedCheck_3220_;
goto v_resetjp_3210_;
}
else
{
lean_inc(v_v_3209_);
lean_inc(v_k_3208_);
lean_inc(v_size_3207_);
lean_dec(v_r_2571_);
v___x_3211_ = lean_box(0);
v_isShared_3212_ = v_isSharedCheck_3220_;
goto v_resetjp_3210_;
}
v_resetjp_3210_:
{
lean_object* v___x_3214_; 
if (v_isShared_3212_ == 0)
{
lean_ctor_set(v___x_3211_, 3, v_r_3190_);
v___x_3214_ = v___x_3211_;
goto v_reusejp_3213_;
}
else
{
lean_object* v_reuseFailAlloc_3219_; 
v_reuseFailAlloc_3219_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3219_, 0, v_size_3207_);
lean_ctor_set(v_reuseFailAlloc_3219_, 1, v_k_3208_);
lean_ctor_set(v_reuseFailAlloc_3219_, 2, v_v_3209_);
lean_ctor_set(v_reuseFailAlloc_3219_, 3, v_r_3190_);
lean_ctor_set(v_reuseFailAlloc_3219_, 4, v_r_3190_);
v___x_3214_ = v_reuseFailAlloc_3219_;
goto v_reusejp_3213_;
}
v_reusejp_3213_:
{
lean_object* v___x_3215_; lean_object* v___x_3217_; 
v___x_3215_ = lean_unsigned_to_nat(2u);
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 4, v___x_3214_);
lean_ctor_set(v___x_2573_, 3, v_r_3190_);
lean_ctor_set(v___x_2573_, 0, v___x_3215_);
v___x_3217_ = v___x_2573_;
goto v_reusejp_3216_;
}
else
{
lean_object* v_reuseFailAlloc_3218_; 
v_reuseFailAlloc_3218_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3218_, 0, v___x_3215_);
lean_ctor_set(v_reuseFailAlloc_3218_, 1, v_k_2568_);
lean_ctor_set(v_reuseFailAlloc_3218_, 2, v_v_2569_);
lean_ctor_set(v_reuseFailAlloc_3218_, 3, v_r_3190_);
lean_ctor_set(v_reuseFailAlloc_3218_, 4, v___x_3214_);
v___x_3217_ = v_reuseFailAlloc_3218_;
goto v_reusejp_3216_;
}
v_reusejp_3216_:
{
return v___x_3217_;
}
}
}
}
}
}
else
{
lean_object* v___x_3224_; 
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 3, v_r_2571_);
lean_ctor_set(v___x_2573_, 0, v___x_3053_);
v___x_3224_ = v___x_2573_;
goto v_reusejp_3223_;
}
else
{
lean_object* v_reuseFailAlloc_3225_; 
v_reuseFailAlloc_3225_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3225_, 0, v___x_3053_);
lean_ctor_set(v_reuseFailAlloc_3225_, 1, v_k_2568_);
lean_ctor_set(v_reuseFailAlloc_3225_, 2, v_v_2569_);
lean_ctor_set(v_reuseFailAlloc_3225_, 3, v_r_2571_);
lean_ctor_set(v_reuseFailAlloc_3225_, 4, v_r_2571_);
v___x_3224_ = v_reuseFailAlloc_3225_;
goto v_reusejp_3223_;
}
v_reusejp_3223_:
{
return v___x_3224_;
}
}
}
}
}
}
else
{
return v_t_2567_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg___boxed(lean_object* v_k_3228_, lean_object* v_t_3229_){
_start:
{
lean_object* v_res_3230_; 
v_res_3230_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_3228_, v_t_3229_);
lean_dec(v_k_3228_);
return v_res_3230_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_eraseJoinPointDecl(lean_object* v_ctx_3231_, lean_object* v_j_3232_){
_start:
{
lean_object* v_vars_3233_; lean_object* v_jps_3234_; lean_object* v___x_3236_; uint8_t v_isShared_3237_; uint8_t v_isSharedCheck_3242_; 
v_vars_3233_ = lean_ctor_get(v_ctx_3231_, 0);
v_jps_3234_ = lean_ctor_get(v_ctx_3231_, 1);
v_isSharedCheck_3242_ = !lean_is_exclusive(v_ctx_3231_);
if (v_isSharedCheck_3242_ == 0)
{
v___x_3236_ = v_ctx_3231_;
v_isShared_3237_ = v_isSharedCheck_3242_;
goto v_resetjp_3235_;
}
else
{
lean_inc(v_jps_3234_);
lean_inc(v_vars_3233_);
lean_dec(v_ctx_3231_);
v___x_3236_ = lean_box(0);
v_isShared_3237_ = v_isSharedCheck_3242_;
goto v_resetjp_3235_;
}
v_resetjp_3235_:
{
lean_object* v___x_3238_; lean_object* v___x_3240_; 
v___x_3238_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_j_3232_, v_jps_3234_);
if (v_isShared_3237_ == 0)
{
lean_ctor_set(v___x_3236_, 1, v___x_3238_);
v___x_3240_ = v___x_3236_;
goto v_reusejp_3239_;
}
else
{
lean_object* v_reuseFailAlloc_3241_; 
v_reuseFailAlloc_3241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3241_, 0, v_vars_3233_);
lean_ctor_set(v_reuseFailAlloc_3241_, 1, v___x_3238_);
v___x_3240_ = v_reuseFailAlloc_3241_;
goto v_reusejp_3239_;
}
v_reusejp_3239_:
{
return v___x_3240_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_eraseJoinPointDecl___boxed(lean_object* v_ctx_3243_, lean_object* v_j_3244_){
_start:
{
lean_object* v_res_3245_; 
v_res_3245_ = l_Lean_IR_LocalContext_eraseJoinPointDecl(v_ctx_3243_, v_j_3244_);
lean_dec(v_j_3244_);
return v_res_3245_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0(lean_object* v_00_u03b2_3246_, lean_object* v_k_3247_, lean_object* v_t_3248_, lean_object* v_h_3249_){
_start:
{
lean_object* v___x_3250_; 
v___x_3250_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_3247_, v_t_3248_);
return v___x_3250_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___boxed(lean_object* v_00_u03b2_3251_, lean_object* v_k_3252_, lean_object* v_t_3253_, lean_object* v_h_3254_){
_start:
{
lean_object* v_res_3255_; 
v_res_3255_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0(v_00_u03b2_3251_, v_k_3252_, v_t_3253_, v_h_3254_);
lean_dec(v_k_3252_);
return v_res_3255_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getType(lean_object* v_ctx_3256_, lean_object* v_x_3257_){
_start:
{
lean_object* v_vars_3258_; lean_object* v___x_3259_; 
v_vars_3258_ = lean_ctor_get(v_ctx_3256_, 0);
v___x_3259_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_3258_, v_x_3257_);
if (lean_obj_tag(v___x_3259_) == 0)
{
lean_object* v___x_3260_; 
v___x_3260_ = lean_box(0);
return v___x_3260_;
}
else
{
lean_object* v_val_3261_; lean_object* v___x_3263_; uint8_t v_isShared_3264_; uint8_t v_isSharedCheck_3269_; 
v_val_3261_ = lean_ctor_get(v___x_3259_, 0);
v_isSharedCheck_3269_ = !lean_is_exclusive(v___x_3259_);
if (v_isSharedCheck_3269_ == 0)
{
v___x_3263_ = v___x_3259_;
v_isShared_3264_ = v_isSharedCheck_3269_;
goto v_resetjp_3262_;
}
else
{
lean_inc(v_val_3261_);
lean_dec(v___x_3259_);
v___x_3263_ = lean_box(0);
v_isShared_3264_ = v_isSharedCheck_3269_;
goto v_resetjp_3262_;
}
v_resetjp_3262_:
{
lean_object* v_a_3265_; lean_object* v___x_3267_; 
v_a_3265_ = lean_ctor_get(v_val_3261_, 0);
lean_inc(v_a_3265_);
lean_dec(v_val_3261_);
if (v_isShared_3264_ == 0)
{
lean_ctor_set(v___x_3263_, 0, v_a_3265_);
v___x_3267_ = v___x_3263_;
goto v_reusejp_3266_;
}
else
{
lean_object* v_reuseFailAlloc_3268_; 
v_reuseFailAlloc_3268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3268_, 0, v_a_3265_);
v___x_3267_ = v_reuseFailAlloc_3268_;
goto v_reusejp_3266_;
}
v_reusejp_3266_:
{
return v___x_3267_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getType___boxed(lean_object* v_ctx_3270_, lean_object* v_x_3271_){
_start:
{
lean_object* v_res_3272_; 
v_res_3272_ = l_Lean_IR_LocalContext_getType(v_ctx_3270_, v_x_3271_);
lean_dec(v_x_3271_);
lean_dec_ref(v_ctx_3270_);
return v_res_3272_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getValue(lean_object* v_ctx_3273_, lean_object* v_x_3274_){
_start:
{
lean_object* v_vars_3275_; lean_object* v___x_3276_; 
v_vars_3275_ = lean_ctor_get(v_ctx_3273_, 0);
v___x_3276_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_3275_, v_x_3274_);
if (lean_obj_tag(v___x_3276_) == 0)
{
lean_object* v___x_3277_; 
v___x_3277_ = lean_box(0);
return v___x_3277_;
}
else
{
lean_object* v_val_3278_; lean_object* v___x_3280_; uint8_t v_isShared_3281_; uint8_t v_isSharedCheck_3287_; 
v_val_3278_ = lean_ctor_get(v___x_3276_, 0);
v_isSharedCheck_3287_ = !lean_is_exclusive(v___x_3276_);
if (v_isSharedCheck_3287_ == 0)
{
v___x_3280_ = v___x_3276_;
v_isShared_3281_ = v_isSharedCheck_3287_;
goto v_resetjp_3279_;
}
else
{
lean_inc(v_val_3278_);
lean_dec(v___x_3276_);
v___x_3280_ = lean_box(0);
v_isShared_3281_ = v_isSharedCheck_3287_;
goto v_resetjp_3279_;
}
v_resetjp_3279_:
{
if (lean_obj_tag(v_val_3278_) == 0)
{
lean_object* v___x_3282_; 
lean_dec_ref_known(v_val_3278_, 1);
lean_del_object(v___x_3280_);
v___x_3282_ = lean_box(0);
return v___x_3282_;
}
else
{
lean_object* v_a_3283_; lean_object* v___x_3285_; 
v_a_3283_ = lean_ctor_get(v_val_3278_, 1);
lean_inc_ref(v_a_3283_);
lean_dec_ref_known(v_val_3278_, 2);
if (v_isShared_3281_ == 0)
{
lean_ctor_set(v___x_3280_, 0, v_a_3283_);
v___x_3285_ = v___x_3280_;
goto v_reusejp_3284_;
}
else
{
lean_object* v_reuseFailAlloc_3286_; 
v_reuseFailAlloc_3286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3286_, 0, v_a_3283_);
v___x_3285_ = v_reuseFailAlloc_3286_;
goto v_reusejp_3284_;
}
v_reusejp_3284_:
{
return v___x_3285_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getValue___boxed(lean_object* v_ctx_3288_, lean_object* v_x_3289_){
_start:
{
lean_object* v_res_3290_; 
v_res_3290_ = l_Lean_IR_LocalContext_getValue(v_ctx_3288_, v_x_3289_);
lean_dec(v_x_3289_);
lean_dec_ref(v_ctx_3288_);
return v_res_3290_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_VarId_alphaEqv(lean_object* v_00_u03c1_3291_, lean_object* v_v_u2081_3292_, lean_object* v_v_u2082_3293_){
_start:
{
lean_object* v___x_3294_; 
v___x_3294_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_00_u03c1_3291_, v_v_u2081_3292_);
if (lean_obj_tag(v___x_3294_) == 0)
{
uint8_t v___x_3295_; 
v___x_3295_ = lean_nat_dec_eq(v_v_u2081_3292_, v_v_u2082_3293_);
return v___x_3295_;
}
else
{
lean_object* v_val_3296_; uint8_t v___x_3297_; 
v_val_3296_ = lean_ctor_get(v___x_3294_, 0);
lean_inc(v_val_3296_);
lean_dec_ref_known(v___x_3294_, 1);
v___x_3297_ = lean_nat_dec_eq(v_val_3296_, v_v_u2082_3293_);
lean_dec(v_val_3296_);
return v___x_3297_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_VarId_alphaEqv___boxed(lean_object* v_00_u03c1_3298_, lean_object* v_v_u2081_3299_, lean_object* v_v_u2082_3300_){
_start:
{
uint8_t v_res_3301_; lean_object* v_r_3302_; 
v_res_3301_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3298_, v_v_u2081_3299_, v_v_u2082_3300_);
lean_dec(v_v_u2082_3300_);
lean_dec(v_v_u2081_3299_);
lean_dec(v_00_u03c1_3298_);
v_r_3302_ = lean_box(v_res_3301_);
return v_r_3302_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Arg_alphaEqv(lean_object* v_00_u03c1_3305_, lean_object* v_x_3306_, lean_object* v_x_3307_){
_start:
{
if (lean_obj_tag(v_x_3306_) == 0)
{
if (lean_obj_tag(v_x_3307_) == 0)
{
lean_object* v_id_3308_; lean_object* v_id_3309_; uint8_t v___x_3310_; 
v_id_3308_ = lean_ctor_get(v_x_3306_, 0);
v_id_3309_ = lean_ctor_get(v_x_3307_, 0);
v___x_3310_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3305_, v_id_3308_, v_id_3309_);
return v___x_3310_;
}
else
{
uint8_t v___x_3311_; 
v___x_3311_ = 0;
return v___x_3311_;
}
}
else
{
if (lean_obj_tag(v_x_3307_) == 0)
{
uint8_t v___x_3312_; 
v___x_3312_ = 0;
return v___x_3312_;
}
else
{
uint8_t v___x_3313_; 
v___x_3313_ = 1;
return v___x_3313_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_alphaEqv___boxed(lean_object* v_00_u03c1_3314_, lean_object* v_x_3315_, lean_object* v_x_3316_){
_start:
{
uint8_t v_res_3317_; lean_object* v_r_3318_; 
v_res_3317_ = l_Lean_IR_Arg_alphaEqv(v_00_u03c1_3314_, v_x_3315_, v_x_3316_);
lean_dec(v_x_3316_);
lean_dec(v_x_3315_);
lean_dec(v_00_u03c1_3314_);
v_r_3318_ = lean_box(v_res_3317_);
return v_r_3318_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(lean_object* v_00_u03c1_3321_, lean_object* v_xs_3322_, lean_object* v_ys_3323_, lean_object* v_x_3324_){
_start:
{
lean_object* v_zero_3325_; uint8_t v_isZero_3326_; 
v_zero_3325_ = lean_unsigned_to_nat(0u);
v_isZero_3326_ = lean_nat_dec_eq(v_x_3324_, v_zero_3325_);
if (v_isZero_3326_ == 1)
{
lean_dec(v_x_3324_);
return v_isZero_3326_;
}
else
{
lean_object* v_one_3327_; lean_object* v_n_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; uint8_t v___x_3331_; 
v_one_3327_ = lean_unsigned_to_nat(1u);
v_n_3328_ = lean_nat_sub(v_x_3324_, v_one_3327_);
lean_dec(v_x_3324_);
v___x_3329_ = lean_array_fget_borrowed(v_xs_3322_, v_n_3328_);
v___x_3330_ = lean_array_fget_borrowed(v_ys_3323_, v_n_3328_);
v___x_3331_ = l_Lean_IR_Arg_alphaEqv(v_00_u03c1_3321_, v___x_3329_, v___x_3330_);
if (v___x_3331_ == 0)
{
lean_dec(v_n_3328_);
return v___x_3331_;
}
else
{
v_x_3324_ = v_n_3328_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg___boxed(lean_object* v_00_u03c1_3333_, lean_object* v_xs_3334_, lean_object* v_ys_3335_, lean_object* v_x_3336_){
_start:
{
uint8_t v_res_3337_; lean_object* v_r_3338_; 
v_res_3337_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(v_00_u03c1_3333_, v_xs_3334_, v_ys_3335_, v_x_3336_);
lean_dec_ref(v_ys_3335_);
lean_dec_ref(v_xs_3334_);
lean_dec(v_00_u03c1_3333_);
v_r_3338_ = lean_box(v_res_3337_);
return v_r_3338_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_args_alphaEqv(lean_object* v_00_u03c1_3339_, lean_object* v_args_u2081_3340_, lean_object* v_args_u2082_3341_){
_start:
{
lean_object* v___x_3342_; lean_object* v___x_3343_; uint8_t v___x_3344_; 
v___x_3342_ = lean_array_get_size(v_args_u2081_3340_);
v___x_3343_ = lean_array_get_size(v_args_u2082_3341_);
v___x_3344_ = lean_nat_dec_eq(v___x_3342_, v___x_3343_);
if (v___x_3344_ == 0)
{
return v___x_3344_;
}
else
{
uint8_t v___x_3345_; 
v___x_3345_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(v_00_u03c1_3339_, v_args_u2081_3340_, v_args_u2082_3341_, v___x_3342_);
return v___x_3345_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_args_alphaEqv___boxed(lean_object* v_00_u03c1_3346_, lean_object* v_args_u2081_3347_, lean_object* v_args_u2082_3348_){
_start:
{
uint8_t v_res_3349_; lean_object* v_r_3350_; 
v_res_3349_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3346_, v_args_u2081_3347_, v_args_u2082_3348_);
lean_dec_ref(v_args_u2082_3348_);
lean_dec_ref(v_args_u2081_3347_);
lean_dec(v_00_u03c1_3346_);
v_r_3350_ = lean_box(v_res_3349_);
return v_r_3350_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0(lean_object* v_00_u03c1_3351_, lean_object* v_xs_3352_, lean_object* v_ys_3353_, lean_object* v_hsz_3354_, lean_object* v_x_3355_, lean_object* v_x_3356_){
_start:
{
uint8_t v___x_3357_; 
v___x_3357_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(v_00_u03c1_3351_, v_xs_3352_, v_ys_3353_, v_x_3355_);
return v___x_3357_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___boxed(lean_object* v_00_u03c1_3358_, lean_object* v_xs_3359_, lean_object* v_ys_3360_, lean_object* v_hsz_3361_, lean_object* v_x_3362_, lean_object* v_x_3363_){
_start:
{
uint8_t v_res_3364_; lean_object* v_r_3365_; 
v_res_3364_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0(v_00_u03c1_3358_, v_xs_3359_, v_ys_3360_, v_hsz_3361_, v_x_3362_, v_x_3363_);
lean_dec_ref(v_ys_3360_);
lean_dec_ref(v_xs_3359_);
lean_dec(v_00_u03c1_3358_);
v_r_3365_ = lean_box(v_res_3364_);
return v_r_3365_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Expr_alphaEqv(lean_object* v_00_u03c1_3368_, lean_object* v_x_3369_, lean_object* v_x_3370_){
_start:
{
lean_object* v_n_u2081_3372_; lean_object* v_x_u2081_3373_; lean_object* v_n_u2082_3374_; lean_object* v_x_u2082_3375_; lean_object* v_c_u2081_3379_; lean_object* v_ys_u2081_3380_; lean_object* v_c_u2082_3381_; lean_object* v_ys_u2082_3382_; 
switch(lean_obj_tag(v_x_3369_))
{
case 0:
{
if (lean_obj_tag(v_x_3370_) == 0)
{
lean_object* v_i_3385_; lean_object* v_ys_3386_; lean_object* v_i_3387_; lean_object* v_ys_3388_; uint8_t v___x_3389_; 
v_i_3385_ = lean_ctor_get(v_x_3369_, 0);
v_ys_3386_ = lean_ctor_get(v_x_3369_, 1);
v_i_3387_ = lean_ctor_get(v_x_3370_, 0);
v_ys_3388_ = lean_ctor_get(v_x_3370_, 1);
v___x_3389_ = l_Lean_IR_instBEqCtorInfo_beq(v_i_3385_, v_i_3387_);
if (v___x_3389_ == 0)
{
return v___x_3389_;
}
else
{
uint8_t v___x_3390_; 
v___x_3390_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3368_, v_ys_3386_, v_ys_3388_);
return v___x_3390_;
}
}
else
{
uint8_t v___x_3391_; 
v___x_3391_ = 0;
return v___x_3391_;
}
}
case 1:
{
if (lean_obj_tag(v_x_3370_) == 1)
{
lean_object* v_n_3392_; lean_object* v_x_3393_; lean_object* v_n_3394_; lean_object* v_x_3395_; 
v_n_3392_ = lean_ctor_get(v_x_3369_, 0);
v_x_3393_ = lean_ctor_get(v_x_3369_, 1);
v_n_3394_ = lean_ctor_get(v_x_3370_, 0);
v_x_3395_ = lean_ctor_get(v_x_3370_, 1);
v_n_u2081_3372_ = v_n_3392_;
v_x_u2081_3373_ = v_x_3393_;
v_n_u2082_3374_ = v_n_3394_;
v_x_u2082_3375_ = v_x_3395_;
goto v___jp_3371_;
}
else
{
uint8_t v___x_3396_; 
v___x_3396_ = 0;
return v___x_3396_;
}
}
case 2:
{
if (lean_obj_tag(v_x_3370_) == 2)
{
lean_object* v_x_3397_; lean_object* v_i_3398_; uint8_t v_updtHeader_3399_; lean_object* v_ys_3400_; lean_object* v_x_3401_; lean_object* v_i_3402_; uint8_t v_updtHeader_3403_; lean_object* v_ys_3404_; uint8_t v___x_3405_; 
v_x_3397_ = lean_ctor_get(v_x_3369_, 0);
v_i_3398_ = lean_ctor_get(v_x_3369_, 1);
v_updtHeader_3399_ = lean_ctor_get_uint8(v_x_3369_, sizeof(void*)*3);
v_ys_3400_ = lean_ctor_get(v_x_3369_, 2);
v_x_3401_ = lean_ctor_get(v_x_3370_, 0);
v_i_3402_ = lean_ctor_get(v_x_3370_, 1);
v_updtHeader_3403_ = lean_ctor_get_uint8(v_x_3370_, sizeof(void*)*3);
v_ys_3404_ = lean_ctor_get(v_x_3370_, 2);
v___x_3405_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3368_, v_x_3397_, v_x_3401_);
if (v___x_3405_ == 0)
{
return v___x_3405_;
}
else
{
uint8_t v___x_3406_; 
v___x_3406_ = l_Lean_IR_instBEqCtorInfo_beq(v_i_3398_, v_i_3402_);
if (v___x_3406_ == 0)
{
return v___x_3406_;
}
else
{
if (v_updtHeader_3403_ == 0)
{
if (v_updtHeader_3399_ == 0)
{
uint8_t v___x_3407_; 
v___x_3407_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3368_, v_ys_3400_, v_ys_3404_);
return v___x_3407_;
}
else
{
return v_updtHeader_3403_;
}
}
else
{
if (v_updtHeader_3399_ == 0)
{
return v_updtHeader_3399_;
}
else
{
uint8_t v___x_3408_; 
v___x_3408_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3368_, v_ys_3400_, v_ys_3404_);
return v___x_3408_;
}
}
}
}
}
else
{
uint8_t v___x_3409_; 
v___x_3409_ = 0;
return v___x_3409_;
}
}
case 3:
{
if (lean_obj_tag(v_x_3370_) == 3)
{
lean_object* v_i_3410_; lean_object* v_x_3411_; lean_object* v_i_3412_; lean_object* v_x_3413_; 
v_i_3410_ = lean_ctor_get(v_x_3369_, 0);
v_x_3411_ = lean_ctor_get(v_x_3369_, 1);
v_i_3412_ = lean_ctor_get(v_x_3370_, 0);
v_x_3413_ = lean_ctor_get(v_x_3370_, 1);
v_n_u2081_3372_ = v_i_3410_;
v_x_u2081_3373_ = v_x_3411_;
v_n_u2082_3374_ = v_i_3412_;
v_x_u2082_3375_ = v_x_3413_;
goto v___jp_3371_;
}
else
{
uint8_t v___x_3414_; 
v___x_3414_ = 0;
return v___x_3414_;
}
}
case 4:
{
if (lean_obj_tag(v_x_3370_) == 4)
{
lean_object* v_i_3415_; lean_object* v_x_3416_; lean_object* v_i_3417_; lean_object* v_x_3418_; 
v_i_3415_ = lean_ctor_get(v_x_3369_, 0);
v_x_3416_ = lean_ctor_get(v_x_3369_, 1);
v_i_3417_ = lean_ctor_get(v_x_3370_, 0);
v_x_3418_ = lean_ctor_get(v_x_3370_, 1);
v_n_u2081_3372_ = v_i_3415_;
v_x_u2081_3373_ = v_x_3416_;
v_n_u2082_3374_ = v_i_3417_;
v_x_u2082_3375_ = v_x_3418_;
goto v___jp_3371_;
}
else
{
uint8_t v___x_3419_; 
v___x_3419_ = 0;
return v___x_3419_;
}
}
case 5:
{
if (lean_obj_tag(v_x_3370_) == 5)
{
lean_object* v_n_3420_; lean_object* v_offset_3421_; lean_object* v_x_3422_; lean_object* v_n_3423_; lean_object* v_offset_3424_; lean_object* v_x_3425_; uint8_t v___x_3426_; 
v_n_3420_ = lean_ctor_get(v_x_3369_, 0);
v_offset_3421_ = lean_ctor_get(v_x_3369_, 1);
v_x_3422_ = lean_ctor_get(v_x_3369_, 2);
v_n_3423_ = lean_ctor_get(v_x_3370_, 0);
v_offset_3424_ = lean_ctor_get(v_x_3370_, 1);
v_x_3425_ = lean_ctor_get(v_x_3370_, 2);
v___x_3426_ = lean_nat_dec_eq(v_n_3420_, v_n_3423_);
if (v___x_3426_ == 0)
{
return v___x_3426_;
}
else
{
uint8_t v___x_3427_; 
v___x_3427_ = lean_nat_dec_eq(v_offset_3421_, v_offset_3424_);
if (v___x_3427_ == 0)
{
return v___x_3427_;
}
else
{
uint8_t v___x_3428_; 
v___x_3428_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3368_, v_x_3422_, v_x_3425_);
return v___x_3428_;
}
}
}
else
{
uint8_t v___x_3429_; 
v___x_3429_ = 0;
return v___x_3429_;
}
}
case 6:
{
if (lean_obj_tag(v_x_3370_) == 6)
{
lean_object* v_c_3430_; lean_object* v_ys_3431_; lean_object* v_c_3432_; lean_object* v_ys_3433_; 
v_c_3430_ = lean_ctor_get(v_x_3369_, 0);
v_ys_3431_ = lean_ctor_get(v_x_3369_, 1);
v_c_3432_ = lean_ctor_get(v_x_3370_, 0);
v_ys_3433_ = lean_ctor_get(v_x_3370_, 1);
v_c_u2081_3379_ = v_c_3430_;
v_ys_u2081_3380_ = v_ys_3431_;
v_c_u2082_3381_ = v_c_3432_;
v_ys_u2082_3382_ = v_ys_3433_;
goto v___jp_3378_;
}
else
{
uint8_t v___x_3434_; 
v___x_3434_ = 0;
return v___x_3434_;
}
}
case 7:
{
if (lean_obj_tag(v_x_3370_) == 7)
{
lean_object* v_c_3435_; lean_object* v_ys_3436_; lean_object* v_c_3437_; lean_object* v_ys_3438_; 
v_c_3435_ = lean_ctor_get(v_x_3369_, 0);
v_ys_3436_ = lean_ctor_get(v_x_3369_, 1);
v_c_3437_ = lean_ctor_get(v_x_3370_, 0);
v_ys_3438_ = lean_ctor_get(v_x_3370_, 1);
v_c_u2081_3379_ = v_c_3435_;
v_ys_u2081_3380_ = v_ys_3436_;
v_c_u2082_3381_ = v_c_3437_;
v_ys_u2082_3382_ = v_ys_3438_;
goto v___jp_3378_;
}
else
{
uint8_t v___x_3439_; 
v___x_3439_ = 0;
return v___x_3439_;
}
}
case 8:
{
if (lean_obj_tag(v_x_3370_) == 8)
{
lean_object* v_x_3440_; lean_object* v_ys_3441_; lean_object* v_x_3442_; lean_object* v_ys_3443_; uint8_t v___x_3444_; 
v_x_3440_ = lean_ctor_get(v_x_3369_, 0);
v_ys_3441_ = lean_ctor_get(v_x_3369_, 1);
v_x_3442_ = lean_ctor_get(v_x_3370_, 0);
v_ys_3443_ = lean_ctor_get(v_x_3370_, 1);
v___x_3444_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3368_, v_x_3440_, v_x_3442_);
if (v___x_3444_ == 0)
{
return v___x_3444_;
}
else
{
uint8_t v___x_3445_; 
v___x_3445_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3368_, v_ys_3441_, v_ys_3443_);
return v___x_3445_;
}
}
else
{
uint8_t v___x_3446_; 
v___x_3446_ = 0;
return v___x_3446_;
}
}
case 9:
{
if (lean_obj_tag(v_x_3370_) == 9)
{
lean_object* v_ty_3447_; lean_object* v_x_3448_; lean_object* v_ty_3449_; lean_object* v_x_3450_; uint8_t v___x_3451_; 
v_ty_3447_ = lean_ctor_get(v_x_3369_, 0);
v_x_3448_ = lean_ctor_get(v_x_3369_, 1);
v_ty_3449_ = lean_ctor_get(v_x_3370_, 0);
v_x_3450_ = lean_ctor_get(v_x_3370_, 1);
v___x_3451_ = l_Lean_IR_instBEqIRType_beq(v_ty_3447_, v_ty_3449_);
if (v___x_3451_ == 0)
{
return v___x_3451_;
}
else
{
uint8_t v___x_3452_; 
v___x_3452_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3368_, v_x_3448_, v_x_3450_);
return v___x_3452_;
}
}
else
{
uint8_t v___x_3453_; 
v___x_3453_ = 0;
return v___x_3453_;
}
}
case 10:
{
if (lean_obj_tag(v_x_3370_) == 10)
{
lean_object* v_x_3454_; lean_object* v_x_3455_; uint8_t v___x_3456_; 
v_x_3454_ = lean_ctor_get(v_x_3369_, 0);
v_x_3455_ = lean_ctor_get(v_x_3370_, 0);
v___x_3456_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3368_, v_x_3454_, v_x_3455_);
return v___x_3456_;
}
else
{
uint8_t v___x_3457_; 
v___x_3457_ = 0;
return v___x_3457_;
}
}
case 11:
{
if (lean_obj_tag(v_x_3370_) == 11)
{
lean_object* v_v_3458_; lean_object* v_v_3459_; uint8_t v___x_3460_; 
v_v_3458_ = lean_ctor_get(v_x_3369_, 0);
v_v_3459_ = lean_ctor_get(v_x_3370_, 0);
v___x_3460_ = l_Lean_IR_instBEqLitVal_beq(v_v_3458_, v_v_3459_);
return v___x_3460_;
}
else
{
uint8_t v___x_3461_; 
v___x_3461_ = 0;
return v___x_3461_;
}
}
default: 
{
if (lean_obj_tag(v_x_3370_) == 12)
{
lean_object* v_x_3462_; lean_object* v_x_3463_; uint8_t v___x_3464_; 
v_x_3462_ = lean_ctor_get(v_x_3369_, 0);
v_x_3463_ = lean_ctor_get(v_x_3370_, 0);
v___x_3464_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3368_, v_x_3462_, v_x_3463_);
return v___x_3464_;
}
else
{
uint8_t v___x_3465_; 
v___x_3465_ = 0;
return v___x_3465_;
}
}
}
v___jp_3371_:
{
uint8_t v___x_3376_; 
v___x_3376_ = lean_nat_dec_eq(v_n_u2081_3372_, v_n_u2082_3374_);
if (v___x_3376_ == 0)
{
return v___x_3376_;
}
else
{
uint8_t v___x_3377_; 
v___x_3377_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3368_, v_x_u2081_3373_, v_x_u2082_3375_);
return v___x_3377_;
}
}
v___jp_3378_:
{
uint8_t v___x_3383_; 
v___x_3383_ = lean_name_eq(v_c_u2081_3379_, v_c_u2082_3381_);
if (v___x_3383_ == 0)
{
return v___x_3383_;
}
else
{
uint8_t v___x_3384_; 
v___x_3384_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3368_, v_ys_u2081_3380_, v_ys_u2082_3382_);
return v___x_3384_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_alphaEqv___boxed(lean_object* v_00_u03c1_3466_, lean_object* v_x_3467_, lean_object* v_x_3468_){
_start:
{
uint8_t v_res_3469_; lean_object* v_r_3470_; 
v_res_3469_ = l_Lean_IR_Expr_alphaEqv(v_00_u03c1_3466_, v_x_3467_, v_x_3468_);
lean_dec_ref(v_x_3468_);
lean_dec_ref(v_x_3467_);
lean_dec(v_00_u03c1_3466_);
v_r_3470_ = lean_box(v_res_3469_);
return v_r_3470_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addVarRename(lean_object* v_00_u03c1_3473_, lean_object* v_x_u2081_3474_, lean_object* v_x_u2082_3475_){
_start:
{
uint8_t v___x_3476_; 
v___x_3476_ = lean_nat_dec_eq(v_x_u2081_3474_, v_x_u2082_3475_);
if (v___x_3476_ == 0)
{
lean_object* v___x_3477_; 
v___x_3477_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_x_u2081_3474_, v_x_u2082_3475_, v_00_u03c1_3473_);
return v___x_3477_;
}
else
{
lean_dec(v_x_u2082_3475_);
lean_dec(v_x_u2081_3474_);
return v_00_u03c1_3473_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addParamRename(lean_object* v_00_u03c1_3478_, lean_object* v_p_u2081_3479_, lean_object* v_p_u2082_3480_){
_start:
{
lean_object* v_x_3481_; uint8_t v_borrow_3482_; lean_object* v_ty_3483_; lean_object* v_x_3484_; uint8_t v_borrow_3485_; lean_object* v_ty_3486_; uint8_t v___x_3490_; 
v_x_3481_ = lean_ctor_get(v_p_u2081_3479_, 0);
lean_inc(v_x_3481_);
v_borrow_3482_ = lean_ctor_get_uint8(v_p_u2081_3479_, sizeof(void*)*2);
v_ty_3483_ = lean_ctor_get(v_p_u2081_3479_, 1);
lean_inc(v_ty_3483_);
lean_dec_ref(v_p_u2081_3479_);
v_x_3484_ = lean_ctor_get(v_p_u2082_3480_, 0);
lean_inc(v_x_3484_);
v_borrow_3485_ = lean_ctor_get_uint8(v_p_u2082_3480_, sizeof(void*)*2);
v_ty_3486_ = lean_ctor_get(v_p_u2082_3480_, 1);
lean_inc(v_ty_3486_);
lean_dec_ref(v_p_u2082_3480_);
v___x_3490_ = l_Lean_IR_instBEqIRType_beq(v_ty_3483_, v_ty_3486_);
lean_dec(v_ty_3486_);
lean_dec(v_ty_3483_);
if (v___x_3490_ == 0)
{
lean_object* v___x_3491_; 
lean_dec(v_x_3484_);
lean_dec(v_x_3481_);
lean_dec(v_00_u03c1_3478_);
v___x_3491_ = lean_box(0);
return v___x_3491_;
}
else
{
if (v_borrow_3485_ == 0)
{
if (v_borrow_3482_ == 0)
{
goto v___jp_3487_;
}
else
{
lean_object* v___x_3492_; 
lean_dec(v_x_3484_);
lean_dec(v_x_3481_);
lean_dec(v_00_u03c1_3478_);
v___x_3492_ = lean_box(0);
return v___x_3492_;
}
}
else
{
if (v_borrow_3482_ == 0)
{
lean_object* v___x_3493_; 
lean_dec(v_x_3484_);
lean_dec(v_x_3481_);
lean_dec(v_00_u03c1_3478_);
v___x_3493_ = lean_box(0);
return v___x_3493_;
}
else
{
goto v___jp_3487_;
}
}
}
v___jp_3487_:
{
lean_object* v___x_3488_; lean_object* v___x_3489_; 
v___x_3488_ = l_Lean_IR_addVarRename(v_00_u03c1_3478_, v_x_3481_, v_x_3484_);
v___x_3489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3489_, 0, v___x_3488_);
return v___x_3489_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(lean_object* v_upperBound_3494_, lean_object* v_ps_u2081_3495_, lean_object* v_ps_u2082_3496_, lean_object* v_a_3497_, lean_object* v_b_3498_){
_start:
{
uint8_t v___x_3499_; 
v___x_3499_ = lean_nat_dec_lt(v_a_3497_, v_upperBound_3494_);
if (v___x_3499_ == 0)
{
lean_object* v___x_3500_; 
lean_dec(v_a_3497_);
v___x_3500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3500_, 0, v_b_3498_);
return v___x_3500_;
}
else
{
lean_object* v___x_3501_; lean_object* v___x_3502_; lean_object* v___x_3503_; lean_object* v___x_3504_; 
v___x_3501_ = ((lean_object*)(l_Lean_IR_instInhabitedParam_default));
v___x_3502_ = lean_array_get_borrowed(v___x_3501_, v_ps_u2081_3495_, v_a_3497_);
v___x_3503_ = lean_array_get_borrowed(v___x_3501_, v_ps_u2082_3496_, v_a_3497_);
lean_inc(v___x_3503_);
lean_inc(v___x_3502_);
v___x_3504_ = l_Lean_IR_addParamRename(v_b_3498_, v___x_3502_, v___x_3503_);
if (lean_obj_tag(v___x_3504_) == 0)
{
lean_dec(v_a_3497_);
return v___x_3504_;
}
else
{
lean_object* v_val_3505_; lean_object* v___x_3506_; lean_object* v___x_3507_; 
v_val_3505_ = lean_ctor_get(v___x_3504_, 0);
lean_inc(v_val_3505_);
lean_dec_ref_known(v___x_3504_, 1);
v___x_3506_ = lean_unsigned_to_nat(1u);
v___x_3507_ = lean_nat_add(v_a_3497_, v___x_3506_);
lean_dec(v_a_3497_);
v_a_3497_ = v___x_3507_;
v_b_3498_ = v_val_3505_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg___boxed(lean_object* v_upperBound_3509_, lean_object* v_ps_u2081_3510_, lean_object* v_ps_u2082_3511_, lean_object* v_a_3512_, lean_object* v_b_3513_){
_start:
{
lean_object* v_res_3514_; 
v_res_3514_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(v_upperBound_3509_, v_ps_u2081_3510_, v_ps_u2082_3511_, v_a_3512_, v_b_3513_);
lean_dec_ref(v_ps_u2082_3511_);
lean_dec_ref(v_ps_u2081_3510_);
lean_dec(v_upperBound_3509_);
return v_res_3514_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addParamsRename(lean_object* v_00_u03c1_3515_, lean_object* v_ps_u2081_3516_, lean_object* v_ps_u2082_3517_){
_start:
{
lean_object* v___x_3518_; lean_object* v___x_3519_; uint8_t v___x_3520_; 
v___x_3518_ = lean_array_get_size(v_ps_u2081_3516_);
v___x_3519_ = lean_array_get_size(v_ps_u2082_3517_);
v___x_3520_ = lean_nat_dec_eq(v___x_3518_, v___x_3519_);
if (v___x_3520_ == 0)
{
lean_object* v___x_3521_; 
lean_dec(v_00_u03c1_3515_);
v___x_3521_ = lean_box(0);
return v___x_3521_;
}
else
{
lean_object* v___x_3522_; lean_object* v___x_3523_; 
v___x_3522_ = lean_unsigned_to_nat(0u);
v___x_3523_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(v___x_3518_, v_ps_u2081_3516_, v_ps_u2082_3517_, v___x_3522_, v_00_u03c1_3515_);
return v___x_3523_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addParamsRename___boxed(lean_object* v_00_u03c1_3524_, lean_object* v_ps_u2081_3525_, lean_object* v_ps_u2082_3526_){
_start:
{
lean_object* v_res_3527_; 
v_res_3527_ = l_Lean_IR_addParamsRename(v_00_u03c1_3524_, v_ps_u2081_3525_, v_ps_u2082_3526_);
lean_dec_ref(v_ps_u2082_3526_);
lean_dec_ref(v_ps_u2081_3525_);
return v_res_3527_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0(lean_object* v_upperBound_3528_, lean_object* v_ps_u2081_3529_, lean_object* v_ps_u2082_3530_, lean_object* v_inst_3531_, lean_object* v_R_3532_, lean_object* v_a_3533_, lean_object* v_b_3534_, lean_object* v_c_3535_){
_start:
{
lean_object* v___x_3536_; 
v___x_3536_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(v_upperBound_3528_, v_ps_u2081_3529_, v_ps_u2082_3530_, v_a_3533_, v_b_3534_);
return v___x_3536_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___boxed(lean_object* v_upperBound_3537_, lean_object* v_ps_u2081_3538_, lean_object* v_ps_u2082_3539_, lean_object* v_inst_3540_, lean_object* v_R_3541_, lean_object* v_a_3542_, lean_object* v_b_3543_, lean_object* v_c_3544_){
_start:
{
lean_object* v_res_3545_; 
v_res_3545_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0(v_upperBound_3537_, v_ps_u2081_3538_, v_ps_u2082_3539_, v_inst_3540_, v_R_3541_, v_a_3542_, v_b_3543_, v_c_3544_);
lean_dec_ref(v_ps_u2082_3539_);
lean_dec_ref(v_ps_u2081_3538_);
lean_dec(v_upperBound_3537_);
return v_res_3545_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_alphaEqv(lean_object* v_x_3546_, lean_object* v_x_3547_, lean_object* v_x_3548_){
_start:
{
lean_object* v___y_3550_; uint8_t v___y_3551_; uint8_t v___y_3552_; lean_object* v___y_3553_; lean_object* v___y_3554_; lean_object* v_00_u03c1_3558_; lean_object* v_x_u2081_3559_; lean_object* v_n_u2081_3560_; uint8_t v_c_u2081_3561_; uint8_t v_p_u2081_3562_; lean_object* v_b_u2081_3563_; lean_object* v_x_u2082_3564_; lean_object* v_n_u2082_3565_; uint8_t v_c_u2082_3566_; uint8_t v_p_u2082_3567_; lean_object* v_b_u2082_3568_; 
switch(lean_obj_tag(v_x_3547_))
{
case 0:
{
if (lean_obj_tag(v_x_3548_) == 0)
{
lean_object* v_x_3571_; lean_object* v_ty_3572_; lean_object* v_e_3573_; lean_object* v_b_3574_; lean_object* v_x_3575_; lean_object* v_ty_3576_; lean_object* v_e_3577_; lean_object* v_b_3578_; uint8_t v___x_3579_; 
v_x_3571_ = lean_ctor_get(v_x_3547_, 0);
lean_inc(v_x_3571_);
v_ty_3572_ = lean_ctor_get(v_x_3547_, 1);
lean_inc(v_ty_3572_);
v_e_3573_ = lean_ctor_get(v_x_3547_, 2);
lean_inc_ref(v_e_3573_);
v_b_3574_ = lean_ctor_get(v_x_3547_, 3);
lean_inc(v_b_3574_);
lean_dec_ref_known(v_x_3547_, 4);
v_x_3575_ = lean_ctor_get(v_x_3548_, 0);
lean_inc(v_x_3575_);
v_ty_3576_ = lean_ctor_get(v_x_3548_, 1);
lean_inc(v_ty_3576_);
v_e_3577_ = lean_ctor_get(v_x_3548_, 2);
lean_inc_ref(v_e_3577_);
v_b_3578_ = lean_ctor_get(v_x_3548_, 3);
lean_inc(v_b_3578_);
lean_dec_ref_known(v_x_3548_, 4);
v___x_3579_ = l_Lean_IR_instBEqIRType_beq(v_ty_3572_, v_ty_3576_);
lean_dec(v_ty_3576_);
lean_dec(v_ty_3572_);
if (v___x_3579_ == 0)
{
lean_dec(v_b_3578_);
lean_dec_ref(v_e_3577_);
lean_dec(v_x_3575_);
lean_dec(v_b_3574_);
lean_dec_ref(v_e_3573_);
lean_dec(v_x_3571_);
lean_dec(v_x_3546_);
return v___x_3579_;
}
else
{
uint8_t v___x_3580_; 
v___x_3580_ = l_Lean_IR_Expr_alphaEqv(v_x_3546_, v_e_3573_, v_e_3577_);
lean_dec_ref(v_e_3577_);
lean_dec_ref(v_e_3573_);
if (v___x_3580_ == 0)
{
lean_dec(v_b_3578_);
lean_dec(v_x_3575_);
lean_dec(v_b_3574_);
lean_dec(v_x_3571_);
lean_dec(v_x_3546_);
return v___x_3580_;
}
else
{
lean_object* v___x_3581_; 
v___x_3581_ = l_Lean_IR_addVarRename(v_x_3546_, v_x_3571_, v_x_3575_);
v_x_3546_ = v___x_3581_;
v_x_3547_ = v_b_3574_;
v_x_3548_ = v_b_3578_;
goto _start;
}
}
}
else
{
uint8_t v___x_3583_; 
lean_dec_ref_known(v_x_3547_, 4);
lean_dec(v_x_3548_);
lean_dec(v_x_3546_);
v___x_3583_ = 0;
return v___x_3583_;
}
}
case 1:
{
if (lean_obj_tag(v_x_3548_) == 1)
{
lean_object* v_j_3584_; lean_object* v_xs_3585_; lean_object* v_v_3586_; lean_object* v_b_3587_; lean_object* v_j_3588_; lean_object* v_xs_3589_; lean_object* v_v_3590_; lean_object* v_b_3591_; lean_object* v___x_3592_; 
v_j_3584_ = lean_ctor_get(v_x_3547_, 0);
lean_inc(v_j_3584_);
v_xs_3585_ = lean_ctor_get(v_x_3547_, 1);
lean_inc_ref(v_xs_3585_);
v_v_3586_ = lean_ctor_get(v_x_3547_, 2);
lean_inc(v_v_3586_);
v_b_3587_ = lean_ctor_get(v_x_3547_, 3);
lean_inc(v_b_3587_);
lean_dec_ref_known(v_x_3547_, 4);
v_j_3588_ = lean_ctor_get(v_x_3548_, 0);
lean_inc(v_j_3588_);
v_xs_3589_ = lean_ctor_get(v_x_3548_, 1);
lean_inc_ref(v_xs_3589_);
v_v_3590_ = lean_ctor_get(v_x_3548_, 2);
lean_inc(v_v_3590_);
v_b_3591_ = lean_ctor_get(v_x_3548_, 3);
lean_inc(v_b_3591_);
lean_dec_ref_known(v_x_3548_, 4);
lean_inc(v_x_3546_);
v___x_3592_ = l_Lean_IR_addParamsRename(v_x_3546_, v_xs_3585_, v_xs_3589_);
lean_dec_ref(v_xs_3589_);
lean_dec_ref(v_xs_3585_);
if (lean_obj_tag(v___x_3592_) == 0)
{
uint8_t v___x_3593_; 
lean_dec(v_b_3591_);
lean_dec(v_v_3590_);
lean_dec(v_j_3588_);
lean_dec(v_b_3587_);
lean_dec(v_v_3586_);
lean_dec(v_j_3584_);
lean_dec(v_x_3546_);
v___x_3593_ = 0;
return v___x_3593_;
}
else
{
lean_object* v_val_3594_; uint8_t v___x_3595_; 
v_val_3594_ = lean_ctor_get(v___x_3592_, 0);
lean_inc(v_val_3594_);
lean_dec_ref_known(v___x_3592_, 1);
v___x_3595_ = l_Lean_IR_FnBody_alphaEqv(v_val_3594_, v_v_3586_, v_v_3590_);
if (v___x_3595_ == 0)
{
lean_dec(v_b_3591_);
lean_dec(v_j_3588_);
lean_dec(v_b_3587_);
lean_dec(v_j_3584_);
lean_dec(v_x_3546_);
return v___x_3595_;
}
else
{
lean_object* v___x_3596_; 
v___x_3596_ = l_Lean_IR_addVarRename(v_x_3546_, v_j_3584_, v_j_3588_);
v_x_3546_ = v___x_3596_;
v_x_3547_ = v_b_3587_;
v_x_3548_ = v_b_3591_;
goto _start;
}
}
}
else
{
uint8_t v___x_3598_; 
lean_dec_ref_known(v_x_3547_, 4);
lean_dec(v_x_3548_);
lean_dec(v_x_3546_);
v___x_3598_ = 0;
return v___x_3598_;
}
}
case 2:
{
if (lean_obj_tag(v_x_3548_) == 2)
{
lean_object* v_x_3599_; lean_object* v_i_3600_; lean_object* v_y_3601_; lean_object* v_b_3602_; lean_object* v_x_3603_; lean_object* v_i_3604_; lean_object* v_y_3605_; lean_object* v_b_3606_; uint8_t v___x_3607_; 
v_x_3599_ = lean_ctor_get(v_x_3547_, 0);
lean_inc(v_x_3599_);
v_i_3600_ = lean_ctor_get(v_x_3547_, 1);
lean_inc(v_i_3600_);
v_y_3601_ = lean_ctor_get(v_x_3547_, 2);
lean_inc(v_y_3601_);
v_b_3602_ = lean_ctor_get(v_x_3547_, 3);
lean_inc(v_b_3602_);
lean_dec_ref_known(v_x_3547_, 4);
v_x_3603_ = lean_ctor_get(v_x_3548_, 0);
lean_inc(v_x_3603_);
v_i_3604_ = lean_ctor_get(v_x_3548_, 1);
lean_inc(v_i_3604_);
v_y_3605_ = lean_ctor_get(v_x_3548_, 2);
lean_inc(v_y_3605_);
v_b_3606_ = lean_ctor_get(v_x_3548_, 3);
lean_inc(v_b_3606_);
lean_dec_ref_known(v_x_3548_, 4);
v___x_3607_ = l_Lean_IR_VarId_alphaEqv(v_x_3546_, v_x_3599_, v_x_3603_);
lean_dec(v_x_3603_);
lean_dec(v_x_3599_);
if (v___x_3607_ == 0)
{
lean_dec(v_b_3606_);
lean_dec(v_y_3605_);
lean_dec(v_i_3604_);
lean_dec(v_b_3602_);
lean_dec(v_y_3601_);
lean_dec(v_i_3600_);
lean_dec(v_x_3546_);
return v___x_3607_;
}
else
{
uint8_t v___x_3608_; 
v___x_3608_ = lean_nat_dec_eq(v_i_3600_, v_i_3604_);
lean_dec(v_i_3604_);
lean_dec(v_i_3600_);
if (v___x_3608_ == 0)
{
lean_dec(v_b_3606_);
lean_dec(v_y_3605_);
lean_dec(v_b_3602_);
lean_dec(v_y_3601_);
lean_dec(v_x_3546_);
return v___x_3608_;
}
else
{
uint8_t v___x_3609_; 
v___x_3609_ = l_Lean_IR_Arg_alphaEqv(v_x_3546_, v_y_3601_, v_y_3605_);
lean_dec(v_y_3605_);
lean_dec(v_y_3601_);
if (v___x_3609_ == 0)
{
lean_dec(v_b_3606_);
lean_dec(v_b_3602_);
lean_dec(v_x_3546_);
return v___x_3609_;
}
else
{
v_x_3547_ = v_b_3602_;
v_x_3548_ = v_b_3606_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_3611_; 
lean_dec_ref_known(v_x_3547_, 4);
lean_dec(v_x_3548_);
lean_dec(v_x_3546_);
v___x_3611_ = 0;
return v___x_3611_;
}
}
case 3:
{
if (lean_obj_tag(v_x_3548_) == 3)
{
lean_object* v_x_3612_; lean_object* v_cidx_3613_; lean_object* v_b_3614_; lean_object* v_x_3615_; lean_object* v_cidx_3616_; lean_object* v_b_3617_; uint8_t v___x_3618_; 
v_x_3612_ = lean_ctor_get(v_x_3547_, 0);
lean_inc(v_x_3612_);
v_cidx_3613_ = lean_ctor_get(v_x_3547_, 1);
lean_inc(v_cidx_3613_);
v_b_3614_ = lean_ctor_get(v_x_3547_, 2);
lean_inc(v_b_3614_);
lean_dec_ref_known(v_x_3547_, 3);
v_x_3615_ = lean_ctor_get(v_x_3548_, 0);
lean_inc(v_x_3615_);
v_cidx_3616_ = lean_ctor_get(v_x_3548_, 1);
lean_inc(v_cidx_3616_);
v_b_3617_ = lean_ctor_get(v_x_3548_, 2);
lean_inc(v_b_3617_);
lean_dec_ref_known(v_x_3548_, 3);
v___x_3618_ = l_Lean_IR_VarId_alphaEqv(v_x_3546_, v_x_3612_, v_x_3615_);
lean_dec(v_x_3615_);
lean_dec(v_x_3612_);
if (v___x_3618_ == 0)
{
lean_dec(v_b_3617_);
lean_dec(v_cidx_3616_);
lean_dec(v_b_3614_);
lean_dec(v_cidx_3613_);
lean_dec(v_x_3546_);
return v___x_3618_;
}
else
{
uint8_t v___x_3619_; 
v___x_3619_ = lean_nat_dec_eq(v_cidx_3613_, v_cidx_3616_);
lean_dec(v_cidx_3616_);
lean_dec(v_cidx_3613_);
if (v___x_3619_ == 0)
{
lean_dec(v_b_3617_);
lean_dec(v_b_3614_);
lean_dec(v_x_3546_);
return v___x_3619_;
}
else
{
v_x_3547_ = v_b_3614_;
v_x_3548_ = v_b_3617_;
goto _start;
}
}
}
else
{
uint8_t v___x_3621_; 
lean_dec_ref_known(v_x_3547_, 3);
lean_dec(v_x_3548_);
lean_dec(v_x_3546_);
v___x_3621_ = 0;
return v___x_3621_;
}
}
case 4:
{
if (lean_obj_tag(v_x_3548_) == 4)
{
lean_object* v_x_3622_; lean_object* v_i_3623_; lean_object* v_y_3624_; lean_object* v_b_3625_; lean_object* v_x_3626_; lean_object* v_i_3627_; lean_object* v_y_3628_; lean_object* v_b_3629_; uint8_t v___x_3630_; 
v_x_3622_ = lean_ctor_get(v_x_3547_, 0);
lean_inc(v_x_3622_);
v_i_3623_ = lean_ctor_get(v_x_3547_, 1);
lean_inc(v_i_3623_);
v_y_3624_ = lean_ctor_get(v_x_3547_, 2);
lean_inc(v_y_3624_);
v_b_3625_ = lean_ctor_get(v_x_3547_, 3);
lean_inc(v_b_3625_);
lean_dec_ref_known(v_x_3547_, 4);
v_x_3626_ = lean_ctor_get(v_x_3548_, 0);
lean_inc(v_x_3626_);
v_i_3627_ = lean_ctor_get(v_x_3548_, 1);
lean_inc(v_i_3627_);
v_y_3628_ = lean_ctor_get(v_x_3548_, 2);
lean_inc(v_y_3628_);
v_b_3629_ = lean_ctor_get(v_x_3548_, 3);
lean_inc(v_b_3629_);
lean_dec_ref_known(v_x_3548_, 4);
v___x_3630_ = l_Lean_IR_VarId_alphaEqv(v_x_3546_, v_x_3622_, v_x_3626_);
lean_dec(v_x_3626_);
lean_dec(v_x_3622_);
if (v___x_3630_ == 0)
{
lean_dec(v_b_3629_);
lean_dec(v_y_3628_);
lean_dec(v_i_3627_);
lean_dec(v_b_3625_);
lean_dec(v_y_3624_);
lean_dec(v_i_3623_);
lean_dec(v_x_3546_);
return v___x_3630_;
}
else
{
uint8_t v___x_3631_; 
v___x_3631_ = lean_nat_dec_eq(v_i_3623_, v_i_3627_);
lean_dec(v_i_3627_);
lean_dec(v_i_3623_);
if (v___x_3631_ == 0)
{
lean_dec(v_b_3629_);
lean_dec(v_y_3628_);
lean_dec(v_b_3625_);
lean_dec(v_y_3624_);
lean_dec(v_x_3546_);
return v___x_3631_;
}
else
{
uint8_t v___x_3632_; 
v___x_3632_ = l_Lean_IR_VarId_alphaEqv(v_x_3546_, v_y_3624_, v_y_3628_);
lean_dec(v_y_3628_);
lean_dec(v_y_3624_);
if (v___x_3632_ == 0)
{
lean_dec(v_b_3629_);
lean_dec(v_b_3625_);
lean_dec(v_x_3546_);
return v___x_3632_;
}
else
{
v_x_3547_ = v_b_3625_;
v_x_3548_ = v_b_3629_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_3634_; 
lean_dec_ref_known(v_x_3547_, 4);
lean_dec(v_x_3548_);
lean_dec(v_x_3546_);
v___x_3634_ = 0;
return v___x_3634_;
}
}
case 5:
{
if (lean_obj_tag(v_x_3548_) == 5)
{
lean_object* v_x_3635_; lean_object* v_i_3636_; lean_object* v_offset_3637_; lean_object* v_y_3638_; lean_object* v_ty_3639_; lean_object* v_b_3640_; lean_object* v_x_3641_; lean_object* v_i_3642_; lean_object* v_offset_3643_; lean_object* v_y_3644_; lean_object* v_ty_3645_; lean_object* v_b_3646_; uint8_t v___x_3647_; 
v_x_3635_ = lean_ctor_get(v_x_3547_, 0);
lean_inc(v_x_3635_);
v_i_3636_ = lean_ctor_get(v_x_3547_, 1);
lean_inc(v_i_3636_);
v_offset_3637_ = lean_ctor_get(v_x_3547_, 2);
lean_inc(v_offset_3637_);
v_y_3638_ = lean_ctor_get(v_x_3547_, 3);
lean_inc(v_y_3638_);
v_ty_3639_ = lean_ctor_get(v_x_3547_, 4);
lean_inc(v_ty_3639_);
v_b_3640_ = lean_ctor_get(v_x_3547_, 5);
lean_inc(v_b_3640_);
lean_dec_ref_known(v_x_3547_, 6);
v_x_3641_ = lean_ctor_get(v_x_3548_, 0);
lean_inc(v_x_3641_);
v_i_3642_ = lean_ctor_get(v_x_3548_, 1);
lean_inc(v_i_3642_);
v_offset_3643_ = lean_ctor_get(v_x_3548_, 2);
lean_inc(v_offset_3643_);
v_y_3644_ = lean_ctor_get(v_x_3548_, 3);
lean_inc(v_y_3644_);
v_ty_3645_ = lean_ctor_get(v_x_3548_, 4);
lean_inc(v_ty_3645_);
v_b_3646_ = lean_ctor_get(v_x_3548_, 5);
lean_inc(v_b_3646_);
lean_dec_ref_known(v_x_3548_, 6);
v___x_3647_ = l_Lean_IR_VarId_alphaEqv(v_x_3546_, v_x_3635_, v_x_3641_);
lean_dec(v_x_3641_);
lean_dec(v_x_3635_);
if (v___x_3647_ == 0)
{
lean_dec(v_b_3646_);
lean_dec(v_ty_3645_);
lean_dec(v_y_3644_);
lean_dec(v_offset_3643_);
lean_dec(v_i_3642_);
lean_dec(v_b_3640_);
lean_dec(v_ty_3639_);
lean_dec(v_y_3638_);
lean_dec(v_offset_3637_);
lean_dec(v_i_3636_);
lean_dec(v_x_3546_);
return v___x_3647_;
}
else
{
uint8_t v___x_3648_; 
v___x_3648_ = lean_nat_dec_eq(v_i_3636_, v_i_3642_);
lean_dec(v_i_3642_);
lean_dec(v_i_3636_);
if (v___x_3648_ == 0)
{
lean_dec(v_b_3646_);
lean_dec(v_ty_3645_);
lean_dec(v_y_3644_);
lean_dec(v_offset_3643_);
lean_dec(v_b_3640_);
lean_dec(v_ty_3639_);
lean_dec(v_y_3638_);
lean_dec(v_offset_3637_);
lean_dec(v_x_3546_);
return v___x_3648_;
}
else
{
uint8_t v___x_3649_; 
v___x_3649_ = lean_nat_dec_eq(v_offset_3637_, v_offset_3643_);
lean_dec(v_offset_3643_);
lean_dec(v_offset_3637_);
if (v___x_3649_ == 0)
{
lean_dec(v_b_3646_);
lean_dec(v_ty_3645_);
lean_dec(v_y_3644_);
lean_dec(v_b_3640_);
lean_dec(v_ty_3639_);
lean_dec(v_y_3638_);
lean_dec(v_x_3546_);
return v___x_3649_;
}
else
{
uint8_t v___x_3650_; 
v___x_3650_ = l_Lean_IR_VarId_alphaEqv(v_x_3546_, v_y_3638_, v_y_3644_);
lean_dec(v_y_3644_);
lean_dec(v_y_3638_);
if (v___x_3650_ == 0)
{
lean_dec(v_b_3646_);
lean_dec(v_ty_3645_);
lean_dec(v_b_3640_);
lean_dec(v_ty_3639_);
lean_dec(v_x_3546_);
return v___x_3650_;
}
else
{
uint8_t v___x_3651_; 
v___x_3651_ = l_Lean_IR_instBEqIRType_beq(v_ty_3639_, v_ty_3645_);
lean_dec(v_ty_3645_);
lean_dec(v_ty_3639_);
if (v___x_3651_ == 0)
{
lean_dec(v_b_3646_);
lean_dec(v_b_3640_);
lean_dec(v_x_3546_);
return v___x_3651_;
}
else
{
v_x_3547_ = v_b_3640_;
v_x_3548_ = v_b_3646_;
goto _start;
}
}
}
}
}
}
else
{
uint8_t v___x_3653_; 
lean_dec_ref_known(v_x_3547_, 6);
lean_dec(v_x_3548_);
lean_dec(v_x_3546_);
v___x_3653_ = 0;
return v___x_3653_;
}
}
case 6:
{
if (lean_obj_tag(v_x_3548_) == 6)
{
lean_object* v_x_3654_; lean_object* v_n_3655_; uint8_t v_c_3656_; uint8_t v_persistent_3657_; lean_object* v_b_3658_; lean_object* v_x_3659_; lean_object* v_n_3660_; uint8_t v_c_3661_; uint8_t v_persistent_3662_; lean_object* v_b_3663_; 
v_x_3654_ = lean_ctor_get(v_x_3547_, 0);
lean_inc(v_x_3654_);
v_n_3655_ = lean_ctor_get(v_x_3547_, 1);
lean_inc(v_n_3655_);
v_c_3656_ = lean_ctor_get_uint8(v_x_3547_, sizeof(void*)*3);
v_persistent_3657_ = lean_ctor_get_uint8(v_x_3547_, sizeof(void*)*3 + 1);
v_b_3658_ = lean_ctor_get(v_x_3547_, 2);
lean_inc(v_b_3658_);
lean_dec_ref_known(v_x_3547_, 3);
v_x_3659_ = lean_ctor_get(v_x_3548_, 0);
lean_inc(v_x_3659_);
v_n_3660_ = lean_ctor_get(v_x_3548_, 1);
lean_inc(v_n_3660_);
v_c_3661_ = lean_ctor_get_uint8(v_x_3548_, sizeof(void*)*3);
v_persistent_3662_ = lean_ctor_get_uint8(v_x_3548_, sizeof(void*)*3 + 1);
v_b_3663_ = lean_ctor_get(v_x_3548_, 2);
lean_inc(v_b_3663_);
lean_dec_ref_known(v_x_3548_, 3);
v_00_u03c1_3558_ = v_x_3546_;
v_x_u2081_3559_ = v_x_3654_;
v_n_u2081_3560_ = v_n_3655_;
v_c_u2081_3561_ = v_c_3656_;
v_p_u2081_3562_ = v_persistent_3657_;
v_b_u2081_3563_ = v_b_3658_;
v_x_u2082_3564_ = v_x_3659_;
v_n_u2082_3565_ = v_n_3660_;
v_c_u2082_3566_ = v_c_3661_;
v_p_u2082_3567_ = v_persistent_3662_;
v_b_u2082_3568_ = v_b_3663_;
goto v___jp_3557_;
}
else
{
uint8_t v___x_3664_; 
lean_dec_ref_known(v_x_3547_, 3);
lean_dec(v_x_3548_);
lean_dec(v_x_3546_);
v___x_3664_ = 0;
return v___x_3664_;
}
}
case 7:
{
if (lean_obj_tag(v_x_3548_) == 7)
{
lean_object* v_x_3665_; lean_object* v_n_3666_; uint8_t v_c_3667_; uint8_t v_persistent_3668_; lean_object* v_b_3669_; lean_object* v_x_3670_; lean_object* v_n_3671_; uint8_t v_c_3672_; uint8_t v_persistent_3673_; lean_object* v_b_3674_; 
v_x_3665_ = lean_ctor_get(v_x_3547_, 0);
lean_inc(v_x_3665_);
v_n_3666_ = lean_ctor_get(v_x_3547_, 1);
lean_inc(v_n_3666_);
v_c_3667_ = lean_ctor_get_uint8(v_x_3547_, sizeof(void*)*3);
v_persistent_3668_ = lean_ctor_get_uint8(v_x_3547_, sizeof(void*)*3 + 1);
v_b_3669_ = lean_ctor_get(v_x_3547_, 2);
lean_inc(v_b_3669_);
lean_dec_ref_known(v_x_3547_, 3);
v_x_3670_ = lean_ctor_get(v_x_3548_, 0);
lean_inc(v_x_3670_);
v_n_3671_ = lean_ctor_get(v_x_3548_, 1);
lean_inc(v_n_3671_);
v_c_3672_ = lean_ctor_get_uint8(v_x_3548_, sizeof(void*)*3);
v_persistent_3673_ = lean_ctor_get_uint8(v_x_3548_, sizeof(void*)*3 + 1);
v_b_3674_ = lean_ctor_get(v_x_3548_, 2);
lean_inc(v_b_3674_);
lean_dec_ref_known(v_x_3548_, 3);
v_00_u03c1_3558_ = v_x_3546_;
v_x_u2081_3559_ = v_x_3665_;
v_n_u2081_3560_ = v_n_3666_;
v_c_u2081_3561_ = v_c_3667_;
v_p_u2081_3562_ = v_persistent_3668_;
v_b_u2081_3563_ = v_b_3669_;
v_x_u2082_3564_ = v_x_3670_;
v_n_u2082_3565_ = v_n_3671_;
v_c_u2082_3566_ = v_c_3672_;
v_p_u2082_3567_ = v_persistent_3673_;
v_b_u2082_3568_ = v_b_3674_;
goto v___jp_3557_;
}
else
{
uint8_t v___x_3675_; 
lean_dec_ref_known(v_x_3547_, 3);
lean_dec(v_x_3548_);
lean_dec(v_x_3546_);
v___x_3675_ = 0;
return v___x_3675_;
}
}
case 8:
{
if (lean_obj_tag(v_x_3548_) == 8)
{
lean_object* v_x_3676_; lean_object* v_b_3677_; lean_object* v_x_3678_; lean_object* v_b_3679_; uint8_t v___x_3680_; 
v_x_3676_ = lean_ctor_get(v_x_3547_, 0);
lean_inc(v_x_3676_);
v_b_3677_ = lean_ctor_get(v_x_3547_, 1);
lean_inc(v_b_3677_);
lean_dec_ref_known(v_x_3547_, 2);
v_x_3678_ = lean_ctor_get(v_x_3548_, 0);
lean_inc(v_x_3678_);
v_b_3679_ = lean_ctor_get(v_x_3548_, 1);
lean_inc(v_b_3679_);
lean_dec_ref_known(v_x_3548_, 2);
v___x_3680_ = l_Lean_IR_VarId_alphaEqv(v_x_3546_, v_x_3676_, v_x_3678_);
lean_dec(v_x_3678_);
lean_dec(v_x_3676_);
if (v___x_3680_ == 0)
{
lean_dec(v_b_3679_);
lean_dec(v_b_3677_);
lean_dec(v_x_3546_);
return v___x_3680_;
}
else
{
v_x_3547_ = v_b_3677_;
v_x_3548_ = v_b_3679_;
goto _start;
}
}
else
{
uint8_t v___x_3682_; 
lean_dec_ref_known(v_x_3547_, 2);
lean_dec(v_x_3548_);
lean_dec(v_x_3546_);
v___x_3682_ = 0;
return v___x_3682_;
}
}
case 9:
{
if (lean_obj_tag(v_x_3548_) == 9)
{
lean_object* v_tid_3683_; lean_object* v_x_3684_; lean_object* v_cs_3685_; lean_object* v_tid_3686_; lean_object* v_x_3687_; lean_object* v_cs_3688_; uint8_t v___x_3689_; 
v_tid_3683_ = lean_ctor_get(v_x_3547_, 0);
lean_inc(v_tid_3683_);
v_x_3684_ = lean_ctor_get(v_x_3547_, 1);
lean_inc(v_x_3684_);
v_cs_3685_ = lean_ctor_get(v_x_3547_, 3);
lean_inc_ref(v_cs_3685_);
lean_dec_ref_known(v_x_3547_, 4);
v_tid_3686_ = lean_ctor_get(v_x_3548_, 0);
lean_inc(v_tid_3686_);
v_x_3687_ = lean_ctor_get(v_x_3548_, 1);
lean_inc(v_x_3687_);
v_cs_3688_ = lean_ctor_get(v_x_3548_, 3);
lean_inc_ref(v_cs_3688_);
lean_dec_ref_known(v_x_3548_, 4);
v___x_3689_ = lean_name_eq(v_tid_3683_, v_tid_3686_);
lean_dec(v_tid_3686_);
lean_dec(v_tid_3683_);
if (v___x_3689_ == 0)
{
lean_dec_ref(v_cs_3688_);
lean_dec(v_x_3687_);
lean_dec_ref(v_cs_3685_);
lean_dec(v_x_3684_);
lean_dec(v_x_3546_);
return v___x_3689_;
}
else
{
uint8_t v___x_3690_; 
v___x_3690_ = l_Lean_IR_VarId_alphaEqv(v_x_3546_, v_x_3684_, v_x_3687_);
lean_dec(v_x_3687_);
lean_dec(v_x_3684_);
if (v___x_3690_ == 0)
{
lean_dec_ref(v_cs_3688_);
lean_dec_ref(v_cs_3685_);
lean_dec(v_x_3546_);
return v___x_3690_;
}
else
{
lean_object* v___x_3691_; lean_object* v___x_3692_; uint8_t v___x_3693_; 
v___x_3691_ = lean_array_get_size(v_cs_3685_);
v___x_3692_ = lean_array_get_size(v_cs_3688_);
v___x_3693_ = lean_nat_dec_eq(v___x_3691_, v___x_3692_);
if (v___x_3693_ == 0)
{
lean_dec_ref(v_cs_3688_);
lean_dec_ref(v_cs_3685_);
lean_dec(v_x_3546_);
return v___x_3693_;
}
else
{
uint8_t v___x_3694_; 
v___x_3694_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(v_x_3546_, v_cs_3685_, v_cs_3688_, v___x_3691_);
lean_dec_ref(v_cs_3688_);
lean_dec_ref(v_cs_3685_);
return v___x_3694_;
}
}
}
}
else
{
uint8_t v___x_3695_; 
lean_dec_ref_known(v_x_3547_, 4);
lean_dec(v_x_3548_);
lean_dec(v_x_3546_);
v___x_3695_ = 0;
return v___x_3695_;
}
}
case 10:
{
if (lean_obj_tag(v_x_3548_) == 10)
{
lean_object* v_x_3696_; lean_object* v_x_3697_; uint8_t v___x_3698_; 
v_x_3696_ = lean_ctor_get(v_x_3547_, 0);
lean_inc(v_x_3696_);
lean_dec_ref_known(v_x_3547_, 1);
v_x_3697_ = lean_ctor_get(v_x_3548_, 0);
lean_inc(v_x_3697_);
lean_dec_ref_known(v_x_3548_, 1);
v___x_3698_ = l_Lean_IR_Arg_alphaEqv(v_x_3546_, v_x_3696_, v_x_3697_);
lean_dec(v_x_3697_);
lean_dec(v_x_3696_);
lean_dec(v_x_3546_);
return v___x_3698_;
}
else
{
uint8_t v___x_3699_; 
lean_dec_ref_known(v_x_3547_, 1);
lean_dec(v_x_3548_);
lean_dec(v_x_3546_);
v___x_3699_ = 0;
return v___x_3699_;
}
}
case 11:
{
if (lean_obj_tag(v_x_3548_) == 11)
{
lean_object* v_j_3700_; lean_object* v_ys_3701_; lean_object* v_j_3702_; lean_object* v_ys_3703_; uint8_t v___x_3704_; 
v_j_3700_ = lean_ctor_get(v_x_3547_, 0);
lean_inc(v_j_3700_);
v_ys_3701_ = lean_ctor_get(v_x_3547_, 1);
lean_inc_ref(v_ys_3701_);
lean_dec_ref_known(v_x_3547_, 2);
v_j_3702_ = lean_ctor_get(v_x_3548_, 0);
lean_inc(v_j_3702_);
v_ys_3703_ = lean_ctor_get(v_x_3548_, 1);
lean_inc_ref(v_ys_3703_);
lean_dec_ref_known(v_x_3548_, 2);
v___x_3704_ = lean_nat_dec_eq(v_j_3700_, v_j_3702_);
lean_dec(v_j_3702_);
lean_dec(v_j_3700_);
if (v___x_3704_ == 0)
{
lean_dec_ref(v_ys_3703_);
lean_dec_ref(v_ys_3701_);
lean_dec(v_x_3546_);
return v___x_3704_;
}
else
{
uint8_t v___x_3705_; 
v___x_3705_ = l_Lean_IR_args_alphaEqv(v_x_3546_, v_ys_3701_, v_ys_3703_);
lean_dec_ref(v_ys_3703_);
lean_dec_ref(v_ys_3701_);
lean_dec(v_x_3546_);
return v___x_3705_;
}
}
else
{
uint8_t v___x_3706_; 
lean_dec_ref_known(v_x_3547_, 2);
lean_dec(v_x_3548_);
lean_dec(v_x_3546_);
v___x_3706_ = 0;
return v___x_3706_;
}
}
default: 
{
lean_dec(v_x_3546_);
if (lean_obj_tag(v_x_3548_) == 12)
{
uint8_t v___x_3707_; 
v___x_3707_ = 1;
return v___x_3707_;
}
else
{
uint8_t v___x_3708_; 
lean_dec(v_x_3548_);
v___x_3708_ = 0;
return v___x_3708_;
}
}
}
v___jp_3549_:
{
if (v___y_3552_ == 0)
{
if (v___y_3551_ == 0)
{
v_x_3546_ = v___y_3554_;
v_x_3547_ = v___y_3553_;
v_x_3548_ = v___y_3550_;
goto _start;
}
else
{
lean_dec(v___y_3554_);
lean_dec(v___y_3553_);
lean_dec(v___y_3550_);
return v___y_3552_;
}
}
else
{
if (v___y_3551_ == 0)
{
lean_dec(v___y_3554_);
lean_dec(v___y_3553_);
lean_dec(v___y_3550_);
return v___y_3551_;
}
else
{
v_x_3546_ = v___y_3554_;
v_x_3547_ = v___y_3553_;
v_x_3548_ = v___y_3550_;
goto _start;
}
}
}
v___jp_3557_:
{
uint8_t v___x_3569_; 
v___x_3569_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3558_, v_x_u2081_3559_, v_x_u2082_3564_);
lean_dec(v_x_u2082_3564_);
lean_dec(v_x_u2081_3559_);
if (v___x_3569_ == 0)
{
lean_dec(v_b_u2082_3568_);
lean_dec(v_n_u2082_3565_);
lean_dec(v_b_u2081_3563_);
lean_dec(v_n_u2081_3560_);
lean_dec(v_00_u03c1_3558_);
return v___x_3569_;
}
else
{
uint8_t v___x_3570_; 
v___x_3570_ = lean_nat_dec_eq(v_n_u2081_3560_, v_n_u2082_3565_);
lean_dec(v_n_u2082_3565_);
lean_dec(v_n_u2081_3560_);
if (v___x_3570_ == 0)
{
lean_dec(v_b_u2082_3568_);
lean_dec(v_b_u2081_3563_);
lean_dec(v_00_u03c1_3558_);
return v___x_3570_;
}
else
{
if (v_c_u2082_3566_ == 0)
{
if (v_c_u2081_3561_ == 0)
{
v___y_3550_ = v_b_u2082_3568_;
v___y_3551_ = v_p_u2081_3562_;
v___y_3552_ = v_p_u2082_3567_;
v___y_3553_ = v_b_u2081_3563_;
v___y_3554_ = v_00_u03c1_3558_;
goto v___jp_3549_;
}
else
{
lean_dec(v_b_u2082_3568_);
lean_dec(v_b_u2081_3563_);
lean_dec(v_00_u03c1_3558_);
return v_c_u2082_3566_;
}
}
else
{
if (v_c_u2081_3561_ == 0)
{
lean_dec(v_b_u2082_3568_);
lean_dec(v_b_u2081_3563_);
lean_dec(v_00_u03c1_3558_);
return v_c_u2081_3561_;
}
else
{
v___y_3550_ = v_b_u2082_3568_;
v___y_3551_ = v_p_u2081_3562_;
v___y_3552_ = v_p_u2082_3567_;
v___y_3553_ = v_b_u2081_3563_;
v___y_3554_ = v_00_u03c1_3558_;
goto v___jp_3549_;
}
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(lean_object* v_x_3709_, lean_object* v_xs_3710_, lean_object* v_ys_3711_, lean_object* v_x_3712_){
_start:
{
lean_object* v_zero_3713_; uint8_t v_isZero_3714_; 
v_zero_3713_ = lean_unsigned_to_nat(0u);
v_isZero_3714_ = lean_nat_dec_eq(v_x_3712_, v_zero_3713_);
if (v_isZero_3714_ == 1)
{
lean_dec(v_x_3712_);
lean_dec(v_x_3709_);
return v_isZero_3714_;
}
else
{
lean_object* v_one_3715_; lean_object* v_n_3716_; uint8_t v___y_3718_; lean_object* v___x_3720_; lean_object* v___x_3721_; 
v_one_3715_ = lean_unsigned_to_nat(1u);
v_n_3716_ = lean_nat_sub(v_x_3712_, v_one_3715_);
lean_dec(v_x_3712_);
v___x_3720_ = lean_array_fget_borrowed(v_xs_3710_, v_n_3716_);
v___x_3721_ = lean_array_fget_borrowed(v_ys_3711_, v_n_3716_);
if (lean_obj_tag(v___x_3720_) == 0)
{
if (lean_obj_tag(v___x_3721_) == 0)
{
lean_object* v_info_3722_; lean_object* v_b_3723_; lean_object* v_info_3724_; lean_object* v_b_3725_; uint8_t v___x_3726_; 
v_info_3722_ = lean_ctor_get(v___x_3720_, 0);
v_b_3723_ = lean_ctor_get(v___x_3720_, 1);
v_info_3724_ = lean_ctor_get(v___x_3721_, 0);
v_b_3725_ = lean_ctor_get(v___x_3721_, 1);
v___x_3726_ = l_Lean_IR_instBEqCtorInfo_beq(v_info_3722_, v_info_3724_);
if (v___x_3726_ == 0)
{
lean_dec(v_n_3716_);
lean_dec(v_x_3709_);
return v___x_3726_;
}
else
{
uint8_t v___x_3727_; 
lean_inc(v_b_3725_);
lean_inc(v_b_3723_);
lean_inc(v_x_3709_);
v___x_3727_ = l_Lean_IR_FnBody_alphaEqv(v_x_3709_, v_b_3723_, v_b_3725_);
v___y_3718_ = v___x_3727_;
goto v___jp_3717_;
}
}
else
{
lean_dec(v_n_3716_);
lean_dec(v_x_3709_);
return v_isZero_3714_;
}
}
else
{
if (lean_obj_tag(v___x_3721_) == 0)
{
lean_dec(v_n_3716_);
lean_dec(v_x_3709_);
return v_isZero_3714_;
}
else
{
lean_object* v_b_3728_; lean_object* v_b_3729_; uint8_t v___x_3730_; 
v_b_3728_ = lean_ctor_get(v___x_3720_, 0);
v_b_3729_ = lean_ctor_get(v___x_3721_, 0);
lean_inc(v_b_3729_);
lean_inc(v_b_3728_);
lean_inc(v_x_3709_);
v___x_3730_ = l_Lean_IR_FnBody_alphaEqv(v_x_3709_, v_b_3728_, v_b_3729_);
v___y_3718_ = v___x_3730_;
goto v___jp_3717_;
}
}
v___jp_3717_:
{
if (v___y_3718_ == 0)
{
lean_dec(v_n_3716_);
lean_dec(v_x_3709_);
return v___y_3718_;
}
else
{
v_x_3712_ = v_n_3716_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg___boxed(lean_object* v_x_3731_, lean_object* v_xs_3732_, lean_object* v_ys_3733_, lean_object* v_x_3734_){
_start:
{
uint8_t v_res_3735_; lean_object* v_r_3736_; 
v_res_3735_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(v_x_3731_, v_xs_3732_, v_ys_3733_, v_x_3734_);
lean_dec_ref(v_ys_3733_);
lean_dec_ref(v_xs_3732_);
v_r_3736_ = lean_box(v_res_3735_);
return v_r_3736_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_alphaEqv___boxed(lean_object* v_x_3737_, lean_object* v_x_3738_, lean_object* v_x_3739_){
_start:
{
uint8_t v_res_3740_; lean_object* v_r_3741_; 
v_res_3740_ = l_Lean_IR_FnBody_alphaEqv(v_x_3737_, v_x_3738_, v_x_3739_);
v_r_3741_ = lean_box(v_res_3740_);
return v_r_3741_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0(lean_object* v_x_3742_, lean_object* v_xs_3743_, lean_object* v_ys_3744_, lean_object* v_hsz_3745_, lean_object* v_x_3746_, lean_object* v_x_3747_){
_start:
{
uint8_t v___x_3748_; 
v___x_3748_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(v_x_3742_, v_xs_3743_, v_ys_3744_, v_x_3746_);
return v___x_3748_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___boxed(lean_object* v_x_3749_, lean_object* v_xs_3750_, lean_object* v_ys_3751_, lean_object* v_hsz_3752_, lean_object* v_x_3753_, lean_object* v_x_3754_){
_start:
{
uint8_t v_res_3755_; lean_object* v_r_3756_; 
v_res_3755_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0(v_x_3749_, v_xs_3750_, v_ys_3751_, v_hsz_3752_, v_x_3753_, v_x_3754_);
lean_dec_ref(v_ys_3751_);
lean_dec_ref(v_xs_3750_);
v_r_3756_ = lean_box(v_res_3755_);
return v_r_3756_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_beq(lean_object* v_b_u2081_3757_, lean_object* v_b_u2082_3758_){
_start:
{
lean_object* v___x_3759_; uint8_t v___x_3760_; 
v___x_3759_ = lean_box(1);
v___x_3760_ = l_Lean_IR_FnBody_alphaEqv(v___x_3759_, v_b_u2081_3757_, v_b_u2082_3758_);
return v___x_3760_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_beq___boxed(lean_object* v_b_u2081_3761_, lean_object* v_b_u2082_3762_){
_start:
{
uint8_t v_res_3763_; lean_object* v_r_3764_; 
v_res_3763_ = l_Lean_IR_FnBody_beq(v_b_u2081_3761_, v_b_u2082_3762_);
v_r_3764_ = lean_box(v_res_3763_);
return v_r_3764_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkIf(lean_object* v_x_3785_, lean_object* v_t_3786_, lean_object* v_e_3787_){
_start:
{
lean_object* v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; 
v___x_3788_ = ((lean_object*)(l_Lean_IR_mkIf___closed__1));
v___x_3789_ = lean_box(1);
v___x_3790_ = ((lean_object*)(l_Lean_IR_mkIf___closed__4));
v___x_3791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3791_, 0, v___x_3790_);
lean_ctor_set(v___x_3791_, 1, v_e_3787_);
v___x_3792_ = ((lean_object*)(l_Lean_IR_mkIf___closed__7));
v___x_3793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3793_, 0, v___x_3792_);
lean_ctor_set(v___x_3793_, 1, v_t_3786_);
v___x_3794_ = lean_unsigned_to_nat(2u);
v___x_3795_ = lean_mk_empty_array_with_capacity(v___x_3794_);
v___x_3796_ = lean_array_push(v___x_3795_, v___x_3791_);
v___x_3797_ = lean_array_push(v___x_3796_, v___x_3793_);
v___x_3798_ = lean_alloc_ctor(9, 4, 0);
lean_ctor_set(v___x_3798_, 0, v___x_3788_);
lean_ctor_set(v___x_3798_, 1, v_x_3785_);
lean_ctor_set(v___x_3798_, 2, v___x_3789_);
lean_ctor_set(v___x_3798_, 3, v___x_3797_);
return v___x_3798_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getUnboxOpName(lean_object* v_t_3805_){
_start:
{
switch(lean_obj_tag(v_t_3805_))
{
case 0:
{
lean_object* v___x_3806_; 
v___x_3806_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__0));
return v___x_3806_;
}
case 3:
{
lean_object* v___x_3807_; 
v___x_3807_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__2));
return v___x_3807_;
}
case 4:
{
lean_object* v___x_3808_; 
v___x_3808_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__3));
return v___x_3808_;
}
case 5:
{
lean_object* v___x_3809_; 
v___x_3809_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__4));
return v___x_3809_;
}
case 9:
{
lean_object* v___x_3810_; 
v___x_3810_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__5));
return v___x_3810_;
}
default: 
{
lean_object* v___x_3811_; 
v___x_3811_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__1));
return v___x_3811_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getUnboxOpName___boxed(lean_object* v_t_3812_){
_start:
{
lean_object* v_res_3813_; 
v_res_3813_ = l_Lean_IR_getUnboxOpName(v_t_3812_);
lean_dec(v_t_3812_);
return v_res_3813_;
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
