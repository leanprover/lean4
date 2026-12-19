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
if (lean_obj_tag(v_t_746_) == 0)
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
if (lean_obj_tag(v_x_782_) == 0)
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
if (lean_obj_tag(v_x_805_) == 0)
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
if (lean_obj_tag(v_x_837_) == 0)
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
if (lean_obj_tag(v_t_853_) == 0)
{
lean_object* v_v_855_; lean_object* v___x_856_; 
v_v_855_ = lean_ctor_get(v_t_853_, 0);
lean_inc(v_v_855_);
lean_dec_ref_known(v_t_853_, 1);
v___x_856_ = lean_apply_1(v_k_854_, v_v_855_);
return v___x_856_;
}
else
{
lean_object* v_v_857_; lean_object* v___x_858_; 
v_v_857_ = lean_ctor_get(v_t_853_, 0);
lean_inc_ref(v_v_857_);
lean_dec_ref(v_t_853_);
v___x_858_ = lean_apply_1(v_k_854_, v_v_857_);
return v___x_858_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_ctorElim(lean_object* v_motive_859_, lean_object* v_ctorIdx_860_, lean_object* v_t_861_, lean_object* v_h_862_, lean_object* v_k_863_){
_start:
{
lean_object* v___x_864_; 
v___x_864_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_861_, v_k_863_);
return v___x_864_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_ctorElim___boxed(lean_object* v_motive_865_, lean_object* v_ctorIdx_866_, lean_object* v_t_867_, lean_object* v_h_868_, lean_object* v_k_869_){
_start:
{
lean_object* v_res_870_; 
v_res_870_ = l_Lean_IR_LitVal_ctorElim(v_motive_865_, v_ctorIdx_866_, v_t_867_, v_h_868_, v_k_869_);
lean_dec(v_ctorIdx_866_);
return v_res_870_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_num_elim___redArg(lean_object* v_t_871_, lean_object* v_num_872_){
_start:
{
lean_object* v___x_873_; 
v___x_873_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_871_, v_num_872_);
return v___x_873_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_num_elim(lean_object* v_motive_874_, lean_object* v_t_875_, lean_object* v_h_876_, lean_object* v_num_877_){
_start:
{
lean_object* v___x_878_; 
v___x_878_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_875_, v_num_877_);
return v___x_878_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_str_elim___redArg(lean_object* v_t_879_, lean_object* v_str_880_){
_start:
{
lean_object* v___x_881_; 
v___x_881_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_879_, v_str_880_);
return v___x_881_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_str_elim(lean_object* v_motive_882_, lean_object* v_t_883_, lean_object* v_h_884_, lean_object* v_str_885_){
_start:
{
lean_object* v___x_886_; 
v___x_886_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_883_, v_str_885_);
return v___x_886_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_byteArray_elim___redArg(lean_object* v_t_887_, lean_object* v_byteArray_888_){
_start:
{
lean_object* v___x_889_; 
v___x_889_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_887_, v_byteArray_888_);
return v___x_889_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LitVal_byteArray_elim(lean_object* v_motive_890_, lean_object* v_t_891_, lean_object* v_h_892_, lean_object* v_byteArray_893_){
_start:
{
lean_object* v___x_894_; 
v___x_894_ = l_Lean_IR_LitVal_ctorElim___redArg(v_t_891_, v_byteArray_893_);
return v___x_894_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_instBEqLitVal_beq(lean_object* v_x_899_, lean_object* v_x_900_){
_start:
{
switch(lean_obj_tag(v_x_899_))
{
case 0:
{
if (lean_obj_tag(v_x_900_) == 0)
{
lean_object* v_v_901_; lean_object* v_v_902_; uint8_t v___x_903_; 
v_v_901_ = lean_ctor_get(v_x_899_, 0);
v_v_902_ = lean_ctor_get(v_x_900_, 0);
v___x_903_ = lean_nat_dec_eq(v_v_901_, v_v_902_);
return v___x_903_;
}
else
{
uint8_t v___x_904_; 
v___x_904_ = 0;
return v___x_904_;
}
}
case 1:
{
if (lean_obj_tag(v_x_900_) == 1)
{
lean_object* v_v_905_; lean_object* v_v_906_; uint8_t v___x_907_; 
v_v_905_ = lean_ctor_get(v_x_899_, 0);
v_v_906_ = lean_ctor_get(v_x_900_, 0);
v___x_907_ = lean_string_dec_eq(v_v_905_, v_v_906_);
return v___x_907_;
}
else
{
uint8_t v___x_908_; 
v___x_908_ = 0;
return v___x_908_;
}
}
default: 
{
if (lean_obj_tag(v_x_900_) == 2)
{
lean_object* v_v_909_; lean_object* v_v_910_; uint8_t v___x_911_; 
v_v_909_ = lean_ctor_get(v_x_899_, 0);
v_v_910_ = lean_ctor_get(v_x_900_, 0);
v___x_911_ = lean_sarray_dec_eq(v_v_909_, v_v_910_);
return v___x_911_;
}
else
{
uint8_t v___x_912_; 
v___x_912_ = 0;
return v___x_912_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instBEqLitVal_beq___boxed(lean_object* v_x_913_, lean_object* v_x_914_){
_start:
{
uint8_t v_res_915_; lean_object* v_r_916_; 
v_res_915_ = l_Lean_IR_instBEqLitVal_beq(v_x_913_, v_x_914_);
lean_dec_ref(v_x_914_);
lean_dec_ref(v_x_913_);
v_r_916_ = lean_box(v_res_915_);
return v_r_916_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_instBEqCtorInfo_beq(lean_object* v_x_924_, lean_object* v_x_925_){
_start:
{
lean_object* v_name_926_; lean_object* v_cidx_927_; lean_object* v_size_928_; lean_object* v_usize_929_; lean_object* v_ssize_930_; lean_object* v_name_931_; lean_object* v_cidx_932_; lean_object* v_size_933_; lean_object* v_usize_934_; lean_object* v_ssize_935_; uint8_t v___x_936_; 
v_name_926_ = lean_ctor_get(v_x_924_, 0);
v_cidx_927_ = lean_ctor_get(v_x_924_, 1);
v_size_928_ = lean_ctor_get(v_x_924_, 2);
v_usize_929_ = lean_ctor_get(v_x_924_, 3);
v_ssize_930_ = lean_ctor_get(v_x_924_, 4);
v_name_931_ = lean_ctor_get(v_x_925_, 0);
v_cidx_932_ = lean_ctor_get(v_x_925_, 1);
v_size_933_ = lean_ctor_get(v_x_925_, 2);
v_usize_934_ = lean_ctor_get(v_x_925_, 3);
v_ssize_935_ = lean_ctor_get(v_x_925_, 4);
v___x_936_ = lean_name_eq(v_name_926_, v_name_931_);
if (v___x_936_ == 0)
{
return v___x_936_;
}
else
{
uint8_t v___x_937_; 
v___x_937_ = lean_nat_dec_eq(v_cidx_927_, v_cidx_932_);
if (v___x_937_ == 0)
{
return v___x_937_;
}
else
{
uint8_t v___x_938_; 
v___x_938_ = lean_nat_dec_eq(v_size_928_, v_size_933_);
if (v___x_938_ == 0)
{
return v___x_938_;
}
else
{
uint8_t v___x_939_; 
v___x_939_ = lean_nat_dec_eq(v_usize_929_, v_usize_934_);
if (v___x_939_ == 0)
{
return v___x_939_;
}
else
{
uint8_t v___x_940_; 
v___x_940_ = lean_nat_dec_eq(v_ssize_930_, v_ssize_935_);
return v___x_940_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instBEqCtorInfo_beq___boxed(lean_object* v_x_941_, lean_object* v_x_942_){
_start:
{
uint8_t v_res_943_; lean_object* v_r_944_; 
v_res_943_ = l_Lean_IR_instBEqCtorInfo_beq(v_x_941_, v_x_942_);
lean_dec_ref(v_x_942_);
lean_dec_ref(v_x_941_);
v_r_944_ = lean_box(v_res_943_);
return v_r_944_;
}
}
static lean_object* _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_956_; lean_object* v___x_957_; 
v___x_956_ = lean_unsigned_to_nat(8u);
v___x_957_ = lean_nat_to_int(v___x_956_);
return v___x_957_;
}
}
static lean_object* _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11(void){
_start:
{
lean_object* v___x_967_; lean_object* v___x_968_; 
v___x_967_ = lean_unsigned_to_nat(9u);
v___x_968_ = lean_nat_to_int(v___x_967_);
return v___x_968_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg(lean_object* v_x_972_){
_start:
{
lean_object* v_name_973_; lean_object* v_cidx_974_; lean_object* v_size_975_; lean_object* v_usize_976_; lean_object* v_ssize_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; uint8_t v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; 
v_name_973_ = lean_ctor_get(v_x_972_, 0);
lean_inc(v_name_973_);
v_cidx_974_ = lean_ctor_get(v_x_972_, 1);
lean_inc(v_cidx_974_);
v_size_975_ = lean_ctor_get(v_x_972_, 2);
lean_inc(v_size_975_);
v_usize_976_ = lean_ctor_get(v_x_972_, 3);
lean_inc(v_usize_976_);
v_ssize_977_ = lean_ctor_get(v_x_972_, 4);
lean_inc(v_ssize_977_);
lean_dec_ref(v_x_972_);
v___x_978_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__5));
v___x_979_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__3));
v___x_980_ = lean_obj_once(&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4, &l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4_once, _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4);
v___x_981_ = lean_unsigned_to_nat(0u);
v___x_982_ = l_Lean_Name_reprPrec(v_name_973_, v___x_981_);
v___x_983_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_983_, 0, v___x_980_);
lean_ctor_set(v___x_983_, 1, v___x_982_);
v___x_984_ = 0;
v___x_985_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_985_, 0, v___x_983_);
lean_ctor_set_uint8(v___x_985_, sizeof(void*)*1, v___x_984_);
v___x_986_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_986_, 0, v___x_979_);
lean_ctor_set(v___x_986_, 1, v___x_985_);
v___x_987_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__2));
v___x_988_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_988_, 0, v___x_986_);
lean_ctor_set(v___x_988_, 1, v___x_987_);
v___x_989_ = lean_box(1);
v___x_990_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_990_, 0, v___x_988_);
lean_ctor_set(v___x_990_, 1, v___x_989_);
v___x_991_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__6));
v___x_992_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_992_, 0, v___x_990_);
lean_ctor_set(v___x_992_, 1, v___x_991_);
v___x_993_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_993_, 0, v___x_992_);
lean_ctor_set(v___x_993_, 1, v___x_978_);
v___x_994_ = l_Nat_reprFast(v_cidx_974_);
lean_dec(v_cidx_974_);
v___x_995_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_995_, 0, v___x_994_);
v___x_996_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_996_, 0, v___x_980_);
lean_ctor_set(v___x_996_, 1, v___x_995_);
v___x_997_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_997_, 0, v___x_996_);
lean_ctor_set_uint8(v___x_997_, sizeof(void*)*1, v___x_984_);
v___x_998_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_998_, 0, v___x_993_);
lean_ctor_set(v___x_998_, 1, v___x_997_);
v___x_999_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_999_, 0, v___x_998_);
lean_ctor_set(v___x_999_, 1, v___x_987_);
v___x_1000_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1000_, 0, v___x_999_);
lean_ctor_set(v___x_1000_, 1, v___x_989_);
v___x_1001_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__8));
v___x_1002_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1002_, 0, v___x_1000_);
lean_ctor_set(v___x_1002_, 1, v___x_1001_);
v___x_1003_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1003_, 0, v___x_1002_);
lean_ctor_set(v___x_1003_, 1, v___x_978_);
v___x_1004_ = l_Nat_reprFast(v_size_975_);
lean_dec(v_size_975_);
v___x_1005_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1005_, 0, v___x_1004_);
v___x_1006_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1006_, 0, v___x_980_);
lean_ctor_set(v___x_1006_, 1, v___x_1005_);
v___x_1007_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1007_, 0, v___x_1006_);
lean_ctor_set_uint8(v___x_1007_, sizeof(void*)*1, v___x_984_);
v___x_1008_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1008_, 0, v___x_1003_);
lean_ctor_set(v___x_1008_, 1, v___x_1007_);
v___x_1009_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1009_, 0, v___x_1008_);
lean_ctor_set(v___x_1009_, 1, v___x_987_);
v___x_1010_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1010_, 0, v___x_1009_);
lean_ctor_set(v___x_1010_, 1, v___x_989_);
v___x_1011_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__10));
v___x_1012_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1012_, 0, v___x_1010_);
lean_ctor_set(v___x_1012_, 1, v___x_1011_);
v___x_1013_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1013_, 0, v___x_1012_);
lean_ctor_set(v___x_1013_, 1, v___x_978_);
v___x_1014_ = lean_obj_once(&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11, &l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11_once, _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11);
v___x_1015_ = l_Nat_reprFast(v_usize_976_);
lean_dec(v_usize_976_);
v___x_1016_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1016_, 0, v___x_1015_);
v___x_1017_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1017_, 0, v___x_1014_);
lean_ctor_set(v___x_1017_, 1, v___x_1016_);
v___x_1018_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1018_, 0, v___x_1017_);
lean_ctor_set_uint8(v___x_1018_, sizeof(void*)*1, v___x_984_);
v___x_1019_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1019_, 0, v___x_1013_);
lean_ctor_set(v___x_1019_, 1, v___x_1018_);
v___x_1020_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1020_, 0, v___x_1019_);
lean_ctor_set(v___x_1020_, 1, v___x_987_);
v___x_1021_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1021_, 0, v___x_1020_);
lean_ctor_set(v___x_1021_, 1, v___x_989_);
v___x_1022_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__13));
v___x_1023_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1023_, 0, v___x_1021_);
lean_ctor_set(v___x_1023_, 1, v___x_1022_);
v___x_1024_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1023_);
lean_ctor_set(v___x_1024_, 1, v___x_978_);
v___x_1025_ = l_Nat_reprFast(v_ssize_977_);
lean_dec(v_ssize_977_);
v___x_1026_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1025_);
v___x_1027_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1027_, 0, v___x_1014_);
lean_ctor_set(v___x_1027_, 1, v___x_1026_);
v___x_1028_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1028_, 0, v___x_1027_);
lean_ctor_set_uint8(v___x_1028_, sizeof(void*)*1, v___x_984_);
v___x_1029_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1029_, 0, v___x_1024_);
lean_ctor_set(v___x_1029_, 1, v___x_1028_);
v___x_1030_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__10, &l_Lean_IR_instReprVarId_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__10);
v___x_1031_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__11));
v___x_1032_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1032_, 0, v___x_1031_);
lean_ctor_set(v___x_1032_, 1, v___x_1029_);
v___x_1033_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__12));
v___x_1034_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1034_, 0, v___x_1032_);
lean_ctor_set(v___x_1034_, 1, v___x_1033_);
v___x_1035_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1035_, 0, v___x_1030_);
lean_ctor_set(v___x_1035_, 1, v___x_1034_);
v___x_1036_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1036_, 0, v___x_1035_);
lean_ctor_set_uint8(v___x_1036_, sizeof(void*)*1, v___x_984_);
return v___x_1036_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprCtorInfo_repr(lean_object* v_x_1037_, lean_object* v_prec_1038_){
_start:
{
lean_object* v___x_1039_; 
v___x_1039_ = l_Lean_IR_instReprCtorInfo_repr___redArg(v_x_1037_);
return v___x_1039_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprCtorInfo_repr___boxed(lean_object* v_x_1040_, lean_object* v_prec_1041_){
_start:
{
lean_object* v_res_1042_; 
v_res_1042_ = l_Lean_IR_instReprCtorInfo_repr(v_x_1040_, v_prec_1041_);
lean_dec(v_prec_1041_);
return v_res_1042_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_CtorInfo_isRef(lean_object* v_info_1045_){
_start:
{
lean_object* v_size_1046_; lean_object* v_usize_1047_; lean_object* v_ssize_1048_; lean_object* v___x_1049_; uint8_t v___x_1050_; 
v_size_1046_ = lean_ctor_get(v_info_1045_, 2);
v_usize_1047_ = lean_ctor_get(v_info_1045_, 3);
v_ssize_1048_ = lean_ctor_get(v_info_1045_, 4);
v___x_1049_ = lean_unsigned_to_nat(0u);
v___x_1050_ = lean_nat_dec_lt(v___x_1049_, v_size_1046_);
if (v___x_1050_ == 0)
{
uint8_t v___x_1051_; 
v___x_1051_ = lean_nat_dec_lt(v___x_1049_, v_usize_1047_);
if (v___x_1051_ == 0)
{
uint8_t v___x_1052_; 
v___x_1052_ = lean_nat_dec_lt(v___x_1049_, v_ssize_1048_);
return v___x_1052_;
}
else
{
return v___x_1051_;
}
}
else
{
return v___x_1050_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_isRef___boxed(lean_object* v_info_1053_){
_start:
{
uint8_t v_res_1054_; lean_object* v_r_1055_; 
v_res_1054_ = l_Lean_IR_CtorInfo_isRef(v_info_1053_);
lean_dec_ref(v_info_1053_);
v_r_1055_ = lean_box(v_res_1054_);
return v_r_1055_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_CtorInfo_isScalar(lean_object* v_info_1056_){
_start:
{
uint8_t v___x_1057_; 
v___x_1057_ = l_Lean_IR_CtorInfo_isRef(v_info_1056_);
if (v___x_1057_ == 0)
{
uint8_t v___x_1058_; 
v___x_1058_ = 1;
return v___x_1058_;
}
else
{
uint8_t v___x_1059_; 
v___x_1059_ = 0;
return v___x_1059_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_isScalar___boxed(lean_object* v_info_1060_){
_start:
{
uint8_t v_res_1061_; lean_object* v_r_1062_; 
v_res_1061_ = l_Lean_IR_CtorInfo_isScalar(v_info_1060_);
lean_dec_ref(v_info_1060_);
v_r_1062_ = lean_box(v_res_1061_);
return v_r_1062_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_type(lean_object* v_info_1063_){
_start:
{
uint8_t v___x_1064_; 
v___x_1064_ = l_Lean_IR_CtorInfo_isRef(v_info_1063_);
if (v___x_1064_ == 0)
{
lean_object* v___x_1065_; 
v___x_1065_ = lean_box(12);
return v___x_1065_;
}
else
{
lean_object* v___x_1066_; 
v___x_1066_ = lean_box(7);
return v___x_1066_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_type___boxed(lean_object* v_info_1067_){
_start:
{
lean_object* v_res_1068_; 
v_res_1068_ = l_Lean_IR_CtorInfo_type(v_info_1067_);
lean_dec_ref(v_info_1067_);
return v_res_1068_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorIdx___impl(lean_object* v_x_1069_){
_start:
{
lean_object* v___x_1070_; 
v___x_1070_ = lean_obj_tag_nat(v_x_1069_);
return v___x_1070_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorIdx___impl___boxed(lean_object* v_x_1071_){
_start:
{
lean_object* v_res_1072_; 
v_res_1072_ = l_Lean_IR_Expr_ctorIdx___impl(v_x_1071_);
lean_dec_ref(v_x_1071_);
return v_res_1072_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim___redArg(lean_object* v_t_1073_, lean_object* v_k_1074_){
_start:
{
switch(lean_obj_tag(v_t_1073_))
{
case 0:
{
lean_object* v_i_1075_; lean_object* v_ys_1076_; lean_object* v___x_1077_; 
v_i_1075_ = lean_ctor_get(v_t_1073_, 0);
lean_inc_ref(v_i_1075_);
v_ys_1076_ = lean_ctor_get(v_t_1073_, 1);
lean_inc_ref(v_ys_1076_);
lean_dec_ref_known(v_t_1073_, 2);
v___x_1077_ = lean_apply_2(v_k_1074_, v_i_1075_, v_ys_1076_);
return v___x_1077_;
}
case 2:
{
lean_object* v_x_1078_; lean_object* v_i_1079_; uint8_t v_updtHeader_1080_; lean_object* v_ys_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; 
v_x_1078_ = lean_ctor_get(v_t_1073_, 0);
lean_inc(v_x_1078_);
v_i_1079_ = lean_ctor_get(v_t_1073_, 1);
lean_inc_ref(v_i_1079_);
v_updtHeader_1080_ = lean_ctor_get_uint8(v_t_1073_, sizeof(void*)*3);
v_ys_1081_ = lean_ctor_get(v_t_1073_, 2);
lean_inc_ref(v_ys_1081_);
lean_dec_ref_known(v_t_1073_, 3);
v___x_1082_ = lean_box(v_updtHeader_1080_);
v___x_1083_ = lean_apply_4(v_k_1074_, v_x_1078_, v_i_1079_, v___x_1082_, v_ys_1081_);
return v___x_1083_;
}
case 5:
{
lean_object* v_n_1084_; lean_object* v_offset_1085_; lean_object* v_x_1086_; lean_object* v___x_1087_; 
v_n_1084_ = lean_ctor_get(v_t_1073_, 0);
lean_inc(v_n_1084_);
v_offset_1085_ = lean_ctor_get(v_t_1073_, 1);
lean_inc(v_offset_1085_);
v_x_1086_ = lean_ctor_get(v_t_1073_, 2);
lean_inc(v_x_1086_);
lean_dec_ref_known(v_t_1073_, 3);
v___x_1087_ = lean_apply_3(v_k_1074_, v_n_1084_, v_offset_1085_, v_x_1086_);
return v___x_1087_;
}
case 6:
{
lean_object* v_c_1088_; lean_object* v_ys_1089_; lean_object* v_mod_1090_; lean_object* v___x_1091_; 
v_c_1088_ = lean_ctor_get(v_t_1073_, 0);
lean_inc(v_c_1088_);
v_ys_1089_ = lean_ctor_get(v_t_1073_, 1);
lean_inc_ref(v_ys_1089_);
v_mod_1090_ = lean_ctor_get(v_t_1073_, 2);
lean_inc(v_mod_1090_);
lean_dec_ref_known(v_t_1073_, 3);
v___x_1091_ = lean_apply_3(v_k_1074_, v_c_1088_, v_ys_1089_, v_mod_1090_);
return v___x_1091_;
}
case 7:
{
lean_object* v_c_1092_; lean_object* v_ys_1093_; lean_object* v_mod_1094_; lean_object* v___x_1095_; 
v_c_1092_ = lean_ctor_get(v_t_1073_, 0);
lean_inc(v_c_1092_);
v_ys_1093_ = lean_ctor_get(v_t_1073_, 1);
lean_inc_ref(v_ys_1093_);
v_mod_1094_ = lean_ctor_get(v_t_1073_, 2);
lean_inc(v_mod_1094_);
lean_dec_ref_known(v_t_1073_, 3);
v___x_1095_ = lean_apply_3(v_k_1074_, v_c_1092_, v_ys_1093_, v_mod_1094_);
return v___x_1095_;
}
case 8:
{
lean_object* v_x_1096_; lean_object* v_ys_1097_; lean_object* v___x_1098_; 
v_x_1096_ = lean_ctor_get(v_t_1073_, 0);
lean_inc(v_x_1096_);
v_ys_1097_ = lean_ctor_get(v_t_1073_, 1);
lean_inc_ref(v_ys_1097_);
lean_dec_ref_known(v_t_1073_, 2);
v___x_1098_ = lean_apply_2(v_k_1074_, v_x_1096_, v_ys_1097_);
return v___x_1098_;
}
case 10:
{
lean_object* v_x_1099_; lean_object* v___x_1100_; 
v_x_1099_ = lean_ctor_get(v_t_1073_, 0);
lean_inc(v_x_1099_);
lean_dec_ref_known(v_t_1073_, 1);
v___x_1100_ = lean_apply_1(v_k_1074_, v_x_1099_);
return v___x_1100_;
}
case 11:
{
lean_object* v_v_1101_; lean_object* v___x_1102_; 
v_v_1101_ = lean_ctor_get(v_t_1073_, 0);
lean_inc_ref(v_v_1101_);
lean_dec_ref_known(v_t_1073_, 1);
v___x_1102_ = lean_apply_1(v_k_1074_, v_v_1101_);
return v___x_1102_;
}
case 12:
{
lean_object* v_x_1103_; lean_object* v___x_1104_; 
v_x_1103_ = lean_ctor_get(v_t_1073_, 0);
lean_inc(v_x_1103_);
lean_dec_ref_known(v_t_1073_, 1);
v___x_1104_ = lean_apply_1(v_k_1074_, v_x_1103_);
return v___x_1104_;
}
default: 
{
lean_object* v_n_1105_; lean_object* v_x_1106_; lean_object* v___x_1107_; 
v_n_1105_ = lean_ctor_get(v_t_1073_, 0);
lean_inc(v_n_1105_);
v_x_1106_ = lean_ctor_get(v_t_1073_, 1);
lean_inc(v_x_1106_);
lean_dec_ref(v_t_1073_);
v___x_1107_ = lean_apply_2(v_k_1074_, v_n_1105_, v_x_1106_);
return v___x_1107_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim(lean_object* v_motive_1108_, lean_object* v_ctorIdx_1109_, lean_object* v_t_1110_, lean_object* v_h_1111_, lean_object* v_k_1112_){
_start:
{
lean_object* v___x_1113_; 
v___x_1113_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1110_, v_k_1112_);
return v___x_1113_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim___boxed(lean_object* v_motive_1114_, lean_object* v_ctorIdx_1115_, lean_object* v_t_1116_, lean_object* v_h_1117_, lean_object* v_k_1118_){
_start:
{
lean_object* v_res_1119_; 
v_res_1119_ = l_Lean_IR_Expr_ctorElim(v_motive_1114_, v_ctorIdx_1115_, v_t_1116_, v_h_1117_, v_k_1118_);
lean_dec(v_ctorIdx_1115_);
return v_res_1119_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctor_elim___redArg(lean_object* v_t_1120_, lean_object* v_ctor_1121_){
_start:
{
lean_object* v___x_1122_; 
v___x_1122_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1120_, v_ctor_1121_);
return v___x_1122_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctor_elim(lean_object* v_motive_1123_, lean_object* v_t_1124_, lean_object* v_h_1125_, lean_object* v_ctor_1126_){
_start:
{
lean_object* v___x_1127_; 
v___x_1127_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1124_, v_ctor_1126_);
return v___x_1127_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reset_elim___redArg(lean_object* v_t_1128_, lean_object* v_reset_1129_){
_start:
{
lean_object* v___x_1130_; 
v___x_1130_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1128_, v_reset_1129_);
return v___x_1130_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reset_elim(lean_object* v_motive_1131_, lean_object* v_t_1132_, lean_object* v_h_1133_, lean_object* v_reset_1134_){
_start:
{
lean_object* v___x_1135_; 
v___x_1135_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1132_, v_reset_1134_);
return v___x_1135_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reuse_elim___redArg(lean_object* v_t_1136_, lean_object* v_reuse_1137_){
_start:
{
lean_object* v___x_1138_; 
v___x_1138_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1136_, v_reuse_1137_);
return v___x_1138_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reuse_elim(lean_object* v_motive_1139_, lean_object* v_t_1140_, lean_object* v_h_1141_, lean_object* v_reuse_1142_){
_start:
{
lean_object* v___x_1143_; 
v___x_1143_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1140_, v_reuse_1142_);
return v___x_1143_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_proj_elim___redArg(lean_object* v_t_1144_, lean_object* v_proj_1145_){
_start:
{
lean_object* v___x_1146_; 
v___x_1146_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1144_, v_proj_1145_);
return v___x_1146_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_proj_elim(lean_object* v_motive_1147_, lean_object* v_t_1148_, lean_object* v_h_1149_, lean_object* v_proj_1150_){
_start:
{
lean_object* v___x_1151_; 
v___x_1151_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1148_, v_proj_1150_);
return v___x_1151_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_uproj_elim___redArg(lean_object* v_t_1152_, lean_object* v_uproj_1153_){
_start:
{
lean_object* v___x_1154_; 
v___x_1154_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1152_, v_uproj_1153_);
return v___x_1154_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_uproj_elim(lean_object* v_motive_1155_, lean_object* v_t_1156_, lean_object* v_h_1157_, lean_object* v_uproj_1158_){
_start:
{
lean_object* v___x_1159_; 
v___x_1159_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1156_, v_uproj_1158_);
return v___x_1159_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_sproj_elim___redArg(lean_object* v_t_1160_, lean_object* v_sproj_1161_){
_start:
{
lean_object* v___x_1162_; 
v___x_1162_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1160_, v_sproj_1161_);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_sproj_elim(lean_object* v_motive_1163_, lean_object* v_t_1164_, lean_object* v_h_1165_, lean_object* v_sproj_1166_){
_start:
{
lean_object* v___x_1167_; 
v___x_1167_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1164_, v_sproj_1166_);
return v___x_1167_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_fap_elim___redArg(lean_object* v_t_1168_, lean_object* v_fap_1169_){
_start:
{
lean_object* v___x_1170_; 
v___x_1170_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1168_, v_fap_1169_);
return v___x_1170_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_fap_elim(lean_object* v_motive_1171_, lean_object* v_t_1172_, lean_object* v_h_1173_, lean_object* v_fap_1174_){
_start:
{
lean_object* v___x_1175_; 
v___x_1175_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1172_, v_fap_1174_);
return v___x_1175_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_pap_elim___redArg(lean_object* v_t_1176_, lean_object* v_pap_1177_){
_start:
{
lean_object* v___x_1178_; 
v___x_1178_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1176_, v_pap_1177_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_pap_elim(lean_object* v_motive_1179_, lean_object* v_t_1180_, lean_object* v_h_1181_, lean_object* v_pap_1182_){
_start:
{
lean_object* v___x_1183_; 
v___x_1183_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1180_, v_pap_1182_);
return v___x_1183_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ap_elim___redArg(lean_object* v_t_1184_, lean_object* v_ap_1185_){
_start:
{
lean_object* v___x_1186_; 
v___x_1186_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1184_, v_ap_1185_);
return v___x_1186_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ap_elim(lean_object* v_motive_1187_, lean_object* v_t_1188_, lean_object* v_h_1189_, lean_object* v_ap_1190_){
_start:
{
lean_object* v___x_1191_; 
v___x_1191_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1188_, v_ap_1190_);
return v___x_1191_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_box_elim___redArg(lean_object* v_t_1192_, lean_object* v_box_1193_){
_start:
{
lean_object* v___x_1194_; 
v___x_1194_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1192_, v_box_1193_);
return v___x_1194_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_box_elim(lean_object* v_motive_1195_, lean_object* v_t_1196_, lean_object* v_h_1197_, lean_object* v_box_1198_){
_start:
{
lean_object* v___x_1199_; 
v___x_1199_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1196_, v_box_1198_);
return v___x_1199_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_unbox_elim___redArg(lean_object* v_t_1200_, lean_object* v_unbox_1201_){
_start:
{
lean_object* v___x_1202_; 
v___x_1202_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1200_, v_unbox_1201_);
return v___x_1202_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_unbox_elim(lean_object* v_motive_1203_, lean_object* v_t_1204_, lean_object* v_h_1205_, lean_object* v_unbox_1206_){
_start:
{
lean_object* v___x_1207_; 
v___x_1207_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1204_, v_unbox_1206_);
return v___x_1207_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_lit_elim___redArg(lean_object* v_t_1208_, lean_object* v_lit_1209_){
_start:
{
lean_object* v___x_1210_; 
v___x_1210_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1208_, v_lit_1209_);
return v___x_1210_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_lit_elim(lean_object* v_motive_1211_, lean_object* v_t_1212_, lean_object* v_h_1213_, lean_object* v_lit_1214_){
_start:
{
lean_object* v___x_1215_; 
v___x_1215_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1212_, v_lit_1214_);
return v___x_1215_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_isShared_elim___redArg(lean_object* v_t_1216_, lean_object* v_isShared_1217_){
_start:
{
lean_object* v___x_1218_; 
v___x_1218_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1216_, v_isShared_1217_);
return v___x_1218_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_isShared_elim(lean_object* v_motive_1219_, lean_object* v_t_1220_, lean_object* v_h_1221_, lean_object* v_isShared_1222_){
_start:
{
lean_object* v___x_1223_; 
v___x_1223_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1220_, v_isShared_1222_);
return v___x_1223_;
}
}
static lean_object* _init_l_Lean_IR_instReprParam_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1246_; lean_object* v___x_1247_; 
v___x_1246_ = lean_unsigned_to_nat(5u);
v___x_1247_ = lean_nat_to_int(v___x_1246_);
return v___x_1247_;
}
}
static lean_object* _init_l_Lean_IR_instReprParam_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_1251_; lean_object* v___x_1252_; 
v___x_1251_ = lean_unsigned_to_nat(10u);
v___x_1252_ = lean_nat_to_int(v___x_1251_);
return v___x_1252_;
}
}
static lean_object* _init_l_Lean_IR_instReprParam_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_1256_; lean_object* v___x_1257_; 
v___x_1256_ = lean_unsigned_to_nat(6u);
v___x_1257_ = lean_nat_to_int(v___x_1256_);
return v___x_1257_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr___redArg(lean_object* v_x_1258_){
_start:
{
lean_object* v_x_1259_; uint8_t v_borrow_1260_; lean_object* v_ty_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; uint8_t v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; 
v_x_1259_ = lean_ctor_get(v_x_1258_, 0);
lean_inc(v_x_1259_);
v_borrow_1260_ = lean_ctor_get_uint8(v_x_1258_, sizeof(void*)*2);
v_ty_1261_ = lean_ctor_get(v_x_1258_, 1);
lean_inc(v_ty_1261_);
lean_dec_ref(v_x_1258_);
v___x_1262_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__5));
v___x_1263_ = ((lean_object*)(l_Lean_IR_instReprParam_repr___redArg___closed__3));
v___x_1264_ = lean_obj_once(&l_Lean_IR_instReprParam_repr___redArg___closed__4, &l_Lean_IR_instReprParam_repr___redArg___closed__4_once, _init_l_Lean_IR_instReprParam_repr___redArg___closed__4);
v___x_1265_ = lean_unsigned_to_nat(0u);
v___x_1266_ = l_Lean_IR_instReprVarId_repr___redArg(v_x_1259_);
lean_dec(v_x_1259_);
v___x_1267_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1267_, 0, v___x_1264_);
lean_ctor_set(v___x_1267_, 1, v___x_1266_);
v___x_1268_ = 0;
v___x_1269_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1269_, 0, v___x_1267_);
lean_ctor_set_uint8(v___x_1269_, sizeof(void*)*1, v___x_1268_);
v___x_1270_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1270_, 0, v___x_1263_);
lean_ctor_set(v___x_1270_, 1, v___x_1269_);
v___x_1271_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__2));
v___x_1272_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1272_, 0, v___x_1270_);
lean_ctor_set(v___x_1272_, 1, v___x_1271_);
v___x_1273_ = lean_box(1);
v___x_1274_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1272_);
lean_ctor_set(v___x_1274_, 1, v___x_1273_);
v___x_1275_ = ((lean_object*)(l_Lean_IR_instReprParam_repr___redArg___closed__6));
v___x_1276_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1276_, 0, v___x_1274_);
lean_ctor_set(v___x_1276_, 1, v___x_1275_);
v___x_1277_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1277_, 0, v___x_1276_);
lean_ctor_set(v___x_1277_, 1, v___x_1262_);
v___x_1278_ = lean_obj_once(&l_Lean_IR_instReprParam_repr___redArg___closed__7, &l_Lean_IR_instReprParam_repr___redArg___closed__7_once, _init_l_Lean_IR_instReprParam_repr___redArg___closed__7);
v___x_1279_ = l_Bool_repr___redArg(v_borrow_1260_);
v___x_1280_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1280_, 0, v___x_1278_);
lean_ctor_set(v___x_1280_, 1, v___x_1279_);
v___x_1281_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1281_, 0, v___x_1280_);
lean_ctor_set_uint8(v___x_1281_, sizeof(void*)*1, v___x_1268_);
v___x_1282_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1282_, 0, v___x_1277_);
lean_ctor_set(v___x_1282_, 1, v___x_1281_);
v___x_1283_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1283_, 0, v___x_1282_);
lean_ctor_set(v___x_1283_, 1, v___x_1271_);
v___x_1284_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1284_, 0, v___x_1283_);
lean_ctor_set(v___x_1284_, 1, v___x_1273_);
v___x_1285_ = ((lean_object*)(l_Lean_IR_instReprParam_repr___redArg___closed__9));
v___x_1286_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1286_, 0, v___x_1284_);
lean_ctor_set(v___x_1286_, 1, v___x_1285_);
v___x_1287_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1287_, 0, v___x_1286_);
lean_ctor_set(v___x_1287_, 1, v___x_1262_);
v___x_1288_ = lean_obj_once(&l_Lean_IR_instReprParam_repr___redArg___closed__10, &l_Lean_IR_instReprParam_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprParam_repr___redArg___closed__10);
v___x_1289_ = l_Lean_IR_instReprIRType_repr(v_ty_1261_, v___x_1265_);
v___x_1290_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1290_, 0, v___x_1288_);
lean_ctor_set(v___x_1290_, 1, v___x_1289_);
v___x_1291_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1291_, 0, v___x_1290_);
lean_ctor_set_uint8(v___x_1291_, sizeof(void*)*1, v___x_1268_);
v___x_1292_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1292_, 0, v___x_1287_);
lean_ctor_set(v___x_1292_, 1, v___x_1291_);
v___x_1293_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__10, &l_Lean_IR_instReprVarId_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__10);
v___x_1294_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__11));
v___x_1295_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1295_, 0, v___x_1294_);
lean_ctor_set(v___x_1295_, 1, v___x_1292_);
v___x_1296_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__12));
v___x_1297_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1297_, 0, v___x_1295_);
lean_ctor_set(v___x_1297_, 1, v___x_1296_);
v___x_1298_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1298_, 0, v___x_1293_);
lean_ctor_set(v___x_1298_, 1, v___x_1297_);
v___x_1299_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1299_, 0, v___x_1298_);
lean_ctor_set_uint8(v___x_1299_, sizeof(void*)*1, v___x_1268_);
return v___x_1299_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr(lean_object* v_x_1300_, lean_object* v_prec_1301_){
_start:
{
lean_object* v___x_1302_; 
v___x_1302_ = l_Lean_IR_instReprParam_repr___redArg(v_x_1300_);
return v___x_1302_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr___boxed(lean_object* v_x_1303_, lean_object* v_prec_1304_){
_start:
{
lean_object* v_res_1305_; 
v_res_1305_ = l_Lean_IR_instReprParam_repr(v_x_1303_, v_prec_1304_);
lean_dec(v_prec_1304_);
return v_res_1305_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorIdx___impl(lean_object* v_x_1308_){
_start:
{
lean_object* v___x_1309_; 
v___x_1309_ = lean_obj_tag_nat(v_x_1308_);
return v___x_1309_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorIdx___impl___boxed(lean_object* v_x_1310_){
_start:
{
lean_object* v_res_1311_; 
v_res_1311_ = l_Lean_IR_Alt_ctorIdx___impl(v_x_1310_);
lean_dec_ref(v_x_1310_);
return v_res_1311_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim___redArg(lean_object* v_t_1312_, lean_object* v_k_1313_){
_start:
{
if (lean_obj_tag(v_t_1312_) == 0)
{
lean_object* v_info_1314_; lean_object* v_b_1315_; lean_object* v___x_1316_; 
v_info_1314_ = lean_ctor_get(v_t_1312_, 0);
lean_inc_ref(v_info_1314_);
v_b_1315_ = lean_ctor_get(v_t_1312_, 1);
lean_inc(v_b_1315_);
lean_dec_ref_known(v_t_1312_, 2);
v___x_1316_ = lean_apply_2(v_k_1313_, v_info_1314_, v_b_1315_);
return v___x_1316_;
}
else
{
lean_object* v_b_1317_; lean_object* v___x_1318_; 
v_b_1317_ = lean_ctor_get(v_t_1312_, 0);
lean_inc(v_b_1317_);
lean_dec_ref_known(v_t_1312_, 1);
v___x_1318_ = lean_apply_1(v_k_1313_, v_b_1317_);
return v___x_1318_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim(lean_object* v_motive__1_1319_, lean_object* v_ctorIdx_1320_, lean_object* v_t_1321_, lean_object* v_h_1322_, lean_object* v_k_1323_){
_start:
{
lean_object* v___x_1324_; 
v___x_1324_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1321_, v_k_1323_);
return v___x_1324_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim___boxed(lean_object* v_motive__1_1325_, lean_object* v_ctorIdx_1326_, lean_object* v_t_1327_, lean_object* v_h_1328_, lean_object* v_k_1329_){
_start:
{
lean_object* v_res_1330_; 
v_res_1330_ = l_Lean_IR_Alt_ctorElim(v_motive__1_1325_, v_ctorIdx_1326_, v_t_1327_, v_h_1328_, v_k_1329_);
lean_dec(v_ctorIdx_1326_);
return v_res_1330_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctor_elim___redArg(lean_object* v_t_1331_, lean_object* v_ctor_1332_){
_start:
{
lean_object* v___x_1333_; 
v___x_1333_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1331_, v_ctor_1332_);
return v___x_1333_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctor_elim(lean_object* v_motive__1_1334_, lean_object* v_t_1335_, lean_object* v_h_1336_, lean_object* v_ctor_1337_){
_start:
{
lean_object* v___x_1338_; 
v___x_1338_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1335_, v_ctor_1337_);
return v___x_1338_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_default_elim___redArg(lean_object* v_t_1339_, lean_object* v_default_1340_){
_start:
{
lean_object* v___x_1341_; 
v___x_1341_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1339_, v_default_1340_);
return v___x_1341_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_default_elim(lean_object* v_motive__1_1342_, lean_object* v_t_1343_, lean_object* v_h_1344_, lean_object* v_default_1345_){
_start:
{
lean_object* v___x_1346_; 
v___x_1346_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1343_, v_default_1345_);
return v___x_1346_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorIdx___impl(lean_object* v_x_1347_){
_start:
{
lean_object* v___x_1348_; 
v___x_1348_ = lean_obj_tag_nat(v_x_1347_);
return v___x_1348_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorIdx___impl___boxed(lean_object* v_x_1349_){
_start:
{
lean_object* v_res_1350_; 
v_res_1350_ = l_Lean_IR_FnBody_ctorIdx___impl(v_x_1349_);
lean_dec(v_x_1349_);
return v_res_1350_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim___redArg(lean_object* v_t_1351_, lean_object* v_k_1352_){
_start:
{
switch(lean_obj_tag(v_t_1351_))
{
case 0:
{
lean_object* v_x_1353_; lean_object* v_ty_1354_; lean_object* v_e_1355_; lean_object* v_b_1356_; lean_object* v___x_1357_; 
v_x_1353_ = lean_ctor_get(v_t_1351_, 0);
lean_inc(v_x_1353_);
v_ty_1354_ = lean_ctor_get(v_t_1351_, 1);
lean_inc(v_ty_1354_);
v_e_1355_ = lean_ctor_get(v_t_1351_, 2);
lean_inc_ref(v_e_1355_);
v_b_1356_ = lean_ctor_get(v_t_1351_, 3);
lean_inc(v_b_1356_);
lean_dec_ref_known(v_t_1351_, 4);
v___x_1357_ = lean_apply_4(v_k_1352_, v_x_1353_, v_ty_1354_, v_e_1355_, v_b_1356_);
return v___x_1357_;
}
case 1:
{
lean_object* v_j_1358_; lean_object* v_xs_1359_; lean_object* v_v_1360_; lean_object* v_b_1361_; lean_object* v___x_1362_; 
v_j_1358_ = lean_ctor_get(v_t_1351_, 0);
lean_inc(v_j_1358_);
v_xs_1359_ = lean_ctor_get(v_t_1351_, 1);
lean_inc_ref(v_xs_1359_);
v_v_1360_ = lean_ctor_get(v_t_1351_, 2);
lean_inc(v_v_1360_);
v_b_1361_ = lean_ctor_get(v_t_1351_, 3);
lean_inc(v_b_1361_);
lean_dec_ref_known(v_t_1351_, 4);
v___x_1362_ = lean_apply_4(v_k_1352_, v_j_1358_, v_xs_1359_, v_v_1360_, v_b_1361_);
return v___x_1362_;
}
case 3:
{
lean_object* v_x_1363_; lean_object* v_cidx_1364_; lean_object* v_b_1365_; lean_object* v___x_1366_; 
v_x_1363_ = lean_ctor_get(v_t_1351_, 0);
lean_inc(v_x_1363_);
v_cidx_1364_ = lean_ctor_get(v_t_1351_, 1);
lean_inc(v_cidx_1364_);
v_b_1365_ = lean_ctor_get(v_t_1351_, 2);
lean_inc(v_b_1365_);
lean_dec_ref_known(v_t_1351_, 3);
v___x_1366_ = lean_apply_3(v_k_1352_, v_x_1363_, v_cidx_1364_, v_b_1365_);
return v___x_1366_;
}
case 5:
{
lean_object* v_x_1367_; lean_object* v_i_1368_; lean_object* v_offset_1369_; lean_object* v_y_1370_; lean_object* v_ty_1371_; lean_object* v_b_1372_; lean_object* v___x_1373_; 
v_x_1367_ = lean_ctor_get(v_t_1351_, 0);
lean_inc(v_x_1367_);
v_i_1368_ = lean_ctor_get(v_t_1351_, 1);
lean_inc(v_i_1368_);
v_offset_1369_ = lean_ctor_get(v_t_1351_, 2);
lean_inc(v_offset_1369_);
v_y_1370_ = lean_ctor_get(v_t_1351_, 3);
lean_inc(v_y_1370_);
v_ty_1371_ = lean_ctor_get(v_t_1351_, 4);
lean_inc(v_ty_1371_);
v_b_1372_ = lean_ctor_get(v_t_1351_, 5);
lean_inc(v_b_1372_);
lean_dec_ref_known(v_t_1351_, 6);
v___x_1373_ = lean_apply_6(v_k_1352_, v_x_1367_, v_i_1368_, v_offset_1369_, v_y_1370_, v_ty_1371_, v_b_1372_);
return v___x_1373_;
}
case 6:
{
lean_object* v_x_1374_; lean_object* v_n_1375_; uint8_t v_c_1376_; uint8_t v_persistent_1377_; lean_object* v_b_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; 
v_x_1374_ = lean_ctor_get(v_t_1351_, 0);
lean_inc(v_x_1374_);
v_n_1375_ = lean_ctor_get(v_t_1351_, 1);
lean_inc(v_n_1375_);
v_c_1376_ = lean_ctor_get_uint8(v_t_1351_, sizeof(void*)*3);
v_persistent_1377_ = lean_ctor_get_uint8(v_t_1351_, sizeof(void*)*3 + 1);
v_b_1378_ = lean_ctor_get(v_t_1351_, 2);
lean_inc(v_b_1378_);
lean_dec_ref_known(v_t_1351_, 3);
v___x_1379_ = lean_box(v_c_1376_);
v___x_1380_ = lean_box(v_persistent_1377_);
v___x_1381_ = lean_apply_5(v_k_1352_, v_x_1374_, v_n_1375_, v___x_1379_, v___x_1380_, v_b_1378_);
return v___x_1381_;
}
case 7:
{
lean_object* v_x_1382_; lean_object* v_n_1383_; uint8_t v_c_1384_; uint8_t v_persistent_1385_; lean_object* v_b_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; 
v_x_1382_ = lean_ctor_get(v_t_1351_, 0);
lean_inc(v_x_1382_);
v_n_1383_ = lean_ctor_get(v_t_1351_, 1);
lean_inc(v_n_1383_);
v_c_1384_ = lean_ctor_get_uint8(v_t_1351_, sizeof(void*)*3);
v_persistent_1385_ = lean_ctor_get_uint8(v_t_1351_, sizeof(void*)*3 + 1);
v_b_1386_ = lean_ctor_get(v_t_1351_, 2);
lean_inc(v_b_1386_);
lean_dec_ref_known(v_t_1351_, 3);
v___x_1387_ = lean_box(v_c_1384_);
v___x_1388_ = lean_box(v_persistent_1385_);
v___x_1389_ = lean_apply_5(v_k_1352_, v_x_1382_, v_n_1383_, v___x_1387_, v___x_1388_, v_b_1386_);
return v___x_1389_;
}
case 8:
{
lean_object* v_x_1390_; lean_object* v_b_1391_; lean_object* v___x_1392_; 
v_x_1390_ = lean_ctor_get(v_t_1351_, 0);
lean_inc(v_x_1390_);
v_b_1391_ = lean_ctor_get(v_t_1351_, 1);
lean_inc(v_b_1391_);
lean_dec_ref_known(v_t_1351_, 2);
v___x_1392_ = lean_apply_2(v_k_1352_, v_x_1390_, v_b_1391_);
return v___x_1392_;
}
case 9:
{
lean_object* v_tid_1393_; lean_object* v_x_1394_; lean_object* v_xType_1395_; lean_object* v_cs_1396_; lean_object* v___x_1397_; 
v_tid_1393_ = lean_ctor_get(v_t_1351_, 0);
lean_inc(v_tid_1393_);
v_x_1394_ = lean_ctor_get(v_t_1351_, 1);
lean_inc(v_x_1394_);
v_xType_1395_ = lean_ctor_get(v_t_1351_, 2);
lean_inc(v_xType_1395_);
v_cs_1396_ = lean_ctor_get(v_t_1351_, 3);
lean_inc_ref(v_cs_1396_);
lean_dec_ref_known(v_t_1351_, 4);
v___x_1397_ = lean_apply_4(v_k_1352_, v_tid_1393_, v_x_1394_, v_xType_1395_, v_cs_1396_);
return v___x_1397_;
}
case 10:
{
lean_object* v_x_1398_; lean_object* v___x_1399_; 
v_x_1398_ = lean_ctor_get(v_t_1351_, 0);
lean_inc(v_x_1398_);
lean_dec_ref_known(v_t_1351_, 1);
v___x_1399_ = lean_apply_1(v_k_1352_, v_x_1398_);
return v___x_1399_;
}
case 11:
{
lean_object* v_j_1400_; lean_object* v_ys_1401_; lean_object* v___x_1402_; 
v_j_1400_ = lean_ctor_get(v_t_1351_, 0);
lean_inc(v_j_1400_);
v_ys_1401_ = lean_ctor_get(v_t_1351_, 1);
lean_inc_ref(v_ys_1401_);
lean_dec_ref_known(v_t_1351_, 2);
v___x_1402_ = lean_apply_2(v_k_1352_, v_j_1400_, v_ys_1401_);
return v___x_1402_;
}
case 12:
{
return v_k_1352_;
}
default: 
{
lean_object* v_x_1403_; lean_object* v_i_1404_; lean_object* v_y_1405_; lean_object* v_b_1406_; lean_object* v___x_1407_; 
v_x_1403_ = lean_ctor_get(v_t_1351_, 0);
lean_inc(v_x_1403_);
v_i_1404_ = lean_ctor_get(v_t_1351_, 1);
lean_inc(v_i_1404_);
v_y_1405_ = lean_ctor_get(v_t_1351_, 2);
lean_inc(v_y_1405_);
v_b_1406_ = lean_ctor_get(v_t_1351_, 3);
lean_inc(v_b_1406_);
lean_dec(v_t_1351_);
v___x_1407_ = lean_apply_4(v_k_1352_, v_x_1403_, v_i_1404_, v_y_1405_, v_b_1406_);
return v___x_1407_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim(lean_object* v_motive__2_1408_, lean_object* v_ctorIdx_1409_, lean_object* v_t_1410_, lean_object* v_h_1411_, lean_object* v_k_1412_){
_start:
{
lean_object* v___x_1413_; 
v___x_1413_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1410_, v_k_1412_);
return v___x_1413_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim___boxed(lean_object* v_motive__2_1414_, lean_object* v_ctorIdx_1415_, lean_object* v_t_1416_, lean_object* v_h_1417_, lean_object* v_k_1418_){
_start:
{
lean_object* v_res_1419_; 
v_res_1419_ = l_Lean_IR_FnBody_ctorElim(v_motive__2_1414_, v_ctorIdx_1415_, v_t_1416_, v_h_1417_, v_k_1418_);
lean_dec(v_ctorIdx_1415_);
return v_res_1419_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_vdecl_elim___redArg(lean_object* v_t_1420_, lean_object* v_vdecl_1421_){
_start:
{
lean_object* v___x_1422_; 
v___x_1422_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1420_, v_vdecl_1421_);
return v___x_1422_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_vdecl_elim(lean_object* v_motive__2_1423_, lean_object* v_t_1424_, lean_object* v_h_1425_, lean_object* v_vdecl_1426_){
_start:
{
lean_object* v___x_1427_; 
v___x_1427_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1424_, v_vdecl_1426_);
return v___x_1427_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jdecl_elim___redArg(lean_object* v_t_1428_, lean_object* v_jdecl_1429_){
_start:
{
lean_object* v___x_1430_; 
v___x_1430_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1428_, v_jdecl_1429_);
return v___x_1430_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jdecl_elim(lean_object* v_motive__2_1431_, lean_object* v_t_1432_, lean_object* v_h_1433_, lean_object* v_jdecl_1434_){
_start:
{
lean_object* v___x_1435_; 
v___x_1435_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1432_, v_jdecl_1434_);
return v___x_1435_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_set_elim___redArg(lean_object* v_t_1436_, lean_object* v_set_1437_){
_start:
{
lean_object* v___x_1438_; 
v___x_1438_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1436_, v_set_1437_);
return v___x_1438_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_set_elim(lean_object* v_motive__2_1439_, lean_object* v_t_1440_, lean_object* v_h_1441_, lean_object* v_set_1442_){
_start:
{
lean_object* v___x_1443_; 
v___x_1443_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1440_, v_set_1442_);
return v___x_1443_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setTag_elim___redArg(lean_object* v_t_1444_, lean_object* v_setTag_1445_){
_start:
{
lean_object* v___x_1446_; 
v___x_1446_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1444_, v_setTag_1445_);
return v___x_1446_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setTag_elim(lean_object* v_motive__2_1447_, lean_object* v_t_1448_, lean_object* v_h_1449_, lean_object* v_setTag_1450_){
_start:
{
lean_object* v___x_1451_; 
v___x_1451_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1448_, v_setTag_1450_);
return v___x_1451_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_uset_elim___redArg(lean_object* v_t_1452_, lean_object* v_uset_1453_){
_start:
{
lean_object* v___x_1454_; 
v___x_1454_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1452_, v_uset_1453_);
return v___x_1454_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_uset_elim(lean_object* v_motive__2_1455_, lean_object* v_t_1456_, lean_object* v_h_1457_, lean_object* v_uset_1458_){
_start:
{
lean_object* v___x_1459_; 
v___x_1459_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1456_, v_uset_1458_);
return v___x_1459_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_sset_elim___redArg(lean_object* v_t_1460_, lean_object* v_sset_1461_){
_start:
{
lean_object* v___x_1462_; 
v___x_1462_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1460_, v_sset_1461_);
return v___x_1462_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_sset_elim(lean_object* v_motive__2_1463_, lean_object* v_t_1464_, lean_object* v_h_1465_, lean_object* v_sset_1466_){
_start:
{
lean_object* v___x_1467_; 
v___x_1467_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1464_, v_sset_1466_);
return v___x_1467_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_inc_elim___redArg(lean_object* v_t_1468_, lean_object* v_inc_1469_){
_start:
{
lean_object* v___x_1470_; 
v___x_1470_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1468_, v_inc_1469_);
return v___x_1470_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_inc_elim(lean_object* v_motive__2_1471_, lean_object* v_t_1472_, lean_object* v_h_1473_, lean_object* v_inc_1474_){
_start:
{
lean_object* v___x_1475_; 
v___x_1475_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1472_, v_inc_1474_);
return v___x_1475_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_dec_elim___redArg(lean_object* v_t_1476_, lean_object* v_dec_1477_){
_start:
{
lean_object* v___x_1478_; 
v___x_1478_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1476_, v_dec_1477_);
return v___x_1478_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_dec_elim(lean_object* v_motive__2_1479_, lean_object* v_t_1480_, lean_object* v_h_1481_, lean_object* v_dec_1482_){
_start:
{
lean_object* v___x_1483_; 
v___x_1483_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1480_, v_dec_1482_);
return v___x_1483_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_del_elim___redArg(lean_object* v_t_1484_, lean_object* v_del_1485_){
_start:
{
lean_object* v___x_1486_; 
v___x_1486_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1484_, v_del_1485_);
return v___x_1486_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_del_elim(lean_object* v_motive__2_1487_, lean_object* v_t_1488_, lean_object* v_h_1489_, lean_object* v_del_1490_){
_start:
{
lean_object* v___x_1491_; 
v___x_1491_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1488_, v_del_1490_);
return v___x_1491_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_case_elim___redArg(lean_object* v_t_1492_, lean_object* v_case_1493_){
_start:
{
lean_object* v___x_1494_; 
v___x_1494_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1492_, v_case_1493_);
return v___x_1494_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_case_elim(lean_object* v_motive__2_1495_, lean_object* v_t_1496_, lean_object* v_h_1497_, lean_object* v_case_1498_){
_start:
{
lean_object* v___x_1499_; 
v___x_1499_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1496_, v_case_1498_);
return v___x_1499_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ret_elim___redArg(lean_object* v_t_1500_, lean_object* v_ret_1501_){
_start:
{
lean_object* v___x_1502_; 
v___x_1502_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1500_, v_ret_1501_);
return v___x_1502_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ret_elim(lean_object* v_motive__2_1503_, lean_object* v_t_1504_, lean_object* v_h_1505_, lean_object* v_ret_1506_){
_start:
{
lean_object* v___x_1507_; 
v___x_1507_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1504_, v_ret_1506_);
return v___x_1507_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jmp_elim___redArg(lean_object* v_t_1508_, lean_object* v_jmp_1509_){
_start:
{
lean_object* v___x_1510_; 
v___x_1510_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1508_, v_jmp_1509_);
return v___x_1510_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jmp_elim(lean_object* v_motive__2_1511_, lean_object* v_t_1512_, lean_object* v_h_1513_, lean_object* v_jmp_1514_){
_start:
{
lean_object* v___x_1515_; 
v___x_1515_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1512_, v_jmp_1514_);
return v___x_1515_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_unreachable_elim___redArg(lean_object* v_t_1516_, lean_object* v_unreachable_1517_){
_start:
{
lean_object* v___x_1518_; 
v___x_1518_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1516_, v_unreachable_1517_);
return v___x_1518_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_unreachable_elim(lean_object* v_motive__2_1519_, lean_object* v_t_1520_, lean_object* v_h_1521_, lean_object* v_unreachable_1522_){
_start:
{
lean_object* v___x_1523_; 
v___x_1523_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1520_, v_unreachable_1522_);
return v___x_1523_;
}
}
static lean_object* _init_l_Lean_IR_FnBody_nil(void){
_start:
{
lean_object* v___x_1538_; 
v___x_1538_ = lean_box(12);
return v___x_1538_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_isTerminal(lean_object* v_x_1539_){
_start:
{
switch(lean_obj_tag(v_x_1539_))
{
case 9:
{
uint8_t v___x_1540_; 
v___x_1540_ = 1;
return v___x_1540_;
}
case 10:
{
uint8_t v___x_1541_; 
v___x_1541_ = 1;
return v___x_1541_;
}
case 11:
{
uint8_t v___x_1542_; 
v___x_1542_ = 1;
return v___x_1542_;
}
case 12:
{
uint8_t v___x_1543_; 
v___x_1543_ = 1;
return v___x_1543_;
}
default: 
{
uint8_t v___x_1544_; 
v___x_1544_ = 0;
return v___x_1544_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_isTerminal___boxed(lean_object* v_x_1545_){
_start:
{
uint8_t v_res_1546_; lean_object* v_r_1547_; 
v_res_1546_ = l_Lean_IR_FnBody_isTerminal(v_x_1545_);
lean_dec(v_x_1545_);
v_r_1547_ = lean_box(v_res_1546_);
return v_r_1547_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_body(lean_object* v_x_1548_){
_start:
{
switch(lean_obj_tag(v_x_1548_))
{
case 0:
{
lean_object* v_b_1549_; 
v_b_1549_ = lean_ctor_get(v_x_1548_, 3);
lean_inc(v_b_1549_);
return v_b_1549_;
}
case 1:
{
lean_object* v_b_1550_; 
v_b_1550_ = lean_ctor_get(v_x_1548_, 3);
lean_inc(v_b_1550_);
return v_b_1550_;
}
case 2:
{
lean_object* v_b_1551_; 
v_b_1551_ = lean_ctor_get(v_x_1548_, 3);
lean_inc(v_b_1551_);
return v_b_1551_;
}
case 4:
{
lean_object* v_b_1552_; 
v_b_1552_ = lean_ctor_get(v_x_1548_, 3);
lean_inc(v_b_1552_);
return v_b_1552_;
}
case 5:
{
lean_object* v_b_1553_; 
v_b_1553_ = lean_ctor_get(v_x_1548_, 5);
lean_inc(v_b_1553_);
return v_b_1553_;
}
case 3:
{
lean_object* v_b_1554_; 
v_b_1554_ = lean_ctor_get(v_x_1548_, 2);
lean_inc(v_b_1554_);
return v_b_1554_;
}
case 6:
{
lean_object* v_b_1555_; 
v_b_1555_ = lean_ctor_get(v_x_1548_, 2);
lean_inc(v_b_1555_);
return v_b_1555_;
}
case 7:
{
lean_object* v_b_1556_; 
v_b_1556_ = lean_ctor_get(v_x_1548_, 2);
lean_inc(v_b_1556_);
return v_b_1556_;
}
case 8:
{
lean_object* v_b_1557_; 
v_b_1557_ = lean_ctor_get(v_x_1548_, 1);
lean_inc(v_b_1557_);
return v_b_1557_;
}
default: 
{
lean_inc(v_x_1548_);
return v_x_1548_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_body___boxed(lean_object* v_x_1558_){
_start:
{
lean_object* v_res_1559_; 
v_res_1559_ = l_Lean_IR_FnBody_body(v_x_1558_);
lean_dec(v_x_1558_);
return v_res_1559_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setBody(lean_object* v_x_1560_, lean_object* v_x_1561_){
_start:
{
switch(lean_obj_tag(v_x_1560_))
{
case 0:
{
lean_object* v_x_1562_; lean_object* v_ty_1563_; lean_object* v_e_1564_; lean_object* v___x_1566_; uint8_t v_isShared_1567_; uint8_t v_isSharedCheck_1571_; 
v_x_1562_ = lean_ctor_get(v_x_1560_, 0);
v_ty_1563_ = lean_ctor_get(v_x_1560_, 1);
v_e_1564_ = lean_ctor_get(v_x_1560_, 2);
v_isSharedCheck_1571_ = !lean_is_exclusive(v_x_1560_);
if (v_isSharedCheck_1571_ == 0)
{
lean_object* v_unused_1572_; 
v_unused_1572_ = lean_ctor_get(v_x_1560_, 3);
lean_dec(v_unused_1572_);
v___x_1566_ = v_x_1560_;
v_isShared_1567_ = v_isSharedCheck_1571_;
goto v_resetjp_1565_;
}
else
{
lean_inc(v_e_1564_);
lean_inc(v_ty_1563_);
lean_inc(v_x_1562_);
lean_dec(v_x_1560_);
v___x_1566_ = lean_box(0);
v_isShared_1567_ = v_isSharedCheck_1571_;
goto v_resetjp_1565_;
}
v_resetjp_1565_:
{
lean_object* v___x_1569_; 
if (v_isShared_1567_ == 0)
{
lean_ctor_set(v___x_1566_, 3, v_x_1561_);
v___x_1569_ = v___x_1566_;
goto v_reusejp_1568_;
}
else
{
lean_object* v_reuseFailAlloc_1570_; 
v_reuseFailAlloc_1570_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1570_, 0, v_x_1562_);
lean_ctor_set(v_reuseFailAlloc_1570_, 1, v_ty_1563_);
lean_ctor_set(v_reuseFailAlloc_1570_, 2, v_e_1564_);
lean_ctor_set(v_reuseFailAlloc_1570_, 3, v_x_1561_);
v___x_1569_ = v_reuseFailAlloc_1570_;
goto v_reusejp_1568_;
}
v_reusejp_1568_:
{
return v___x_1569_;
}
}
}
case 1:
{
lean_object* v_j_1573_; lean_object* v_xs_1574_; lean_object* v_v_1575_; lean_object* v___x_1577_; uint8_t v_isShared_1578_; uint8_t v_isSharedCheck_1582_; 
v_j_1573_ = lean_ctor_get(v_x_1560_, 0);
v_xs_1574_ = lean_ctor_get(v_x_1560_, 1);
v_v_1575_ = lean_ctor_get(v_x_1560_, 2);
v_isSharedCheck_1582_ = !lean_is_exclusive(v_x_1560_);
if (v_isSharedCheck_1582_ == 0)
{
lean_object* v_unused_1583_; 
v_unused_1583_ = lean_ctor_get(v_x_1560_, 3);
lean_dec(v_unused_1583_);
v___x_1577_ = v_x_1560_;
v_isShared_1578_ = v_isSharedCheck_1582_;
goto v_resetjp_1576_;
}
else
{
lean_inc(v_v_1575_);
lean_inc(v_xs_1574_);
lean_inc(v_j_1573_);
lean_dec(v_x_1560_);
v___x_1577_ = lean_box(0);
v_isShared_1578_ = v_isSharedCheck_1582_;
goto v_resetjp_1576_;
}
v_resetjp_1576_:
{
lean_object* v___x_1580_; 
if (v_isShared_1578_ == 0)
{
lean_ctor_set(v___x_1577_, 3, v_x_1561_);
v___x_1580_ = v___x_1577_;
goto v_reusejp_1579_;
}
else
{
lean_object* v_reuseFailAlloc_1581_; 
v_reuseFailAlloc_1581_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1581_, 0, v_j_1573_);
lean_ctor_set(v_reuseFailAlloc_1581_, 1, v_xs_1574_);
lean_ctor_set(v_reuseFailAlloc_1581_, 2, v_v_1575_);
lean_ctor_set(v_reuseFailAlloc_1581_, 3, v_x_1561_);
v___x_1580_ = v_reuseFailAlloc_1581_;
goto v_reusejp_1579_;
}
v_reusejp_1579_:
{
return v___x_1580_;
}
}
}
case 2:
{
lean_object* v_x_1584_; lean_object* v_i_1585_; lean_object* v_y_1586_; lean_object* v___x_1588_; uint8_t v_isShared_1589_; uint8_t v_isSharedCheck_1593_; 
v_x_1584_ = lean_ctor_get(v_x_1560_, 0);
v_i_1585_ = lean_ctor_get(v_x_1560_, 1);
v_y_1586_ = lean_ctor_get(v_x_1560_, 2);
v_isSharedCheck_1593_ = !lean_is_exclusive(v_x_1560_);
if (v_isSharedCheck_1593_ == 0)
{
lean_object* v_unused_1594_; 
v_unused_1594_ = lean_ctor_get(v_x_1560_, 3);
lean_dec(v_unused_1594_);
v___x_1588_ = v_x_1560_;
v_isShared_1589_ = v_isSharedCheck_1593_;
goto v_resetjp_1587_;
}
else
{
lean_inc(v_y_1586_);
lean_inc(v_i_1585_);
lean_inc(v_x_1584_);
lean_dec(v_x_1560_);
v___x_1588_ = lean_box(0);
v_isShared_1589_ = v_isSharedCheck_1593_;
goto v_resetjp_1587_;
}
v_resetjp_1587_:
{
lean_object* v___x_1591_; 
if (v_isShared_1589_ == 0)
{
lean_ctor_set(v___x_1588_, 3, v_x_1561_);
v___x_1591_ = v___x_1588_;
goto v_reusejp_1590_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v_x_1584_);
lean_ctor_set(v_reuseFailAlloc_1592_, 1, v_i_1585_);
lean_ctor_set(v_reuseFailAlloc_1592_, 2, v_y_1586_);
lean_ctor_set(v_reuseFailAlloc_1592_, 3, v_x_1561_);
v___x_1591_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1590_;
}
v_reusejp_1590_:
{
return v___x_1591_;
}
}
}
case 4:
{
lean_object* v_x_1595_; lean_object* v_i_1596_; lean_object* v_y_1597_; lean_object* v___x_1599_; uint8_t v_isShared_1600_; uint8_t v_isSharedCheck_1604_; 
v_x_1595_ = lean_ctor_get(v_x_1560_, 0);
v_i_1596_ = lean_ctor_get(v_x_1560_, 1);
v_y_1597_ = lean_ctor_get(v_x_1560_, 2);
v_isSharedCheck_1604_ = !lean_is_exclusive(v_x_1560_);
if (v_isSharedCheck_1604_ == 0)
{
lean_object* v_unused_1605_; 
v_unused_1605_ = lean_ctor_get(v_x_1560_, 3);
lean_dec(v_unused_1605_);
v___x_1599_ = v_x_1560_;
v_isShared_1600_ = v_isSharedCheck_1604_;
goto v_resetjp_1598_;
}
else
{
lean_inc(v_y_1597_);
lean_inc(v_i_1596_);
lean_inc(v_x_1595_);
lean_dec(v_x_1560_);
v___x_1599_ = lean_box(0);
v_isShared_1600_ = v_isSharedCheck_1604_;
goto v_resetjp_1598_;
}
v_resetjp_1598_:
{
lean_object* v___x_1602_; 
if (v_isShared_1600_ == 0)
{
lean_ctor_set(v___x_1599_, 3, v_x_1561_);
v___x_1602_ = v___x_1599_;
goto v_reusejp_1601_;
}
else
{
lean_object* v_reuseFailAlloc_1603_; 
v_reuseFailAlloc_1603_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1603_, 0, v_x_1595_);
lean_ctor_set(v_reuseFailAlloc_1603_, 1, v_i_1596_);
lean_ctor_set(v_reuseFailAlloc_1603_, 2, v_y_1597_);
lean_ctor_set(v_reuseFailAlloc_1603_, 3, v_x_1561_);
v___x_1602_ = v_reuseFailAlloc_1603_;
goto v_reusejp_1601_;
}
v_reusejp_1601_:
{
return v___x_1602_;
}
}
}
case 5:
{
lean_object* v_x_1606_; lean_object* v_i_1607_; lean_object* v_offset_1608_; lean_object* v_y_1609_; lean_object* v_ty_1610_; lean_object* v___x_1612_; uint8_t v_isShared_1613_; uint8_t v_isSharedCheck_1617_; 
v_x_1606_ = lean_ctor_get(v_x_1560_, 0);
v_i_1607_ = lean_ctor_get(v_x_1560_, 1);
v_offset_1608_ = lean_ctor_get(v_x_1560_, 2);
v_y_1609_ = lean_ctor_get(v_x_1560_, 3);
v_ty_1610_ = lean_ctor_get(v_x_1560_, 4);
v_isSharedCheck_1617_ = !lean_is_exclusive(v_x_1560_);
if (v_isSharedCheck_1617_ == 0)
{
lean_object* v_unused_1618_; 
v_unused_1618_ = lean_ctor_get(v_x_1560_, 5);
lean_dec(v_unused_1618_);
v___x_1612_ = v_x_1560_;
v_isShared_1613_ = v_isSharedCheck_1617_;
goto v_resetjp_1611_;
}
else
{
lean_inc(v_ty_1610_);
lean_inc(v_y_1609_);
lean_inc(v_offset_1608_);
lean_inc(v_i_1607_);
lean_inc(v_x_1606_);
lean_dec(v_x_1560_);
v___x_1612_ = lean_box(0);
v_isShared_1613_ = v_isSharedCheck_1617_;
goto v_resetjp_1611_;
}
v_resetjp_1611_:
{
lean_object* v___x_1615_; 
if (v_isShared_1613_ == 0)
{
lean_ctor_set(v___x_1612_, 5, v_x_1561_);
v___x_1615_ = v___x_1612_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(5, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v_x_1606_);
lean_ctor_set(v_reuseFailAlloc_1616_, 1, v_i_1607_);
lean_ctor_set(v_reuseFailAlloc_1616_, 2, v_offset_1608_);
lean_ctor_set(v_reuseFailAlloc_1616_, 3, v_y_1609_);
lean_ctor_set(v_reuseFailAlloc_1616_, 4, v_ty_1610_);
lean_ctor_set(v_reuseFailAlloc_1616_, 5, v_x_1561_);
v___x_1615_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
return v___x_1615_;
}
}
}
case 3:
{
lean_object* v_x_1619_; lean_object* v_cidx_1620_; lean_object* v___x_1622_; uint8_t v_isShared_1623_; uint8_t v_isSharedCheck_1627_; 
v_x_1619_ = lean_ctor_get(v_x_1560_, 0);
v_cidx_1620_ = lean_ctor_get(v_x_1560_, 1);
v_isSharedCheck_1627_ = !lean_is_exclusive(v_x_1560_);
if (v_isSharedCheck_1627_ == 0)
{
lean_object* v_unused_1628_; 
v_unused_1628_ = lean_ctor_get(v_x_1560_, 2);
lean_dec(v_unused_1628_);
v___x_1622_ = v_x_1560_;
v_isShared_1623_ = v_isSharedCheck_1627_;
goto v_resetjp_1621_;
}
else
{
lean_inc(v_cidx_1620_);
lean_inc(v_x_1619_);
lean_dec(v_x_1560_);
v___x_1622_ = lean_box(0);
v_isShared_1623_ = v_isSharedCheck_1627_;
goto v_resetjp_1621_;
}
v_resetjp_1621_:
{
lean_object* v___x_1625_; 
if (v_isShared_1623_ == 0)
{
lean_ctor_set(v___x_1622_, 2, v_x_1561_);
v___x_1625_ = v___x_1622_;
goto v_reusejp_1624_;
}
else
{
lean_object* v_reuseFailAlloc_1626_; 
v_reuseFailAlloc_1626_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1626_, 0, v_x_1619_);
lean_ctor_set(v_reuseFailAlloc_1626_, 1, v_cidx_1620_);
lean_ctor_set(v_reuseFailAlloc_1626_, 2, v_x_1561_);
v___x_1625_ = v_reuseFailAlloc_1626_;
goto v_reusejp_1624_;
}
v_reusejp_1624_:
{
return v___x_1625_;
}
}
}
case 6:
{
lean_object* v_x_1629_; lean_object* v_n_1630_; uint8_t v_c_1631_; uint8_t v_persistent_1632_; lean_object* v___x_1634_; uint8_t v_isShared_1635_; uint8_t v_isSharedCheck_1639_; 
v_x_1629_ = lean_ctor_get(v_x_1560_, 0);
v_n_1630_ = lean_ctor_get(v_x_1560_, 1);
v_c_1631_ = lean_ctor_get_uint8(v_x_1560_, sizeof(void*)*3);
v_persistent_1632_ = lean_ctor_get_uint8(v_x_1560_, sizeof(void*)*3 + 1);
v_isSharedCheck_1639_ = !lean_is_exclusive(v_x_1560_);
if (v_isSharedCheck_1639_ == 0)
{
lean_object* v_unused_1640_; 
v_unused_1640_ = lean_ctor_get(v_x_1560_, 2);
lean_dec(v_unused_1640_);
v___x_1634_ = v_x_1560_;
v_isShared_1635_ = v_isSharedCheck_1639_;
goto v_resetjp_1633_;
}
else
{
lean_inc(v_n_1630_);
lean_inc(v_x_1629_);
lean_dec(v_x_1560_);
v___x_1634_ = lean_box(0);
v_isShared_1635_ = v_isSharedCheck_1639_;
goto v_resetjp_1633_;
}
v_resetjp_1633_:
{
lean_object* v___x_1637_; 
if (v_isShared_1635_ == 0)
{
lean_ctor_set(v___x_1634_, 2, v_x_1561_);
v___x_1637_ = v___x_1634_;
goto v_reusejp_1636_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(6, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v_x_1629_);
lean_ctor_set(v_reuseFailAlloc_1638_, 1, v_n_1630_);
lean_ctor_set(v_reuseFailAlloc_1638_, 2, v_x_1561_);
lean_ctor_set_uint8(v_reuseFailAlloc_1638_, sizeof(void*)*3, v_c_1631_);
lean_ctor_set_uint8(v_reuseFailAlloc_1638_, sizeof(void*)*3 + 1, v_persistent_1632_);
v___x_1637_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1636_;
}
v_reusejp_1636_:
{
return v___x_1637_;
}
}
}
case 7:
{
lean_object* v_x_1641_; lean_object* v_n_1642_; uint8_t v_c_1643_; uint8_t v_persistent_1644_; lean_object* v___x_1646_; uint8_t v_isShared_1647_; uint8_t v_isSharedCheck_1651_; 
v_x_1641_ = lean_ctor_get(v_x_1560_, 0);
v_n_1642_ = lean_ctor_get(v_x_1560_, 1);
v_c_1643_ = lean_ctor_get_uint8(v_x_1560_, sizeof(void*)*3);
v_persistent_1644_ = lean_ctor_get_uint8(v_x_1560_, sizeof(void*)*3 + 1);
v_isSharedCheck_1651_ = !lean_is_exclusive(v_x_1560_);
if (v_isSharedCheck_1651_ == 0)
{
lean_object* v_unused_1652_; 
v_unused_1652_ = lean_ctor_get(v_x_1560_, 2);
lean_dec(v_unused_1652_);
v___x_1646_ = v_x_1560_;
v_isShared_1647_ = v_isSharedCheck_1651_;
goto v_resetjp_1645_;
}
else
{
lean_inc(v_n_1642_);
lean_inc(v_x_1641_);
lean_dec(v_x_1560_);
v___x_1646_ = lean_box(0);
v_isShared_1647_ = v_isSharedCheck_1651_;
goto v_resetjp_1645_;
}
v_resetjp_1645_:
{
lean_object* v___x_1649_; 
if (v_isShared_1647_ == 0)
{
lean_ctor_set(v___x_1646_, 2, v_x_1561_);
v___x_1649_ = v___x_1646_;
goto v_reusejp_1648_;
}
else
{
lean_object* v_reuseFailAlloc_1650_; 
v_reuseFailAlloc_1650_ = lean_alloc_ctor(7, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1650_, 0, v_x_1641_);
lean_ctor_set(v_reuseFailAlloc_1650_, 1, v_n_1642_);
lean_ctor_set(v_reuseFailAlloc_1650_, 2, v_x_1561_);
lean_ctor_set_uint8(v_reuseFailAlloc_1650_, sizeof(void*)*3, v_c_1643_);
lean_ctor_set_uint8(v_reuseFailAlloc_1650_, sizeof(void*)*3 + 1, v_persistent_1644_);
v___x_1649_ = v_reuseFailAlloc_1650_;
goto v_reusejp_1648_;
}
v_reusejp_1648_:
{
return v___x_1649_;
}
}
}
case 8:
{
lean_object* v_x_1653_; lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1660_; 
v_x_1653_ = lean_ctor_get(v_x_1560_, 0);
v_isSharedCheck_1660_ = !lean_is_exclusive(v_x_1560_);
if (v_isSharedCheck_1660_ == 0)
{
lean_object* v_unused_1661_; 
v_unused_1661_ = lean_ctor_get(v_x_1560_, 1);
lean_dec(v_unused_1661_);
v___x_1655_ = v_x_1560_;
v_isShared_1656_ = v_isSharedCheck_1660_;
goto v_resetjp_1654_;
}
else
{
lean_inc(v_x_1653_);
lean_dec(v_x_1560_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1660_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v___x_1658_; 
if (v_isShared_1656_ == 0)
{
lean_ctor_set(v___x_1655_, 1, v_x_1561_);
v___x_1658_ = v___x_1655_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1659_; 
v_reuseFailAlloc_1659_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1659_, 0, v_x_1653_);
lean_ctor_set(v_reuseFailAlloc_1659_, 1, v_x_1561_);
v___x_1658_ = v_reuseFailAlloc_1659_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
return v___x_1658_;
}
}
}
default: 
{
lean_dec(v_x_1561_);
return v_x_1560_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_resetBody(lean_object* v_b_1662_){
_start:
{
lean_object* v___x_1663_; lean_object* v___x_1664_; 
v___x_1663_ = lean_box(12);
v___x_1664_ = l_Lean_IR_FnBody_setBody(v_b_1662_, v___x_1663_);
return v___x_1664_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_split(lean_object* v_b_1665_){
_start:
{
lean_object* v___y_1667_; 
switch(lean_obj_tag(v_b_1665_))
{
case 0:
{
lean_object* v_b_1671_; 
v_b_1671_ = lean_ctor_get(v_b_1665_, 3);
lean_inc(v_b_1671_);
v___y_1667_ = v_b_1671_;
goto v___jp_1666_;
}
case 1:
{
lean_object* v_b_1672_; 
v_b_1672_ = lean_ctor_get(v_b_1665_, 3);
lean_inc(v_b_1672_);
v___y_1667_ = v_b_1672_;
goto v___jp_1666_;
}
case 2:
{
lean_object* v_b_1673_; 
v_b_1673_ = lean_ctor_get(v_b_1665_, 3);
lean_inc(v_b_1673_);
v___y_1667_ = v_b_1673_;
goto v___jp_1666_;
}
case 4:
{
lean_object* v_b_1674_; 
v_b_1674_ = lean_ctor_get(v_b_1665_, 3);
lean_inc(v_b_1674_);
v___y_1667_ = v_b_1674_;
goto v___jp_1666_;
}
case 5:
{
lean_object* v_b_1675_; 
v_b_1675_ = lean_ctor_get(v_b_1665_, 5);
lean_inc(v_b_1675_);
v___y_1667_ = v_b_1675_;
goto v___jp_1666_;
}
case 3:
{
lean_object* v_b_1676_; 
v_b_1676_ = lean_ctor_get(v_b_1665_, 2);
lean_inc(v_b_1676_);
v___y_1667_ = v_b_1676_;
goto v___jp_1666_;
}
case 6:
{
lean_object* v_b_1677_; 
v_b_1677_ = lean_ctor_get(v_b_1665_, 2);
lean_inc(v_b_1677_);
v___y_1667_ = v_b_1677_;
goto v___jp_1666_;
}
case 7:
{
lean_object* v_b_1678_; 
v_b_1678_ = lean_ctor_get(v_b_1665_, 2);
lean_inc(v_b_1678_);
v___y_1667_ = v_b_1678_;
goto v___jp_1666_;
}
case 8:
{
lean_object* v_b_1679_; 
v_b_1679_ = lean_ctor_get(v_b_1665_, 1);
lean_inc(v_b_1679_);
v___y_1667_ = v_b_1679_;
goto v___jp_1666_;
}
default: 
{
lean_inc(v_b_1665_);
v___y_1667_ = v_b_1665_;
goto v___jp_1666_;
}
}
v___jp_1666_:
{
lean_object* v___x_1668_; lean_object* v_c_1669_; lean_object* v___x_1670_; 
v___x_1668_ = lean_box(12);
v_c_1669_ = l_Lean_IR_FnBody_setBody(v_b_1665_, v___x_1668_);
v___x_1670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1670_, 0, v_c_1669_);
lean_ctor_set(v___x_1670_, 1, v___y_1667_);
return v___x_1670_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_body(lean_object* v_x_1680_){
_start:
{
if (lean_obj_tag(v_x_1680_) == 0)
{
lean_object* v_b_1681_; 
v_b_1681_ = lean_ctor_get(v_x_1680_, 1);
lean_inc(v_b_1681_);
return v_b_1681_;
}
else
{
lean_object* v_b_1682_; 
v_b_1682_ = lean_ctor_get(v_x_1680_, 0);
lean_inc(v_b_1682_);
return v_b_1682_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_body___boxed(lean_object* v_x_1683_){
_start:
{
lean_object* v_res_1684_; 
v_res_1684_ = l_Lean_IR_Alt_body(v_x_1683_);
lean_dec_ref(v_x_1683_);
return v_res_1684_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_setBody(lean_object* v_x_1685_, lean_object* v_x_1686_){
_start:
{
if (lean_obj_tag(v_x_1685_) == 0)
{
lean_object* v_info_1687_; lean_object* v___x_1689_; uint8_t v_isShared_1690_; uint8_t v_isSharedCheck_1694_; 
v_info_1687_ = lean_ctor_get(v_x_1685_, 0);
v_isSharedCheck_1694_ = !lean_is_exclusive(v_x_1685_);
if (v_isSharedCheck_1694_ == 0)
{
lean_object* v_unused_1695_; 
v_unused_1695_ = lean_ctor_get(v_x_1685_, 1);
lean_dec(v_unused_1695_);
v___x_1689_ = v_x_1685_;
v_isShared_1690_ = v_isSharedCheck_1694_;
goto v_resetjp_1688_;
}
else
{
lean_inc(v_info_1687_);
lean_dec(v_x_1685_);
v___x_1689_ = lean_box(0);
v_isShared_1690_ = v_isSharedCheck_1694_;
goto v_resetjp_1688_;
}
v_resetjp_1688_:
{
lean_object* v___x_1692_; 
if (v_isShared_1690_ == 0)
{
lean_ctor_set(v___x_1689_, 1, v_x_1686_);
v___x_1692_ = v___x_1689_;
goto v_reusejp_1691_;
}
else
{
lean_object* v_reuseFailAlloc_1693_; 
v_reuseFailAlloc_1693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1693_, 0, v_info_1687_);
lean_ctor_set(v_reuseFailAlloc_1693_, 1, v_x_1686_);
v___x_1692_ = v_reuseFailAlloc_1693_;
goto v_reusejp_1691_;
}
v_reusejp_1691_:
{
return v___x_1692_;
}
}
}
else
{
lean_object* v___x_1697_; uint8_t v_isShared_1698_; uint8_t v_isSharedCheck_1702_; 
v_isSharedCheck_1702_ = !lean_is_exclusive(v_x_1685_);
if (v_isSharedCheck_1702_ == 0)
{
lean_object* v_unused_1703_; 
v_unused_1703_ = lean_ctor_get(v_x_1685_, 0);
lean_dec(v_unused_1703_);
v___x_1697_ = v_x_1685_;
v_isShared_1698_ = v_isSharedCheck_1702_;
goto v_resetjp_1696_;
}
else
{
lean_dec(v_x_1685_);
v___x_1697_ = lean_box(0);
v_isShared_1698_ = v_isSharedCheck_1702_;
goto v_resetjp_1696_;
}
v_resetjp_1696_:
{
lean_object* v___x_1700_; 
if (v_isShared_1698_ == 0)
{
lean_ctor_set(v___x_1697_, 0, v_x_1686_);
v___x_1700_ = v___x_1697_;
goto v_reusejp_1699_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v_x_1686_);
v___x_1700_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1699_;
}
v_reusejp_1699_:
{
return v___x_1700_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBody(lean_object* v_f_1704_, lean_object* v_x_1705_){
_start:
{
if (lean_obj_tag(v_x_1705_) == 0)
{
lean_object* v_info_1706_; lean_object* v_b_1707_; lean_object* v___x_1709_; uint8_t v_isShared_1710_; uint8_t v_isSharedCheck_1715_; 
v_info_1706_ = lean_ctor_get(v_x_1705_, 0);
v_b_1707_ = lean_ctor_get(v_x_1705_, 1);
v_isSharedCheck_1715_ = !lean_is_exclusive(v_x_1705_);
if (v_isSharedCheck_1715_ == 0)
{
v___x_1709_ = v_x_1705_;
v_isShared_1710_ = v_isSharedCheck_1715_;
goto v_resetjp_1708_;
}
else
{
lean_inc(v_b_1707_);
lean_inc(v_info_1706_);
lean_dec(v_x_1705_);
v___x_1709_ = lean_box(0);
v_isShared_1710_ = v_isSharedCheck_1715_;
goto v_resetjp_1708_;
}
v_resetjp_1708_:
{
lean_object* v___x_1711_; lean_object* v___x_1713_; 
v___x_1711_ = lean_apply_1(v_f_1704_, v_b_1707_);
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 1, v___x_1711_);
v___x_1713_ = v___x_1709_;
goto v_reusejp_1712_;
}
else
{
lean_object* v_reuseFailAlloc_1714_; 
v_reuseFailAlloc_1714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1714_, 0, v_info_1706_);
lean_ctor_set(v_reuseFailAlloc_1714_, 1, v___x_1711_);
v___x_1713_ = v_reuseFailAlloc_1714_;
goto v_reusejp_1712_;
}
v_reusejp_1712_:
{
return v___x_1713_;
}
}
}
else
{
lean_object* v_b_1716_; lean_object* v___x_1718_; uint8_t v_isShared_1719_; uint8_t v_isSharedCheck_1724_; 
v_b_1716_ = lean_ctor_get(v_x_1705_, 0);
v_isSharedCheck_1724_ = !lean_is_exclusive(v_x_1705_);
if (v_isSharedCheck_1724_ == 0)
{
v___x_1718_ = v_x_1705_;
v_isShared_1719_ = v_isSharedCheck_1724_;
goto v_resetjp_1717_;
}
else
{
lean_inc(v_b_1716_);
lean_dec(v_x_1705_);
v___x_1718_ = lean_box(0);
v_isShared_1719_ = v_isSharedCheck_1724_;
goto v_resetjp_1717_;
}
v_resetjp_1717_:
{
lean_object* v___x_1720_; lean_object* v___x_1722_; 
v___x_1720_ = lean_apply_1(v_f_1704_, v_b_1716_);
if (v_isShared_1719_ == 0)
{
lean_ctor_set(v___x_1718_, 0, v___x_1720_);
v___x_1722_ = v___x_1718_;
goto v_reusejp_1721_;
}
else
{
lean_object* v_reuseFailAlloc_1723_; 
v_reuseFailAlloc_1723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1723_, 0, v___x_1720_);
v___x_1722_ = v_reuseFailAlloc_1723_;
goto v_reusejp_1721_;
}
v_reusejp_1721_:
{
return v___x_1722_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg___lam__0(lean_object* v_info_1725_, lean_object* v_b_1726_){
_start:
{
lean_object* v___x_1727_; 
v___x_1727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1727_, 0, v_info_1725_);
lean_ctor_set(v___x_1727_, 1, v_b_1726_);
return v___x_1727_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg___lam__1(lean_object* v_b_1728_){
_start:
{
lean_object* v___x_1729_; 
v___x_1729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1729_, 0, v_b_1728_);
return v___x_1729_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg(lean_object* v_inst_1731_, lean_object* v_f_1732_, lean_object* v_x_1733_){
_start:
{
lean_object* v_toApplicative_1734_; 
v_toApplicative_1734_ = lean_ctor_get(v_inst_1731_, 0);
lean_inc_ref(v_toApplicative_1734_);
lean_dec_ref(v_inst_1731_);
if (lean_obj_tag(v_x_1733_) == 0)
{
lean_object* v_toFunctor_1735_; lean_object* v_info_1736_; lean_object* v_b_1737_; lean_object* v_map_1738_; lean_object* v___f_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; 
v_toFunctor_1735_ = lean_ctor_get(v_toApplicative_1734_, 0);
lean_inc_ref(v_toFunctor_1735_);
lean_dec_ref(v_toApplicative_1734_);
v_info_1736_ = lean_ctor_get(v_x_1733_, 0);
lean_inc_ref(v_info_1736_);
v_b_1737_ = lean_ctor_get(v_x_1733_, 1);
lean_inc(v_b_1737_);
lean_dec_ref_known(v_x_1733_, 2);
v_map_1738_ = lean_ctor_get(v_toFunctor_1735_, 0);
lean_inc(v_map_1738_);
lean_dec_ref(v_toFunctor_1735_);
v___f_1739_ = lean_alloc_closure((void*)(l_Lean_IR_Alt_modifyBodyM___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1739_, 0, v_info_1736_);
v___x_1740_ = lean_apply_1(v_f_1732_, v_b_1737_);
v___x_1741_ = lean_apply_4(v_map_1738_, lean_box(0), lean_box(0), v___f_1739_, v___x_1740_);
return v___x_1741_;
}
else
{
lean_object* v_toFunctor_1742_; lean_object* v_b_1743_; lean_object* v_map_1744_; lean_object* v___f_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; 
v_toFunctor_1742_ = lean_ctor_get(v_toApplicative_1734_, 0);
lean_inc_ref(v_toFunctor_1742_);
lean_dec_ref(v_toApplicative_1734_);
v_b_1743_ = lean_ctor_get(v_x_1733_, 0);
lean_inc(v_b_1743_);
lean_dec_ref_known(v_x_1733_, 1);
v_map_1744_ = lean_ctor_get(v_toFunctor_1742_, 0);
lean_inc(v_map_1744_);
lean_dec_ref(v_toFunctor_1742_);
v___f_1745_ = ((lean_object*)(l_Lean_IR_Alt_modifyBodyM___redArg___closed__0));
v___x_1746_ = lean_apply_1(v_f_1732_, v_b_1743_);
v___x_1747_ = lean_apply_4(v_map_1744_, lean_box(0), lean_box(0), v___f_1745_, v___x_1746_);
return v___x_1747_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM(lean_object* v_m_1748_, lean_object* v_inst_1749_, lean_object* v_f_1750_, lean_object* v_x_1751_){
_start:
{
lean_object* v_toApplicative_1752_; 
v_toApplicative_1752_ = lean_ctor_get(v_inst_1749_, 0);
lean_inc_ref(v_toApplicative_1752_);
lean_dec_ref(v_inst_1749_);
if (lean_obj_tag(v_x_1751_) == 0)
{
lean_object* v_toFunctor_1753_; lean_object* v_info_1754_; lean_object* v_b_1755_; lean_object* v_map_1756_; lean_object* v___f_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; 
v_toFunctor_1753_ = lean_ctor_get(v_toApplicative_1752_, 0);
lean_inc_ref(v_toFunctor_1753_);
lean_dec_ref(v_toApplicative_1752_);
v_info_1754_ = lean_ctor_get(v_x_1751_, 0);
lean_inc_ref(v_info_1754_);
v_b_1755_ = lean_ctor_get(v_x_1751_, 1);
lean_inc(v_b_1755_);
lean_dec_ref_known(v_x_1751_, 2);
v_map_1756_ = lean_ctor_get(v_toFunctor_1753_, 0);
lean_inc(v_map_1756_);
lean_dec_ref(v_toFunctor_1753_);
v___f_1757_ = lean_alloc_closure((void*)(l_Lean_IR_Alt_modifyBodyM___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1757_, 0, v_info_1754_);
v___x_1758_ = lean_apply_1(v_f_1750_, v_b_1755_);
v___x_1759_ = lean_apply_4(v_map_1756_, lean_box(0), lean_box(0), v___f_1757_, v___x_1758_);
return v___x_1759_;
}
else
{
lean_object* v_toFunctor_1760_; lean_object* v_b_1761_; lean_object* v_map_1762_; lean_object* v___f_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; 
v_toFunctor_1760_ = lean_ctor_get(v_toApplicative_1752_, 0);
lean_inc_ref(v_toFunctor_1760_);
lean_dec_ref(v_toApplicative_1752_);
v_b_1761_ = lean_ctor_get(v_x_1751_, 0);
lean_inc(v_b_1761_);
lean_dec_ref_known(v_x_1751_, 1);
v_map_1762_ = lean_ctor_get(v_toFunctor_1760_, 0);
lean_inc(v_map_1762_);
lean_dec_ref(v_toFunctor_1760_);
v___f_1763_ = ((lean_object*)(l_Lean_IR_Alt_modifyBodyM___redArg___closed__0));
v___x_1764_ = lean_apply_1(v_f_1750_, v_b_1761_);
v___x_1765_ = lean_apply_4(v_map_1762_, lean_box(0), lean_box(0), v___f_1763_, v___x_1764_);
return v___x_1765_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Alt_isDefault(lean_object* v_x_1766_){
_start:
{
if (lean_obj_tag(v_x_1766_) == 0)
{
uint8_t v___x_1767_; 
v___x_1767_ = 0;
return v___x_1767_;
}
else
{
uint8_t v___x_1768_; 
v___x_1768_ = 1;
return v___x_1768_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_isDefault___boxed(lean_object* v_x_1769_){
_start:
{
uint8_t v_res_1770_; lean_object* v_r_1771_; 
v_res_1770_ = l_Lean_IR_Alt_isDefault(v_x_1769_);
lean_dec_ref(v_x_1769_);
v_r_1771_ = lean_box(v_res_1770_);
return v_r_1771_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_push(lean_object* v_bs_1772_, lean_object* v_b_1773_){
_start:
{
lean_object* v___x_1774_; lean_object* v_b_1775_; lean_object* v___x_1776_; 
v___x_1774_ = lean_box(12);
v_b_1775_ = l_Lean_IR_FnBody_setBody(v_b_1773_, v___x_1774_);
v___x_1776_ = lean_array_push(v_bs_1772_, v_b_1775_);
return v___x_1776_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_flattenAux(lean_object* v_b_1777_, lean_object* v_r_1778_){
_start:
{
lean_object* v___y_1780_; uint8_t v___x_1783_; 
v___x_1783_ = l_Lean_IR_FnBody_isTerminal(v_b_1777_);
if (v___x_1783_ == 0)
{
switch(lean_obj_tag(v_b_1777_))
{
case 0:
{
lean_object* v_b_1784_; 
v_b_1784_ = lean_ctor_get(v_b_1777_, 3);
lean_inc(v_b_1784_);
v___y_1780_ = v_b_1784_;
goto v___jp_1779_;
}
case 1:
{
lean_object* v_b_1785_; 
v_b_1785_ = lean_ctor_get(v_b_1777_, 3);
lean_inc(v_b_1785_);
v___y_1780_ = v_b_1785_;
goto v___jp_1779_;
}
case 2:
{
lean_object* v_b_1786_; 
v_b_1786_ = lean_ctor_get(v_b_1777_, 3);
lean_inc(v_b_1786_);
v___y_1780_ = v_b_1786_;
goto v___jp_1779_;
}
case 4:
{
lean_object* v_b_1787_; 
v_b_1787_ = lean_ctor_get(v_b_1777_, 3);
lean_inc(v_b_1787_);
v___y_1780_ = v_b_1787_;
goto v___jp_1779_;
}
case 5:
{
lean_object* v_b_1788_; 
v_b_1788_ = lean_ctor_get(v_b_1777_, 5);
lean_inc(v_b_1788_);
v___y_1780_ = v_b_1788_;
goto v___jp_1779_;
}
case 3:
{
lean_object* v_b_1789_; 
v_b_1789_ = lean_ctor_get(v_b_1777_, 2);
lean_inc(v_b_1789_);
v___y_1780_ = v_b_1789_;
goto v___jp_1779_;
}
case 6:
{
lean_object* v_b_1790_; 
v_b_1790_ = lean_ctor_get(v_b_1777_, 2);
lean_inc(v_b_1790_);
v___y_1780_ = v_b_1790_;
goto v___jp_1779_;
}
case 7:
{
lean_object* v_b_1791_; 
v_b_1791_ = lean_ctor_get(v_b_1777_, 2);
lean_inc(v_b_1791_);
v___y_1780_ = v_b_1791_;
goto v___jp_1779_;
}
case 8:
{
lean_object* v_b_1792_; 
v_b_1792_ = lean_ctor_get(v_b_1777_, 1);
lean_inc(v_b_1792_);
v___y_1780_ = v_b_1792_;
goto v___jp_1779_;
}
default: 
{
lean_inc(v_b_1777_);
v___y_1780_ = v_b_1777_;
goto v___jp_1779_;
}
}
}
else
{
lean_object* v___x_1793_; 
v___x_1793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1793_, 0, v_r_1778_);
lean_ctor_set(v___x_1793_, 1, v_b_1777_);
return v___x_1793_;
}
v___jp_1779_:
{
lean_object* v___x_1781_; 
v___x_1781_ = l_Lean_IR_push(v_r_1778_, v_b_1777_);
v_b_1777_ = v___y_1780_;
v_r_1778_ = v___x_1781_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_flatten(lean_object* v_b_1796_){
_start:
{
lean_object* v___x_1797_; lean_object* v___x_1798_; 
v___x_1797_ = ((lean_object*)(l_Lean_IR_FnBody_flatten___closed__0));
v___x_1798_ = l_Lean_IR_flattenAux(v_b_1796_, v___x_1797_);
return v___x_1798_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_reshapeAux_spec__0(lean_object* v___x_1799_, lean_object* v_msg_1800_){
_start:
{
lean_object* v___x_1801_; 
v___x_1801_ = lean_panic_fn_borrowed(v___x_1799_, v_msg_1800_);
return v___x_1801_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_reshapeAux_spec__0___boxed(lean_object* v___x_1802_, lean_object* v_msg_1803_){
_start:
{
lean_object* v_res_1804_; 
v_res_1804_ = l_panic___at___00Lean_IR_reshapeAux_spec__0(v___x_1802_, v_msg_1803_);
lean_dec_ref(v___x_1802_);
return v_res_1804_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_reshapeAux(lean_object* v_a_1809_, lean_object* v_i_1810_, lean_object* v_b_1811_){
_start:
{
lean_object* v___x_1812_; uint8_t v___x_1813_; 
v___x_1812_ = lean_unsigned_to_nat(0u);
v___x_1813_ = lean_nat_dec_eq(v_i_1810_, v___x_1812_);
if (v___x_1813_ == 0)
{
lean_object* v___x_1814_; lean_object* v_i_1815_; lean_object* v_fst_1817_; lean_object* v_snd_1818_; lean_object* v___x_1821_; lean_object* v___x_1822_; uint8_t v___x_1823_; 
v___x_1814_ = lean_unsigned_to_nat(1u);
v_i_1815_ = lean_nat_sub(v_i_1810_, v___x_1814_);
lean_dec(v_i_1810_);
v___x_1821_ = ((lean_object*)(l_Lean_IR_instInhabitedFnBody_default__1));
v___x_1822_ = lean_array_get_size(v_a_1809_);
v___x_1823_ = lean_nat_dec_lt(v_i_1815_, v___x_1822_);
if (v___x_1823_ == 0)
{
lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v_fst_1836_; lean_object* v_snd_1837_; 
v___x_1824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1824_, 0, v___x_1821_);
lean_ctor_set(v___x_1824_, 1, v_a_1809_);
v___x_1825_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__0));
v___x_1826_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__1));
v___x_1827_ = lean_unsigned_to_nat(463u);
v___x_1828_ = lean_unsigned_to_nat(4u);
v___x_1829_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__2));
v___x_1830_ = l_Nat_reprFast(v_i_1815_);
v___x_1831_ = lean_string_append(v___x_1829_, v___x_1830_);
lean_dec_ref(v___x_1830_);
v___x_1832_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__3));
v___x_1833_ = lean_string_append(v___x_1831_, v___x_1832_);
v___x_1834_ = l_mkPanicMessageWithDecl(v___x_1825_, v___x_1826_, v___x_1827_, v___x_1828_, v___x_1833_);
lean_dec_ref(v___x_1833_);
v___x_1835_ = lean_panic_fn_borrowed(v___x_1824_, v___x_1834_);
lean_dec_ref_known(v___x_1824_, 2);
v_fst_1836_ = lean_ctor_get(v___x_1835_, 0);
lean_inc(v_fst_1836_);
v_snd_1837_ = lean_ctor_get(v___x_1835_, 1);
lean_inc(v_snd_1837_);
lean_dec(v___x_1835_);
v_fst_1817_ = v_fst_1836_;
v_snd_1818_ = v_snd_1837_;
goto v___jp_1816_;
}
else
{
lean_object* v_e_1838_; lean_object* v_xs_x27_1839_; 
v_e_1838_ = lean_array_fget(v_a_1809_, v_i_1815_);
v_xs_x27_1839_ = lean_array_fset(v_a_1809_, v_i_1815_, v___x_1821_);
v_fst_1817_ = v_e_1838_;
v_snd_1818_ = v_xs_x27_1839_;
goto v___jp_1816_;
}
v___jp_1816_:
{
lean_object* v_b_1819_; 
v_b_1819_ = l_Lean_IR_FnBody_setBody(v_fst_1817_, v_b_1811_);
v_a_1809_ = v_snd_1818_;
v_i_1810_ = v_i_1815_;
v_b_1811_ = v_b_1819_;
goto _start;
}
}
else
{
lean_dec(v_i_1810_);
lean_dec_ref(v_a_1809_);
return v_b_1811_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_reshape(lean_object* v_bs_1840_, lean_object* v_term_1841_){
_start:
{
lean_object* v___x_1842_; lean_object* v___x_1843_; 
v___x_1842_ = lean_array_get_size(v_bs_1840_);
v___x_1843_ = l_Lean_IR_reshapeAux(v_bs_1840_, v___x_1842_, v_term_1841_);
return v___x_1843_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPs___lam__0(lean_object* v_f_1844_, lean_object* v_x_1845_){
_start:
{
if (lean_obj_tag(v_x_1845_) == 1)
{
lean_object* v_j_1846_; lean_object* v_xs_1847_; lean_object* v_v_1848_; lean_object* v_b_1849_; lean_object* v___x_1851_; uint8_t v_isShared_1852_; uint8_t v_isSharedCheck_1857_; 
v_j_1846_ = lean_ctor_get(v_x_1845_, 0);
v_xs_1847_ = lean_ctor_get(v_x_1845_, 1);
v_v_1848_ = lean_ctor_get(v_x_1845_, 2);
v_b_1849_ = lean_ctor_get(v_x_1845_, 3);
v_isSharedCheck_1857_ = !lean_is_exclusive(v_x_1845_);
if (v_isSharedCheck_1857_ == 0)
{
v___x_1851_ = v_x_1845_;
v_isShared_1852_ = v_isSharedCheck_1857_;
goto v_resetjp_1850_;
}
else
{
lean_inc(v_b_1849_);
lean_inc(v_v_1848_);
lean_inc(v_xs_1847_);
lean_inc(v_j_1846_);
lean_dec(v_x_1845_);
v___x_1851_ = lean_box(0);
v_isShared_1852_ = v_isSharedCheck_1857_;
goto v_resetjp_1850_;
}
v_resetjp_1850_:
{
lean_object* v___x_1853_; lean_object* v___x_1855_; 
v___x_1853_ = lean_apply_1(v_f_1844_, v_v_1848_);
if (v_isShared_1852_ == 0)
{
lean_ctor_set(v___x_1851_, 2, v___x_1853_);
v___x_1855_ = v___x_1851_;
goto v_reusejp_1854_;
}
else
{
lean_object* v_reuseFailAlloc_1856_; 
v_reuseFailAlloc_1856_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1856_, 0, v_j_1846_);
lean_ctor_set(v_reuseFailAlloc_1856_, 1, v_xs_1847_);
lean_ctor_set(v_reuseFailAlloc_1856_, 2, v___x_1853_);
lean_ctor_set(v_reuseFailAlloc_1856_, 3, v_b_1849_);
v___x_1855_ = v_reuseFailAlloc_1856_;
goto v_reusejp_1854_;
}
v_reusejp_1854_:
{
return v___x_1855_;
}
}
}
else
{
lean_dec_ref(v_f_1844_);
return v_x_1845_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPs(lean_object* v_bs_1877_, lean_object* v_f_1878_){
_start:
{
lean_object* v___f_1879_; lean_object* v___x_1880_; size_t v_sz_1881_; size_t v___x_1882_; lean_object* v___x_1883_; 
v___f_1879_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPs___lam__0), 2, 1);
lean_closure_set(v___f_1879_, 0, v_f_1878_);
v___x_1880_ = ((lean_object*)(l_Lean_IR_modifyJPs___closed__9));
v_sz_1881_ = lean_array_size(v_bs_1877_);
v___x_1882_ = ((size_t)0ULL);
v___x_1883_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1880_, v___f_1879_, v_sz_1881_, v___x_1882_, v_bs_1877_);
return v___x_1883_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg___lam__0(lean_object* v_j_1884_, lean_object* v_xs_1885_, lean_object* v_b_1886_, lean_object* v_toPure_1887_, lean_object* v_____do__lift_1888_){
_start:
{
lean_object* v___x_1889_; lean_object* v___x_1890_; 
v___x_1889_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1889_, 0, v_j_1884_);
lean_ctor_set(v___x_1889_, 1, v_xs_1885_);
lean_ctor_set(v___x_1889_, 2, v_____do__lift_1888_);
lean_ctor_set(v___x_1889_, 3, v_b_1886_);
v___x_1890_ = lean_apply_2(v_toPure_1887_, lean_box(0), v___x_1889_);
return v___x_1890_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg___lam__1(lean_object* v_toPure_1891_, lean_object* v_f_1892_, lean_object* v_toBind_1893_, lean_object* v_b_1894_){
_start:
{
if (lean_obj_tag(v_b_1894_) == 1)
{
lean_object* v_j_1895_; lean_object* v_xs_1896_; lean_object* v_v_1897_; lean_object* v_b_1898_; lean_object* v___f_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; 
v_j_1895_ = lean_ctor_get(v_b_1894_, 0);
lean_inc(v_j_1895_);
v_xs_1896_ = lean_ctor_get(v_b_1894_, 1);
lean_inc_ref(v_xs_1896_);
v_v_1897_ = lean_ctor_get(v_b_1894_, 2);
lean_inc(v_v_1897_);
v_b_1898_ = lean_ctor_get(v_b_1894_, 3);
lean_inc(v_b_1898_);
lean_dec_ref_known(v_b_1894_, 4);
v___f_1899_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPsM___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1899_, 0, v_j_1895_);
lean_closure_set(v___f_1899_, 1, v_xs_1896_);
lean_closure_set(v___f_1899_, 2, v_b_1898_);
lean_closure_set(v___f_1899_, 3, v_toPure_1891_);
v___x_1900_ = lean_apply_1(v_f_1892_, v_v_1897_);
v___x_1901_ = lean_apply_4(v_toBind_1893_, lean_box(0), lean_box(0), v___x_1900_, v___f_1899_);
return v___x_1901_;
}
else
{
lean_object* v___x_1902_; 
lean_dec(v_toBind_1893_);
lean_dec(v_f_1892_);
v___x_1902_ = lean_apply_2(v_toPure_1891_, lean_box(0), v_b_1894_);
return v___x_1902_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg(lean_object* v_inst_1903_, lean_object* v_bs_1904_, lean_object* v_f_1905_){
_start:
{
lean_object* v_toApplicative_1906_; lean_object* v_toBind_1907_; lean_object* v_toPure_1908_; lean_object* v___f_1909_; size_t v_sz_1910_; size_t v___x_1911_; lean_object* v___x_1912_; 
v_toApplicative_1906_ = lean_ctor_get(v_inst_1903_, 0);
v_toBind_1907_ = lean_ctor_get(v_inst_1903_, 1);
v_toPure_1908_ = lean_ctor_get(v_toApplicative_1906_, 1);
lean_inc(v_toBind_1907_);
lean_inc(v_toPure_1908_);
v___f_1909_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPsM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1909_, 0, v_toPure_1908_);
lean_closure_set(v___f_1909_, 1, v_f_1905_);
lean_closure_set(v___f_1909_, 2, v_toBind_1907_);
v_sz_1910_ = lean_array_size(v_bs_1904_);
v___x_1911_ = ((size_t)0ULL);
v___x_1912_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1903_, v___f_1909_, v_sz_1910_, v___x_1911_, v_bs_1904_);
return v___x_1912_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM(lean_object* v_m_1913_, lean_object* v_inst_1914_, lean_object* v_bs_1915_, lean_object* v_f_1916_){
_start:
{
lean_object* v_toApplicative_1917_; lean_object* v_toBind_1918_; lean_object* v_toPure_1919_; lean_object* v___f_1920_; size_t v_sz_1921_; size_t v___x_1922_; lean_object* v___x_1923_; 
v_toApplicative_1917_ = lean_ctor_get(v_inst_1914_, 0);
v_toBind_1918_ = lean_ctor_get(v_inst_1914_, 1);
v_toPure_1919_ = lean_ctor_get(v_toApplicative_1917_, 1);
lean_inc(v_toBind_1918_);
lean_inc(v_toPure_1919_);
v___f_1920_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPsM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1920_, 0, v_toPure_1919_);
lean_closure_set(v___f_1920_, 1, v_f_1916_);
lean_closure_set(v___f_1920_, 2, v_toBind_1918_);
v_sz_1921_ = lean_array_size(v_bs_1915_);
v___x_1922_ = ((size_t)0ULL);
v___x_1923_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1914_, v___f_1920_, v_sz_1921_, v___x_1922_, v_bs_1915_);
return v___x_1923_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorIdx___impl(lean_object* v_x_1924_){
_start:
{
lean_object* v___x_1925_; 
v___x_1925_ = lean_obj_tag_nat(v_x_1924_);
return v___x_1925_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorIdx___impl___boxed(lean_object* v_x_1926_){
_start:
{
lean_object* v_res_1927_; 
v_res_1927_ = l_Lean_IR_Decl_ctorIdx___impl(v_x_1926_);
lean_dec_ref(v_x_1926_);
return v_res_1927_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim___redArg(lean_object* v_t_1928_, lean_object* v_k_1929_){
_start:
{
if (lean_obj_tag(v_t_1928_) == 0)
{
lean_object* v_f_1930_; lean_object* v_xs_1931_; lean_object* v_type_1932_; lean_object* v_body_1933_; lean_object* v_info_1934_; lean_object* v___x_1935_; 
v_f_1930_ = lean_ctor_get(v_t_1928_, 0);
lean_inc(v_f_1930_);
v_xs_1931_ = lean_ctor_get(v_t_1928_, 1);
lean_inc_ref(v_xs_1931_);
v_type_1932_ = lean_ctor_get(v_t_1928_, 2);
lean_inc(v_type_1932_);
v_body_1933_ = lean_ctor_get(v_t_1928_, 3);
lean_inc(v_body_1933_);
v_info_1934_ = lean_ctor_get(v_t_1928_, 4);
lean_inc_ref(v_info_1934_);
lean_dec_ref_known(v_t_1928_, 5);
v___x_1935_ = lean_apply_5(v_k_1929_, v_f_1930_, v_xs_1931_, v_type_1932_, v_body_1933_, v_info_1934_);
return v___x_1935_;
}
else
{
lean_object* v_f_1936_; lean_object* v_xs_1937_; lean_object* v_type_1938_; lean_object* v_ext_1939_; lean_object* v___x_1940_; 
v_f_1936_ = lean_ctor_get(v_t_1928_, 0);
lean_inc(v_f_1936_);
v_xs_1937_ = lean_ctor_get(v_t_1928_, 1);
lean_inc_ref(v_xs_1937_);
v_type_1938_ = lean_ctor_get(v_t_1928_, 2);
lean_inc(v_type_1938_);
v_ext_1939_ = lean_ctor_get(v_t_1928_, 3);
lean_inc(v_ext_1939_);
lean_dec_ref_known(v_t_1928_, 4);
v___x_1940_ = lean_apply_4(v_k_1929_, v_f_1936_, v_xs_1937_, v_type_1938_, v_ext_1939_);
return v___x_1940_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim(lean_object* v_motive_1941_, lean_object* v_ctorIdx_1942_, lean_object* v_t_1943_, lean_object* v_h_1944_, lean_object* v_k_1945_){
_start:
{
lean_object* v___x_1946_; 
v___x_1946_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1943_, v_k_1945_);
return v___x_1946_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim___boxed(lean_object* v_motive_1947_, lean_object* v_ctorIdx_1948_, lean_object* v_t_1949_, lean_object* v_h_1950_, lean_object* v_k_1951_){
_start:
{
lean_object* v_res_1952_; 
v_res_1952_ = l_Lean_IR_Decl_ctorElim(v_motive_1947_, v_ctorIdx_1948_, v_t_1949_, v_h_1950_, v_k_1951_);
lean_dec(v_ctorIdx_1948_);
return v_res_1952_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_fdecl_elim___redArg(lean_object* v_t_1953_, lean_object* v_fdecl_1954_){
_start:
{
lean_object* v___x_1955_; 
v___x_1955_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1953_, v_fdecl_1954_);
return v___x_1955_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_fdecl_elim(lean_object* v_motive_1956_, lean_object* v_t_1957_, lean_object* v_h_1958_, lean_object* v_fdecl_1959_){
_start:
{
lean_object* v___x_1960_; 
v___x_1960_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1957_, v_fdecl_1959_);
return v___x_1960_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_extern_elim___redArg(lean_object* v_t_1961_, lean_object* v_extern_1962_){
_start:
{
lean_object* v___x_1963_; 
v___x_1963_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1961_, v_extern_1962_);
return v___x_1963_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_extern_elim(lean_object* v_motive_1964_, lean_object* v_t_1965_, lean_object* v_h_1966_, lean_object* v_extern_1967_){
_start:
{
lean_object* v___x_1968_; 
v___x_1968_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1965_, v_extern_1967_);
return v___x_1968_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_name(lean_object* v_x_1978_){
_start:
{
lean_object* v_f_1979_; 
v_f_1979_ = lean_ctor_get(v_x_1978_, 0);
lean_inc(v_f_1979_);
return v_f_1979_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_name___boxed(lean_object* v_x_1980_){
_start:
{
lean_object* v_res_1981_; 
v_res_1981_ = l_Lean_IR_Decl_name(v_x_1980_);
lean_dec_ref(v_x_1980_);
return v_res_1981_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_params(lean_object* v_x_1982_){
_start:
{
lean_object* v_xs_1983_; 
v_xs_1983_ = lean_ctor_get(v_x_1982_, 1);
lean_inc_ref(v_xs_1983_);
return v_xs_1983_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_params___boxed(lean_object* v_x_1984_){
_start:
{
lean_object* v_res_1985_; 
v_res_1985_ = l_Lean_IR_Decl_params(v_x_1984_);
lean_dec_ref(v_x_1984_);
return v_res_1985_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_resultType(lean_object* v_x_1986_){
_start:
{
lean_object* v_type_1987_; 
v_type_1987_ = lean_ctor_get(v_x_1986_, 2);
lean_inc(v_type_1987_);
return v_type_1987_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_resultType___boxed(lean_object* v_x_1988_){
_start:
{
lean_object* v_res_1989_; 
v_res_1989_ = l_Lean_IR_Decl_resultType(v_x_1988_);
lean_dec_ref(v_x_1988_);
return v_res_1989_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Decl_isExtern(lean_object* v_x_1990_){
_start:
{
if (lean_obj_tag(v_x_1990_) == 1)
{
uint8_t v___x_1991_; 
v___x_1991_ = 1;
return v___x_1991_;
}
else
{
uint8_t v___x_1992_; 
v___x_1992_ = 0;
return v___x_1992_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_isExtern___boxed(lean_object* v_x_1993_){
_start:
{
uint8_t v_res_1994_; lean_object* v_r_1995_; 
v_res_1994_ = l_Lean_IR_Decl_isExtern(v_x_1993_);
lean_dec_ref(v_x_1993_);
v_r_1995_ = lean_box(v_res_1994_);
return v_r_1995_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_getInfo(lean_object* v_x_1999_){
_start:
{
if (lean_obj_tag(v_x_1999_) == 0)
{
lean_object* v_info_2000_; 
v_info_2000_ = lean_ctor_get(v_x_1999_, 4);
lean_inc_ref(v_info_2000_);
return v_info_2000_;
}
else
{
lean_object* v___x_2001_; 
v___x_2001_ = ((lean_object*)(l_Lean_IR_Decl_getInfo___closed__0));
return v___x_2001_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_getInfo___boxed(lean_object* v_x_2002_){
_start:
{
lean_object* v_res_2003_; 
v_res_2003_ = l_Lean_IR_Decl_getInfo(v_x_2002_);
lean_dec_ref(v_x_2002_);
return v_res_2003_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_Decl_updateBody_x21_spec__0(lean_object* v_msg_2004_){
_start:
{
lean_object* v___x_2005_; lean_object* v___x_2006_; 
v___x_2005_ = ((lean_object*)(l_Lean_IR_instInhabitedDecl_default));
v___x_2006_ = lean_panic_fn_borrowed(v___x_2005_, v_msg_2004_);
return v___x_2006_;
}
}
static lean_object* _init_l_Lean_IR_Decl_updateBody_x21___closed__3(void){
_start:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; 
v___x_2010_ = ((lean_object*)(l_Lean_IR_Decl_updateBody_x21___closed__2));
v___x_2011_ = lean_unsigned_to_nat(9u);
v___x_2012_ = lean_unsigned_to_nat(385u);
v___x_2013_ = ((lean_object*)(l_Lean_IR_Decl_updateBody_x21___closed__1));
v___x_2014_ = ((lean_object*)(l_Lean_IR_Decl_updateBody_x21___closed__0));
v___x_2015_ = l_mkPanicMessageWithDecl(v___x_2014_, v___x_2013_, v___x_2012_, v___x_2011_, v___x_2010_);
return v___x_2015_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_updateBody_x21(lean_object* v_d_2016_, lean_object* v_bNew_2017_){
_start:
{
if (lean_obj_tag(v_d_2016_) == 0)
{
lean_object* v_f_2018_; lean_object* v_xs_2019_; lean_object* v_type_2020_; lean_object* v_info_2021_; lean_object* v___x_2023_; uint8_t v_isShared_2024_; uint8_t v_isSharedCheck_2028_; 
v_f_2018_ = lean_ctor_get(v_d_2016_, 0);
v_xs_2019_ = lean_ctor_get(v_d_2016_, 1);
v_type_2020_ = lean_ctor_get(v_d_2016_, 2);
v_info_2021_ = lean_ctor_get(v_d_2016_, 4);
v_isSharedCheck_2028_ = !lean_is_exclusive(v_d_2016_);
if (v_isSharedCheck_2028_ == 0)
{
lean_object* v_unused_2029_; 
v_unused_2029_ = lean_ctor_get(v_d_2016_, 3);
lean_dec(v_unused_2029_);
v___x_2023_ = v_d_2016_;
v_isShared_2024_ = v_isSharedCheck_2028_;
goto v_resetjp_2022_;
}
else
{
lean_inc(v_info_2021_);
lean_inc(v_type_2020_);
lean_inc(v_xs_2019_);
lean_inc(v_f_2018_);
lean_dec(v_d_2016_);
v___x_2023_ = lean_box(0);
v_isShared_2024_ = v_isSharedCheck_2028_;
goto v_resetjp_2022_;
}
v_resetjp_2022_:
{
lean_object* v___x_2026_; 
if (v_isShared_2024_ == 0)
{
lean_ctor_set(v___x_2023_, 3, v_bNew_2017_);
v___x_2026_ = v___x_2023_;
goto v_reusejp_2025_;
}
else
{
lean_object* v_reuseFailAlloc_2027_; 
v_reuseFailAlloc_2027_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2027_, 0, v_f_2018_);
lean_ctor_set(v_reuseFailAlloc_2027_, 1, v_xs_2019_);
lean_ctor_set(v_reuseFailAlloc_2027_, 2, v_type_2020_);
lean_ctor_set(v_reuseFailAlloc_2027_, 3, v_bNew_2017_);
lean_ctor_set(v_reuseFailAlloc_2027_, 4, v_info_2021_);
v___x_2026_ = v_reuseFailAlloc_2027_;
goto v_reusejp_2025_;
}
v_reusejp_2025_:
{
return v___x_2026_;
}
}
}
else
{
lean_object* v___x_2030_; lean_object* v___x_2031_; 
lean_dec(v_bNew_2017_);
lean_dec_ref(v_d_2016_);
v___x_2030_ = lean_obj_once(&l_Lean_IR_Decl_updateBody_x21___closed__3, &l_Lean_IR_Decl_updateBody_x21___closed__3_once, _init_l_Lean_IR_Decl_updateBody_x21___closed__3);
v___x_2031_ = l_panic___at___00Lean_IR_Decl_updateBody_x21_spec__0(v___x_2030_);
return v___x_2031_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkDummyExternDecl(lean_object* v_f_2032_, lean_object* v_xs_2033_, lean_object* v_ty_2034_){
_start:
{
lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; 
v___x_2035_ = lean_box(12);
v___x_2036_ = ((lean_object*)(l_Lean_IR_Decl_getInfo___closed__0));
v___x_2037_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2037_, 0, v_f_2032_);
lean_ctor_set(v___x_2037_, 1, v_xs_2033_);
lean_ctor_set(v___x_2037_, 2, v_ty_2034_);
lean_ctor_set(v___x_2037_, 3, v___x_2035_);
lean_ctor_set(v___x_2037_, 4, v___x_2036_);
return v___x_2037_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(lean_object* v_k_2038_, lean_object* v_v_2039_, lean_object* v_t_2040_){
_start:
{
if (lean_obj_tag(v_t_2040_) == 0)
{
lean_object* v_size_2041_; lean_object* v_k_2042_; lean_object* v_v_2043_; lean_object* v_l_2044_; lean_object* v_r_2045_; lean_object* v___x_2047_; uint8_t v_isShared_2048_; uint8_t v_isSharedCheck_2326_; 
v_size_2041_ = lean_ctor_get(v_t_2040_, 0);
v_k_2042_ = lean_ctor_get(v_t_2040_, 1);
v_v_2043_ = lean_ctor_get(v_t_2040_, 2);
v_l_2044_ = lean_ctor_get(v_t_2040_, 3);
v_r_2045_ = lean_ctor_get(v_t_2040_, 4);
v_isSharedCheck_2326_ = !lean_is_exclusive(v_t_2040_);
if (v_isSharedCheck_2326_ == 0)
{
v___x_2047_ = v_t_2040_;
v_isShared_2048_ = v_isSharedCheck_2326_;
goto v_resetjp_2046_;
}
else
{
lean_inc(v_r_2045_);
lean_inc(v_l_2044_);
lean_inc(v_v_2043_);
lean_inc(v_k_2042_);
lean_inc(v_size_2041_);
lean_dec(v_t_2040_);
v___x_2047_ = lean_box(0);
v_isShared_2048_ = v_isSharedCheck_2326_;
goto v_resetjp_2046_;
}
v_resetjp_2046_:
{
uint8_t v___x_2049_; 
v___x_2049_ = lean_nat_dec_lt(v_k_2038_, v_k_2042_);
if (v___x_2049_ == 0)
{
uint8_t v___x_2050_; 
v___x_2050_ = lean_nat_dec_eq(v_k_2038_, v_k_2042_);
if (v___x_2050_ == 0)
{
lean_object* v_impl_2051_; lean_object* v___x_2052_; 
lean_dec(v_size_2041_);
v_impl_2051_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_k_2038_, v_v_2039_, v_r_2045_);
v___x_2052_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_2044_) == 0)
{
lean_object* v_size_2053_; lean_object* v_size_2054_; lean_object* v_k_2055_; lean_object* v_v_2056_; lean_object* v_l_2057_; lean_object* v_r_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; uint8_t v___x_2061_; 
v_size_2053_ = lean_ctor_get(v_l_2044_, 0);
v_size_2054_ = lean_ctor_get(v_impl_2051_, 0);
v_k_2055_ = lean_ctor_get(v_impl_2051_, 1);
v_v_2056_ = lean_ctor_get(v_impl_2051_, 2);
v_l_2057_ = lean_ctor_get(v_impl_2051_, 3);
lean_inc(v_l_2057_);
v_r_2058_ = lean_ctor_get(v_impl_2051_, 4);
v___x_2059_ = lean_unsigned_to_nat(3u);
v___x_2060_ = lean_nat_mul(v___x_2059_, v_size_2053_);
v___x_2061_ = lean_nat_dec_lt(v___x_2060_, v_size_2054_);
lean_dec(v___x_2060_);
if (v___x_2061_ == 0)
{
lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2065_; 
lean_dec(v_l_2057_);
v___x_2062_ = lean_nat_add(v___x_2052_, v_size_2053_);
v___x_2063_ = lean_nat_add(v___x_2062_, v_size_2054_);
lean_dec(v___x_2062_);
if (v_isShared_2048_ == 0)
{
lean_ctor_set(v___x_2047_, 4, v_impl_2051_);
lean_ctor_set(v___x_2047_, 0, v___x_2063_);
v___x_2065_ = v___x_2047_;
goto v_reusejp_2064_;
}
else
{
lean_object* v_reuseFailAlloc_2066_; 
v_reuseFailAlloc_2066_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2066_, 0, v___x_2063_);
lean_ctor_set(v_reuseFailAlloc_2066_, 1, v_k_2042_);
lean_ctor_set(v_reuseFailAlloc_2066_, 2, v_v_2043_);
lean_ctor_set(v_reuseFailAlloc_2066_, 3, v_l_2044_);
lean_ctor_set(v_reuseFailAlloc_2066_, 4, v_impl_2051_);
v___x_2065_ = v_reuseFailAlloc_2066_;
goto v_reusejp_2064_;
}
v_reusejp_2064_:
{
return v___x_2065_;
}
}
else
{
lean_object* v___x_2068_; uint8_t v_isShared_2069_; uint8_t v_isSharedCheck_2130_; 
lean_inc(v_r_2058_);
lean_inc(v_v_2056_);
lean_inc(v_k_2055_);
lean_inc(v_size_2054_);
v_isSharedCheck_2130_ = !lean_is_exclusive(v_impl_2051_);
if (v_isSharedCheck_2130_ == 0)
{
lean_object* v_unused_2131_; lean_object* v_unused_2132_; lean_object* v_unused_2133_; lean_object* v_unused_2134_; lean_object* v_unused_2135_; 
v_unused_2131_ = lean_ctor_get(v_impl_2051_, 4);
lean_dec(v_unused_2131_);
v_unused_2132_ = lean_ctor_get(v_impl_2051_, 3);
lean_dec(v_unused_2132_);
v_unused_2133_ = lean_ctor_get(v_impl_2051_, 2);
lean_dec(v_unused_2133_);
v_unused_2134_ = lean_ctor_get(v_impl_2051_, 1);
lean_dec(v_unused_2134_);
v_unused_2135_ = lean_ctor_get(v_impl_2051_, 0);
lean_dec(v_unused_2135_);
v___x_2068_ = v_impl_2051_;
v_isShared_2069_ = v_isSharedCheck_2130_;
goto v_resetjp_2067_;
}
else
{
lean_dec(v_impl_2051_);
v___x_2068_ = lean_box(0);
v_isShared_2069_ = v_isSharedCheck_2130_;
goto v_resetjp_2067_;
}
v_resetjp_2067_:
{
lean_object* v_size_2070_; lean_object* v_k_2071_; lean_object* v_v_2072_; lean_object* v_l_2073_; lean_object* v_r_2074_; lean_object* v_size_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; uint8_t v___x_2078_; 
v_size_2070_ = lean_ctor_get(v_l_2057_, 0);
v_k_2071_ = lean_ctor_get(v_l_2057_, 1);
v_v_2072_ = lean_ctor_get(v_l_2057_, 2);
v_l_2073_ = lean_ctor_get(v_l_2057_, 3);
v_r_2074_ = lean_ctor_get(v_l_2057_, 4);
v_size_2075_ = lean_ctor_get(v_r_2058_, 0);
v___x_2076_ = lean_unsigned_to_nat(2u);
v___x_2077_ = lean_nat_mul(v___x_2076_, v_size_2075_);
v___x_2078_ = lean_nat_dec_lt(v_size_2070_, v___x_2077_);
lean_dec(v___x_2077_);
if (v___x_2078_ == 0)
{
lean_object* v___x_2080_; uint8_t v_isShared_2081_; uint8_t v_isSharedCheck_2106_; 
lean_inc(v_r_2074_);
lean_inc(v_l_2073_);
lean_inc(v_v_2072_);
lean_inc(v_k_2071_);
v_isSharedCheck_2106_ = !lean_is_exclusive(v_l_2057_);
if (v_isSharedCheck_2106_ == 0)
{
lean_object* v_unused_2107_; lean_object* v_unused_2108_; lean_object* v_unused_2109_; lean_object* v_unused_2110_; lean_object* v_unused_2111_; 
v_unused_2107_ = lean_ctor_get(v_l_2057_, 4);
lean_dec(v_unused_2107_);
v_unused_2108_ = lean_ctor_get(v_l_2057_, 3);
lean_dec(v_unused_2108_);
v_unused_2109_ = lean_ctor_get(v_l_2057_, 2);
lean_dec(v_unused_2109_);
v_unused_2110_ = lean_ctor_get(v_l_2057_, 1);
lean_dec(v_unused_2110_);
v_unused_2111_ = lean_ctor_get(v_l_2057_, 0);
lean_dec(v_unused_2111_);
v___x_2080_ = v_l_2057_;
v_isShared_2081_ = v_isSharedCheck_2106_;
goto v_resetjp_2079_;
}
else
{
lean_dec(v_l_2057_);
v___x_2080_ = lean_box(0);
v_isShared_2081_ = v_isSharedCheck_2106_;
goto v_resetjp_2079_;
}
v_resetjp_2079_:
{
lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___y_2085_; lean_object* v___y_2086_; lean_object* v___y_2087_; lean_object* v___y_2096_; 
v___x_2082_ = lean_nat_add(v___x_2052_, v_size_2053_);
v___x_2083_ = lean_nat_add(v___x_2082_, v_size_2054_);
lean_dec(v_size_2054_);
if (lean_obj_tag(v_l_2073_) == 0)
{
lean_object* v_size_2104_; 
v_size_2104_ = lean_ctor_get(v_l_2073_, 0);
lean_inc(v_size_2104_);
v___y_2096_ = v_size_2104_;
goto v___jp_2095_;
}
else
{
lean_object* v___x_2105_; 
v___x_2105_ = lean_unsigned_to_nat(0u);
v___y_2096_ = v___x_2105_;
goto v___jp_2095_;
}
v___jp_2084_:
{
lean_object* v___x_2088_; lean_object* v___x_2090_; 
v___x_2088_ = lean_nat_add(v___y_2085_, v___y_2087_);
lean_dec(v___y_2087_);
lean_dec(v___y_2085_);
if (v_isShared_2081_ == 0)
{
lean_ctor_set(v___x_2080_, 4, v_r_2058_);
lean_ctor_set(v___x_2080_, 3, v_r_2074_);
lean_ctor_set(v___x_2080_, 2, v_v_2056_);
lean_ctor_set(v___x_2080_, 1, v_k_2055_);
lean_ctor_set(v___x_2080_, 0, v___x_2088_);
v___x_2090_ = v___x_2080_;
goto v_reusejp_2089_;
}
else
{
lean_object* v_reuseFailAlloc_2094_; 
v_reuseFailAlloc_2094_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2094_, 0, v___x_2088_);
lean_ctor_set(v_reuseFailAlloc_2094_, 1, v_k_2055_);
lean_ctor_set(v_reuseFailAlloc_2094_, 2, v_v_2056_);
lean_ctor_set(v_reuseFailAlloc_2094_, 3, v_r_2074_);
lean_ctor_set(v_reuseFailAlloc_2094_, 4, v_r_2058_);
v___x_2090_ = v_reuseFailAlloc_2094_;
goto v_reusejp_2089_;
}
v_reusejp_2089_:
{
lean_object* v___x_2092_; 
if (v_isShared_2069_ == 0)
{
lean_ctor_set(v___x_2068_, 4, v___x_2090_);
lean_ctor_set(v___x_2068_, 3, v___y_2086_);
lean_ctor_set(v___x_2068_, 2, v_v_2072_);
lean_ctor_set(v___x_2068_, 1, v_k_2071_);
lean_ctor_set(v___x_2068_, 0, v___x_2083_);
v___x_2092_ = v___x_2068_;
goto v_reusejp_2091_;
}
else
{
lean_object* v_reuseFailAlloc_2093_; 
v_reuseFailAlloc_2093_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2093_, 0, v___x_2083_);
lean_ctor_set(v_reuseFailAlloc_2093_, 1, v_k_2071_);
lean_ctor_set(v_reuseFailAlloc_2093_, 2, v_v_2072_);
lean_ctor_set(v_reuseFailAlloc_2093_, 3, v___y_2086_);
lean_ctor_set(v_reuseFailAlloc_2093_, 4, v___x_2090_);
v___x_2092_ = v_reuseFailAlloc_2093_;
goto v_reusejp_2091_;
}
v_reusejp_2091_:
{
return v___x_2092_;
}
}
}
v___jp_2095_:
{
lean_object* v___x_2097_; lean_object* v___x_2099_; 
v___x_2097_ = lean_nat_add(v___x_2082_, v___y_2096_);
lean_dec(v___y_2096_);
lean_dec(v___x_2082_);
if (v_isShared_2048_ == 0)
{
lean_ctor_set(v___x_2047_, 4, v_l_2073_);
lean_ctor_set(v___x_2047_, 0, v___x_2097_);
v___x_2099_ = v___x_2047_;
goto v_reusejp_2098_;
}
else
{
lean_object* v_reuseFailAlloc_2103_; 
v_reuseFailAlloc_2103_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2103_, 0, v___x_2097_);
lean_ctor_set(v_reuseFailAlloc_2103_, 1, v_k_2042_);
lean_ctor_set(v_reuseFailAlloc_2103_, 2, v_v_2043_);
lean_ctor_set(v_reuseFailAlloc_2103_, 3, v_l_2044_);
lean_ctor_set(v_reuseFailAlloc_2103_, 4, v_l_2073_);
v___x_2099_ = v_reuseFailAlloc_2103_;
goto v_reusejp_2098_;
}
v_reusejp_2098_:
{
lean_object* v___x_2100_; 
v___x_2100_ = lean_nat_add(v___x_2052_, v_size_2075_);
if (lean_obj_tag(v_r_2074_) == 0)
{
lean_object* v_size_2101_; 
v_size_2101_ = lean_ctor_get(v_r_2074_, 0);
lean_inc(v_size_2101_);
v___y_2085_ = v___x_2100_;
v___y_2086_ = v___x_2099_;
v___y_2087_ = v_size_2101_;
goto v___jp_2084_;
}
else
{
lean_object* v___x_2102_; 
v___x_2102_ = lean_unsigned_to_nat(0u);
v___y_2085_ = v___x_2100_;
v___y_2086_ = v___x_2099_;
v___y_2087_ = v___x_2102_;
goto v___jp_2084_;
}
}
}
}
}
else
{
lean_object* v___x_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2116_; 
lean_del_object(v___x_2047_);
v___x_2112_ = lean_nat_add(v___x_2052_, v_size_2053_);
v___x_2113_ = lean_nat_add(v___x_2112_, v_size_2054_);
lean_dec(v_size_2054_);
v___x_2114_ = lean_nat_add(v___x_2112_, v_size_2070_);
lean_dec(v___x_2112_);
lean_inc_ref(v_l_2044_);
if (v_isShared_2069_ == 0)
{
lean_ctor_set(v___x_2068_, 4, v_l_2057_);
lean_ctor_set(v___x_2068_, 3, v_l_2044_);
lean_ctor_set(v___x_2068_, 2, v_v_2043_);
lean_ctor_set(v___x_2068_, 1, v_k_2042_);
lean_ctor_set(v___x_2068_, 0, v___x_2114_);
v___x_2116_ = v___x_2068_;
goto v_reusejp_2115_;
}
else
{
lean_object* v_reuseFailAlloc_2129_; 
v_reuseFailAlloc_2129_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2129_, 0, v___x_2114_);
lean_ctor_set(v_reuseFailAlloc_2129_, 1, v_k_2042_);
lean_ctor_set(v_reuseFailAlloc_2129_, 2, v_v_2043_);
lean_ctor_set(v_reuseFailAlloc_2129_, 3, v_l_2044_);
lean_ctor_set(v_reuseFailAlloc_2129_, 4, v_l_2057_);
v___x_2116_ = v_reuseFailAlloc_2129_;
goto v_reusejp_2115_;
}
v_reusejp_2115_:
{
lean_object* v___x_2118_; uint8_t v_isShared_2119_; uint8_t v_isSharedCheck_2123_; 
v_isSharedCheck_2123_ = !lean_is_exclusive(v_l_2044_);
if (v_isSharedCheck_2123_ == 0)
{
lean_object* v_unused_2124_; lean_object* v_unused_2125_; lean_object* v_unused_2126_; lean_object* v_unused_2127_; lean_object* v_unused_2128_; 
v_unused_2124_ = lean_ctor_get(v_l_2044_, 4);
lean_dec(v_unused_2124_);
v_unused_2125_ = lean_ctor_get(v_l_2044_, 3);
lean_dec(v_unused_2125_);
v_unused_2126_ = lean_ctor_get(v_l_2044_, 2);
lean_dec(v_unused_2126_);
v_unused_2127_ = lean_ctor_get(v_l_2044_, 1);
lean_dec(v_unused_2127_);
v_unused_2128_ = lean_ctor_get(v_l_2044_, 0);
lean_dec(v_unused_2128_);
v___x_2118_ = v_l_2044_;
v_isShared_2119_ = v_isSharedCheck_2123_;
goto v_resetjp_2117_;
}
else
{
lean_dec(v_l_2044_);
v___x_2118_ = lean_box(0);
v_isShared_2119_ = v_isSharedCheck_2123_;
goto v_resetjp_2117_;
}
v_resetjp_2117_:
{
lean_object* v___x_2121_; 
if (v_isShared_2119_ == 0)
{
lean_ctor_set(v___x_2118_, 4, v_r_2058_);
lean_ctor_set(v___x_2118_, 3, v___x_2116_);
lean_ctor_set(v___x_2118_, 2, v_v_2056_);
lean_ctor_set(v___x_2118_, 1, v_k_2055_);
lean_ctor_set(v___x_2118_, 0, v___x_2113_);
v___x_2121_ = v___x_2118_;
goto v_reusejp_2120_;
}
else
{
lean_object* v_reuseFailAlloc_2122_; 
v_reuseFailAlloc_2122_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2122_, 0, v___x_2113_);
lean_ctor_set(v_reuseFailAlloc_2122_, 1, v_k_2055_);
lean_ctor_set(v_reuseFailAlloc_2122_, 2, v_v_2056_);
lean_ctor_set(v_reuseFailAlloc_2122_, 3, v___x_2116_);
lean_ctor_set(v_reuseFailAlloc_2122_, 4, v_r_2058_);
v___x_2121_ = v_reuseFailAlloc_2122_;
goto v_reusejp_2120_;
}
v_reusejp_2120_:
{
return v___x_2121_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2136_; 
v_l_2136_ = lean_ctor_get(v_impl_2051_, 3);
lean_inc(v_l_2136_);
if (lean_obj_tag(v_l_2136_) == 0)
{
lean_object* v_r_2137_; lean_object* v_k_2138_; lean_object* v_v_2139_; lean_object* v___x_2141_; uint8_t v_isShared_2142_; uint8_t v_isSharedCheck_2162_; 
v_r_2137_ = lean_ctor_get(v_impl_2051_, 4);
v_k_2138_ = lean_ctor_get(v_impl_2051_, 1);
v_v_2139_ = lean_ctor_get(v_impl_2051_, 2);
v_isSharedCheck_2162_ = !lean_is_exclusive(v_impl_2051_);
if (v_isSharedCheck_2162_ == 0)
{
lean_object* v_unused_2163_; lean_object* v_unused_2164_; 
v_unused_2163_ = lean_ctor_get(v_impl_2051_, 3);
lean_dec(v_unused_2163_);
v_unused_2164_ = lean_ctor_get(v_impl_2051_, 0);
lean_dec(v_unused_2164_);
v___x_2141_ = v_impl_2051_;
v_isShared_2142_ = v_isSharedCheck_2162_;
goto v_resetjp_2140_;
}
else
{
lean_inc(v_r_2137_);
lean_inc(v_v_2139_);
lean_inc(v_k_2138_);
lean_dec(v_impl_2051_);
v___x_2141_ = lean_box(0);
v_isShared_2142_ = v_isSharedCheck_2162_;
goto v_resetjp_2140_;
}
v_resetjp_2140_:
{
lean_object* v_k_2143_; lean_object* v_v_2144_; lean_object* v___x_2146_; uint8_t v_isShared_2147_; uint8_t v_isSharedCheck_2158_; 
v_k_2143_ = lean_ctor_get(v_l_2136_, 1);
v_v_2144_ = lean_ctor_get(v_l_2136_, 2);
v_isSharedCheck_2158_ = !lean_is_exclusive(v_l_2136_);
if (v_isSharedCheck_2158_ == 0)
{
lean_object* v_unused_2159_; lean_object* v_unused_2160_; lean_object* v_unused_2161_; 
v_unused_2159_ = lean_ctor_get(v_l_2136_, 4);
lean_dec(v_unused_2159_);
v_unused_2160_ = lean_ctor_get(v_l_2136_, 3);
lean_dec(v_unused_2160_);
v_unused_2161_ = lean_ctor_get(v_l_2136_, 0);
lean_dec(v_unused_2161_);
v___x_2146_ = v_l_2136_;
v_isShared_2147_ = v_isSharedCheck_2158_;
goto v_resetjp_2145_;
}
else
{
lean_inc(v_v_2144_);
lean_inc(v_k_2143_);
lean_dec(v_l_2136_);
v___x_2146_ = lean_box(0);
v_isShared_2147_ = v_isSharedCheck_2158_;
goto v_resetjp_2145_;
}
v_resetjp_2145_:
{
lean_object* v___x_2148_; lean_object* v___x_2150_; 
v___x_2148_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2137_, 2);
if (v_isShared_2147_ == 0)
{
lean_ctor_set(v___x_2146_, 4, v_r_2137_);
lean_ctor_set(v___x_2146_, 3, v_r_2137_);
lean_ctor_set(v___x_2146_, 2, v_v_2043_);
lean_ctor_set(v___x_2146_, 1, v_k_2042_);
lean_ctor_set(v___x_2146_, 0, v___x_2052_);
v___x_2150_ = v___x_2146_;
goto v_reusejp_2149_;
}
else
{
lean_object* v_reuseFailAlloc_2157_; 
v_reuseFailAlloc_2157_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2157_, 0, v___x_2052_);
lean_ctor_set(v_reuseFailAlloc_2157_, 1, v_k_2042_);
lean_ctor_set(v_reuseFailAlloc_2157_, 2, v_v_2043_);
lean_ctor_set(v_reuseFailAlloc_2157_, 3, v_r_2137_);
lean_ctor_set(v_reuseFailAlloc_2157_, 4, v_r_2137_);
v___x_2150_ = v_reuseFailAlloc_2157_;
goto v_reusejp_2149_;
}
v_reusejp_2149_:
{
lean_object* v___x_2152_; 
lean_inc(v_r_2137_);
if (v_isShared_2142_ == 0)
{
lean_ctor_set(v___x_2141_, 3, v_r_2137_);
lean_ctor_set(v___x_2141_, 0, v___x_2052_);
v___x_2152_ = v___x_2141_;
goto v_reusejp_2151_;
}
else
{
lean_object* v_reuseFailAlloc_2156_; 
v_reuseFailAlloc_2156_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2156_, 0, v___x_2052_);
lean_ctor_set(v_reuseFailAlloc_2156_, 1, v_k_2138_);
lean_ctor_set(v_reuseFailAlloc_2156_, 2, v_v_2139_);
lean_ctor_set(v_reuseFailAlloc_2156_, 3, v_r_2137_);
lean_ctor_set(v_reuseFailAlloc_2156_, 4, v_r_2137_);
v___x_2152_ = v_reuseFailAlloc_2156_;
goto v_reusejp_2151_;
}
v_reusejp_2151_:
{
lean_object* v___x_2154_; 
if (v_isShared_2048_ == 0)
{
lean_ctor_set(v___x_2047_, 4, v___x_2152_);
lean_ctor_set(v___x_2047_, 3, v___x_2150_);
lean_ctor_set(v___x_2047_, 2, v_v_2144_);
lean_ctor_set(v___x_2047_, 1, v_k_2143_);
lean_ctor_set(v___x_2047_, 0, v___x_2148_);
v___x_2154_ = v___x_2047_;
goto v_reusejp_2153_;
}
else
{
lean_object* v_reuseFailAlloc_2155_; 
v_reuseFailAlloc_2155_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2155_, 0, v___x_2148_);
lean_ctor_set(v_reuseFailAlloc_2155_, 1, v_k_2143_);
lean_ctor_set(v_reuseFailAlloc_2155_, 2, v_v_2144_);
lean_ctor_set(v_reuseFailAlloc_2155_, 3, v___x_2150_);
lean_ctor_set(v_reuseFailAlloc_2155_, 4, v___x_2152_);
v___x_2154_ = v_reuseFailAlloc_2155_;
goto v_reusejp_2153_;
}
v_reusejp_2153_:
{
return v___x_2154_;
}
}
}
}
}
}
else
{
lean_object* v_r_2165_; 
v_r_2165_ = lean_ctor_get(v_impl_2051_, 4);
lean_inc(v_r_2165_);
if (lean_obj_tag(v_r_2165_) == 0)
{
lean_object* v_k_2166_; lean_object* v_v_2167_; lean_object* v___x_2169_; uint8_t v_isShared_2170_; uint8_t v_isSharedCheck_2178_; 
v_k_2166_ = lean_ctor_get(v_impl_2051_, 1);
v_v_2167_ = lean_ctor_get(v_impl_2051_, 2);
v_isSharedCheck_2178_ = !lean_is_exclusive(v_impl_2051_);
if (v_isSharedCheck_2178_ == 0)
{
lean_object* v_unused_2179_; lean_object* v_unused_2180_; lean_object* v_unused_2181_; 
v_unused_2179_ = lean_ctor_get(v_impl_2051_, 4);
lean_dec(v_unused_2179_);
v_unused_2180_ = lean_ctor_get(v_impl_2051_, 3);
lean_dec(v_unused_2180_);
v_unused_2181_ = lean_ctor_get(v_impl_2051_, 0);
lean_dec(v_unused_2181_);
v___x_2169_ = v_impl_2051_;
v_isShared_2170_ = v_isSharedCheck_2178_;
goto v_resetjp_2168_;
}
else
{
lean_inc(v_v_2167_);
lean_inc(v_k_2166_);
lean_dec(v_impl_2051_);
v___x_2169_ = lean_box(0);
v_isShared_2170_ = v_isSharedCheck_2178_;
goto v_resetjp_2168_;
}
v_resetjp_2168_:
{
lean_object* v___x_2171_; lean_object* v___x_2173_; 
v___x_2171_ = lean_unsigned_to_nat(3u);
if (v_isShared_2170_ == 0)
{
lean_ctor_set(v___x_2169_, 4, v_l_2136_);
lean_ctor_set(v___x_2169_, 2, v_v_2043_);
lean_ctor_set(v___x_2169_, 1, v_k_2042_);
lean_ctor_set(v___x_2169_, 0, v___x_2052_);
v___x_2173_ = v___x_2169_;
goto v_reusejp_2172_;
}
else
{
lean_object* v_reuseFailAlloc_2177_; 
v_reuseFailAlloc_2177_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2177_, 0, v___x_2052_);
lean_ctor_set(v_reuseFailAlloc_2177_, 1, v_k_2042_);
lean_ctor_set(v_reuseFailAlloc_2177_, 2, v_v_2043_);
lean_ctor_set(v_reuseFailAlloc_2177_, 3, v_l_2136_);
lean_ctor_set(v_reuseFailAlloc_2177_, 4, v_l_2136_);
v___x_2173_ = v_reuseFailAlloc_2177_;
goto v_reusejp_2172_;
}
v_reusejp_2172_:
{
lean_object* v___x_2175_; 
if (v_isShared_2048_ == 0)
{
lean_ctor_set(v___x_2047_, 4, v_r_2165_);
lean_ctor_set(v___x_2047_, 3, v___x_2173_);
lean_ctor_set(v___x_2047_, 2, v_v_2167_);
lean_ctor_set(v___x_2047_, 1, v_k_2166_);
lean_ctor_set(v___x_2047_, 0, v___x_2171_);
v___x_2175_ = v___x_2047_;
goto v_reusejp_2174_;
}
else
{
lean_object* v_reuseFailAlloc_2176_; 
v_reuseFailAlloc_2176_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2176_, 0, v___x_2171_);
lean_ctor_set(v_reuseFailAlloc_2176_, 1, v_k_2166_);
lean_ctor_set(v_reuseFailAlloc_2176_, 2, v_v_2167_);
lean_ctor_set(v_reuseFailAlloc_2176_, 3, v___x_2173_);
lean_ctor_set(v_reuseFailAlloc_2176_, 4, v_r_2165_);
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
else
{
lean_object* v___x_2182_; lean_object* v___x_2184_; 
v___x_2182_ = lean_unsigned_to_nat(2u);
if (v_isShared_2048_ == 0)
{
lean_ctor_set(v___x_2047_, 4, v_impl_2051_);
lean_ctor_set(v___x_2047_, 3, v_r_2165_);
lean_ctor_set(v___x_2047_, 0, v___x_2182_);
v___x_2184_ = v___x_2047_;
goto v_reusejp_2183_;
}
else
{
lean_object* v_reuseFailAlloc_2185_; 
v_reuseFailAlloc_2185_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2185_, 0, v___x_2182_);
lean_ctor_set(v_reuseFailAlloc_2185_, 1, v_k_2042_);
lean_ctor_set(v_reuseFailAlloc_2185_, 2, v_v_2043_);
lean_ctor_set(v_reuseFailAlloc_2185_, 3, v_r_2165_);
lean_ctor_set(v_reuseFailAlloc_2185_, 4, v_impl_2051_);
v___x_2184_ = v_reuseFailAlloc_2185_;
goto v_reusejp_2183_;
}
v_reusejp_2183_:
{
return v___x_2184_;
}
}
}
}
}
else
{
lean_object* v___x_2187_; 
lean_dec(v_v_2043_);
lean_dec(v_k_2042_);
if (v_isShared_2048_ == 0)
{
lean_ctor_set(v___x_2047_, 2, v_v_2039_);
lean_ctor_set(v___x_2047_, 1, v_k_2038_);
v___x_2187_ = v___x_2047_;
goto v_reusejp_2186_;
}
else
{
lean_object* v_reuseFailAlloc_2188_; 
v_reuseFailAlloc_2188_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2188_, 0, v_size_2041_);
lean_ctor_set(v_reuseFailAlloc_2188_, 1, v_k_2038_);
lean_ctor_set(v_reuseFailAlloc_2188_, 2, v_v_2039_);
lean_ctor_set(v_reuseFailAlloc_2188_, 3, v_l_2044_);
lean_ctor_set(v_reuseFailAlloc_2188_, 4, v_r_2045_);
v___x_2187_ = v_reuseFailAlloc_2188_;
goto v_reusejp_2186_;
}
v_reusejp_2186_:
{
return v___x_2187_;
}
}
}
else
{
lean_object* v_impl_2189_; lean_object* v___x_2190_; 
lean_dec(v_size_2041_);
v_impl_2189_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_k_2038_, v_v_2039_, v_l_2044_);
v___x_2190_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_2045_) == 0)
{
lean_object* v_size_2191_; lean_object* v_size_2192_; lean_object* v_k_2193_; lean_object* v_v_2194_; lean_object* v_l_2195_; lean_object* v_r_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; uint8_t v___x_2199_; 
v_size_2191_ = lean_ctor_get(v_r_2045_, 0);
v_size_2192_ = lean_ctor_get(v_impl_2189_, 0);
v_k_2193_ = lean_ctor_get(v_impl_2189_, 1);
v_v_2194_ = lean_ctor_get(v_impl_2189_, 2);
v_l_2195_ = lean_ctor_get(v_impl_2189_, 3);
v_r_2196_ = lean_ctor_get(v_impl_2189_, 4);
lean_inc(v_r_2196_);
v___x_2197_ = lean_unsigned_to_nat(3u);
v___x_2198_ = lean_nat_mul(v___x_2197_, v_size_2191_);
v___x_2199_ = lean_nat_dec_lt(v___x_2198_, v_size_2192_);
lean_dec(v___x_2198_);
if (v___x_2199_ == 0)
{
lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2203_; 
lean_dec(v_r_2196_);
v___x_2200_ = lean_nat_add(v___x_2190_, v_size_2192_);
v___x_2201_ = lean_nat_add(v___x_2200_, v_size_2191_);
lean_dec(v___x_2200_);
if (v_isShared_2048_ == 0)
{
lean_ctor_set(v___x_2047_, 3, v_impl_2189_);
lean_ctor_set(v___x_2047_, 0, v___x_2201_);
v___x_2203_ = v___x_2047_;
goto v_reusejp_2202_;
}
else
{
lean_object* v_reuseFailAlloc_2204_; 
v_reuseFailAlloc_2204_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2204_, 0, v___x_2201_);
lean_ctor_set(v_reuseFailAlloc_2204_, 1, v_k_2042_);
lean_ctor_set(v_reuseFailAlloc_2204_, 2, v_v_2043_);
lean_ctor_set(v_reuseFailAlloc_2204_, 3, v_impl_2189_);
lean_ctor_set(v_reuseFailAlloc_2204_, 4, v_r_2045_);
v___x_2203_ = v_reuseFailAlloc_2204_;
goto v_reusejp_2202_;
}
v_reusejp_2202_:
{
return v___x_2203_;
}
}
else
{
lean_object* v___x_2206_; uint8_t v_isShared_2207_; uint8_t v_isSharedCheck_2270_; 
lean_inc(v_l_2195_);
lean_inc(v_v_2194_);
lean_inc(v_k_2193_);
lean_inc(v_size_2192_);
v_isSharedCheck_2270_ = !lean_is_exclusive(v_impl_2189_);
if (v_isSharedCheck_2270_ == 0)
{
lean_object* v_unused_2271_; lean_object* v_unused_2272_; lean_object* v_unused_2273_; lean_object* v_unused_2274_; lean_object* v_unused_2275_; 
v_unused_2271_ = lean_ctor_get(v_impl_2189_, 4);
lean_dec(v_unused_2271_);
v_unused_2272_ = lean_ctor_get(v_impl_2189_, 3);
lean_dec(v_unused_2272_);
v_unused_2273_ = lean_ctor_get(v_impl_2189_, 2);
lean_dec(v_unused_2273_);
v_unused_2274_ = lean_ctor_get(v_impl_2189_, 1);
lean_dec(v_unused_2274_);
v_unused_2275_ = lean_ctor_get(v_impl_2189_, 0);
lean_dec(v_unused_2275_);
v___x_2206_ = v_impl_2189_;
v_isShared_2207_ = v_isSharedCheck_2270_;
goto v_resetjp_2205_;
}
else
{
lean_dec(v_impl_2189_);
v___x_2206_ = lean_box(0);
v_isShared_2207_ = v_isSharedCheck_2270_;
goto v_resetjp_2205_;
}
v_resetjp_2205_:
{
lean_object* v_size_2208_; lean_object* v_size_2209_; lean_object* v_k_2210_; lean_object* v_v_2211_; lean_object* v_l_2212_; lean_object* v_r_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; uint8_t v___x_2216_; 
v_size_2208_ = lean_ctor_get(v_l_2195_, 0);
v_size_2209_ = lean_ctor_get(v_r_2196_, 0);
v_k_2210_ = lean_ctor_get(v_r_2196_, 1);
v_v_2211_ = lean_ctor_get(v_r_2196_, 2);
v_l_2212_ = lean_ctor_get(v_r_2196_, 3);
v_r_2213_ = lean_ctor_get(v_r_2196_, 4);
v___x_2214_ = lean_unsigned_to_nat(2u);
v___x_2215_ = lean_nat_mul(v___x_2214_, v_size_2208_);
v___x_2216_ = lean_nat_dec_lt(v_size_2209_, v___x_2215_);
lean_dec(v___x_2215_);
if (v___x_2216_ == 0)
{
lean_object* v___x_2218_; uint8_t v_isShared_2219_; uint8_t v_isSharedCheck_2245_; 
lean_inc(v_r_2213_);
lean_inc(v_l_2212_);
lean_inc(v_v_2211_);
lean_inc(v_k_2210_);
v_isSharedCheck_2245_ = !lean_is_exclusive(v_r_2196_);
if (v_isSharedCheck_2245_ == 0)
{
lean_object* v_unused_2246_; lean_object* v_unused_2247_; lean_object* v_unused_2248_; lean_object* v_unused_2249_; lean_object* v_unused_2250_; 
v_unused_2246_ = lean_ctor_get(v_r_2196_, 4);
lean_dec(v_unused_2246_);
v_unused_2247_ = lean_ctor_get(v_r_2196_, 3);
lean_dec(v_unused_2247_);
v_unused_2248_ = lean_ctor_get(v_r_2196_, 2);
lean_dec(v_unused_2248_);
v_unused_2249_ = lean_ctor_get(v_r_2196_, 1);
lean_dec(v_unused_2249_);
v_unused_2250_ = lean_ctor_get(v_r_2196_, 0);
lean_dec(v_unused_2250_);
v___x_2218_ = v_r_2196_;
v_isShared_2219_ = v_isSharedCheck_2245_;
goto v_resetjp_2217_;
}
else
{
lean_dec(v_r_2196_);
v___x_2218_ = lean_box(0);
v_isShared_2219_ = v_isSharedCheck_2245_;
goto v_resetjp_2217_;
}
v_resetjp_2217_:
{
lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___y_2223_; lean_object* v___y_2224_; lean_object* v___y_2225_; lean_object* v___x_2233_; lean_object* v___y_2235_; 
v___x_2220_ = lean_nat_add(v___x_2190_, v_size_2192_);
lean_dec(v_size_2192_);
v___x_2221_ = lean_nat_add(v___x_2220_, v_size_2191_);
lean_dec(v___x_2220_);
v___x_2233_ = lean_nat_add(v___x_2190_, v_size_2208_);
if (lean_obj_tag(v_l_2212_) == 0)
{
lean_object* v_size_2243_; 
v_size_2243_ = lean_ctor_get(v_l_2212_, 0);
lean_inc(v_size_2243_);
v___y_2235_ = v_size_2243_;
goto v___jp_2234_;
}
else
{
lean_object* v___x_2244_; 
v___x_2244_ = lean_unsigned_to_nat(0u);
v___y_2235_ = v___x_2244_;
goto v___jp_2234_;
}
v___jp_2222_:
{
lean_object* v___x_2226_; lean_object* v___x_2228_; 
v___x_2226_ = lean_nat_add(v___y_2224_, v___y_2225_);
lean_dec(v___y_2225_);
lean_dec(v___y_2224_);
if (v_isShared_2219_ == 0)
{
lean_ctor_set(v___x_2218_, 4, v_r_2045_);
lean_ctor_set(v___x_2218_, 3, v_r_2213_);
lean_ctor_set(v___x_2218_, 2, v_v_2043_);
lean_ctor_set(v___x_2218_, 1, v_k_2042_);
lean_ctor_set(v___x_2218_, 0, v___x_2226_);
v___x_2228_ = v___x_2218_;
goto v_reusejp_2227_;
}
else
{
lean_object* v_reuseFailAlloc_2232_; 
v_reuseFailAlloc_2232_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2232_, 0, v___x_2226_);
lean_ctor_set(v_reuseFailAlloc_2232_, 1, v_k_2042_);
lean_ctor_set(v_reuseFailAlloc_2232_, 2, v_v_2043_);
lean_ctor_set(v_reuseFailAlloc_2232_, 3, v_r_2213_);
lean_ctor_set(v_reuseFailAlloc_2232_, 4, v_r_2045_);
v___x_2228_ = v_reuseFailAlloc_2232_;
goto v_reusejp_2227_;
}
v_reusejp_2227_:
{
lean_object* v___x_2230_; 
if (v_isShared_2207_ == 0)
{
lean_ctor_set(v___x_2206_, 4, v___x_2228_);
lean_ctor_set(v___x_2206_, 3, v___y_2223_);
lean_ctor_set(v___x_2206_, 2, v_v_2211_);
lean_ctor_set(v___x_2206_, 1, v_k_2210_);
lean_ctor_set(v___x_2206_, 0, v___x_2221_);
v___x_2230_ = v___x_2206_;
goto v_reusejp_2229_;
}
else
{
lean_object* v_reuseFailAlloc_2231_; 
v_reuseFailAlloc_2231_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2231_, 0, v___x_2221_);
lean_ctor_set(v_reuseFailAlloc_2231_, 1, v_k_2210_);
lean_ctor_set(v_reuseFailAlloc_2231_, 2, v_v_2211_);
lean_ctor_set(v_reuseFailAlloc_2231_, 3, v___y_2223_);
lean_ctor_set(v_reuseFailAlloc_2231_, 4, v___x_2228_);
v___x_2230_ = v_reuseFailAlloc_2231_;
goto v_reusejp_2229_;
}
v_reusejp_2229_:
{
return v___x_2230_;
}
}
}
v___jp_2234_:
{
lean_object* v___x_2236_; lean_object* v___x_2238_; 
v___x_2236_ = lean_nat_add(v___x_2233_, v___y_2235_);
lean_dec(v___y_2235_);
lean_dec(v___x_2233_);
if (v_isShared_2048_ == 0)
{
lean_ctor_set(v___x_2047_, 4, v_l_2212_);
lean_ctor_set(v___x_2047_, 3, v_l_2195_);
lean_ctor_set(v___x_2047_, 2, v_v_2194_);
lean_ctor_set(v___x_2047_, 1, v_k_2193_);
lean_ctor_set(v___x_2047_, 0, v___x_2236_);
v___x_2238_ = v___x_2047_;
goto v_reusejp_2237_;
}
else
{
lean_object* v_reuseFailAlloc_2242_; 
v_reuseFailAlloc_2242_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2242_, 0, v___x_2236_);
lean_ctor_set(v_reuseFailAlloc_2242_, 1, v_k_2193_);
lean_ctor_set(v_reuseFailAlloc_2242_, 2, v_v_2194_);
lean_ctor_set(v_reuseFailAlloc_2242_, 3, v_l_2195_);
lean_ctor_set(v_reuseFailAlloc_2242_, 4, v_l_2212_);
v___x_2238_ = v_reuseFailAlloc_2242_;
goto v_reusejp_2237_;
}
v_reusejp_2237_:
{
lean_object* v___x_2239_; 
v___x_2239_ = lean_nat_add(v___x_2190_, v_size_2191_);
if (lean_obj_tag(v_r_2213_) == 0)
{
lean_object* v_size_2240_; 
v_size_2240_ = lean_ctor_get(v_r_2213_, 0);
lean_inc(v_size_2240_);
v___y_2223_ = v___x_2238_;
v___y_2224_ = v___x_2239_;
v___y_2225_ = v_size_2240_;
goto v___jp_2222_;
}
else
{
lean_object* v___x_2241_; 
v___x_2241_ = lean_unsigned_to_nat(0u);
v___y_2223_ = v___x_2238_;
v___y_2224_ = v___x_2239_;
v___y_2225_ = v___x_2241_;
goto v___jp_2222_;
}
}
}
}
}
else
{
lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2256_; 
lean_del_object(v___x_2047_);
v___x_2251_ = lean_nat_add(v___x_2190_, v_size_2192_);
lean_dec(v_size_2192_);
v___x_2252_ = lean_nat_add(v___x_2251_, v_size_2191_);
lean_dec(v___x_2251_);
v___x_2253_ = lean_nat_add(v___x_2190_, v_size_2191_);
v___x_2254_ = lean_nat_add(v___x_2253_, v_size_2209_);
lean_dec(v___x_2253_);
lean_inc_ref(v_r_2045_);
if (v_isShared_2207_ == 0)
{
lean_ctor_set(v___x_2206_, 4, v_r_2045_);
lean_ctor_set(v___x_2206_, 3, v_r_2196_);
lean_ctor_set(v___x_2206_, 2, v_v_2043_);
lean_ctor_set(v___x_2206_, 1, v_k_2042_);
lean_ctor_set(v___x_2206_, 0, v___x_2254_);
v___x_2256_ = v___x_2206_;
goto v_reusejp_2255_;
}
else
{
lean_object* v_reuseFailAlloc_2269_; 
v_reuseFailAlloc_2269_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2269_, 0, v___x_2254_);
lean_ctor_set(v_reuseFailAlloc_2269_, 1, v_k_2042_);
lean_ctor_set(v_reuseFailAlloc_2269_, 2, v_v_2043_);
lean_ctor_set(v_reuseFailAlloc_2269_, 3, v_r_2196_);
lean_ctor_set(v_reuseFailAlloc_2269_, 4, v_r_2045_);
v___x_2256_ = v_reuseFailAlloc_2269_;
goto v_reusejp_2255_;
}
v_reusejp_2255_:
{
lean_object* v___x_2258_; uint8_t v_isShared_2259_; uint8_t v_isSharedCheck_2263_; 
v_isSharedCheck_2263_ = !lean_is_exclusive(v_r_2045_);
if (v_isSharedCheck_2263_ == 0)
{
lean_object* v_unused_2264_; lean_object* v_unused_2265_; lean_object* v_unused_2266_; lean_object* v_unused_2267_; lean_object* v_unused_2268_; 
v_unused_2264_ = lean_ctor_get(v_r_2045_, 4);
lean_dec(v_unused_2264_);
v_unused_2265_ = lean_ctor_get(v_r_2045_, 3);
lean_dec(v_unused_2265_);
v_unused_2266_ = lean_ctor_get(v_r_2045_, 2);
lean_dec(v_unused_2266_);
v_unused_2267_ = lean_ctor_get(v_r_2045_, 1);
lean_dec(v_unused_2267_);
v_unused_2268_ = lean_ctor_get(v_r_2045_, 0);
lean_dec(v_unused_2268_);
v___x_2258_ = v_r_2045_;
v_isShared_2259_ = v_isSharedCheck_2263_;
goto v_resetjp_2257_;
}
else
{
lean_dec(v_r_2045_);
v___x_2258_ = lean_box(0);
v_isShared_2259_ = v_isSharedCheck_2263_;
goto v_resetjp_2257_;
}
v_resetjp_2257_:
{
lean_object* v___x_2261_; 
if (v_isShared_2259_ == 0)
{
lean_ctor_set(v___x_2258_, 4, v___x_2256_);
lean_ctor_set(v___x_2258_, 3, v_l_2195_);
lean_ctor_set(v___x_2258_, 2, v_v_2194_);
lean_ctor_set(v___x_2258_, 1, v_k_2193_);
lean_ctor_set(v___x_2258_, 0, v___x_2252_);
v___x_2261_ = v___x_2258_;
goto v_reusejp_2260_;
}
else
{
lean_object* v_reuseFailAlloc_2262_; 
v_reuseFailAlloc_2262_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2262_, 0, v___x_2252_);
lean_ctor_set(v_reuseFailAlloc_2262_, 1, v_k_2193_);
lean_ctor_set(v_reuseFailAlloc_2262_, 2, v_v_2194_);
lean_ctor_set(v_reuseFailAlloc_2262_, 3, v_l_2195_);
lean_ctor_set(v_reuseFailAlloc_2262_, 4, v___x_2256_);
v___x_2261_ = v_reuseFailAlloc_2262_;
goto v_reusejp_2260_;
}
v_reusejp_2260_:
{
return v___x_2261_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2276_; 
v_l_2276_ = lean_ctor_get(v_impl_2189_, 3);
if (lean_obj_tag(v_l_2276_) == 0)
{
lean_object* v_r_2277_; lean_object* v_k_2278_; lean_object* v_v_2279_; lean_object* v___x_2281_; uint8_t v_isShared_2282_; uint8_t v_isSharedCheck_2290_; 
lean_inc_ref(v_l_2276_);
v_r_2277_ = lean_ctor_get(v_impl_2189_, 4);
v_k_2278_ = lean_ctor_get(v_impl_2189_, 1);
v_v_2279_ = lean_ctor_get(v_impl_2189_, 2);
v_isSharedCheck_2290_ = !lean_is_exclusive(v_impl_2189_);
if (v_isSharedCheck_2290_ == 0)
{
lean_object* v_unused_2291_; lean_object* v_unused_2292_; 
v_unused_2291_ = lean_ctor_get(v_impl_2189_, 3);
lean_dec(v_unused_2291_);
v_unused_2292_ = lean_ctor_get(v_impl_2189_, 0);
lean_dec(v_unused_2292_);
v___x_2281_ = v_impl_2189_;
v_isShared_2282_ = v_isSharedCheck_2290_;
goto v_resetjp_2280_;
}
else
{
lean_inc(v_r_2277_);
lean_inc(v_v_2279_);
lean_inc(v_k_2278_);
lean_dec(v_impl_2189_);
v___x_2281_ = lean_box(0);
v_isShared_2282_ = v_isSharedCheck_2290_;
goto v_resetjp_2280_;
}
v_resetjp_2280_:
{
lean_object* v___x_2283_; lean_object* v___x_2285_; 
v___x_2283_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2277_);
if (v_isShared_2282_ == 0)
{
lean_ctor_set(v___x_2281_, 3, v_r_2277_);
lean_ctor_set(v___x_2281_, 2, v_v_2043_);
lean_ctor_set(v___x_2281_, 1, v_k_2042_);
lean_ctor_set(v___x_2281_, 0, v___x_2190_);
v___x_2285_ = v___x_2281_;
goto v_reusejp_2284_;
}
else
{
lean_object* v_reuseFailAlloc_2289_; 
v_reuseFailAlloc_2289_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2289_, 0, v___x_2190_);
lean_ctor_set(v_reuseFailAlloc_2289_, 1, v_k_2042_);
lean_ctor_set(v_reuseFailAlloc_2289_, 2, v_v_2043_);
lean_ctor_set(v_reuseFailAlloc_2289_, 3, v_r_2277_);
lean_ctor_set(v_reuseFailAlloc_2289_, 4, v_r_2277_);
v___x_2285_ = v_reuseFailAlloc_2289_;
goto v_reusejp_2284_;
}
v_reusejp_2284_:
{
lean_object* v___x_2287_; 
if (v_isShared_2048_ == 0)
{
lean_ctor_set(v___x_2047_, 4, v___x_2285_);
lean_ctor_set(v___x_2047_, 3, v_l_2276_);
lean_ctor_set(v___x_2047_, 2, v_v_2279_);
lean_ctor_set(v___x_2047_, 1, v_k_2278_);
lean_ctor_set(v___x_2047_, 0, v___x_2283_);
v___x_2287_ = v___x_2047_;
goto v_reusejp_2286_;
}
else
{
lean_object* v_reuseFailAlloc_2288_; 
v_reuseFailAlloc_2288_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2288_, 0, v___x_2283_);
lean_ctor_set(v_reuseFailAlloc_2288_, 1, v_k_2278_);
lean_ctor_set(v_reuseFailAlloc_2288_, 2, v_v_2279_);
lean_ctor_set(v_reuseFailAlloc_2288_, 3, v_l_2276_);
lean_ctor_set(v_reuseFailAlloc_2288_, 4, v___x_2285_);
v___x_2287_ = v_reuseFailAlloc_2288_;
goto v_reusejp_2286_;
}
v_reusejp_2286_:
{
return v___x_2287_;
}
}
}
}
else
{
lean_object* v_r_2293_; 
v_r_2293_ = lean_ctor_get(v_impl_2189_, 4);
lean_inc(v_r_2293_);
if (lean_obj_tag(v_r_2293_) == 0)
{
lean_object* v_k_2294_; lean_object* v_v_2295_; lean_object* v___x_2297_; uint8_t v_isShared_2298_; uint8_t v_isSharedCheck_2318_; 
lean_inc(v_l_2276_);
v_k_2294_ = lean_ctor_get(v_impl_2189_, 1);
v_v_2295_ = lean_ctor_get(v_impl_2189_, 2);
v_isSharedCheck_2318_ = !lean_is_exclusive(v_impl_2189_);
if (v_isSharedCheck_2318_ == 0)
{
lean_object* v_unused_2319_; lean_object* v_unused_2320_; lean_object* v_unused_2321_; 
v_unused_2319_ = lean_ctor_get(v_impl_2189_, 4);
lean_dec(v_unused_2319_);
v_unused_2320_ = lean_ctor_get(v_impl_2189_, 3);
lean_dec(v_unused_2320_);
v_unused_2321_ = lean_ctor_get(v_impl_2189_, 0);
lean_dec(v_unused_2321_);
v___x_2297_ = v_impl_2189_;
v_isShared_2298_ = v_isSharedCheck_2318_;
goto v_resetjp_2296_;
}
else
{
lean_inc(v_v_2295_);
lean_inc(v_k_2294_);
lean_dec(v_impl_2189_);
v___x_2297_ = lean_box(0);
v_isShared_2298_ = v_isSharedCheck_2318_;
goto v_resetjp_2296_;
}
v_resetjp_2296_:
{
lean_object* v_k_2299_; lean_object* v_v_2300_; lean_object* v___x_2302_; uint8_t v_isShared_2303_; uint8_t v_isSharedCheck_2314_; 
v_k_2299_ = lean_ctor_get(v_r_2293_, 1);
v_v_2300_ = lean_ctor_get(v_r_2293_, 2);
v_isSharedCheck_2314_ = !lean_is_exclusive(v_r_2293_);
if (v_isSharedCheck_2314_ == 0)
{
lean_object* v_unused_2315_; lean_object* v_unused_2316_; lean_object* v_unused_2317_; 
v_unused_2315_ = lean_ctor_get(v_r_2293_, 4);
lean_dec(v_unused_2315_);
v_unused_2316_ = lean_ctor_get(v_r_2293_, 3);
lean_dec(v_unused_2316_);
v_unused_2317_ = lean_ctor_get(v_r_2293_, 0);
lean_dec(v_unused_2317_);
v___x_2302_ = v_r_2293_;
v_isShared_2303_ = v_isSharedCheck_2314_;
goto v_resetjp_2301_;
}
else
{
lean_inc(v_v_2300_);
lean_inc(v_k_2299_);
lean_dec(v_r_2293_);
v___x_2302_ = lean_box(0);
v_isShared_2303_ = v_isSharedCheck_2314_;
goto v_resetjp_2301_;
}
v_resetjp_2301_:
{
lean_object* v___x_2304_; lean_object* v___x_2306_; 
v___x_2304_ = lean_unsigned_to_nat(3u);
if (v_isShared_2303_ == 0)
{
lean_ctor_set(v___x_2302_, 4, v_l_2276_);
lean_ctor_set(v___x_2302_, 3, v_l_2276_);
lean_ctor_set(v___x_2302_, 2, v_v_2295_);
lean_ctor_set(v___x_2302_, 1, v_k_2294_);
lean_ctor_set(v___x_2302_, 0, v___x_2190_);
v___x_2306_ = v___x_2302_;
goto v_reusejp_2305_;
}
else
{
lean_object* v_reuseFailAlloc_2313_; 
v_reuseFailAlloc_2313_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2313_, 0, v___x_2190_);
lean_ctor_set(v_reuseFailAlloc_2313_, 1, v_k_2294_);
lean_ctor_set(v_reuseFailAlloc_2313_, 2, v_v_2295_);
lean_ctor_set(v_reuseFailAlloc_2313_, 3, v_l_2276_);
lean_ctor_set(v_reuseFailAlloc_2313_, 4, v_l_2276_);
v___x_2306_ = v_reuseFailAlloc_2313_;
goto v_reusejp_2305_;
}
v_reusejp_2305_:
{
lean_object* v___x_2308_; 
if (v_isShared_2298_ == 0)
{
lean_ctor_set(v___x_2297_, 4, v_l_2276_);
lean_ctor_set(v___x_2297_, 2, v_v_2043_);
lean_ctor_set(v___x_2297_, 1, v_k_2042_);
lean_ctor_set(v___x_2297_, 0, v___x_2190_);
v___x_2308_ = v___x_2297_;
goto v_reusejp_2307_;
}
else
{
lean_object* v_reuseFailAlloc_2312_; 
v_reuseFailAlloc_2312_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2312_, 0, v___x_2190_);
lean_ctor_set(v_reuseFailAlloc_2312_, 1, v_k_2042_);
lean_ctor_set(v_reuseFailAlloc_2312_, 2, v_v_2043_);
lean_ctor_set(v_reuseFailAlloc_2312_, 3, v_l_2276_);
lean_ctor_set(v_reuseFailAlloc_2312_, 4, v_l_2276_);
v___x_2308_ = v_reuseFailAlloc_2312_;
goto v_reusejp_2307_;
}
v_reusejp_2307_:
{
lean_object* v___x_2310_; 
if (v_isShared_2048_ == 0)
{
lean_ctor_set(v___x_2047_, 4, v___x_2308_);
lean_ctor_set(v___x_2047_, 3, v___x_2306_);
lean_ctor_set(v___x_2047_, 2, v_v_2300_);
lean_ctor_set(v___x_2047_, 1, v_k_2299_);
lean_ctor_set(v___x_2047_, 0, v___x_2304_);
v___x_2310_ = v___x_2047_;
goto v_reusejp_2309_;
}
else
{
lean_object* v_reuseFailAlloc_2311_; 
v_reuseFailAlloc_2311_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2311_, 0, v___x_2304_);
lean_ctor_set(v_reuseFailAlloc_2311_, 1, v_k_2299_);
lean_ctor_set(v_reuseFailAlloc_2311_, 2, v_v_2300_);
lean_ctor_set(v_reuseFailAlloc_2311_, 3, v___x_2306_);
lean_ctor_set(v_reuseFailAlloc_2311_, 4, v___x_2308_);
v___x_2310_ = v_reuseFailAlloc_2311_;
goto v_reusejp_2309_;
}
v_reusejp_2309_:
{
return v___x_2310_;
}
}
}
}
}
}
else
{
lean_object* v___x_2322_; lean_object* v___x_2324_; 
v___x_2322_ = lean_unsigned_to_nat(2u);
if (v_isShared_2048_ == 0)
{
lean_ctor_set(v___x_2047_, 4, v_r_2293_);
lean_ctor_set(v___x_2047_, 3, v_impl_2189_);
lean_ctor_set(v___x_2047_, 0, v___x_2322_);
v___x_2324_ = v___x_2047_;
goto v_reusejp_2323_;
}
else
{
lean_object* v_reuseFailAlloc_2325_; 
v_reuseFailAlloc_2325_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2325_, 0, v___x_2322_);
lean_ctor_set(v_reuseFailAlloc_2325_, 1, v_k_2042_);
lean_ctor_set(v_reuseFailAlloc_2325_, 2, v_v_2043_);
lean_ctor_set(v_reuseFailAlloc_2325_, 3, v_impl_2189_);
lean_ctor_set(v_reuseFailAlloc_2325_, 4, v_r_2293_);
v___x_2324_ = v_reuseFailAlloc_2325_;
goto v_reusejp_2323_;
}
v_reusejp_2323_:
{
return v___x_2324_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2327_; lean_object* v___x_2328_; 
v___x_2327_ = lean_unsigned_to_nat(1u);
v___x_2328_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2328_, 0, v___x_2327_);
lean_ctor_set(v___x_2328_, 1, v_k_2038_);
lean_ctor_set(v___x_2328_, 2, v_v_2039_);
lean_ctor_set(v___x_2328_, 3, v_t_2040_);
lean_ctor_set(v___x_2328_, 4, v_t_2040_);
return v___x_2328_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(lean_object* v_k_2329_, lean_object* v_t_2330_){
_start:
{
if (lean_obj_tag(v_t_2330_) == 0)
{
lean_object* v_k_2331_; lean_object* v_l_2332_; lean_object* v_r_2333_; uint8_t v___x_2334_; 
v_k_2331_ = lean_ctor_get(v_t_2330_, 1);
v_l_2332_ = lean_ctor_get(v_t_2330_, 3);
v_r_2333_ = lean_ctor_get(v_t_2330_, 4);
v___x_2334_ = lean_nat_dec_lt(v_k_2329_, v_k_2331_);
if (v___x_2334_ == 0)
{
uint8_t v___x_2335_; 
v___x_2335_ = lean_nat_dec_eq(v_k_2329_, v_k_2331_);
if (v___x_2335_ == 0)
{
v_t_2330_ = v_r_2333_;
goto _start;
}
else
{
return v___x_2335_;
}
}
else
{
v_t_2330_ = v_l_2332_;
goto _start;
}
}
else
{
uint8_t v___x_2338_; 
v___x_2338_ = 0;
return v___x_2338_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg___boxed(lean_object* v_k_2339_, lean_object* v_t_2340_){
_start:
{
uint8_t v_res_2341_; lean_object* v_r_2342_; 
v_res_2341_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_k_2339_, v_t_2340_);
lean_dec(v_t_2340_);
lean_dec(v_k_2339_);
v_r_2342_ = lean_box(v_res_2341_);
return v_r_2342_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkIndexSet(lean_object* v_idx_2343_){
_start:
{
lean_object* v___x_2344_; uint8_t v___x_2345_; 
v___x_2344_ = lean_box(1);
v___x_2345_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_idx_2343_, v___x_2344_);
if (v___x_2345_ == 0)
{
lean_object* v___x_2346_; lean_object* v___x_2347_; 
v___x_2346_ = lean_box(0);
v___x_2347_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_idx_2343_, v___x_2346_, v___x_2344_);
return v___x_2347_;
}
else
{
lean_dec(v_idx_2343_);
return v___x_2344_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0(lean_object* v_00_u03b2_2348_, lean_object* v_k_2349_, lean_object* v_t_2350_){
_start:
{
uint8_t v___x_2351_; 
v___x_2351_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_k_2349_, v_t_2350_);
return v___x_2351_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___boxed(lean_object* v_00_u03b2_2352_, lean_object* v_k_2353_, lean_object* v_t_2354_){
_start:
{
uint8_t v_res_2355_; lean_object* v_r_2356_; 
v_res_2355_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0(v_00_u03b2_2352_, v_k_2353_, v_t_2354_);
lean_dec(v_t_2354_);
lean_dec(v_k_2353_);
v_r_2356_ = lean_box(v_res_2355_);
return v_r_2356_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1(lean_object* v_00_u03b2_2357_, lean_object* v_k_2358_, lean_object* v_v_2359_, lean_object* v_t_2360_, lean_object* v_hl_2361_){
_start:
{
lean_object* v___x_2362_; 
v___x_2362_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_k_2358_, v_v_2359_, v_t_2360_);
return v___x_2362_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorIdx___impl(lean_object* v_x_2363_){
_start:
{
lean_object* v___x_2364_; 
v___x_2364_ = lean_obj_tag_nat(v_x_2363_);
return v___x_2364_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorIdx___impl___boxed(lean_object* v_x_2365_){
_start:
{
lean_object* v_res_2366_; 
v_res_2366_ = l_Lean_IR_LocalContextEntry_ctorIdx___impl(v_x_2365_);
lean_dec_ref(v_x_2365_);
return v_res_2366_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim___redArg(lean_object* v_t_2367_, lean_object* v_k_2368_){
_start:
{
if (lean_obj_tag(v_t_2367_) == 0)
{
lean_object* v_a_2369_; lean_object* v___x_2370_; 
v_a_2369_ = lean_ctor_get(v_t_2367_, 0);
lean_inc(v_a_2369_);
lean_dec_ref_known(v_t_2367_, 1);
v___x_2370_ = lean_apply_1(v_k_2368_, v_a_2369_);
return v___x_2370_;
}
else
{
lean_object* v_a_2371_; lean_object* v_a_2372_; lean_object* v___x_2373_; 
v_a_2371_ = lean_ctor_get(v_t_2367_, 0);
lean_inc(v_a_2371_);
v_a_2372_ = lean_ctor_get(v_t_2367_, 1);
lean_inc_ref(v_a_2372_);
lean_dec_ref_known(v_t_2367_, 2);
v___x_2373_ = lean_apply_2(v_k_2368_, v_a_2371_, v_a_2372_);
return v___x_2373_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim(lean_object* v_motive_2374_, lean_object* v_ctorIdx_2375_, lean_object* v_t_2376_, lean_object* v_h_2377_, lean_object* v_k_2378_){
_start:
{
lean_object* v___x_2379_; 
v___x_2379_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2376_, v_k_2378_);
return v___x_2379_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim___boxed(lean_object* v_motive_2380_, lean_object* v_ctorIdx_2381_, lean_object* v_t_2382_, lean_object* v_h_2383_, lean_object* v_k_2384_){
_start:
{
lean_object* v_res_2385_; 
v_res_2385_ = l_Lean_IR_LocalContextEntry_ctorElim(v_motive_2380_, v_ctorIdx_2381_, v_t_2382_, v_h_2383_, v_k_2384_);
lean_dec(v_ctorIdx_2381_);
return v_res_2385_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_param_elim___redArg(lean_object* v_t_2386_, lean_object* v_param_2387_){
_start:
{
lean_object* v___x_2388_; 
v___x_2388_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2386_, v_param_2387_);
return v___x_2388_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_param_elim(lean_object* v_motive_2389_, lean_object* v_t_2390_, lean_object* v_h_2391_, lean_object* v_param_2392_){
_start:
{
lean_object* v___x_2393_; 
v___x_2393_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2390_, v_param_2392_);
return v___x_2393_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_localVar_elim___redArg(lean_object* v_t_2394_, lean_object* v_localVar_2395_){
_start:
{
lean_object* v___x_2396_; 
v___x_2396_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2394_, v_localVar_2395_);
return v___x_2396_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_localVar_elim(lean_object* v_motive_2397_, lean_object* v_t_2398_, lean_object* v_h_2399_, lean_object* v_localVar_2400_){
_start:
{
lean_object* v___x_2401_; 
v___x_2401_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2398_, v_localVar_2400_);
return v___x_2401_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addLocal(lean_object* v_ctx_2402_, lean_object* v_x_2403_, lean_object* v_t_2404_, lean_object* v_v_2405_){
_start:
{
lean_object* v_vars_2406_; lean_object* v_jps_2407_; lean_object* v___x_2409_; uint8_t v_isShared_2410_; uint8_t v_isSharedCheck_2416_; 
v_vars_2406_ = lean_ctor_get(v_ctx_2402_, 0);
v_jps_2407_ = lean_ctor_get(v_ctx_2402_, 1);
v_isSharedCheck_2416_ = !lean_is_exclusive(v_ctx_2402_);
if (v_isSharedCheck_2416_ == 0)
{
v___x_2409_ = v_ctx_2402_;
v_isShared_2410_ = v_isSharedCheck_2416_;
goto v_resetjp_2408_;
}
else
{
lean_inc(v_jps_2407_);
lean_inc(v_vars_2406_);
lean_dec(v_ctx_2402_);
v___x_2409_ = lean_box(0);
v_isShared_2410_ = v_isSharedCheck_2416_;
goto v_resetjp_2408_;
}
v_resetjp_2408_:
{
lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2414_; 
v___x_2411_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2411_, 0, v_t_2404_);
lean_ctor_set(v___x_2411_, 1, v_v_2405_);
v___x_2412_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_x_2403_, v___x_2411_, v_vars_2406_);
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 0, v___x_2412_);
v___x_2414_ = v___x_2409_;
goto v_reusejp_2413_;
}
else
{
lean_object* v_reuseFailAlloc_2415_; 
v_reuseFailAlloc_2415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2415_, 0, v___x_2412_);
lean_ctor_set(v_reuseFailAlloc_2415_, 1, v_jps_2407_);
v___x_2414_ = v_reuseFailAlloc_2415_;
goto v_reusejp_2413_;
}
v_reusejp_2413_:
{
return v___x_2414_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addJP(lean_object* v_ctx_2417_, lean_object* v_j_2418_, lean_object* v_xs_2419_, lean_object* v_b_2420_){
_start:
{
lean_object* v_vars_2421_; lean_object* v_jps_2422_; lean_object* v___x_2424_; uint8_t v_isShared_2425_; uint8_t v_isSharedCheck_2431_; 
v_vars_2421_ = lean_ctor_get(v_ctx_2417_, 0);
v_jps_2422_ = lean_ctor_get(v_ctx_2417_, 1);
v_isSharedCheck_2431_ = !lean_is_exclusive(v_ctx_2417_);
if (v_isSharedCheck_2431_ == 0)
{
v___x_2424_ = v_ctx_2417_;
v_isShared_2425_ = v_isSharedCheck_2431_;
goto v_resetjp_2423_;
}
else
{
lean_inc(v_jps_2422_);
lean_inc(v_vars_2421_);
lean_dec(v_ctx_2417_);
v___x_2424_ = lean_box(0);
v_isShared_2425_ = v_isSharedCheck_2431_;
goto v_resetjp_2423_;
}
v_resetjp_2423_:
{
lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2429_; 
v___x_2426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2426_, 0, v_xs_2419_);
lean_ctor_set(v___x_2426_, 1, v_b_2420_);
v___x_2427_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_j_2418_, v___x_2426_, v_jps_2422_);
if (v_isShared_2425_ == 0)
{
lean_ctor_set(v___x_2424_, 1, v___x_2427_);
v___x_2429_ = v___x_2424_;
goto v_reusejp_2428_;
}
else
{
lean_object* v_reuseFailAlloc_2430_; 
v_reuseFailAlloc_2430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2430_, 0, v_vars_2421_);
lean_ctor_set(v_reuseFailAlloc_2430_, 1, v___x_2427_);
v___x_2429_ = v_reuseFailAlloc_2430_;
goto v_reusejp_2428_;
}
v_reusejp_2428_:
{
return v___x_2429_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParam(lean_object* v_ctx_2432_, lean_object* v_p_2433_){
_start:
{
lean_object* v_vars_2434_; lean_object* v_jps_2435_; lean_object* v___x_2437_; uint8_t v_isShared_2438_; uint8_t v_isSharedCheck_2446_; 
v_vars_2434_ = lean_ctor_get(v_ctx_2432_, 0);
v_jps_2435_ = lean_ctor_get(v_ctx_2432_, 1);
v_isSharedCheck_2446_ = !lean_is_exclusive(v_ctx_2432_);
if (v_isSharedCheck_2446_ == 0)
{
v___x_2437_ = v_ctx_2432_;
v_isShared_2438_ = v_isSharedCheck_2446_;
goto v_resetjp_2436_;
}
else
{
lean_inc(v_jps_2435_);
lean_inc(v_vars_2434_);
lean_dec(v_ctx_2432_);
v___x_2437_ = lean_box(0);
v_isShared_2438_ = v_isSharedCheck_2446_;
goto v_resetjp_2436_;
}
v_resetjp_2436_:
{
lean_object* v_x_2439_; lean_object* v_ty_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2444_; 
v_x_2439_ = lean_ctor_get(v_p_2433_, 0);
lean_inc(v_x_2439_);
v_ty_2440_ = lean_ctor_get(v_p_2433_, 1);
lean_inc(v_ty_2440_);
lean_dec_ref(v_p_2433_);
v___x_2441_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2441_, 0, v_ty_2440_);
v___x_2442_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_x_2439_, v___x_2441_, v_vars_2434_);
if (v_isShared_2438_ == 0)
{
lean_ctor_set(v___x_2437_, 0, v___x_2442_);
v___x_2444_ = v___x_2437_;
goto v_reusejp_2443_;
}
else
{
lean_object* v_reuseFailAlloc_2445_; 
v_reuseFailAlloc_2445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2445_, 0, v___x_2442_);
lean_ctor_set(v_reuseFailAlloc_2445_, 1, v_jps_2435_);
v___x_2444_ = v_reuseFailAlloc_2445_;
goto v_reusejp_2443_;
}
v_reusejp_2443_:
{
return v___x_2444_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(lean_object* v_as_2447_, size_t v_i_2448_, size_t v_stop_2449_, lean_object* v_b_2450_){
_start:
{
uint8_t v___x_2451_; 
v___x_2451_ = lean_usize_dec_eq(v_i_2448_, v_stop_2449_);
if (v___x_2451_ == 0)
{
lean_object* v___x_2452_; lean_object* v___x_2453_; size_t v___x_2454_; size_t v___x_2455_; 
v___x_2452_ = lean_array_uget_borrowed(v_as_2447_, v_i_2448_);
lean_inc(v___x_2452_);
v___x_2453_ = l_Lean_IR_LocalContext_addParam(v_b_2450_, v___x_2452_);
v___x_2454_ = ((size_t)1ULL);
v___x_2455_ = lean_usize_add(v_i_2448_, v___x_2454_);
v_i_2448_ = v___x_2455_;
v_b_2450_ = v___x_2453_;
goto _start;
}
else
{
return v_b_2450_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0___boxed(lean_object* v_as_2457_, lean_object* v_i_2458_, lean_object* v_stop_2459_, lean_object* v_b_2460_){
_start:
{
size_t v_i_boxed_2461_; size_t v_stop_boxed_2462_; lean_object* v_res_2463_; 
v_i_boxed_2461_ = lean_unbox_usize(v_i_2458_);
lean_dec(v_i_2458_);
v_stop_boxed_2462_ = lean_unbox_usize(v_stop_2459_);
lean_dec(v_stop_2459_);
v_res_2463_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(v_as_2457_, v_i_boxed_2461_, v_stop_boxed_2462_, v_b_2460_);
lean_dec_ref(v_as_2457_);
return v_res_2463_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParams(lean_object* v_ctx_2464_, lean_object* v_ps_2465_){
_start:
{
lean_object* v___x_2466_; lean_object* v___x_2467_; uint8_t v___x_2468_; 
v___x_2466_ = lean_unsigned_to_nat(0u);
v___x_2467_ = lean_array_get_size(v_ps_2465_);
v___x_2468_ = lean_nat_dec_lt(v___x_2466_, v___x_2467_);
if (v___x_2468_ == 0)
{
return v_ctx_2464_;
}
else
{
size_t v___x_2469_; size_t v___x_2470_; lean_object* v___x_2471_; 
v___x_2469_ = ((size_t)0ULL);
v___x_2470_ = lean_usize_of_nat(v___x_2467_);
v___x_2471_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(v_ps_2465_, v___x_2469_, v___x_2470_, v_ctx_2464_);
return v___x_2471_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParams___boxed(lean_object* v_ctx_2472_, lean_object* v_ps_2473_){
_start:
{
lean_object* v_res_2474_; 
v_res_2474_ = l_Lean_IR_LocalContext_addParams(v_ctx_2472_, v_ps_2473_);
lean_dec_ref(v_ps_2473_);
return v_res_2474_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isJP(lean_object* v_ctx_2475_, lean_object* v_j_2476_){
_start:
{
lean_object* v_jps_2477_; uint8_t v___x_2478_; 
v_jps_2477_ = lean_ctor_get(v_ctx_2475_, 1);
v___x_2478_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_j_2476_, v_jps_2477_);
return v___x_2478_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isJP___boxed(lean_object* v_ctx_2479_, lean_object* v_j_2480_){
_start:
{
uint8_t v_res_2481_; lean_object* v_r_2482_; 
v_res_2481_ = l_Lean_IR_LocalContext_isJP(v_ctx_2479_, v_j_2480_);
lean_dec(v_j_2480_);
lean_dec_ref(v_ctx_2479_);
v_r_2482_ = lean_box(v_res_2481_);
return v_r_2482_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(lean_object* v_t_2483_, lean_object* v_k_2484_){
_start:
{
if (lean_obj_tag(v_t_2483_) == 0)
{
lean_object* v_k_2485_; lean_object* v_v_2486_; lean_object* v_l_2487_; lean_object* v_r_2488_; uint8_t v___x_2489_; 
v_k_2485_ = lean_ctor_get(v_t_2483_, 1);
v_v_2486_ = lean_ctor_get(v_t_2483_, 2);
v_l_2487_ = lean_ctor_get(v_t_2483_, 3);
v_r_2488_ = lean_ctor_get(v_t_2483_, 4);
v___x_2489_ = lean_nat_dec_lt(v_k_2484_, v_k_2485_);
if (v___x_2489_ == 0)
{
uint8_t v___x_2490_; 
v___x_2490_ = lean_nat_dec_eq(v_k_2484_, v_k_2485_);
if (v___x_2490_ == 0)
{
v_t_2483_ = v_r_2488_;
goto _start;
}
else
{
lean_object* v___x_2492_; 
lean_inc(v_v_2486_);
v___x_2492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2492_, 0, v_v_2486_);
return v___x_2492_;
}
}
else
{
v_t_2483_ = v_l_2487_;
goto _start;
}
}
else
{
lean_object* v___x_2494_; 
v___x_2494_ = lean_box(0);
return v___x_2494_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg___boxed(lean_object* v_t_2495_, lean_object* v_k_2496_){
_start:
{
lean_object* v_res_2497_; 
v_res_2497_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_t_2495_, v_k_2496_);
lean_dec(v_k_2496_);
lean_dec(v_t_2495_);
return v_res_2497_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPBody(lean_object* v_ctx_2498_, lean_object* v_j_2499_){
_start:
{
lean_object* v_jps_2500_; lean_object* v___x_2501_; 
v_jps_2500_ = lean_ctor_get(v_ctx_2498_, 1);
v___x_2501_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_jps_2500_, v_j_2499_);
if (lean_obj_tag(v___x_2501_) == 0)
{
lean_object* v___x_2502_; 
v___x_2502_ = lean_box(0);
return v___x_2502_;
}
else
{
lean_object* v_val_2503_; lean_object* v___x_2505_; uint8_t v_isShared_2506_; uint8_t v_isSharedCheck_2511_; 
v_val_2503_ = lean_ctor_get(v___x_2501_, 0);
v_isSharedCheck_2511_ = !lean_is_exclusive(v___x_2501_);
if (v_isSharedCheck_2511_ == 0)
{
v___x_2505_ = v___x_2501_;
v_isShared_2506_ = v_isSharedCheck_2511_;
goto v_resetjp_2504_;
}
else
{
lean_inc(v_val_2503_);
lean_dec(v___x_2501_);
v___x_2505_ = lean_box(0);
v_isShared_2506_ = v_isSharedCheck_2511_;
goto v_resetjp_2504_;
}
v_resetjp_2504_:
{
lean_object* v_snd_2507_; lean_object* v___x_2509_; 
v_snd_2507_ = lean_ctor_get(v_val_2503_, 1);
lean_inc(v_snd_2507_);
lean_dec(v_val_2503_);
if (v_isShared_2506_ == 0)
{
lean_ctor_set(v___x_2505_, 0, v_snd_2507_);
v___x_2509_ = v___x_2505_;
goto v_reusejp_2508_;
}
else
{
lean_object* v_reuseFailAlloc_2510_; 
v_reuseFailAlloc_2510_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2510_, 0, v_snd_2507_);
v___x_2509_ = v_reuseFailAlloc_2510_;
goto v_reusejp_2508_;
}
v_reusejp_2508_:
{
return v___x_2509_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPBody___boxed(lean_object* v_ctx_2512_, lean_object* v_j_2513_){
_start:
{
lean_object* v_res_2514_; 
v_res_2514_ = l_Lean_IR_LocalContext_getJPBody(v_ctx_2512_, v_j_2513_);
lean_dec(v_j_2513_);
lean_dec_ref(v_ctx_2512_);
return v_res_2514_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0(lean_object* v_00_u03b4_2515_, lean_object* v_t_2516_, lean_object* v_k_2517_){
_start:
{
lean_object* v___x_2518_; 
v___x_2518_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_t_2516_, v_k_2517_);
return v___x_2518_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___boxed(lean_object* v_00_u03b4_2519_, lean_object* v_t_2520_, lean_object* v_k_2521_){
_start:
{
lean_object* v_res_2522_; 
v_res_2522_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0(v_00_u03b4_2519_, v_t_2520_, v_k_2521_);
lean_dec(v_k_2521_);
lean_dec(v_t_2520_);
return v_res_2522_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPParams(lean_object* v_ctx_2523_, lean_object* v_j_2524_){
_start:
{
lean_object* v_jps_2525_; lean_object* v___x_2526_; 
v_jps_2525_ = lean_ctor_get(v_ctx_2523_, 1);
v___x_2526_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_jps_2525_, v_j_2524_);
if (lean_obj_tag(v___x_2526_) == 0)
{
lean_object* v___x_2527_; 
v___x_2527_ = lean_box(0);
return v___x_2527_;
}
else
{
lean_object* v_val_2528_; lean_object* v___x_2530_; uint8_t v_isShared_2531_; uint8_t v_isSharedCheck_2536_; 
v_val_2528_ = lean_ctor_get(v___x_2526_, 0);
v_isSharedCheck_2536_ = !lean_is_exclusive(v___x_2526_);
if (v_isSharedCheck_2536_ == 0)
{
v___x_2530_ = v___x_2526_;
v_isShared_2531_ = v_isSharedCheck_2536_;
goto v_resetjp_2529_;
}
else
{
lean_inc(v_val_2528_);
lean_dec(v___x_2526_);
v___x_2530_ = lean_box(0);
v_isShared_2531_ = v_isSharedCheck_2536_;
goto v_resetjp_2529_;
}
v_resetjp_2529_:
{
lean_object* v_fst_2532_; lean_object* v___x_2534_; 
v_fst_2532_ = lean_ctor_get(v_val_2528_, 0);
lean_inc(v_fst_2532_);
lean_dec(v_val_2528_);
if (v_isShared_2531_ == 0)
{
lean_ctor_set(v___x_2530_, 0, v_fst_2532_);
v___x_2534_ = v___x_2530_;
goto v_reusejp_2533_;
}
else
{
lean_object* v_reuseFailAlloc_2535_; 
v_reuseFailAlloc_2535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2535_, 0, v_fst_2532_);
v___x_2534_ = v_reuseFailAlloc_2535_;
goto v_reusejp_2533_;
}
v_reusejp_2533_:
{
return v___x_2534_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPParams___boxed(lean_object* v_ctx_2537_, lean_object* v_j_2538_){
_start:
{
lean_object* v_res_2539_; 
v_res_2539_ = l_Lean_IR_LocalContext_getJPParams(v_ctx_2537_, v_j_2538_);
lean_dec(v_j_2538_);
lean_dec_ref(v_ctx_2537_);
return v_res_2539_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isParam(lean_object* v_ctx_2540_, lean_object* v_x_2541_){
_start:
{
lean_object* v_vars_2542_; lean_object* v___x_2543_; 
v_vars_2542_ = lean_ctor_get(v_ctx_2540_, 0);
v___x_2543_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_2542_, v_x_2541_);
if (lean_obj_tag(v___x_2543_) == 1)
{
lean_object* v_val_2544_; 
v_val_2544_ = lean_ctor_get(v___x_2543_, 0);
lean_inc(v_val_2544_);
lean_dec_ref_known(v___x_2543_, 1);
if (lean_obj_tag(v_val_2544_) == 0)
{
uint8_t v___x_2545_; 
lean_dec_ref_known(v_val_2544_, 1);
v___x_2545_ = 1;
return v___x_2545_;
}
else
{
uint8_t v___x_2546_; 
lean_dec(v_val_2544_);
v___x_2546_ = 0;
return v___x_2546_;
}
}
else
{
uint8_t v___x_2547_; 
lean_dec(v___x_2543_);
v___x_2547_ = 0;
return v___x_2547_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isParam___boxed(lean_object* v_ctx_2548_, lean_object* v_x_2549_){
_start:
{
uint8_t v_res_2550_; lean_object* v_r_2551_; 
v_res_2550_ = l_Lean_IR_LocalContext_isParam(v_ctx_2548_, v_x_2549_);
lean_dec(v_x_2549_);
lean_dec_ref(v_ctx_2548_);
v_r_2551_ = lean_box(v_res_2550_);
return v_r_2551_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isLocalVar(lean_object* v_ctx_2552_, lean_object* v_x_2553_){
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
if (lean_obj_tag(v_val_2556_) == 1)
{
uint8_t v___x_2557_; 
lean_dec_ref_known(v_val_2556_, 2);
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
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isLocalVar___boxed(lean_object* v_ctx_2560_, lean_object* v_x_2561_){
_start:
{
uint8_t v_res_2562_; lean_object* v_r_2563_; 
v_res_2562_ = l_Lean_IR_LocalContext_isLocalVar(v_ctx_2560_, v_x_2561_);
lean_dec(v_x_2561_);
lean_dec_ref(v_ctx_2560_);
v_r_2563_ = lean_box(v_res_2562_);
return v_r_2563_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(lean_object* v_k_2564_, lean_object* v_t_2565_){
_start:
{
if (lean_obj_tag(v_t_2565_) == 0)
{
lean_object* v_k_2566_; lean_object* v_v_2567_; lean_object* v_l_2568_; lean_object* v_r_2569_; lean_object* v___x_2571_; uint8_t v_isShared_2572_; uint8_t v_isSharedCheck_3224_; 
v_k_2566_ = lean_ctor_get(v_t_2565_, 1);
v_v_2567_ = lean_ctor_get(v_t_2565_, 2);
v_l_2568_ = lean_ctor_get(v_t_2565_, 3);
v_r_2569_ = lean_ctor_get(v_t_2565_, 4);
v_isSharedCheck_3224_ = !lean_is_exclusive(v_t_2565_);
if (v_isSharedCheck_3224_ == 0)
{
lean_object* v_unused_3225_; 
v_unused_3225_ = lean_ctor_get(v_t_2565_, 0);
lean_dec(v_unused_3225_);
v___x_2571_ = v_t_2565_;
v_isShared_2572_ = v_isSharedCheck_3224_;
goto v_resetjp_2570_;
}
else
{
lean_inc(v_r_2569_);
lean_inc(v_l_2568_);
lean_inc(v_v_2567_);
lean_inc(v_k_2566_);
lean_dec(v_t_2565_);
v___x_2571_ = lean_box(0);
v_isShared_2572_ = v_isSharedCheck_3224_;
goto v_resetjp_2570_;
}
v_resetjp_2570_:
{
uint8_t v___x_2573_; 
v___x_2573_ = lean_nat_dec_lt(v_k_2564_, v_k_2566_);
if (v___x_2573_ == 0)
{
uint8_t v___x_2574_; 
v___x_2574_ = lean_nat_dec_eq(v_k_2564_, v_k_2566_);
if (v___x_2574_ == 0)
{
lean_object* v_impl_2575_; lean_object* v___x_2576_; 
v_impl_2575_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_2564_, v_r_2569_);
v___x_2576_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_2575_) == 0)
{
if (lean_obj_tag(v_l_2568_) == 0)
{
lean_object* v_size_2577_; lean_object* v_size_2578_; lean_object* v_k_2579_; lean_object* v_v_2580_; lean_object* v_l_2581_; lean_object* v_r_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; uint8_t v___x_2585_; 
v_size_2577_ = lean_ctor_get(v_impl_2575_, 0);
v_size_2578_ = lean_ctor_get(v_l_2568_, 0);
v_k_2579_ = lean_ctor_get(v_l_2568_, 1);
v_v_2580_ = lean_ctor_get(v_l_2568_, 2);
v_l_2581_ = lean_ctor_get(v_l_2568_, 3);
v_r_2582_ = lean_ctor_get(v_l_2568_, 4);
lean_inc(v_r_2582_);
v___x_2583_ = lean_unsigned_to_nat(3u);
v___x_2584_ = lean_nat_mul(v___x_2583_, v_size_2577_);
v___x_2585_ = lean_nat_dec_lt(v___x_2584_, v_size_2578_);
lean_dec(v___x_2584_);
if (v___x_2585_ == 0)
{
lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2589_; 
lean_dec(v_r_2582_);
v___x_2586_ = lean_nat_add(v___x_2576_, v_size_2578_);
v___x_2587_ = lean_nat_add(v___x_2586_, v_size_2577_);
lean_dec(v___x_2586_);
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 4, v_impl_2575_);
lean_ctor_set(v___x_2571_, 0, v___x_2587_);
v___x_2589_ = v___x_2571_;
goto v_reusejp_2588_;
}
else
{
lean_object* v_reuseFailAlloc_2590_; 
v_reuseFailAlloc_2590_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2590_, 0, v___x_2587_);
lean_ctor_set(v_reuseFailAlloc_2590_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_2590_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_2590_, 3, v_l_2568_);
lean_ctor_set(v_reuseFailAlloc_2590_, 4, v_impl_2575_);
v___x_2589_ = v_reuseFailAlloc_2590_;
goto v_reusejp_2588_;
}
v_reusejp_2588_:
{
return v___x_2589_;
}
}
else
{
lean_object* v___x_2592_; uint8_t v_isShared_2593_; uint8_t v_isSharedCheck_2656_; 
lean_inc(v_l_2581_);
lean_inc(v_v_2580_);
lean_inc(v_k_2579_);
lean_inc(v_size_2578_);
v_isSharedCheck_2656_ = !lean_is_exclusive(v_l_2568_);
if (v_isSharedCheck_2656_ == 0)
{
lean_object* v_unused_2657_; lean_object* v_unused_2658_; lean_object* v_unused_2659_; lean_object* v_unused_2660_; lean_object* v_unused_2661_; 
v_unused_2657_ = lean_ctor_get(v_l_2568_, 4);
lean_dec(v_unused_2657_);
v_unused_2658_ = lean_ctor_get(v_l_2568_, 3);
lean_dec(v_unused_2658_);
v_unused_2659_ = lean_ctor_get(v_l_2568_, 2);
lean_dec(v_unused_2659_);
v_unused_2660_ = lean_ctor_get(v_l_2568_, 1);
lean_dec(v_unused_2660_);
v_unused_2661_ = lean_ctor_get(v_l_2568_, 0);
lean_dec(v_unused_2661_);
v___x_2592_ = v_l_2568_;
v_isShared_2593_ = v_isSharedCheck_2656_;
goto v_resetjp_2591_;
}
else
{
lean_dec(v_l_2568_);
v___x_2592_ = lean_box(0);
v_isShared_2593_ = v_isSharedCheck_2656_;
goto v_resetjp_2591_;
}
v_resetjp_2591_:
{
lean_object* v_size_2594_; lean_object* v_size_2595_; lean_object* v_k_2596_; lean_object* v_v_2597_; lean_object* v_l_2598_; lean_object* v_r_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; uint8_t v___x_2602_; 
v_size_2594_ = lean_ctor_get(v_l_2581_, 0);
v_size_2595_ = lean_ctor_get(v_r_2582_, 0);
v_k_2596_ = lean_ctor_get(v_r_2582_, 1);
v_v_2597_ = lean_ctor_get(v_r_2582_, 2);
v_l_2598_ = lean_ctor_get(v_r_2582_, 3);
v_r_2599_ = lean_ctor_get(v_r_2582_, 4);
v___x_2600_ = lean_unsigned_to_nat(2u);
v___x_2601_ = lean_nat_mul(v___x_2600_, v_size_2594_);
v___x_2602_ = lean_nat_dec_lt(v_size_2595_, v___x_2601_);
lean_dec(v___x_2601_);
if (v___x_2602_ == 0)
{
lean_object* v___x_2604_; uint8_t v_isShared_2605_; uint8_t v_isSharedCheck_2631_; 
lean_inc(v_r_2599_);
lean_inc(v_l_2598_);
lean_inc(v_v_2597_);
lean_inc(v_k_2596_);
v_isSharedCheck_2631_ = !lean_is_exclusive(v_r_2582_);
if (v_isSharedCheck_2631_ == 0)
{
lean_object* v_unused_2632_; lean_object* v_unused_2633_; lean_object* v_unused_2634_; lean_object* v_unused_2635_; lean_object* v_unused_2636_; 
v_unused_2632_ = lean_ctor_get(v_r_2582_, 4);
lean_dec(v_unused_2632_);
v_unused_2633_ = lean_ctor_get(v_r_2582_, 3);
lean_dec(v_unused_2633_);
v_unused_2634_ = lean_ctor_get(v_r_2582_, 2);
lean_dec(v_unused_2634_);
v_unused_2635_ = lean_ctor_get(v_r_2582_, 1);
lean_dec(v_unused_2635_);
v_unused_2636_ = lean_ctor_get(v_r_2582_, 0);
lean_dec(v_unused_2636_);
v___x_2604_ = v_r_2582_;
v_isShared_2605_ = v_isSharedCheck_2631_;
goto v_resetjp_2603_;
}
else
{
lean_dec(v_r_2582_);
v___x_2604_ = lean_box(0);
v_isShared_2605_ = v_isSharedCheck_2631_;
goto v_resetjp_2603_;
}
v_resetjp_2603_:
{
lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___y_2609_; lean_object* v___y_2610_; lean_object* v___y_2611_; lean_object* v___x_2619_; lean_object* v___y_2621_; 
v___x_2606_ = lean_nat_add(v___x_2576_, v_size_2578_);
lean_dec(v_size_2578_);
v___x_2607_ = lean_nat_add(v___x_2606_, v_size_2577_);
lean_dec(v___x_2606_);
v___x_2619_ = lean_nat_add(v___x_2576_, v_size_2594_);
if (lean_obj_tag(v_l_2598_) == 0)
{
lean_object* v_size_2629_; 
v_size_2629_ = lean_ctor_get(v_l_2598_, 0);
lean_inc(v_size_2629_);
v___y_2621_ = v_size_2629_;
goto v___jp_2620_;
}
else
{
lean_object* v___x_2630_; 
v___x_2630_ = lean_unsigned_to_nat(0u);
v___y_2621_ = v___x_2630_;
goto v___jp_2620_;
}
v___jp_2608_:
{
lean_object* v___x_2612_; lean_object* v___x_2614_; 
v___x_2612_ = lean_nat_add(v___y_2609_, v___y_2611_);
lean_dec(v___y_2611_);
lean_dec(v___y_2609_);
if (v_isShared_2605_ == 0)
{
lean_ctor_set(v___x_2604_, 4, v_impl_2575_);
lean_ctor_set(v___x_2604_, 3, v_r_2599_);
lean_ctor_set(v___x_2604_, 2, v_v_2567_);
lean_ctor_set(v___x_2604_, 1, v_k_2566_);
lean_ctor_set(v___x_2604_, 0, v___x_2612_);
v___x_2614_ = v___x_2604_;
goto v_reusejp_2613_;
}
else
{
lean_object* v_reuseFailAlloc_2618_; 
v_reuseFailAlloc_2618_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2618_, 0, v___x_2612_);
lean_ctor_set(v_reuseFailAlloc_2618_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_2618_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_2618_, 3, v_r_2599_);
lean_ctor_set(v_reuseFailAlloc_2618_, 4, v_impl_2575_);
v___x_2614_ = v_reuseFailAlloc_2618_;
goto v_reusejp_2613_;
}
v_reusejp_2613_:
{
lean_object* v___x_2616_; 
if (v_isShared_2593_ == 0)
{
lean_ctor_set(v___x_2592_, 4, v___x_2614_);
lean_ctor_set(v___x_2592_, 3, v___y_2610_);
lean_ctor_set(v___x_2592_, 2, v_v_2597_);
lean_ctor_set(v___x_2592_, 1, v_k_2596_);
lean_ctor_set(v___x_2592_, 0, v___x_2607_);
v___x_2616_ = v___x_2592_;
goto v_reusejp_2615_;
}
else
{
lean_object* v_reuseFailAlloc_2617_; 
v_reuseFailAlloc_2617_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2617_, 0, v___x_2607_);
lean_ctor_set(v_reuseFailAlloc_2617_, 1, v_k_2596_);
lean_ctor_set(v_reuseFailAlloc_2617_, 2, v_v_2597_);
lean_ctor_set(v_reuseFailAlloc_2617_, 3, v___y_2610_);
lean_ctor_set(v_reuseFailAlloc_2617_, 4, v___x_2614_);
v___x_2616_ = v_reuseFailAlloc_2617_;
goto v_reusejp_2615_;
}
v_reusejp_2615_:
{
return v___x_2616_;
}
}
}
v___jp_2620_:
{
lean_object* v___x_2622_; lean_object* v___x_2624_; 
v___x_2622_ = lean_nat_add(v___x_2619_, v___y_2621_);
lean_dec(v___y_2621_);
lean_dec(v___x_2619_);
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 4, v_l_2598_);
lean_ctor_set(v___x_2571_, 3, v_l_2581_);
lean_ctor_set(v___x_2571_, 2, v_v_2580_);
lean_ctor_set(v___x_2571_, 1, v_k_2579_);
lean_ctor_set(v___x_2571_, 0, v___x_2622_);
v___x_2624_ = v___x_2571_;
goto v_reusejp_2623_;
}
else
{
lean_object* v_reuseFailAlloc_2628_; 
v_reuseFailAlloc_2628_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2628_, 0, v___x_2622_);
lean_ctor_set(v_reuseFailAlloc_2628_, 1, v_k_2579_);
lean_ctor_set(v_reuseFailAlloc_2628_, 2, v_v_2580_);
lean_ctor_set(v_reuseFailAlloc_2628_, 3, v_l_2581_);
lean_ctor_set(v_reuseFailAlloc_2628_, 4, v_l_2598_);
v___x_2624_ = v_reuseFailAlloc_2628_;
goto v_reusejp_2623_;
}
v_reusejp_2623_:
{
lean_object* v___x_2625_; 
v___x_2625_ = lean_nat_add(v___x_2576_, v_size_2577_);
if (lean_obj_tag(v_r_2599_) == 0)
{
lean_object* v_size_2626_; 
v_size_2626_ = lean_ctor_get(v_r_2599_, 0);
lean_inc(v_size_2626_);
v___y_2609_ = v___x_2625_;
v___y_2610_ = v___x_2624_;
v___y_2611_ = v_size_2626_;
goto v___jp_2608_;
}
else
{
lean_object* v___x_2627_; 
v___x_2627_ = lean_unsigned_to_nat(0u);
v___y_2609_ = v___x_2625_;
v___y_2610_ = v___x_2624_;
v___y_2611_ = v___x_2627_;
goto v___jp_2608_;
}
}
}
}
}
else
{
lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2642_; 
lean_del_object(v___x_2571_);
v___x_2637_ = lean_nat_add(v___x_2576_, v_size_2578_);
lean_dec(v_size_2578_);
v___x_2638_ = lean_nat_add(v___x_2637_, v_size_2577_);
lean_dec(v___x_2637_);
v___x_2639_ = lean_nat_add(v___x_2576_, v_size_2577_);
v___x_2640_ = lean_nat_add(v___x_2639_, v_size_2595_);
lean_dec(v___x_2639_);
lean_inc_ref(v_impl_2575_);
if (v_isShared_2593_ == 0)
{
lean_ctor_set(v___x_2592_, 4, v_impl_2575_);
lean_ctor_set(v___x_2592_, 3, v_r_2582_);
lean_ctor_set(v___x_2592_, 2, v_v_2567_);
lean_ctor_set(v___x_2592_, 1, v_k_2566_);
lean_ctor_set(v___x_2592_, 0, v___x_2640_);
v___x_2642_ = v___x_2592_;
goto v_reusejp_2641_;
}
else
{
lean_object* v_reuseFailAlloc_2655_; 
v_reuseFailAlloc_2655_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2655_, 0, v___x_2640_);
lean_ctor_set(v_reuseFailAlloc_2655_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_2655_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_2655_, 3, v_r_2582_);
lean_ctor_set(v_reuseFailAlloc_2655_, 4, v_impl_2575_);
v___x_2642_ = v_reuseFailAlloc_2655_;
goto v_reusejp_2641_;
}
v_reusejp_2641_:
{
lean_object* v___x_2644_; uint8_t v_isShared_2645_; uint8_t v_isSharedCheck_2649_; 
v_isSharedCheck_2649_ = !lean_is_exclusive(v_impl_2575_);
if (v_isSharedCheck_2649_ == 0)
{
lean_object* v_unused_2650_; lean_object* v_unused_2651_; lean_object* v_unused_2652_; lean_object* v_unused_2653_; lean_object* v_unused_2654_; 
v_unused_2650_ = lean_ctor_get(v_impl_2575_, 4);
lean_dec(v_unused_2650_);
v_unused_2651_ = lean_ctor_get(v_impl_2575_, 3);
lean_dec(v_unused_2651_);
v_unused_2652_ = lean_ctor_get(v_impl_2575_, 2);
lean_dec(v_unused_2652_);
v_unused_2653_ = lean_ctor_get(v_impl_2575_, 1);
lean_dec(v_unused_2653_);
v_unused_2654_ = lean_ctor_get(v_impl_2575_, 0);
lean_dec(v_unused_2654_);
v___x_2644_ = v_impl_2575_;
v_isShared_2645_ = v_isSharedCheck_2649_;
goto v_resetjp_2643_;
}
else
{
lean_dec(v_impl_2575_);
v___x_2644_ = lean_box(0);
v_isShared_2645_ = v_isSharedCheck_2649_;
goto v_resetjp_2643_;
}
v_resetjp_2643_:
{
lean_object* v___x_2647_; 
if (v_isShared_2645_ == 0)
{
lean_ctor_set(v___x_2644_, 4, v___x_2642_);
lean_ctor_set(v___x_2644_, 3, v_l_2581_);
lean_ctor_set(v___x_2644_, 2, v_v_2580_);
lean_ctor_set(v___x_2644_, 1, v_k_2579_);
lean_ctor_set(v___x_2644_, 0, v___x_2638_);
v___x_2647_ = v___x_2644_;
goto v_reusejp_2646_;
}
else
{
lean_object* v_reuseFailAlloc_2648_; 
v_reuseFailAlloc_2648_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2648_, 0, v___x_2638_);
lean_ctor_set(v_reuseFailAlloc_2648_, 1, v_k_2579_);
lean_ctor_set(v_reuseFailAlloc_2648_, 2, v_v_2580_);
lean_ctor_set(v_reuseFailAlloc_2648_, 3, v_l_2581_);
lean_ctor_set(v_reuseFailAlloc_2648_, 4, v___x_2642_);
v___x_2647_ = v_reuseFailAlloc_2648_;
goto v_reusejp_2646_;
}
v_reusejp_2646_:
{
return v___x_2647_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_2662_; lean_object* v___x_2663_; lean_object* v___x_2665_; 
v_size_2662_ = lean_ctor_get(v_impl_2575_, 0);
v___x_2663_ = lean_nat_add(v___x_2576_, v_size_2662_);
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 4, v_impl_2575_);
lean_ctor_set(v___x_2571_, 0, v___x_2663_);
v___x_2665_ = v___x_2571_;
goto v_reusejp_2664_;
}
else
{
lean_object* v_reuseFailAlloc_2666_; 
v_reuseFailAlloc_2666_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2666_, 0, v___x_2663_);
lean_ctor_set(v_reuseFailAlloc_2666_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_2666_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_2666_, 3, v_l_2568_);
lean_ctor_set(v_reuseFailAlloc_2666_, 4, v_impl_2575_);
v___x_2665_ = v_reuseFailAlloc_2666_;
goto v_reusejp_2664_;
}
v_reusejp_2664_:
{
return v___x_2665_;
}
}
}
else
{
if (lean_obj_tag(v_l_2568_) == 0)
{
lean_object* v_l_2667_; 
v_l_2667_ = lean_ctor_get(v_l_2568_, 3);
if (lean_obj_tag(v_l_2667_) == 0)
{
lean_object* v_r_2668_; 
lean_inc_ref(v_l_2667_);
v_r_2668_ = lean_ctor_get(v_l_2568_, 4);
lean_inc(v_r_2668_);
if (lean_obj_tag(v_r_2668_) == 0)
{
lean_object* v_size_2669_; lean_object* v_k_2670_; lean_object* v_v_2671_; lean_object* v___x_2673_; uint8_t v_isShared_2674_; uint8_t v_isSharedCheck_2684_; 
v_size_2669_ = lean_ctor_get(v_l_2568_, 0);
v_k_2670_ = lean_ctor_get(v_l_2568_, 1);
v_v_2671_ = lean_ctor_get(v_l_2568_, 2);
v_isSharedCheck_2684_ = !lean_is_exclusive(v_l_2568_);
if (v_isSharedCheck_2684_ == 0)
{
lean_object* v_unused_2685_; lean_object* v_unused_2686_; 
v_unused_2685_ = lean_ctor_get(v_l_2568_, 4);
lean_dec(v_unused_2685_);
v_unused_2686_ = lean_ctor_get(v_l_2568_, 3);
lean_dec(v_unused_2686_);
v___x_2673_ = v_l_2568_;
v_isShared_2674_ = v_isSharedCheck_2684_;
goto v_resetjp_2672_;
}
else
{
lean_inc(v_v_2671_);
lean_inc(v_k_2670_);
lean_inc(v_size_2669_);
lean_dec(v_l_2568_);
v___x_2673_ = lean_box(0);
v_isShared_2674_ = v_isSharedCheck_2684_;
goto v_resetjp_2672_;
}
v_resetjp_2672_:
{
lean_object* v_size_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2679_; 
v_size_2675_ = lean_ctor_get(v_r_2668_, 0);
v___x_2676_ = lean_nat_add(v___x_2576_, v_size_2669_);
lean_dec(v_size_2669_);
v___x_2677_ = lean_nat_add(v___x_2576_, v_size_2675_);
if (v_isShared_2674_ == 0)
{
lean_ctor_set(v___x_2673_, 4, v_impl_2575_);
lean_ctor_set(v___x_2673_, 3, v_r_2668_);
lean_ctor_set(v___x_2673_, 2, v_v_2567_);
lean_ctor_set(v___x_2673_, 1, v_k_2566_);
lean_ctor_set(v___x_2673_, 0, v___x_2677_);
v___x_2679_ = v___x_2673_;
goto v_reusejp_2678_;
}
else
{
lean_object* v_reuseFailAlloc_2683_; 
v_reuseFailAlloc_2683_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2683_, 0, v___x_2677_);
lean_ctor_set(v_reuseFailAlloc_2683_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_2683_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_2683_, 3, v_r_2668_);
lean_ctor_set(v_reuseFailAlloc_2683_, 4, v_impl_2575_);
v___x_2679_ = v_reuseFailAlloc_2683_;
goto v_reusejp_2678_;
}
v_reusejp_2678_:
{
lean_object* v___x_2681_; 
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 4, v___x_2679_);
lean_ctor_set(v___x_2571_, 3, v_l_2667_);
lean_ctor_set(v___x_2571_, 2, v_v_2671_);
lean_ctor_set(v___x_2571_, 1, v_k_2670_);
lean_ctor_set(v___x_2571_, 0, v___x_2676_);
v___x_2681_ = v___x_2571_;
goto v_reusejp_2680_;
}
else
{
lean_object* v_reuseFailAlloc_2682_; 
v_reuseFailAlloc_2682_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2682_, 0, v___x_2676_);
lean_ctor_set(v_reuseFailAlloc_2682_, 1, v_k_2670_);
lean_ctor_set(v_reuseFailAlloc_2682_, 2, v_v_2671_);
lean_ctor_set(v_reuseFailAlloc_2682_, 3, v_l_2667_);
lean_ctor_set(v_reuseFailAlloc_2682_, 4, v___x_2679_);
v___x_2681_ = v_reuseFailAlloc_2682_;
goto v_reusejp_2680_;
}
v_reusejp_2680_:
{
return v___x_2681_;
}
}
}
}
else
{
lean_object* v_k_2687_; lean_object* v_v_2688_; lean_object* v___x_2690_; uint8_t v_isShared_2691_; uint8_t v_isSharedCheck_2699_; 
v_k_2687_ = lean_ctor_get(v_l_2568_, 1);
v_v_2688_ = lean_ctor_get(v_l_2568_, 2);
v_isSharedCheck_2699_ = !lean_is_exclusive(v_l_2568_);
if (v_isSharedCheck_2699_ == 0)
{
lean_object* v_unused_2700_; lean_object* v_unused_2701_; lean_object* v_unused_2702_; 
v_unused_2700_ = lean_ctor_get(v_l_2568_, 4);
lean_dec(v_unused_2700_);
v_unused_2701_ = lean_ctor_get(v_l_2568_, 3);
lean_dec(v_unused_2701_);
v_unused_2702_ = lean_ctor_get(v_l_2568_, 0);
lean_dec(v_unused_2702_);
v___x_2690_ = v_l_2568_;
v_isShared_2691_ = v_isSharedCheck_2699_;
goto v_resetjp_2689_;
}
else
{
lean_inc(v_v_2688_);
lean_inc(v_k_2687_);
lean_dec(v_l_2568_);
v___x_2690_ = lean_box(0);
v_isShared_2691_ = v_isSharedCheck_2699_;
goto v_resetjp_2689_;
}
v_resetjp_2689_:
{
lean_object* v___x_2692_; lean_object* v___x_2694_; 
v___x_2692_ = lean_unsigned_to_nat(3u);
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 3, v_r_2668_);
lean_ctor_set(v___x_2690_, 2, v_v_2567_);
lean_ctor_set(v___x_2690_, 1, v_k_2566_);
lean_ctor_set(v___x_2690_, 0, v___x_2576_);
v___x_2694_ = v___x_2690_;
goto v_reusejp_2693_;
}
else
{
lean_object* v_reuseFailAlloc_2698_; 
v_reuseFailAlloc_2698_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2698_, 0, v___x_2576_);
lean_ctor_set(v_reuseFailAlloc_2698_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_2698_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_2698_, 3, v_r_2668_);
lean_ctor_set(v_reuseFailAlloc_2698_, 4, v_r_2668_);
v___x_2694_ = v_reuseFailAlloc_2698_;
goto v_reusejp_2693_;
}
v_reusejp_2693_:
{
lean_object* v___x_2696_; 
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 4, v___x_2694_);
lean_ctor_set(v___x_2571_, 3, v_l_2667_);
lean_ctor_set(v___x_2571_, 2, v_v_2688_);
lean_ctor_set(v___x_2571_, 1, v_k_2687_);
lean_ctor_set(v___x_2571_, 0, v___x_2692_);
v___x_2696_ = v___x_2571_;
goto v_reusejp_2695_;
}
else
{
lean_object* v_reuseFailAlloc_2697_; 
v_reuseFailAlloc_2697_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2697_, 0, v___x_2692_);
lean_ctor_set(v_reuseFailAlloc_2697_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_2697_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_2697_, 3, v_l_2667_);
lean_ctor_set(v_reuseFailAlloc_2697_, 4, v___x_2694_);
v___x_2696_ = v_reuseFailAlloc_2697_;
goto v_reusejp_2695_;
}
v_reusejp_2695_:
{
return v___x_2696_;
}
}
}
}
}
else
{
lean_object* v_r_2703_; 
v_r_2703_ = lean_ctor_get(v_l_2568_, 4);
lean_inc(v_r_2703_);
if (lean_obj_tag(v_r_2703_) == 0)
{
lean_object* v_k_2704_; lean_object* v_v_2705_; lean_object* v___x_2707_; uint8_t v_isShared_2708_; uint8_t v_isSharedCheck_2728_; 
lean_inc(v_l_2667_);
v_k_2704_ = lean_ctor_get(v_l_2568_, 1);
v_v_2705_ = lean_ctor_get(v_l_2568_, 2);
v_isSharedCheck_2728_ = !lean_is_exclusive(v_l_2568_);
if (v_isSharedCheck_2728_ == 0)
{
lean_object* v_unused_2729_; lean_object* v_unused_2730_; lean_object* v_unused_2731_; 
v_unused_2729_ = lean_ctor_get(v_l_2568_, 4);
lean_dec(v_unused_2729_);
v_unused_2730_ = lean_ctor_get(v_l_2568_, 3);
lean_dec(v_unused_2730_);
v_unused_2731_ = lean_ctor_get(v_l_2568_, 0);
lean_dec(v_unused_2731_);
v___x_2707_ = v_l_2568_;
v_isShared_2708_ = v_isSharedCheck_2728_;
goto v_resetjp_2706_;
}
else
{
lean_inc(v_v_2705_);
lean_inc(v_k_2704_);
lean_dec(v_l_2568_);
v___x_2707_ = lean_box(0);
v_isShared_2708_ = v_isSharedCheck_2728_;
goto v_resetjp_2706_;
}
v_resetjp_2706_:
{
lean_object* v_k_2709_; lean_object* v_v_2710_; lean_object* v___x_2712_; uint8_t v_isShared_2713_; uint8_t v_isSharedCheck_2724_; 
v_k_2709_ = lean_ctor_get(v_r_2703_, 1);
v_v_2710_ = lean_ctor_get(v_r_2703_, 2);
v_isSharedCheck_2724_ = !lean_is_exclusive(v_r_2703_);
if (v_isSharedCheck_2724_ == 0)
{
lean_object* v_unused_2725_; lean_object* v_unused_2726_; lean_object* v_unused_2727_; 
v_unused_2725_ = lean_ctor_get(v_r_2703_, 4);
lean_dec(v_unused_2725_);
v_unused_2726_ = lean_ctor_get(v_r_2703_, 3);
lean_dec(v_unused_2726_);
v_unused_2727_ = lean_ctor_get(v_r_2703_, 0);
lean_dec(v_unused_2727_);
v___x_2712_ = v_r_2703_;
v_isShared_2713_ = v_isSharedCheck_2724_;
goto v_resetjp_2711_;
}
else
{
lean_inc(v_v_2710_);
lean_inc(v_k_2709_);
lean_dec(v_r_2703_);
v___x_2712_ = lean_box(0);
v_isShared_2713_ = v_isSharedCheck_2724_;
goto v_resetjp_2711_;
}
v_resetjp_2711_:
{
lean_object* v___x_2714_; lean_object* v___x_2716_; 
v___x_2714_ = lean_unsigned_to_nat(3u);
if (v_isShared_2713_ == 0)
{
lean_ctor_set(v___x_2712_, 4, v_l_2667_);
lean_ctor_set(v___x_2712_, 3, v_l_2667_);
lean_ctor_set(v___x_2712_, 2, v_v_2705_);
lean_ctor_set(v___x_2712_, 1, v_k_2704_);
lean_ctor_set(v___x_2712_, 0, v___x_2576_);
v___x_2716_ = v___x_2712_;
goto v_reusejp_2715_;
}
else
{
lean_object* v_reuseFailAlloc_2723_; 
v_reuseFailAlloc_2723_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2723_, 0, v___x_2576_);
lean_ctor_set(v_reuseFailAlloc_2723_, 1, v_k_2704_);
lean_ctor_set(v_reuseFailAlloc_2723_, 2, v_v_2705_);
lean_ctor_set(v_reuseFailAlloc_2723_, 3, v_l_2667_);
lean_ctor_set(v_reuseFailAlloc_2723_, 4, v_l_2667_);
v___x_2716_ = v_reuseFailAlloc_2723_;
goto v_reusejp_2715_;
}
v_reusejp_2715_:
{
lean_object* v___x_2718_; 
if (v_isShared_2708_ == 0)
{
lean_ctor_set(v___x_2707_, 4, v_l_2667_);
lean_ctor_set(v___x_2707_, 2, v_v_2567_);
lean_ctor_set(v___x_2707_, 1, v_k_2566_);
lean_ctor_set(v___x_2707_, 0, v___x_2576_);
v___x_2718_ = v___x_2707_;
goto v_reusejp_2717_;
}
else
{
lean_object* v_reuseFailAlloc_2722_; 
v_reuseFailAlloc_2722_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2722_, 0, v___x_2576_);
lean_ctor_set(v_reuseFailAlloc_2722_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_2722_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_2722_, 3, v_l_2667_);
lean_ctor_set(v_reuseFailAlloc_2722_, 4, v_l_2667_);
v___x_2718_ = v_reuseFailAlloc_2722_;
goto v_reusejp_2717_;
}
v_reusejp_2717_:
{
lean_object* v___x_2720_; 
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 4, v___x_2718_);
lean_ctor_set(v___x_2571_, 3, v___x_2716_);
lean_ctor_set(v___x_2571_, 2, v_v_2710_);
lean_ctor_set(v___x_2571_, 1, v_k_2709_);
lean_ctor_set(v___x_2571_, 0, v___x_2714_);
v___x_2720_ = v___x_2571_;
goto v_reusejp_2719_;
}
else
{
lean_object* v_reuseFailAlloc_2721_; 
v_reuseFailAlloc_2721_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2721_, 0, v___x_2714_);
lean_ctor_set(v_reuseFailAlloc_2721_, 1, v_k_2709_);
lean_ctor_set(v_reuseFailAlloc_2721_, 2, v_v_2710_);
lean_ctor_set(v_reuseFailAlloc_2721_, 3, v___x_2716_);
lean_ctor_set(v_reuseFailAlloc_2721_, 4, v___x_2718_);
v___x_2720_ = v_reuseFailAlloc_2721_;
goto v_reusejp_2719_;
}
v_reusejp_2719_:
{
return v___x_2720_;
}
}
}
}
}
}
else
{
lean_object* v___x_2732_; lean_object* v___x_2734_; 
v___x_2732_ = lean_unsigned_to_nat(2u);
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 4, v_r_2703_);
lean_ctor_set(v___x_2571_, 0, v___x_2732_);
v___x_2734_ = v___x_2571_;
goto v_reusejp_2733_;
}
else
{
lean_object* v_reuseFailAlloc_2735_; 
v_reuseFailAlloc_2735_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2735_, 0, v___x_2732_);
lean_ctor_set(v_reuseFailAlloc_2735_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_2735_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_2735_, 3, v_l_2568_);
lean_ctor_set(v_reuseFailAlloc_2735_, 4, v_r_2703_);
v___x_2734_ = v_reuseFailAlloc_2735_;
goto v_reusejp_2733_;
}
v_reusejp_2733_:
{
return v___x_2734_;
}
}
}
}
else
{
lean_object* v___x_2737_; 
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 4, v_l_2568_);
lean_ctor_set(v___x_2571_, 0, v___x_2576_);
v___x_2737_ = v___x_2571_;
goto v_reusejp_2736_;
}
else
{
lean_object* v_reuseFailAlloc_2738_; 
v_reuseFailAlloc_2738_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2738_, 0, v___x_2576_);
lean_ctor_set(v_reuseFailAlloc_2738_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_2738_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_2738_, 3, v_l_2568_);
lean_ctor_set(v_reuseFailAlloc_2738_, 4, v_l_2568_);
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
lean_del_object(v___x_2571_);
lean_dec(v_v_2567_);
lean_dec(v_k_2566_);
if (lean_obj_tag(v_l_2568_) == 0)
{
if (lean_obj_tag(v_r_2569_) == 0)
{
lean_object* v_size_2739_; lean_object* v_k_2740_; lean_object* v_v_2741_; lean_object* v_l_2742_; lean_object* v_r_2743_; lean_object* v_size_2744_; lean_object* v_k_2745_; lean_object* v_v_2746_; lean_object* v_l_2747_; lean_object* v_r_2748_; lean_object* v___x_2749_; uint8_t v___x_2750_; 
v_size_2739_ = lean_ctor_get(v_l_2568_, 0);
v_k_2740_ = lean_ctor_get(v_l_2568_, 1);
v_v_2741_ = lean_ctor_get(v_l_2568_, 2);
v_l_2742_ = lean_ctor_get(v_l_2568_, 3);
v_r_2743_ = lean_ctor_get(v_l_2568_, 4);
lean_inc(v_r_2743_);
v_size_2744_ = lean_ctor_get(v_r_2569_, 0);
v_k_2745_ = lean_ctor_get(v_r_2569_, 1);
v_v_2746_ = lean_ctor_get(v_r_2569_, 2);
v_l_2747_ = lean_ctor_get(v_r_2569_, 3);
lean_inc(v_l_2747_);
v_r_2748_ = lean_ctor_get(v_r_2569_, 4);
v___x_2749_ = lean_unsigned_to_nat(1u);
v___x_2750_ = lean_nat_dec_lt(v_size_2739_, v_size_2744_);
if (v___x_2750_ == 0)
{
lean_object* v___x_2752_; uint8_t v_isShared_2753_; uint8_t v_isSharedCheck_2886_; 
lean_inc(v_l_2742_);
lean_inc(v_v_2741_);
lean_inc(v_k_2740_);
v_isSharedCheck_2886_ = !lean_is_exclusive(v_l_2568_);
if (v_isSharedCheck_2886_ == 0)
{
lean_object* v_unused_2887_; lean_object* v_unused_2888_; lean_object* v_unused_2889_; lean_object* v_unused_2890_; lean_object* v_unused_2891_; 
v_unused_2887_ = lean_ctor_get(v_l_2568_, 4);
lean_dec(v_unused_2887_);
v_unused_2888_ = lean_ctor_get(v_l_2568_, 3);
lean_dec(v_unused_2888_);
v_unused_2889_ = lean_ctor_get(v_l_2568_, 2);
lean_dec(v_unused_2889_);
v_unused_2890_ = lean_ctor_get(v_l_2568_, 1);
lean_dec(v_unused_2890_);
v_unused_2891_ = lean_ctor_get(v_l_2568_, 0);
lean_dec(v_unused_2891_);
v___x_2752_ = v_l_2568_;
v_isShared_2753_ = v_isSharedCheck_2886_;
goto v_resetjp_2751_;
}
else
{
lean_dec(v_l_2568_);
v___x_2752_ = lean_box(0);
v_isShared_2753_ = v_isSharedCheck_2886_;
goto v_resetjp_2751_;
}
v_resetjp_2751_:
{
lean_object* v___x_2754_; lean_object* v_tree_2755_; 
v___x_2754_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_2740_, v_v_2741_, v_l_2742_, v_r_2743_);
v_tree_2755_ = lean_ctor_get(v___x_2754_, 2);
if (lean_obj_tag(v_tree_2755_) == 0)
{
lean_object* v_k_2756_; lean_object* v_v_2757_; lean_object* v_size_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; uint8_t v___x_2761_; 
lean_inc_ref(v_tree_2755_);
v_k_2756_ = lean_ctor_get(v___x_2754_, 0);
lean_inc(v_k_2756_);
v_v_2757_ = lean_ctor_get(v___x_2754_, 1);
lean_inc(v_v_2757_);
lean_dec_ref(v___x_2754_);
v_size_2758_ = lean_ctor_get(v_tree_2755_, 0);
v___x_2759_ = lean_unsigned_to_nat(3u);
v___x_2760_ = lean_nat_mul(v___x_2759_, v_size_2758_);
v___x_2761_ = lean_nat_dec_lt(v___x_2760_, v_size_2744_);
lean_dec(v___x_2760_);
if (v___x_2761_ == 0)
{
lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2765_; 
lean_dec(v_l_2747_);
v___x_2762_ = lean_nat_add(v___x_2749_, v_size_2758_);
v___x_2763_ = lean_nat_add(v___x_2762_, v_size_2744_);
lean_dec(v___x_2762_);
if (v_isShared_2753_ == 0)
{
lean_ctor_set(v___x_2752_, 4, v_r_2569_);
lean_ctor_set(v___x_2752_, 3, v_tree_2755_);
lean_ctor_set(v___x_2752_, 2, v_v_2757_);
lean_ctor_set(v___x_2752_, 1, v_k_2756_);
lean_ctor_set(v___x_2752_, 0, v___x_2763_);
v___x_2765_ = v___x_2752_;
goto v_reusejp_2764_;
}
else
{
lean_object* v_reuseFailAlloc_2766_; 
v_reuseFailAlloc_2766_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2766_, 0, v___x_2763_);
lean_ctor_set(v_reuseFailAlloc_2766_, 1, v_k_2756_);
lean_ctor_set(v_reuseFailAlloc_2766_, 2, v_v_2757_);
lean_ctor_set(v_reuseFailAlloc_2766_, 3, v_tree_2755_);
lean_ctor_set(v_reuseFailAlloc_2766_, 4, v_r_2569_);
v___x_2765_ = v_reuseFailAlloc_2766_;
goto v_reusejp_2764_;
}
v_reusejp_2764_:
{
return v___x_2765_;
}
}
else
{
lean_object* v___x_2768_; uint8_t v_isShared_2769_; uint8_t v_isSharedCheck_2821_; 
lean_inc(v_r_2748_);
lean_inc(v_v_2746_);
lean_inc(v_k_2745_);
lean_inc(v_size_2744_);
v_isSharedCheck_2821_ = !lean_is_exclusive(v_r_2569_);
if (v_isSharedCheck_2821_ == 0)
{
lean_object* v_unused_2822_; lean_object* v_unused_2823_; lean_object* v_unused_2824_; lean_object* v_unused_2825_; lean_object* v_unused_2826_; 
v_unused_2822_ = lean_ctor_get(v_r_2569_, 4);
lean_dec(v_unused_2822_);
v_unused_2823_ = lean_ctor_get(v_r_2569_, 3);
lean_dec(v_unused_2823_);
v_unused_2824_ = lean_ctor_get(v_r_2569_, 2);
lean_dec(v_unused_2824_);
v_unused_2825_ = lean_ctor_get(v_r_2569_, 1);
lean_dec(v_unused_2825_);
v_unused_2826_ = lean_ctor_get(v_r_2569_, 0);
lean_dec(v_unused_2826_);
v___x_2768_ = v_r_2569_;
v_isShared_2769_ = v_isSharedCheck_2821_;
goto v_resetjp_2767_;
}
else
{
lean_dec(v_r_2569_);
v___x_2768_ = lean_box(0);
v_isShared_2769_ = v_isSharedCheck_2821_;
goto v_resetjp_2767_;
}
v_resetjp_2767_:
{
lean_object* v_size_2770_; lean_object* v_k_2771_; lean_object* v_v_2772_; lean_object* v_l_2773_; lean_object* v_r_2774_; lean_object* v_size_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; uint8_t v___x_2778_; 
v_size_2770_ = lean_ctor_get(v_l_2747_, 0);
v_k_2771_ = lean_ctor_get(v_l_2747_, 1);
v_v_2772_ = lean_ctor_get(v_l_2747_, 2);
v_l_2773_ = lean_ctor_get(v_l_2747_, 3);
v_r_2774_ = lean_ctor_get(v_l_2747_, 4);
v_size_2775_ = lean_ctor_get(v_r_2748_, 0);
v___x_2776_ = lean_unsigned_to_nat(2u);
v___x_2777_ = lean_nat_mul(v___x_2776_, v_size_2775_);
v___x_2778_ = lean_nat_dec_lt(v_size_2770_, v___x_2777_);
lean_dec(v___x_2777_);
if (v___x_2778_ == 0)
{
lean_object* v___x_2780_; uint8_t v_isShared_2781_; uint8_t v_isSharedCheck_2806_; 
lean_inc(v_r_2774_);
lean_inc(v_l_2773_);
lean_inc(v_v_2772_);
lean_inc(v_k_2771_);
v_isSharedCheck_2806_ = !lean_is_exclusive(v_l_2747_);
if (v_isSharedCheck_2806_ == 0)
{
lean_object* v_unused_2807_; lean_object* v_unused_2808_; lean_object* v_unused_2809_; lean_object* v_unused_2810_; lean_object* v_unused_2811_; 
v_unused_2807_ = lean_ctor_get(v_l_2747_, 4);
lean_dec(v_unused_2807_);
v_unused_2808_ = lean_ctor_get(v_l_2747_, 3);
lean_dec(v_unused_2808_);
v_unused_2809_ = lean_ctor_get(v_l_2747_, 2);
lean_dec(v_unused_2809_);
v_unused_2810_ = lean_ctor_get(v_l_2747_, 1);
lean_dec(v_unused_2810_);
v_unused_2811_ = lean_ctor_get(v_l_2747_, 0);
lean_dec(v_unused_2811_);
v___x_2780_ = v_l_2747_;
v_isShared_2781_ = v_isSharedCheck_2806_;
goto v_resetjp_2779_;
}
else
{
lean_dec(v_l_2747_);
v___x_2780_ = lean_box(0);
v_isShared_2781_ = v_isSharedCheck_2806_;
goto v_resetjp_2779_;
}
v_resetjp_2779_:
{
lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___y_2785_; lean_object* v___y_2786_; lean_object* v___y_2787_; lean_object* v___y_2796_; 
v___x_2782_ = lean_nat_add(v___x_2749_, v_size_2758_);
v___x_2783_ = lean_nat_add(v___x_2782_, v_size_2744_);
lean_dec(v_size_2744_);
if (lean_obj_tag(v_l_2773_) == 0)
{
lean_object* v_size_2804_; 
v_size_2804_ = lean_ctor_get(v_l_2773_, 0);
lean_inc(v_size_2804_);
v___y_2796_ = v_size_2804_;
goto v___jp_2795_;
}
else
{
lean_object* v___x_2805_; 
v___x_2805_ = lean_unsigned_to_nat(0u);
v___y_2796_ = v___x_2805_;
goto v___jp_2795_;
}
v___jp_2784_:
{
lean_object* v___x_2788_; lean_object* v___x_2790_; 
v___x_2788_ = lean_nat_add(v___y_2785_, v___y_2787_);
lean_dec(v___y_2787_);
lean_dec(v___y_2785_);
if (v_isShared_2781_ == 0)
{
lean_ctor_set(v___x_2780_, 4, v_r_2748_);
lean_ctor_set(v___x_2780_, 3, v_r_2774_);
lean_ctor_set(v___x_2780_, 2, v_v_2746_);
lean_ctor_set(v___x_2780_, 1, v_k_2745_);
lean_ctor_set(v___x_2780_, 0, v___x_2788_);
v___x_2790_ = v___x_2780_;
goto v_reusejp_2789_;
}
else
{
lean_object* v_reuseFailAlloc_2794_; 
v_reuseFailAlloc_2794_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2794_, 0, v___x_2788_);
lean_ctor_set(v_reuseFailAlloc_2794_, 1, v_k_2745_);
lean_ctor_set(v_reuseFailAlloc_2794_, 2, v_v_2746_);
lean_ctor_set(v_reuseFailAlloc_2794_, 3, v_r_2774_);
lean_ctor_set(v_reuseFailAlloc_2794_, 4, v_r_2748_);
v___x_2790_ = v_reuseFailAlloc_2794_;
goto v_reusejp_2789_;
}
v_reusejp_2789_:
{
lean_object* v___x_2792_; 
if (v_isShared_2769_ == 0)
{
lean_ctor_set(v___x_2768_, 4, v___x_2790_);
lean_ctor_set(v___x_2768_, 3, v___y_2786_);
lean_ctor_set(v___x_2768_, 2, v_v_2772_);
lean_ctor_set(v___x_2768_, 1, v_k_2771_);
lean_ctor_set(v___x_2768_, 0, v___x_2783_);
v___x_2792_ = v___x_2768_;
goto v_reusejp_2791_;
}
else
{
lean_object* v_reuseFailAlloc_2793_; 
v_reuseFailAlloc_2793_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2793_, 0, v___x_2783_);
lean_ctor_set(v_reuseFailAlloc_2793_, 1, v_k_2771_);
lean_ctor_set(v_reuseFailAlloc_2793_, 2, v_v_2772_);
lean_ctor_set(v_reuseFailAlloc_2793_, 3, v___y_2786_);
lean_ctor_set(v_reuseFailAlloc_2793_, 4, v___x_2790_);
v___x_2792_ = v_reuseFailAlloc_2793_;
goto v_reusejp_2791_;
}
v_reusejp_2791_:
{
return v___x_2792_;
}
}
}
v___jp_2795_:
{
lean_object* v___x_2797_; lean_object* v___x_2799_; 
v___x_2797_ = lean_nat_add(v___x_2782_, v___y_2796_);
lean_dec(v___y_2796_);
lean_dec(v___x_2782_);
if (v_isShared_2753_ == 0)
{
lean_ctor_set(v___x_2752_, 4, v_l_2773_);
lean_ctor_set(v___x_2752_, 3, v_tree_2755_);
lean_ctor_set(v___x_2752_, 2, v_v_2757_);
lean_ctor_set(v___x_2752_, 1, v_k_2756_);
lean_ctor_set(v___x_2752_, 0, v___x_2797_);
v___x_2799_ = v___x_2752_;
goto v_reusejp_2798_;
}
else
{
lean_object* v_reuseFailAlloc_2803_; 
v_reuseFailAlloc_2803_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2803_, 0, v___x_2797_);
lean_ctor_set(v_reuseFailAlloc_2803_, 1, v_k_2756_);
lean_ctor_set(v_reuseFailAlloc_2803_, 2, v_v_2757_);
lean_ctor_set(v_reuseFailAlloc_2803_, 3, v_tree_2755_);
lean_ctor_set(v_reuseFailAlloc_2803_, 4, v_l_2773_);
v___x_2799_ = v_reuseFailAlloc_2803_;
goto v_reusejp_2798_;
}
v_reusejp_2798_:
{
lean_object* v___x_2800_; 
v___x_2800_ = lean_nat_add(v___x_2749_, v_size_2775_);
if (lean_obj_tag(v_r_2774_) == 0)
{
lean_object* v_size_2801_; 
v_size_2801_ = lean_ctor_get(v_r_2774_, 0);
lean_inc(v_size_2801_);
v___y_2785_ = v___x_2800_;
v___y_2786_ = v___x_2799_;
v___y_2787_ = v_size_2801_;
goto v___jp_2784_;
}
else
{
lean_object* v___x_2802_; 
v___x_2802_ = lean_unsigned_to_nat(0u);
v___y_2785_ = v___x_2800_;
v___y_2786_ = v___x_2799_;
v___y_2787_ = v___x_2802_;
goto v___jp_2784_;
}
}
}
}
}
else
{
lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2816_; 
v___x_2812_ = lean_nat_add(v___x_2749_, v_size_2758_);
v___x_2813_ = lean_nat_add(v___x_2812_, v_size_2744_);
lean_dec(v_size_2744_);
v___x_2814_ = lean_nat_add(v___x_2812_, v_size_2770_);
lean_dec(v___x_2812_);
if (v_isShared_2769_ == 0)
{
lean_ctor_set(v___x_2768_, 4, v_l_2747_);
lean_ctor_set(v___x_2768_, 3, v_tree_2755_);
lean_ctor_set(v___x_2768_, 2, v_v_2757_);
lean_ctor_set(v___x_2768_, 1, v_k_2756_);
lean_ctor_set(v___x_2768_, 0, v___x_2814_);
v___x_2816_ = v___x_2768_;
goto v_reusejp_2815_;
}
else
{
lean_object* v_reuseFailAlloc_2820_; 
v_reuseFailAlloc_2820_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2820_, 0, v___x_2814_);
lean_ctor_set(v_reuseFailAlloc_2820_, 1, v_k_2756_);
lean_ctor_set(v_reuseFailAlloc_2820_, 2, v_v_2757_);
lean_ctor_set(v_reuseFailAlloc_2820_, 3, v_tree_2755_);
lean_ctor_set(v_reuseFailAlloc_2820_, 4, v_l_2747_);
v___x_2816_ = v_reuseFailAlloc_2820_;
goto v_reusejp_2815_;
}
v_reusejp_2815_:
{
lean_object* v___x_2818_; 
if (v_isShared_2753_ == 0)
{
lean_ctor_set(v___x_2752_, 4, v_r_2748_);
lean_ctor_set(v___x_2752_, 3, v___x_2816_);
lean_ctor_set(v___x_2752_, 2, v_v_2746_);
lean_ctor_set(v___x_2752_, 1, v_k_2745_);
lean_ctor_set(v___x_2752_, 0, v___x_2813_);
v___x_2818_ = v___x_2752_;
goto v_reusejp_2817_;
}
else
{
lean_object* v_reuseFailAlloc_2819_; 
v_reuseFailAlloc_2819_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2819_, 0, v___x_2813_);
lean_ctor_set(v_reuseFailAlloc_2819_, 1, v_k_2745_);
lean_ctor_set(v_reuseFailAlloc_2819_, 2, v_v_2746_);
lean_ctor_set(v_reuseFailAlloc_2819_, 3, v___x_2816_);
lean_ctor_set(v_reuseFailAlloc_2819_, 4, v_r_2748_);
v___x_2818_ = v_reuseFailAlloc_2819_;
goto v_reusejp_2817_;
}
v_reusejp_2817_:
{
return v___x_2818_;
}
}
}
}
}
}
else
{
lean_object* v___x_2828_; uint8_t v_isShared_2829_; uint8_t v_isSharedCheck_2880_; 
lean_inc(v_r_2748_);
lean_inc(v_v_2746_);
lean_inc(v_k_2745_);
lean_inc(v_size_2744_);
v_isSharedCheck_2880_ = !lean_is_exclusive(v_r_2569_);
if (v_isSharedCheck_2880_ == 0)
{
lean_object* v_unused_2881_; lean_object* v_unused_2882_; lean_object* v_unused_2883_; lean_object* v_unused_2884_; lean_object* v_unused_2885_; 
v_unused_2881_ = lean_ctor_get(v_r_2569_, 4);
lean_dec(v_unused_2881_);
v_unused_2882_ = lean_ctor_get(v_r_2569_, 3);
lean_dec(v_unused_2882_);
v_unused_2883_ = lean_ctor_get(v_r_2569_, 2);
lean_dec(v_unused_2883_);
v_unused_2884_ = lean_ctor_get(v_r_2569_, 1);
lean_dec(v_unused_2884_);
v_unused_2885_ = lean_ctor_get(v_r_2569_, 0);
lean_dec(v_unused_2885_);
v___x_2828_ = v_r_2569_;
v_isShared_2829_ = v_isSharedCheck_2880_;
goto v_resetjp_2827_;
}
else
{
lean_dec(v_r_2569_);
v___x_2828_ = lean_box(0);
v_isShared_2829_ = v_isSharedCheck_2880_;
goto v_resetjp_2827_;
}
v_resetjp_2827_:
{
if (lean_obj_tag(v_l_2747_) == 0)
{
if (lean_obj_tag(v_r_2748_) == 0)
{
lean_object* v_k_2830_; lean_object* v_v_2831_; lean_object* v_size_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2836_; 
lean_inc(v_tree_2755_);
v_k_2830_ = lean_ctor_get(v___x_2754_, 0);
lean_inc(v_k_2830_);
v_v_2831_ = lean_ctor_get(v___x_2754_, 1);
lean_inc(v_v_2831_);
lean_dec_ref(v___x_2754_);
v_size_2832_ = lean_ctor_get(v_l_2747_, 0);
v___x_2833_ = lean_nat_add(v___x_2749_, v_size_2744_);
lean_dec(v_size_2744_);
v___x_2834_ = lean_nat_add(v___x_2749_, v_size_2832_);
if (v_isShared_2829_ == 0)
{
lean_ctor_set(v___x_2828_, 4, v_l_2747_);
lean_ctor_set(v___x_2828_, 3, v_tree_2755_);
lean_ctor_set(v___x_2828_, 2, v_v_2831_);
lean_ctor_set(v___x_2828_, 1, v_k_2830_);
lean_ctor_set(v___x_2828_, 0, v___x_2834_);
v___x_2836_ = v___x_2828_;
goto v_reusejp_2835_;
}
else
{
lean_object* v_reuseFailAlloc_2840_; 
v_reuseFailAlloc_2840_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2840_, 0, v___x_2834_);
lean_ctor_set(v_reuseFailAlloc_2840_, 1, v_k_2830_);
lean_ctor_set(v_reuseFailAlloc_2840_, 2, v_v_2831_);
lean_ctor_set(v_reuseFailAlloc_2840_, 3, v_tree_2755_);
lean_ctor_set(v_reuseFailAlloc_2840_, 4, v_l_2747_);
v___x_2836_ = v_reuseFailAlloc_2840_;
goto v_reusejp_2835_;
}
v_reusejp_2835_:
{
lean_object* v___x_2838_; 
if (v_isShared_2753_ == 0)
{
lean_ctor_set(v___x_2752_, 4, v_r_2748_);
lean_ctor_set(v___x_2752_, 3, v___x_2836_);
lean_ctor_set(v___x_2752_, 2, v_v_2746_);
lean_ctor_set(v___x_2752_, 1, v_k_2745_);
lean_ctor_set(v___x_2752_, 0, v___x_2833_);
v___x_2838_ = v___x_2752_;
goto v_reusejp_2837_;
}
else
{
lean_object* v_reuseFailAlloc_2839_; 
v_reuseFailAlloc_2839_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2839_, 0, v___x_2833_);
lean_ctor_set(v_reuseFailAlloc_2839_, 1, v_k_2745_);
lean_ctor_set(v_reuseFailAlloc_2839_, 2, v_v_2746_);
lean_ctor_set(v_reuseFailAlloc_2839_, 3, v___x_2836_);
lean_ctor_set(v_reuseFailAlloc_2839_, 4, v_r_2748_);
v___x_2838_ = v_reuseFailAlloc_2839_;
goto v_reusejp_2837_;
}
v_reusejp_2837_:
{
return v___x_2838_;
}
}
}
else
{
lean_object* v_k_2841_; lean_object* v_v_2842_; lean_object* v_k_2843_; lean_object* v_v_2844_; lean_object* v___x_2846_; uint8_t v_isShared_2847_; uint8_t v_isSharedCheck_2858_; 
lean_dec(v_size_2744_);
v_k_2841_ = lean_ctor_get(v___x_2754_, 0);
lean_inc(v_k_2841_);
v_v_2842_ = lean_ctor_get(v___x_2754_, 1);
lean_inc(v_v_2842_);
lean_dec_ref(v___x_2754_);
v_k_2843_ = lean_ctor_get(v_l_2747_, 1);
v_v_2844_ = lean_ctor_get(v_l_2747_, 2);
v_isSharedCheck_2858_ = !lean_is_exclusive(v_l_2747_);
if (v_isSharedCheck_2858_ == 0)
{
lean_object* v_unused_2859_; lean_object* v_unused_2860_; lean_object* v_unused_2861_; 
v_unused_2859_ = lean_ctor_get(v_l_2747_, 4);
lean_dec(v_unused_2859_);
v_unused_2860_ = lean_ctor_get(v_l_2747_, 3);
lean_dec(v_unused_2860_);
v_unused_2861_ = lean_ctor_get(v_l_2747_, 0);
lean_dec(v_unused_2861_);
v___x_2846_ = v_l_2747_;
v_isShared_2847_ = v_isSharedCheck_2858_;
goto v_resetjp_2845_;
}
else
{
lean_inc(v_v_2844_);
lean_inc(v_k_2843_);
lean_dec(v_l_2747_);
v___x_2846_ = lean_box(0);
v_isShared_2847_ = v_isSharedCheck_2858_;
goto v_resetjp_2845_;
}
v_resetjp_2845_:
{
lean_object* v___x_2848_; lean_object* v___x_2850_; 
v___x_2848_ = lean_unsigned_to_nat(3u);
if (v_isShared_2847_ == 0)
{
lean_ctor_set(v___x_2846_, 4, v_r_2748_);
lean_ctor_set(v___x_2846_, 3, v_r_2748_);
lean_ctor_set(v___x_2846_, 2, v_v_2842_);
lean_ctor_set(v___x_2846_, 1, v_k_2841_);
lean_ctor_set(v___x_2846_, 0, v___x_2749_);
v___x_2850_ = v___x_2846_;
goto v_reusejp_2849_;
}
else
{
lean_object* v_reuseFailAlloc_2857_; 
v_reuseFailAlloc_2857_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2857_, 0, v___x_2749_);
lean_ctor_set(v_reuseFailAlloc_2857_, 1, v_k_2841_);
lean_ctor_set(v_reuseFailAlloc_2857_, 2, v_v_2842_);
lean_ctor_set(v_reuseFailAlloc_2857_, 3, v_r_2748_);
lean_ctor_set(v_reuseFailAlloc_2857_, 4, v_r_2748_);
v___x_2850_ = v_reuseFailAlloc_2857_;
goto v_reusejp_2849_;
}
v_reusejp_2849_:
{
lean_object* v___x_2852_; 
if (v_isShared_2829_ == 0)
{
lean_ctor_set(v___x_2828_, 3, v_r_2748_);
lean_ctor_set(v___x_2828_, 0, v___x_2749_);
v___x_2852_ = v___x_2828_;
goto v_reusejp_2851_;
}
else
{
lean_object* v_reuseFailAlloc_2856_; 
v_reuseFailAlloc_2856_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2856_, 0, v___x_2749_);
lean_ctor_set(v_reuseFailAlloc_2856_, 1, v_k_2745_);
lean_ctor_set(v_reuseFailAlloc_2856_, 2, v_v_2746_);
lean_ctor_set(v_reuseFailAlloc_2856_, 3, v_r_2748_);
lean_ctor_set(v_reuseFailAlloc_2856_, 4, v_r_2748_);
v___x_2852_ = v_reuseFailAlloc_2856_;
goto v_reusejp_2851_;
}
v_reusejp_2851_:
{
lean_object* v___x_2854_; 
if (v_isShared_2753_ == 0)
{
lean_ctor_set(v___x_2752_, 4, v___x_2852_);
lean_ctor_set(v___x_2752_, 3, v___x_2850_);
lean_ctor_set(v___x_2752_, 2, v_v_2844_);
lean_ctor_set(v___x_2752_, 1, v_k_2843_);
lean_ctor_set(v___x_2752_, 0, v___x_2848_);
v___x_2854_ = v___x_2752_;
goto v_reusejp_2853_;
}
else
{
lean_object* v_reuseFailAlloc_2855_; 
v_reuseFailAlloc_2855_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2855_, 0, v___x_2848_);
lean_ctor_set(v_reuseFailAlloc_2855_, 1, v_k_2843_);
lean_ctor_set(v_reuseFailAlloc_2855_, 2, v_v_2844_);
lean_ctor_set(v_reuseFailAlloc_2855_, 3, v___x_2850_);
lean_ctor_set(v_reuseFailAlloc_2855_, 4, v___x_2852_);
v___x_2854_ = v_reuseFailAlloc_2855_;
goto v_reusejp_2853_;
}
v_reusejp_2853_:
{
return v___x_2854_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2748_) == 0)
{
lean_object* v_k_2862_; lean_object* v_v_2863_; lean_object* v___x_2864_; lean_object* v___x_2866_; 
lean_dec(v_size_2744_);
v_k_2862_ = lean_ctor_get(v___x_2754_, 0);
lean_inc(v_k_2862_);
v_v_2863_ = lean_ctor_get(v___x_2754_, 1);
lean_inc(v_v_2863_);
lean_dec_ref(v___x_2754_);
v___x_2864_ = lean_unsigned_to_nat(3u);
if (v_isShared_2829_ == 0)
{
lean_ctor_set(v___x_2828_, 4, v_l_2747_);
lean_ctor_set(v___x_2828_, 2, v_v_2863_);
lean_ctor_set(v___x_2828_, 1, v_k_2862_);
lean_ctor_set(v___x_2828_, 0, v___x_2749_);
v___x_2866_ = v___x_2828_;
goto v_reusejp_2865_;
}
else
{
lean_object* v_reuseFailAlloc_2870_; 
v_reuseFailAlloc_2870_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2870_, 0, v___x_2749_);
lean_ctor_set(v_reuseFailAlloc_2870_, 1, v_k_2862_);
lean_ctor_set(v_reuseFailAlloc_2870_, 2, v_v_2863_);
lean_ctor_set(v_reuseFailAlloc_2870_, 3, v_l_2747_);
lean_ctor_set(v_reuseFailAlloc_2870_, 4, v_l_2747_);
v___x_2866_ = v_reuseFailAlloc_2870_;
goto v_reusejp_2865_;
}
v_reusejp_2865_:
{
lean_object* v___x_2868_; 
if (v_isShared_2753_ == 0)
{
lean_ctor_set(v___x_2752_, 4, v_r_2748_);
lean_ctor_set(v___x_2752_, 3, v___x_2866_);
lean_ctor_set(v___x_2752_, 2, v_v_2746_);
lean_ctor_set(v___x_2752_, 1, v_k_2745_);
lean_ctor_set(v___x_2752_, 0, v___x_2864_);
v___x_2868_ = v___x_2752_;
goto v_reusejp_2867_;
}
else
{
lean_object* v_reuseFailAlloc_2869_; 
v_reuseFailAlloc_2869_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2869_, 0, v___x_2864_);
lean_ctor_set(v_reuseFailAlloc_2869_, 1, v_k_2745_);
lean_ctor_set(v_reuseFailAlloc_2869_, 2, v_v_2746_);
lean_ctor_set(v_reuseFailAlloc_2869_, 3, v___x_2866_);
lean_ctor_set(v_reuseFailAlloc_2869_, 4, v_r_2748_);
v___x_2868_ = v_reuseFailAlloc_2869_;
goto v_reusejp_2867_;
}
v_reusejp_2867_:
{
return v___x_2868_;
}
}
}
else
{
lean_object* v_k_2871_; lean_object* v_v_2872_; lean_object* v___x_2874_; 
v_k_2871_ = lean_ctor_get(v___x_2754_, 0);
lean_inc(v_k_2871_);
v_v_2872_ = lean_ctor_get(v___x_2754_, 1);
lean_inc(v_v_2872_);
lean_dec_ref(v___x_2754_);
if (v_isShared_2829_ == 0)
{
lean_ctor_set(v___x_2828_, 3, v_r_2748_);
v___x_2874_ = v___x_2828_;
goto v_reusejp_2873_;
}
else
{
lean_object* v_reuseFailAlloc_2879_; 
v_reuseFailAlloc_2879_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2879_, 0, v_size_2744_);
lean_ctor_set(v_reuseFailAlloc_2879_, 1, v_k_2745_);
lean_ctor_set(v_reuseFailAlloc_2879_, 2, v_v_2746_);
lean_ctor_set(v_reuseFailAlloc_2879_, 3, v_r_2748_);
lean_ctor_set(v_reuseFailAlloc_2879_, 4, v_r_2748_);
v___x_2874_ = v_reuseFailAlloc_2879_;
goto v_reusejp_2873_;
}
v_reusejp_2873_:
{
lean_object* v___x_2875_; lean_object* v___x_2877_; 
v___x_2875_ = lean_unsigned_to_nat(2u);
if (v_isShared_2753_ == 0)
{
lean_ctor_set(v___x_2752_, 4, v___x_2874_);
lean_ctor_set(v___x_2752_, 3, v_r_2748_);
lean_ctor_set(v___x_2752_, 2, v_v_2872_);
lean_ctor_set(v___x_2752_, 1, v_k_2871_);
lean_ctor_set(v___x_2752_, 0, v___x_2875_);
v___x_2877_ = v___x_2752_;
goto v_reusejp_2876_;
}
else
{
lean_object* v_reuseFailAlloc_2878_; 
v_reuseFailAlloc_2878_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2878_, 0, v___x_2875_);
lean_ctor_set(v_reuseFailAlloc_2878_, 1, v_k_2871_);
lean_ctor_set(v_reuseFailAlloc_2878_, 2, v_v_2872_);
lean_ctor_set(v_reuseFailAlloc_2878_, 3, v_r_2748_);
lean_ctor_set(v_reuseFailAlloc_2878_, 4, v___x_2874_);
v___x_2877_ = v_reuseFailAlloc_2878_;
goto v_reusejp_2876_;
}
v_reusejp_2876_:
{
return v___x_2877_;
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
lean_object* v___x_2893_; uint8_t v_isShared_2894_; uint8_t v_isSharedCheck_3044_; 
lean_inc(v_r_2748_);
lean_inc(v_v_2746_);
lean_inc(v_k_2745_);
v_isSharedCheck_3044_ = !lean_is_exclusive(v_r_2569_);
if (v_isSharedCheck_3044_ == 0)
{
lean_object* v_unused_3045_; lean_object* v_unused_3046_; lean_object* v_unused_3047_; lean_object* v_unused_3048_; lean_object* v_unused_3049_; 
v_unused_3045_ = lean_ctor_get(v_r_2569_, 4);
lean_dec(v_unused_3045_);
v_unused_3046_ = lean_ctor_get(v_r_2569_, 3);
lean_dec(v_unused_3046_);
v_unused_3047_ = lean_ctor_get(v_r_2569_, 2);
lean_dec(v_unused_3047_);
v_unused_3048_ = lean_ctor_get(v_r_2569_, 1);
lean_dec(v_unused_3048_);
v_unused_3049_ = lean_ctor_get(v_r_2569_, 0);
lean_dec(v_unused_3049_);
v___x_2893_ = v_r_2569_;
v_isShared_2894_ = v_isSharedCheck_3044_;
goto v_resetjp_2892_;
}
else
{
lean_dec(v_r_2569_);
v___x_2893_ = lean_box(0);
v_isShared_2894_ = v_isSharedCheck_3044_;
goto v_resetjp_2892_;
}
v_resetjp_2892_:
{
lean_object* v___x_2895_; lean_object* v_tree_2896_; 
v___x_2895_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_2745_, v_v_2746_, v_l_2747_, v_r_2748_);
v_tree_2896_ = lean_ctor_get(v___x_2895_, 2);
lean_inc(v_tree_2896_);
if (lean_obj_tag(v_tree_2896_) == 0)
{
lean_object* v_k_2897_; lean_object* v_v_2898_; lean_object* v_size_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; uint8_t v___x_2902_; 
v_k_2897_ = lean_ctor_get(v___x_2895_, 0);
lean_inc(v_k_2897_);
v_v_2898_ = lean_ctor_get(v___x_2895_, 1);
lean_inc(v_v_2898_);
lean_dec_ref(v___x_2895_);
v_size_2899_ = lean_ctor_get(v_tree_2896_, 0);
v___x_2900_ = lean_unsigned_to_nat(3u);
v___x_2901_ = lean_nat_mul(v___x_2900_, v_size_2899_);
v___x_2902_ = lean_nat_dec_lt(v___x_2901_, v_size_2739_);
lean_dec(v___x_2901_);
if (v___x_2902_ == 0)
{
lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2906_; 
lean_dec(v_r_2743_);
v___x_2903_ = lean_nat_add(v___x_2749_, v_size_2739_);
v___x_2904_ = lean_nat_add(v___x_2903_, v_size_2899_);
lean_dec(v___x_2903_);
if (v_isShared_2894_ == 0)
{
lean_ctor_set(v___x_2893_, 4, v_tree_2896_);
lean_ctor_set(v___x_2893_, 3, v_l_2568_);
lean_ctor_set(v___x_2893_, 2, v_v_2898_);
lean_ctor_set(v___x_2893_, 1, v_k_2897_);
lean_ctor_set(v___x_2893_, 0, v___x_2904_);
v___x_2906_ = v___x_2893_;
goto v_reusejp_2905_;
}
else
{
lean_object* v_reuseFailAlloc_2907_; 
v_reuseFailAlloc_2907_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2907_, 0, v___x_2904_);
lean_ctor_set(v_reuseFailAlloc_2907_, 1, v_k_2897_);
lean_ctor_set(v_reuseFailAlloc_2907_, 2, v_v_2898_);
lean_ctor_set(v_reuseFailAlloc_2907_, 3, v_l_2568_);
lean_ctor_set(v_reuseFailAlloc_2907_, 4, v_tree_2896_);
v___x_2906_ = v_reuseFailAlloc_2907_;
goto v_reusejp_2905_;
}
v_reusejp_2905_:
{
return v___x_2906_;
}
}
else
{
lean_object* v___x_2909_; uint8_t v_isShared_2910_; uint8_t v_isSharedCheck_2973_; 
lean_inc(v_l_2742_);
lean_inc(v_v_2741_);
lean_inc(v_k_2740_);
lean_inc(v_size_2739_);
v_isSharedCheck_2973_ = !lean_is_exclusive(v_l_2568_);
if (v_isSharedCheck_2973_ == 0)
{
lean_object* v_unused_2974_; lean_object* v_unused_2975_; lean_object* v_unused_2976_; lean_object* v_unused_2977_; lean_object* v_unused_2978_; 
v_unused_2974_ = lean_ctor_get(v_l_2568_, 4);
lean_dec(v_unused_2974_);
v_unused_2975_ = lean_ctor_get(v_l_2568_, 3);
lean_dec(v_unused_2975_);
v_unused_2976_ = lean_ctor_get(v_l_2568_, 2);
lean_dec(v_unused_2976_);
v_unused_2977_ = lean_ctor_get(v_l_2568_, 1);
lean_dec(v_unused_2977_);
v_unused_2978_ = lean_ctor_get(v_l_2568_, 0);
lean_dec(v_unused_2978_);
v___x_2909_ = v_l_2568_;
v_isShared_2910_ = v_isSharedCheck_2973_;
goto v_resetjp_2908_;
}
else
{
lean_dec(v_l_2568_);
v___x_2909_ = lean_box(0);
v_isShared_2910_ = v_isSharedCheck_2973_;
goto v_resetjp_2908_;
}
v_resetjp_2908_:
{
lean_object* v_size_2911_; lean_object* v_size_2912_; lean_object* v_k_2913_; lean_object* v_v_2914_; lean_object* v_l_2915_; lean_object* v_r_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; uint8_t v___x_2919_; 
v_size_2911_ = lean_ctor_get(v_l_2742_, 0);
v_size_2912_ = lean_ctor_get(v_r_2743_, 0);
v_k_2913_ = lean_ctor_get(v_r_2743_, 1);
v_v_2914_ = lean_ctor_get(v_r_2743_, 2);
v_l_2915_ = lean_ctor_get(v_r_2743_, 3);
v_r_2916_ = lean_ctor_get(v_r_2743_, 4);
v___x_2917_ = lean_unsigned_to_nat(2u);
v___x_2918_ = lean_nat_mul(v___x_2917_, v_size_2911_);
v___x_2919_ = lean_nat_dec_lt(v_size_2912_, v___x_2918_);
lean_dec(v___x_2918_);
if (v___x_2919_ == 0)
{
lean_object* v___x_2921_; uint8_t v_isShared_2922_; uint8_t v_isSharedCheck_2957_; 
lean_inc(v_r_2916_);
lean_inc(v_l_2915_);
lean_inc(v_v_2914_);
lean_inc(v_k_2913_);
lean_del_object(v___x_2909_);
v_isSharedCheck_2957_ = !lean_is_exclusive(v_r_2743_);
if (v_isSharedCheck_2957_ == 0)
{
lean_object* v_unused_2958_; lean_object* v_unused_2959_; lean_object* v_unused_2960_; lean_object* v_unused_2961_; lean_object* v_unused_2962_; 
v_unused_2958_ = lean_ctor_get(v_r_2743_, 4);
lean_dec(v_unused_2958_);
v_unused_2959_ = lean_ctor_get(v_r_2743_, 3);
lean_dec(v_unused_2959_);
v_unused_2960_ = lean_ctor_get(v_r_2743_, 2);
lean_dec(v_unused_2960_);
v_unused_2961_ = lean_ctor_get(v_r_2743_, 1);
lean_dec(v_unused_2961_);
v_unused_2962_ = lean_ctor_get(v_r_2743_, 0);
lean_dec(v_unused_2962_);
v___x_2921_ = v_r_2743_;
v_isShared_2922_ = v_isSharedCheck_2957_;
goto v_resetjp_2920_;
}
else
{
lean_dec(v_r_2743_);
v___x_2921_ = lean_box(0);
v_isShared_2922_ = v_isSharedCheck_2957_;
goto v_resetjp_2920_;
}
v_resetjp_2920_:
{
lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___y_2926_; lean_object* v___y_2927_; lean_object* v___y_2928_; lean_object* v___x_2945_; lean_object* v___y_2947_; 
v___x_2923_ = lean_nat_add(v___x_2749_, v_size_2739_);
lean_dec(v_size_2739_);
v___x_2924_ = lean_nat_add(v___x_2923_, v_size_2899_);
lean_dec(v___x_2923_);
v___x_2945_ = lean_nat_add(v___x_2749_, v_size_2911_);
if (lean_obj_tag(v_l_2915_) == 0)
{
lean_object* v_size_2955_; 
v_size_2955_ = lean_ctor_get(v_l_2915_, 0);
lean_inc(v_size_2955_);
v___y_2947_ = v_size_2955_;
goto v___jp_2946_;
}
else
{
lean_object* v___x_2956_; 
v___x_2956_ = lean_unsigned_to_nat(0u);
v___y_2947_ = v___x_2956_;
goto v___jp_2946_;
}
v___jp_2925_:
{
lean_object* v___x_2929_; lean_object* v___x_2931_; 
v___x_2929_ = lean_nat_add(v___y_2927_, v___y_2928_);
lean_dec(v___y_2928_);
lean_dec(v___y_2927_);
lean_inc_ref(v_tree_2896_);
if (v_isShared_2922_ == 0)
{
lean_ctor_set(v___x_2921_, 4, v_tree_2896_);
lean_ctor_set(v___x_2921_, 3, v_r_2916_);
lean_ctor_set(v___x_2921_, 2, v_v_2898_);
lean_ctor_set(v___x_2921_, 1, v_k_2897_);
lean_ctor_set(v___x_2921_, 0, v___x_2929_);
v___x_2931_ = v___x_2921_;
goto v_reusejp_2930_;
}
else
{
lean_object* v_reuseFailAlloc_2944_; 
v_reuseFailAlloc_2944_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2944_, 0, v___x_2929_);
lean_ctor_set(v_reuseFailAlloc_2944_, 1, v_k_2897_);
lean_ctor_set(v_reuseFailAlloc_2944_, 2, v_v_2898_);
lean_ctor_set(v_reuseFailAlloc_2944_, 3, v_r_2916_);
lean_ctor_set(v_reuseFailAlloc_2944_, 4, v_tree_2896_);
v___x_2931_ = v_reuseFailAlloc_2944_;
goto v_reusejp_2930_;
}
v_reusejp_2930_:
{
lean_object* v___x_2933_; uint8_t v_isShared_2934_; uint8_t v_isSharedCheck_2938_; 
v_isSharedCheck_2938_ = !lean_is_exclusive(v_tree_2896_);
if (v_isSharedCheck_2938_ == 0)
{
lean_object* v_unused_2939_; lean_object* v_unused_2940_; lean_object* v_unused_2941_; lean_object* v_unused_2942_; lean_object* v_unused_2943_; 
v_unused_2939_ = lean_ctor_get(v_tree_2896_, 4);
lean_dec(v_unused_2939_);
v_unused_2940_ = lean_ctor_get(v_tree_2896_, 3);
lean_dec(v_unused_2940_);
v_unused_2941_ = lean_ctor_get(v_tree_2896_, 2);
lean_dec(v_unused_2941_);
v_unused_2942_ = lean_ctor_get(v_tree_2896_, 1);
lean_dec(v_unused_2942_);
v_unused_2943_ = lean_ctor_get(v_tree_2896_, 0);
lean_dec(v_unused_2943_);
v___x_2933_ = v_tree_2896_;
v_isShared_2934_ = v_isSharedCheck_2938_;
goto v_resetjp_2932_;
}
else
{
lean_dec(v_tree_2896_);
v___x_2933_ = lean_box(0);
v_isShared_2934_ = v_isSharedCheck_2938_;
goto v_resetjp_2932_;
}
v_resetjp_2932_:
{
lean_object* v___x_2936_; 
if (v_isShared_2934_ == 0)
{
lean_ctor_set(v___x_2933_, 4, v___x_2931_);
lean_ctor_set(v___x_2933_, 3, v___y_2926_);
lean_ctor_set(v___x_2933_, 2, v_v_2914_);
lean_ctor_set(v___x_2933_, 1, v_k_2913_);
lean_ctor_set(v___x_2933_, 0, v___x_2924_);
v___x_2936_ = v___x_2933_;
goto v_reusejp_2935_;
}
else
{
lean_object* v_reuseFailAlloc_2937_; 
v_reuseFailAlloc_2937_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2937_, 0, v___x_2924_);
lean_ctor_set(v_reuseFailAlloc_2937_, 1, v_k_2913_);
lean_ctor_set(v_reuseFailAlloc_2937_, 2, v_v_2914_);
lean_ctor_set(v_reuseFailAlloc_2937_, 3, v___y_2926_);
lean_ctor_set(v_reuseFailAlloc_2937_, 4, v___x_2931_);
v___x_2936_ = v_reuseFailAlloc_2937_;
goto v_reusejp_2935_;
}
v_reusejp_2935_:
{
return v___x_2936_;
}
}
}
}
v___jp_2946_:
{
lean_object* v___x_2948_; lean_object* v___x_2950_; 
v___x_2948_ = lean_nat_add(v___x_2945_, v___y_2947_);
lean_dec(v___y_2947_);
lean_dec(v___x_2945_);
if (v_isShared_2894_ == 0)
{
lean_ctor_set(v___x_2893_, 4, v_l_2915_);
lean_ctor_set(v___x_2893_, 3, v_l_2742_);
lean_ctor_set(v___x_2893_, 2, v_v_2741_);
lean_ctor_set(v___x_2893_, 1, v_k_2740_);
lean_ctor_set(v___x_2893_, 0, v___x_2948_);
v___x_2950_ = v___x_2893_;
goto v_reusejp_2949_;
}
else
{
lean_object* v_reuseFailAlloc_2954_; 
v_reuseFailAlloc_2954_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2954_, 0, v___x_2948_);
lean_ctor_set(v_reuseFailAlloc_2954_, 1, v_k_2740_);
lean_ctor_set(v_reuseFailAlloc_2954_, 2, v_v_2741_);
lean_ctor_set(v_reuseFailAlloc_2954_, 3, v_l_2742_);
lean_ctor_set(v_reuseFailAlloc_2954_, 4, v_l_2915_);
v___x_2950_ = v_reuseFailAlloc_2954_;
goto v_reusejp_2949_;
}
v_reusejp_2949_:
{
lean_object* v___x_2951_; 
v___x_2951_ = lean_nat_add(v___x_2749_, v_size_2899_);
if (lean_obj_tag(v_r_2916_) == 0)
{
lean_object* v_size_2952_; 
v_size_2952_ = lean_ctor_get(v_r_2916_, 0);
lean_inc(v_size_2952_);
v___y_2926_ = v___x_2950_;
v___y_2927_ = v___x_2951_;
v___y_2928_ = v_size_2952_;
goto v___jp_2925_;
}
else
{
lean_object* v___x_2953_; 
v___x_2953_ = lean_unsigned_to_nat(0u);
v___y_2926_ = v___x_2950_;
v___y_2927_ = v___x_2951_;
v___y_2928_ = v___x_2953_;
goto v___jp_2925_;
}
}
}
}
}
else
{
lean_object* v___x_2963_; lean_object* v___x_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2968_; 
v___x_2963_ = lean_nat_add(v___x_2749_, v_size_2739_);
lean_dec(v_size_2739_);
v___x_2964_ = lean_nat_add(v___x_2963_, v_size_2899_);
lean_dec(v___x_2963_);
v___x_2965_ = lean_nat_add(v___x_2749_, v_size_2899_);
v___x_2966_ = lean_nat_add(v___x_2965_, v_size_2912_);
lean_dec(v___x_2965_);
if (v_isShared_2894_ == 0)
{
lean_ctor_set(v___x_2893_, 4, v_tree_2896_);
lean_ctor_set(v___x_2893_, 3, v_r_2743_);
lean_ctor_set(v___x_2893_, 2, v_v_2898_);
lean_ctor_set(v___x_2893_, 1, v_k_2897_);
lean_ctor_set(v___x_2893_, 0, v___x_2966_);
v___x_2968_ = v___x_2893_;
goto v_reusejp_2967_;
}
else
{
lean_object* v_reuseFailAlloc_2972_; 
v_reuseFailAlloc_2972_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2972_, 0, v___x_2966_);
lean_ctor_set(v_reuseFailAlloc_2972_, 1, v_k_2897_);
lean_ctor_set(v_reuseFailAlloc_2972_, 2, v_v_2898_);
lean_ctor_set(v_reuseFailAlloc_2972_, 3, v_r_2743_);
lean_ctor_set(v_reuseFailAlloc_2972_, 4, v_tree_2896_);
v___x_2968_ = v_reuseFailAlloc_2972_;
goto v_reusejp_2967_;
}
v_reusejp_2967_:
{
lean_object* v___x_2970_; 
if (v_isShared_2910_ == 0)
{
lean_ctor_set(v___x_2909_, 4, v___x_2968_);
lean_ctor_set(v___x_2909_, 0, v___x_2964_);
v___x_2970_ = v___x_2909_;
goto v_reusejp_2969_;
}
else
{
lean_object* v_reuseFailAlloc_2971_; 
v_reuseFailAlloc_2971_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2971_, 0, v___x_2964_);
lean_ctor_set(v_reuseFailAlloc_2971_, 1, v_k_2740_);
lean_ctor_set(v_reuseFailAlloc_2971_, 2, v_v_2741_);
lean_ctor_set(v_reuseFailAlloc_2971_, 3, v_l_2742_);
lean_ctor_set(v_reuseFailAlloc_2971_, 4, v___x_2968_);
v___x_2970_ = v_reuseFailAlloc_2971_;
goto v_reusejp_2969_;
}
v_reusejp_2969_:
{
return v___x_2970_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_2742_) == 0)
{
lean_object* v___x_2980_; uint8_t v_isShared_2981_; uint8_t v_isSharedCheck_3002_; 
lean_inc_ref(v_l_2742_);
lean_inc(v_v_2741_);
lean_inc(v_k_2740_);
lean_inc(v_size_2739_);
v_isSharedCheck_3002_ = !lean_is_exclusive(v_l_2568_);
if (v_isSharedCheck_3002_ == 0)
{
lean_object* v_unused_3003_; lean_object* v_unused_3004_; lean_object* v_unused_3005_; lean_object* v_unused_3006_; lean_object* v_unused_3007_; 
v_unused_3003_ = lean_ctor_get(v_l_2568_, 4);
lean_dec(v_unused_3003_);
v_unused_3004_ = lean_ctor_get(v_l_2568_, 3);
lean_dec(v_unused_3004_);
v_unused_3005_ = lean_ctor_get(v_l_2568_, 2);
lean_dec(v_unused_3005_);
v_unused_3006_ = lean_ctor_get(v_l_2568_, 1);
lean_dec(v_unused_3006_);
v_unused_3007_ = lean_ctor_get(v_l_2568_, 0);
lean_dec(v_unused_3007_);
v___x_2980_ = v_l_2568_;
v_isShared_2981_ = v_isSharedCheck_3002_;
goto v_resetjp_2979_;
}
else
{
lean_dec(v_l_2568_);
v___x_2980_ = lean_box(0);
v_isShared_2981_ = v_isSharedCheck_3002_;
goto v_resetjp_2979_;
}
v_resetjp_2979_:
{
if (lean_obj_tag(v_r_2743_) == 0)
{
lean_object* v_k_2982_; lean_object* v_v_2983_; lean_object* v_size_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v___x_2988_; 
v_k_2982_ = lean_ctor_get(v___x_2895_, 0);
lean_inc(v_k_2982_);
v_v_2983_ = lean_ctor_get(v___x_2895_, 1);
lean_inc(v_v_2983_);
lean_dec_ref(v___x_2895_);
v_size_2984_ = lean_ctor_get(v_r_2743_, 0);
v___x_2985_ = lean_nat_add(v___x_2749_, v_size_2739_);
lean_dec(v_size_2739_);
v___x_2986_ = lean_nat_add(v___x_2749_, v_size_2984_);
if (v_isShared_2894_ == 0)
{
lean_ctor_set(v___x_2893_, 4, v_tree_2896_);
lean_ctor_set(v___x_2893_, 3, v_r_2743_);
lean_ctor_set(v___x_2893_, 2, v_v_2983_);
lean_ctor_set(v___x_2893_, 1, v_k_2982_);
lean_ctor_set(v___x_2893_, 0, v___x_2986_);
v___x_2988_ = v___x_2893_;
goto v_reusejp_2987_;
}
else
{
lean_object* v_reuseFailAlloc_2992_; 
v_reuseFailAlloc_2992_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2992_, 0, v___x_2986_);
lean_ctor_set(v_reuseFailAlloc_2992_, 1, v_k_2982_);
lean_ctor_set(v_reuseFailAlloc_2992_, 2, v_v_2983_);
lean_ctor_set(v_reuseFailAlloc_2992_, 3, v_r_2743_);
lean_ctor_set(v_reuseFailAlloc_2992_, 4, v_tree_2896_);
v___x_2988_ = v_reuseFailAlloc_2992_;
goto v_reusejp_2987_;
}
v_reusejp_2987_:
{
lean_object* v___x_2990_; 
if (v_isShared_2981_ == 0)
{
lean_ctor_set(v___x_2980_, 4, v___x_2988_);
lean_ctor_set(v___x_2980_, 0, v___x_2985_);
v___x_2990_ = v___x_2980_;
goto v_reusejp_2989_;
}
else
{
lean_object* v_reuseFailAlloc_2991_; 
v_reuseFailAlloc_2991_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2991_, 0, v___x_2985_);
lean_ctor_set(v_reuseFailAlloc_2991_, 1, v_k_2740_);
lean_ctor_set(v_reuseFailAlloc_2991_, 2, v_v_2741_);
lean_ctor_set(v_reuseFailAlloc_2991_, 3, v_l_2742_);
lean_ctor_set(v_reuseFailAlloc_2991_, 4, v___x_2988_);
v___x_2990_ = v_reuseFailAlloc_2991_;
goto v_reusejp_2989_;
}
v_reusejp_2989_:
{
return v___x_2990_;
}
}
}
else
{
lean_object* v_k_2993_; lean_object* v_v_2994_; lean_object* v___x_2995_; lean_object* v___x_2997_; 
lean_dec(v_size_2739_);
v_k_2993_ = lean_ctor_get(v___x_2895_, 0);
lean_inc(v_k_2993_);
v_v_2994_ = lean_ctor_get(v___x_2895_, 1);
lean_inc(v_v_2994_);
lean_dec_ref(v___x_2895_);
v___x_2995_ = lean_unsigned_to_nat(3u);
if (v_isShared_2894_ == 0)
{
lean_ctor_set(v___x_2893_, 4, v_r_2743_);
lean_ctor_set(v___x_2893_, 3, v_r_2743_);
lean_ctor_set(v___x_2893_, 2, v_v_2994_);
lean_ctor_set(v___x_2893_, 1, v_k_2993_);
lean_ctor_set(v___x_2893_, 0, v___x_2749_);
v___x_2997_ = v___x_2893_;
goto v_reusejp_2996_;
}
else
{
lean_object* v_reuseFailAlloc_3001_; 
v_reuseFailAlloc_3001_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3001_, 0, v___x_2749_);
lean_ctor_set(v_reuseFailAlloc_3001_, 1, v_k_2993_);
lean_ctor_set(v_reuseFailAlloc_3001_, 2, v_v_2994_);
lean_ctor_set(v_reuseFailAlloc_3001_, 3, v_r_2743_);
lean_ctor_set(v_reuseFailAlloc_3001_, 4, v_r_2743_);
v___x_2997_ = v_reuseFailAlloc_3001_;
goto v_reusejp_2996_;
}
v_reusejp_2996_:
{
lean_object* v___x_2999_; 
if (v_isShared_2981_ == 0)
{
lean_ctor_set(v___x_2980_, 4, v___x_2997_);
lean_ctor_set(v___x_2980_, 0, v___x_2995_);
v___x_2999_ = v___x_2980_;
goto v_reusejp_2998_;
}
else
{
lean_object* v_reuseFailAlloc_3000_; 
v_reuseFailAlloc_3000_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3000_, 0, v___x_2995_);
lean_ctor_set(v_reuseFailAlloc_3000_, 1, v_k_2740_);
lean_ctor_set(v_reuseFailAlloc_3000_, 2, v_v_2741_);
lean_ctor_set(v_reuseFailAlloc_3000_, 3, v_l_2742_);
lean_ctor_set(v_reuseFailAlloc_3000_, 4, v___x_2997_);
v___x_2999_ = v_reuseFailAlloc_3000_;
goto v_reusejp_2998_;
}
v_reusejp_2998_:
{
return v___x_2999_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2743_) == 0)
{
lean_object* v___x_3009_; uint8_t v_isShared_3010_; uint8_t v_isSharedCheck_3032_; 
lean_inc(v_l_2742_);
lean_inc(v_v_2741_);
lean_inc(v_k_2740_);
v_isSharedCheck_3032_ = !lean_is_exclusive(v_l_2568_);
if (v_isSharedCheck_3032_ == 0)
{
lean_object* v_unused_3033_; lean_object* v_unused_3034_; lean_object* v_unused_3035_; lean_object* v_unused_3036_; lean_object* v_unused_3037_; 
v_unused_3033_ = lean_ctor_get(v_l_2568_, 4);
lean_dec(v_unused_3033_);
v_unused_3034_ = lean_ctor_get(v_l_2568_, 3);
lean_dec(v_unused_3034_);
v_unused_3035_ = lean_ctor_get(v_l_2568_, 2);
lean_dec(v_unused_3035_);
v_unused_3036_ = lean_ctor_get(v_l_2568_, 1);
lean_dec(v_unused_3036_);
v_unused_3037_ = lean_ctor_get(v_l_2568_, 0);
lean_dec(v_unused_3037_);
v___x_3009_ = v_l_2568_;
v_isShared_3010_ = v_isSharedCheck_3032_;
goto v_resetjp_3008_;
}
else
{
lean_dec(v_l_2568_);
v___x_3009_ = lean_box(0);
v_isShared_3010_ = v_isSharedCheck_3032_;
goto v_resetjp_3008_;
}
v_resetjp_3008_:
{
lean_object* v_k_3011_; lean_object* v_v_3012_; lean_object* v_k_3013_; lean_object* v_v_3014_; lean_object* v___x_3016_; uint8_t v_isShared_3017_; uint8_t v_isSharedCheck_3028_; 
v_k_3011_ = lean_ctor_get(v___x_2895_, 0);
lean_inc(v_k_3011_);
v_v_3012_ = lean_ctor_get(v___x_2895_, 1);
lean_inc(v_v_3012_);
lean_dec_ref(v___x_2895_);
v_k_3013_ = lean_ctor_get(v_r_2743_, 1);
v_v_3014_ = lean_ctor_get(v_r_2743_, 2);
v_isSharedCheck_3028_ = !lean_is_exclusive(v_r_2743_);
if (v_isSharedCheck_3028_ == 0)
{
lean_object* v_unused_3029_; lean_object* v_unused_3030_; lean_object* v_unused_3031_; 
v_unused_3029_ = lean_ctor_get(v_r_2743_, 4);
lean_dec(v_unused_3029_);
v_unused_3030_ = lean_ctor_get(v_r_2743_, 3);
lean_dec(v_unused_3030_);
v_unused_3031_ = lean_ctor_get(v_r_2743_, 0);
lean_dec(v_unused_3031_);
v___x_3016_ = v_r_2743_;
v_isShared_3017_ = v_isSharedCheck_3028_;
goto v_resetjp_3015_;
}
else
{
lean_inc(v_v_3014_);
lean_inc(v_k_3013_);
lean_dec(v_r_2743_);
v___x_3016_ = lean_box(0);
v_isShared_3017_ = v_isSharedCheck_3028_;
goto v_resetjp_3015_;
}
v_resetjp_3015_:
{
lean_object* v___x_3018_; lean_object* v___x_3020_; 
v___x_3018_ = lean_unsigned_to_nat(3u);
if (v_isShared_3017_ == 0)
{
lean_ctor_set(v___x_3016_, 4, v_l_2742_);
lean_ctor_set(v___x_3016_, 3, v_l_2742_);
lean_ctor_set(v___x_3016_, 2, v_v_2741_);
lean_ctor_set(v___x_3016_, 1, v_k_2740_);
lean_ctor_set(v___x_3016_, 0, v___x_2749_);
v___x_3020_ = v___x_3016_;
goto v_reusejp_3019_;
}
else
{
lean_object* v_reuseFailAlloc_3027_; 
v_reuseFailAlloc_3027_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3027_, 0, v___x_2749_);
lean_ctor_set(v_reuseFailAlloc_3027_, 1, v_k_2740_);
lean_ctor_set(v_reuseFailAlloc_3027_, 2, v_v_2741_);
lean_ctor_set(v_reuseFailAlloc_3027_, 3, v_l_2742_);
lean_ctor_set(v_reuseFailAlloc_3027_, 4, v_l_2742_);
v___x_3020_ = v_reuseFailAlloc_3027_;
goto v_reusejp_3019_;
}
v_reusejp_3019_:
{
lean_object* v___x_3022_; 
if (v_isShared_2894_ == 0)
{
lean_ctor_set(v___x_2893_, 4, v_l_2742_);
lean_ctor_set(v___x_2893_, 3, v_l_2742_);
lean_ctor_set(v___x_2893_, 2, v_v_3012_);
lean_ctor_set(v___x_2893_, 1, v_k_3011_);
lean_ctor_set(v___x_2893_, 0, v___x_2749_);
v___x_3022_ = v___x_2893_;
goto v_reusejp_3021_;
}
else
{
lean_object* v_reuseFailAlloc_3026_; 
v_reuseFailAlloc_3026_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3026_, 0, v___x_2749_);
lean_ctor_set(v_reuseFailAlloc_3026_, 1, v_k_3011_);
lean_ctor_set(v_reuseFailAlloc_3026_, 2, v_v_3012_);
lean_ctor_set(v_reuseFailAlloc_3026_, 3, v_l_2742_);
lean_ctor_set(v_reuseFailAlloc_3026_, 4, v_l_2742_);
v___x_3022_ = v_reuseFailAlloc_3026_;
goto v_reusejp_3021_;
}
v_reusejp_3021_:
{
lean_object* v___x_3024_; 
if (v_isShared_3010_ == 0)
{
lean_ctor_set(v___x_3009_, 4, v___x_3022_);
lean_ctor_set(v___x_3009_, 3, v___x_3020_);
lean_ctor_set(v___x_3009_, 2, v_v_3014_);
lean_ctor_set(v___x_3009_, 1, v_k_3013_);
lean_ctor_set(v___x_3009_, 0, v___x_3018_);
v___x_3024_ = v___x_3009_;
goto v_reusejp_3023_;
}
else
{
lean_object* v_reuseFailAlloc_3025_; 
v_reuseFailAlloc_3025_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3025_, 0, v___x_3018_);
lean_ctor_set(v_reuseFailAlloc_3025_, 1, v_k_3013_);
lean_ctor_set(v_reuseFailAlloc_3025_, 2, v_v_3014_);
lean_ctor_set(v_reuseFailAlloc_3025_, 3, v___x_3020_);
lean_ctor_set(v_reuseFailAlloc_3025_, 4, v___x_3022_);
v___x_3024_ = v_reuseFailAlloc_3025_;
goto v_reusejp_3023_;
}
v_reusejp_3023_:
{
return v___x_3024_;
}
}
}
}
}
}
else
{
lean_object* v_k_3038_; lean_object* v_v_3039_; lean_object* v___x_3040_; lean_object* v___x_3042_; 
v_k_3038_ = lean_ctor_get(v___x_2895_, 0);
lean_inc(v_k_3038_);
v_v_3039_ = lean_ctor_get(v___x_2895_, 1);
lean_inc(v_v_3039_);
lean_dec_ref(v___x_2895_);
v___x_3040_ = lean_unsigned_to_nat(2u);
if (v_isShared_2894_ == 0)
{
lean_ctor_set(v___x_2893_, 4, v_r_2743_);
lean_ctor_set(v___x_2893_, 3, v_l_2568_);
lean_ctor_set(v___x_2893_, 2, v_v_3039_);
lean_ctor_set(v___x_2893_, 1, v_k_3038_);
lean_ctor_set(v___x_2893_, 0, v___x_3040_);
v___x_3042_ = v___x_2893_;
goto v_reusejp_3041_;
}
else
{
lean_object* v_reuseFailAlloc_3043_; 
v_reuseFailAlloc_3043_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3043_, 0, v___x_3040_);
lean_ctor_set(v_reuseFailAlloc_3043_, 1, v_k_3038_);
lean_ctor_set(v_reuseFailAlloc_3043_, 2, v_v_3039_);
lean_ctor_set(v_reuseFailAlloc_3043_, 3, v_l_2568_);
lean_ctor_set(v_reuseFailAlloc_3043_, 4, v_r_2743_);
v___x_3042_ = v_reuseFailAlloc_3043_;
goto v_reusejp_3041_;
}
v_reusejp_3041_:
{
return v___x_3042_;
}
}
}
}
}
}
}
else
{
return v_l_2568_;
}
}
else
{
return v_r_2569_;
}
}
}
else
{
lean_object* v_impl_3050_; lean_object* v___x_3051_; 
v_impl_3050_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_2564_, v_l_2568_);
v___x_3051_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_3050_) == 0)
{
if (lean_obj_tag(v_r_2569_) == 0)
{
lean_object* v_size_3052_; lean_object* v_size_3053_; lean_object* v_k_3054_; lean_object* v_v_3055_; lean_object* v_l_3056_; lean_object* v_r_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; uint8_t v___x_3060_; 
v_size_3052_ = lean_ctor_get(v_impl_3050_, 0);
v_size_3053_ = lean_ctor_get(v_r_2569_, 0);
v_k_3054_ = lean_ctor_get(v_r_2569_, 1);
v_v_3055_ = lean_ctor_get(v_r_2569_, 2);
v_l_3056_ = lean_ctor_get(v_r_2569_, 3);
lean_inc(v_l_3056_);
v_r_3057_ = lean_ctor_get(v_r_2569_, 4);
v___x_3058_ = lean_unsigned_to_nat(3u);
v___x_3059_ = lean_nat_mul(v___x_3058_, v_size_3052_);
v___x_3060_ = lean_nat_dec_lt(v___x_3059_, v_size_3053_);
lean_dec(v___x_3059_);
if (v___x_3060_ == 0)
{
lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3064_; 
lean_dec(v_l_3056_);
v___x_3061_ = lean_nat_add(v___x_3051_, v_size_3052_);
v___x_3062_ = lean_nat_add(v___x_3061_, v_size_3053_);
lean_dec(v___x_3061_);
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 3, v_impl_3050_);
lean_ctor_set(v___x_2571_, 0, v___x_3062_);
v___x_3064_ = v___x_2571_;
goto v_reusejp_3063_;
}
else
{
lean_object* v_reuseFailAlloc_3065_; 
v_reuseFailAlloc_3065_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3065_, 0, v___x_3062_);
lean_ctor_set(v_reuseFailAlloc_3065_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_3065_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_3065_, 3, v_impl_3050_);
lean_ctor_set(v_reuseFailAlloc_3065_, 4, v_r_2569_);
v___x_3064_ = v_reuseFailAlloc_3065_;
goto v_reusejp_3063_;
}
v_reusejp_3063_:
{
return v___x_3064_;
}
}
else
{
lean_object* v___x_3067_; uint8_t v_isShared_3068_; uint8_t v_isSharedCheck_3129_; 
lean_inc(v_r_3057_);
lean_inc(v_v_3055_);
lean_inc(v_k_3054_);
lean_inc(v_size_3053_);
v_isSharedCheck_3129_ = !lean_is_exclusive(v_r_2569_);
if (v_isSharedCheck_3129_ == 0)
{
lean_object* v_unused_3130_; lean_object* v_unused_3131_; lean_object* v_unused_3132_; lean_object* v_unused_3133_; lean_object* v_unused_3134_; 
v_unused_3130_ = lean_ctor_get(v_r_2569_, 4);
lean_dec(v_unused_3130_);
v_unused_3131_ = lean_ctor_get(v_r_2569_, 3);
lean_dec(v_unused_3131_);
v_unused_3132_ = lean_ctor_get(v_r_2569_, 2);
lean_dec(v_unused_3132_);
v_unused_3133_ = lean_ctor_get(v_r_2569_, 1);
lean_dec(v_unused_3133_);
v_unused_3134_ = lean_ctor_get(v_r_2569_, 0);
lean_dec(v_unused_3134_);
v___x_3067_ = v_r_2569_;
v_isShared_3068_ = v_isSharedCheck_3129_;
goto v_resetjp_3066_;
}
else
{
lean_dec(v_r_2569_);
v___x_3067_ = lean_box(0);
v_isShared_3068_ = v_isSharedCheck_3129_;
goto v_resetjp_3066_;
}
v_resetjp_3066_:
{
lean_object* v_size_3069_; lean_object* v_k_3070_; lean_object* v_v_3071_; lean_object* v_l_3072_; lean_object* v_r_3073_; lean_object* v_size_3074_; lean_object* v___x_3075_; lean_object* v___x_3076_; uint8_t v___x_3077_; 
v_size_3069_ = lean_ctor_get(v_l_3056_, 0);
v_k_3070_ = lean_ctor_get(v_l_3056_, 1);
v_v_3071_ = lean_ctor_get(v_l_3056_, 2);
v_l_3072_ = lean_ctor_get(v_l_3056_, 3);
v_r_3073_ = lean_ctor_get(v_l_3056_, 4);
v_size_3074_ = lean_ctor_get(v_r_3057_, 0);
v___x_3075_ = lean_unsigned_to_nat(2u);
v___x_3076_ = lean_nat_mul(v___x_3075_, v_size_3074_);
v___x_3077_ = lean_nat_dec_lt(v_size_3069_, v___x_3076_);
lean_dec(v___x_3076_);
if (v___x_3077_ == 0)
{
lean_object* v___x_3079_; uint8_t v_isShared_3080_; uint8_t v_isSharedCheck_3105_; 
lean_inc(v_r_3073_);
lean_inc(v_l_3072_);
lean_inc(v_v_3071_);
lean_inc(v_k_3070_);
v_isSharedCheck_3105_ = !lean_is_exclusive(v_l_3056_);
if (v_isSharedCheck_3105_ == 0)
{
lean_object* v_unused_3106_; lean_object* v_unused_3107_; lean_object* v_unused_3108_; lean_object* v_unused_3109_; lean_object* v_unused_3110_; 
v_unused_3106_ = lean_ctor_get(v_l_3056_, 4);
lean_dec(v_unused_3106_);
v_unused_3107_ = lean_ctor_get(v_l_3056_, 3);
lean_dec(v_unused_3107_);
v_unused_3108_ = lean_ctor_get(v_l_3056_, 2);
lean_dec(v_unused_3108_);
v_unused_3109_ = lean_ctor_get(v_l_3056_, 1);
lean_dec(v_unused_3109_);
v_unused_3110_ = lean_ctor_get(v_l_3056_, 0);
lean_dec(v_unused_3110_);
v___x_3079_ = v_l_3056_;
v_isShared_3080_ = v_isSharedCheck_3105_;
goto v_resetjp_3078_;
}
else
{
lean_dec(v_l_3056_);
v___x_3079_ = lean_box(0);
v_isShared_3080_ = v_isSharedCheck_3105_;
goto v_resetjp_3078_;
}
v_resetjp_3078_:
{
lean_object* v___x_3081_; lean_object* v___x_3082_; lean_object* v___y_3084_; lean_object* v___y_3085_; lean_object* v___y_3086_; lean_object* v___y_3095_; 
v___x_3081_ = lean_nat_add(v___x_3051_, v_size_3052_);
v___x_3082_ = lean_nat_add(v___x_3081_, v_size_3053_);
lean_dec(v_size_3053_);
if (lean_obj_tag(v_l_3072_) == 0)
{
lean_object* v_size_3103_; 
v_size_3103_ = lean_ctor_get(v_l_3072_, 0);
lean_inc(v_size_3103_);
v___y_3095_ = v_size_3103_;
goto v___jp_3094_;
}
else
{
lean_object* v___x_3104_; 
v___x_3104_ = lean_unsigned_to_nat(0u);
v___y_3095_ = v___x_3104_;
goto v___jp_3094_;
}
v___jp_3083_:
{
lean_object* v___x_3087_; lean_object* v___x_3089_; 
v___x_3087_ = lean_nat_add(v___y_3085_, v___y_3086_);
lean_dec(v___y_3086_);
lean_dec(v___y_3085_);
if (v_isShared_3080_ == 0)
{
lean_ctor_set(v___x_3079_, 4, v_r_3057_);
lean_ctor_set(v___x_3079_, 3, v_r_3073_);
lean_ctor_set(v___x_3079_, 2, v_v_3055_);
lean_ctor_set(v___x_3079_, 1, v_k_3054_);
lean_ctor_set(v___x_3079_, 0, v___x_3087_);
v___x_3089_ = v___x_3079_;
goto v_reusejp_3088_;
}
else
{
lean_object* v_reuseFailAlloc_3093_; 
v_reuseFailAlloc_3093_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3093_, 0, v___x_3087_);
lean_ctor_set(v_reuseFailAlloc_3093_, 1, v_k_3054_);
lean_ctor_set(v_reuseFailAlloc_3093_, 2, v_v_3055_);
lean_ctor_set(v_reuseFailAlloc_3093_, 3, v_r_3073_);
lean_ctor_set(v_reuseFailAlloc_3093_, 4, v_r_3057_);
v___x_3089_ = v_reuseFailAlloc_3093_;
goto v_reusejp_3088_;
}
v_reusejp_3088_:
{
lean_object* v___x_3091_; 
if (v_isShared_3068_ == 0)
{
lean_ctor_set(v___x_3067_, 4, v___x_3089_);
lean_ctor_set(v___x_3067_, 3, v___y_3084_);
lean_ctor_set(v___x_3067_, 2, v_v_3071_);
lean_ctor_set(v___x_3067_, 1, v_k_3070_);
lean_ctor_set(v___x_3067_, 0, v___x_3082_);
v___x_3091_ = v___x_3067_;
goto v_reusejp_3090_;
}
else
{
lean_object* v_reuseFailAlloc_3092_; 
v_reuseFailAlloc_3092_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3092_, 0, v___x_3082_);
lean_ctor_set(v_reuseFailAlloc_3092_, 1, v_k_3070_);
lean_ctor_set(v_reuseFailAlloc_3092_, 2, v_v_3071_);
lean_ctor_set(v_reuseFailAlloc_3092_, 3, v___y_3084_);
lean_ctor_set(v_reuseFailAlloc_3092_, 4, v___x_3089_);
v___x_3091_ = v_reuseFailAlloc_3092_;
goto v_reusejp_3090_;
}
v_reusejp_3090_:
{
return v___x_3091_;
}
}
}
v___jp_3094_:
{
lean_object* v___x_3096_; lean_object* v___x_3098_; 
v___x_3096_ = lean_nat_add(v___x_3081_, v___y_3095_);
lean_dec(v___y_3095_);
lean_dec(v___x_3081_);
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 4, v_l_3072_);
lean_ctor_set(v___x_2571_, 3, v_impl_3050_);
lean_ctor_set(v___x_2571_, 0, v___x_3096_);
v___x_3098_ = v___x_2571_;
goto v_reusejp_3097_;
}
else
{
lean_object* v_reuseFailAlloc_3102_; 
v_reuseFailAlloc_3102_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3102_, 0, v___x_3096_);
lean_ctor_set(v_reuseFailAlloc_3102_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_3102_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_3102_, 3, v_impl_3050_);
lean_ctor_set(v_reuseFailAlloc_3102_, 4, v_l_3072_);
v___x_3098_ = v_reuseFailAlloc_3102_;
goto v_reusejp_3097_;
}
v_reusejp_3097_:
{
lean_object* v___x_3099_; 
v___x_3099_ = lean_nat_add(v___x_3051_, v_size_3074_);
if (lean_obj_tag(v_r_3073_) == 0)
{
lean_object* v_size_3100_; 
v_size_3100_ = lean_ctor_get(v_r_3073_, 0);
lean_inc(v_size_3100_);
v___y_3084_ = v___x_3098_;
v___y_3085_ = v___x_3099_;
v___y_3086_ = v_size_3100_;
goto v___jp_3083_;
}
else
{
lean_object* v___x_3101_; 
v___x_3101_ = lean_unsigned_to_nat(0u);
v___y_3084_ = v___x_3098_;
v___y_3085_ = v___x_3099_;
v___y_3086_ = v___x_3101_;
goto v___jp_3083_;
}
}
}
}
}
else
{
lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3115_; 
lean_del_object(v___x_2571_);
v___x_3111_ = lean_nat_add(v___x_3051_, v_size_3052_);
v___x_3112_ = lean_nat_add(v___x_3111_, v_size_3053_);
lean_dec(v_size_3053_);
v___x_3113_ = lean_nat_add(v___x_3111_, v_size_3069_);
lean_dec(v___x_3111_);
lean_inc_ref(v_impl_3050_);
if (v_isShared_3068_ == 0)
{
lean_ctor_set(v___x_3067_, 4, v_l_3056_);
lean_ctor_set(v___x_3067_, 3, v_impl_3050_);
lean_ctor_set(v___x_3067_, 2, v_v_2567_);
lean_ctor_set(v___x_3067_, 1, v_k_2566_);
lean_ctor_set(v___x_3067_, 0, v___x_3113_);
v___x_3115_ = v___x_3067_;
goto v_reusejp_3114_;
}
else
{
lean_object* v_reuseFailAlloc_3128_; 
v_reuseFailAlloc_3128_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3128_, 0, v___x_3113_);
lean_ctor_set(v_reuseFailAlloc_3128_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_3128_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_3128_, 3, v_impl_3050_);
lean_ctor_set(v_reuseFailAlloc_3128_, 4, v_l_3056_);
v___x_3115_ = v_reuseFailAlloc_3128_;
goto v_reusejp_3114_;
}
v_reusejp_3114_:
{
lean_object* v___x_3117_; uint8_t v_isShared_3118_; uint8_t v_isSharedCheck_3122_; 
v_isSharedCheck_3122_ = !lean_is_exclusive(v_impl_3050_);
if (v_isSharedCheck_3122_ == 0)
{
lean_object* v_unused_3123_; lean_object* v_unused_3124_; lean_object* v_unused_3125_; lean_object* v_unused_3126_; lean_object* v_unused_3127_; 
v_unused_3123_ = lean_ctor_get(v_impl_3050_, 4);
lean_dec(v_unused_3123_);
v_unused_3124_ = lean_ctor_get(v_impl_3050_, 3);
lean_dec(v_unused_3124_);
v_unused_3125_ = lean_ctor_get(v_impl_3050_, 2);
lean_dec(v_unused_3125_);
v_unused_3126_ = lean_ctor_get(v_impl_3050_, 1);
lean_dec(v_unused_3126_);
v_unused_3127_ = lean_ctor_get(v_impl_3050_, 0);
lean_dec(v_unused_3127_);
v___x_3117_ = v_impl_3050_;
v_isShared_3118_ = v_isSharedCheck_3122_;
goto v_resetjp_3116_;
}
else
{
lean_dec(v_impl_3050_);
v___x_3117_ = lean_box(0);
v_isShared_3118_ = v_isSharedCheck_3122_;
goto v_resetjp_3116_;
}
v_resetjp_3116_:
{
lean_object* v___x_3120_; 
if (v_isShared_3118_ == 0)
{
lean_ctor_set(v___x_3117_, 4, v_r_3057_);
lean_ctor_set(v___x_3117_, 3, v___x_3115_);
lean_ctor_set(v___x_3117_, 2, v_v_3055_);
lean_ctor_set(v___x_3117_, 1, v_k_3054_);
lean_ctor_set(v___x_3117_, 0, v___x_3112_);
v___x_3120_ = v___x_3117_;
goto v_reusejp_3119_;
}
else
{
lean_object* v_reuseFailAlloc_3121_; 
v_reuseFailAlloc_3121_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3121_, 0, v___x_3112_);
lean_ctor_set(v_reuseFailAlloc_3121_, 1, v_k_3054_);
lean_ctor_set(v_reuseFailAlloc_3121_, 2, v_v_3055_);
lean_ctor_set(v_reuseFailAlloc_3121_, 3, v___x_3115_);
lean_ctor_set(v_reuseFailAlloc_3121_, 4, v_r_3057_);
v___x_3120_ = v_reuseFailAlloc_3121_;
goto v_reusejp_3119_;
}
v_reusejp_3119_:
{
return v___x_3120_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_3135_; lean_object* v___x_3136_; lean_object* v___x_3138_; 
v_size_3135_ = lean_ctor_get(v_impl_3050_, 0);
v___x_3136_ = lean_nat_add(v___x_3051_, v_size_3135_);
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 3, v_impl_3050_);
lean_ctor_set(v___x_2571_, 0, v___x_3136_);
v___x_3138_ = v___x_2571_;
goto v_reusejp_3137_;
}
else
{
lean_object* v_reuseFailAlloc_3139_; 
v_reuseFailAlloc_3139_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3139_, 0, v___x_3136_);
lean_ctor_set(v_reuseFailAlloc_3139_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_3139_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_3139_, 3, v_impl_3050_);
lean_ctor_set(v_reuseFailAlloc_3139_, 4, v_r_2569_);
v___x_3138_ = v_reuseFailAlloc_3139_;
goto v_reusejp_3137_;
}
v_reusejp_3137_:
{
return v___x_3138_;
}
}
}
else
{
if (lean_obj_tag(v_r_2569_) == 0)
{
lean_object* v_l_3140_; 
v_l_3140_ = lean_ctor_get(v_r_2569_, 3);
lean_inc(v_l_3140_);
if (lean_obj_tag(v_l_3140_) == 0)
{
lean_object* v_r_3141_; 
v_r_3141_ = lean_ctor_get(v_r_2569_, 4);
lean_inc(v_r_3141_);
if (lean_obj_tag(v_r_3141_) == 0)
{
lean_object* v_size_3142_; lean_object* v_k_3143_; lean_object* v_v_3144_; lean_object* v___x_3146_; uint8_t v_isShared_3147_; uint8_t v_isSharedCheck_3157_; 
v_size_3142_ = lean_ctor_get(v_r_2569_, 0);
v_k_3143_ = lean_ctor_get(v_r_2569_, 1);
v_v_3144_ = lean_ctor_get(v_r_2569_, 2);
v_isSharedCheck_3157_ = !lean_is_exclusive(v_r_2569_);
if (v_isSharedCheck_3157_ == 0)
{
lean_object* v_unused_3158_; lean_object* v_unused_3159_; 
v_unused_3158_ = lean_ctor_get(v_r_2569_, 4);
lean_dec(v_unused_3158_);
v_unused_3159_ = lean_ctor_get(v_r_2569_, 3);
lean_dec(v_unused_3159_);
v___x_3146_ = v_r_2569_;
v_isShared_3147_ = v_isSharedCheck_3157_;
goto v_resetjp_3145_;
}
else
{
lean_inc(v_v_3144_);
lean_inc(v_k_3143_);
lean_inc(v_size_3142_);
lean_dec(v_r_2569_);
v___x_3146_ = lean_box(0);
v_isShared_3147_ = v_isSharedCheck_3157_;
goto v_resetjp_3145_;
}
v_resetjp_3145_:
{
lean_object* v_size_3148_; lean_object* v___x_3149_; lean_object* v___x_3150_; lean_object* v___x_3152_; 
v_size_3148_ = lean_ctor_get(v_l_3140_, 0);
v___x_3149_ = lean_nat_add(v___x_3051_, v_size_3142_);
lean_dec(v_size_3142_);
v___x_3150_ = lean_nat_add(v___x_3051_, v_size_3148_);
if (v_isShared_3147_ == 0)
{
lean_ctor_set(v___x_3146_, 4, v_l_3140_);
lean_ctor_set(v___x_3146_, 3, v_impl_3050_);
lean_ctor_set(v___x_3146_, 2, v_v_2567_);
lean_ctor_set(v___x_3146_, 1, v_k_2566_);
lean_ctor_set(v___x_3146_, 0, v___x_3150_);
v___x_3152_ = v___x_3146_;
goto v_reusejp_3151_;
}
else
{
lean_object* v_reuseFailAlloc_3156_; 
v_reuseFailAlloc_3156_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3156_, 0, v___x_3150_);
lean_ctor_set(v_reuseFailAlloc_3156_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_3156_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_3156_, 3, v_impl_3050_);
lean_ctor_set(v_reuseFailAlloc_3156_, 4, v_l_3140_);
v___x_3152_ = v_reuseFailAlloc_3156_;
goto v_reusejp_3151_;
}
v_reusejp_3151_:
{
lean_object* v___x_3154_; 
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 4, v_r_3141_);
lean_ctor_set(v___x_2571_, 3, v___x_3152_);
lean_ctor_set(v___x_2571_, 2, v_v_3144_);
lean_ctor_set(v___x_2571_, 1, v_k_3143_);
lean_ctor_set(v___x_2571_, 0, v___x_3149_);
v___x_3154_ = v___x_2571_;
goto v_reusejp_3153_;
}
else
{
lean_object* v_reuseFailAlloc_3155_; 
v_reuseFailAlloc_3155_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3155_, 0, v___x_3149_);
lean_ctor_set(v_reuseFailAlloc_3155_, 1, v_k_3143_);
lean_ctor_set(v_reuseFailAlloc_3155_, 2, v_v_3144_);
lean_ctor_set(v_reuseFailAlloc_3155_, 3, v___x_3152_);
lean_ctor_set(v_reuseFailAlloc_3155_, 4, v_r_3141_);
v___x_3154_ = v_reuseFailAlloc_3155_;
goto v_reusejp_3153_;
}
v_reusejp_3153_:
{
return v___x_3154_;
}
}
}
}
else
{
lean_object* v_k_3160_; lean_object* v_v_3161_; lean_object* v___x_3163_; uint8_t v_isShared_3164_; uint8_t v_isSharedCheck_3184_; 
v_k_3160_ = lean_ctor_get(v_r_2569_, 1);
v_v_3161_ = lean_ctor_get(v_r_2569_, 2);
v_isSharedCheck_3184_ = !lean_is_exclusive(v_r_2569_);
if (v_isSharedCheck_3184_ == 0)
{
lean_object* v_unused_3185_; lean_object* v_unused_3186_; lean_object* v_unused_3187_; 
v_unused_3185_ = lean_ctor_get(v_r_2569_, 4);
lean_dec(v_unused_3185_);
v_unused_3186_ = lean_ctor_get(v_r_2569_, 3);
lean_dec(v_unused_3186_);
v_unused_3187_ = lean_ctor_get(v_r_2569_, 0);
lean_dec(v_unused_3187_);
v___x_3163_ = v_r_2569_;
v_isShared_3164_ = v_isSharedCheck_3184_;
goto v_resetjp_3162_;
}
else
{
lean_inc(v_v_3161_);
lean_inc(v_k_3160_);
lean_dec(v_r_2569_);
v___x_3163_ = lean_box(0);
v_isShared_3164_ = v_isSharedCheck_3184_;
goto v_resetjp_3162_;
}
v_resetjp_3162_:
{
lean_object* v_k_3165_; lean_object* v_v_3166_; lean_object* v___x_3168_; uint8_t v_isShared_3169_; uint8_t v_isSharedCheck_3180_; 
v_k_3165_ = lean_ctor_get(v_l_3140_, 1);
v_v_3166_ = lean_ctor_get(v_l_3140_, 2);
v_isSharedCheck_3180_ = !lean_is_exclusive(v_l_3140_);
if (v_isSharedCheck_3180_ == 0)
{
lean_object* v_unused_3181_; lean_object* v_unused_3182_; lean_object* v_unused_3183_; 
v_unused_3181_ = lean_ctor_get(v_l_3140_, 4);
lean_dec(v_unused_3181_);
v_unused_3182_ = lean_ctor_get(v_l_3140_, 3);
lean_dec(v_unused_3182_);
v_unused_3183_ = lean_ctor_get(v_l_3140_, 0);
lean_dec(v_unused_3183_);
v___x_3168_ = v_l_3140_;
v_isShared_3169_ = v_isSharedCheck_3180_;
goto v_resetjp_3167_;
}
else
{
lean_inc(v_v_3166_);
lean_inc(v_k_3165_);
lean_dec(v_l_3140_);
v___x_3168_ = lean_box(0);
v_isShared_3169_ = v_isSharedCheck_3180_;
goto v_resetjp_3167_;
}
v_resetjp_3167_:
{
lean_object* v___x_3170_; lean_object* v___x_3172_; 
v___x_3170_ = lean_unsigned_to_nat(3u);
if (v_isShared_3169_ == 0)
{
lean_ctor_set(v___x_3168_, 4, v_r_3141_);
lean_ctor_set(v___x_3168_, 3, v_r_3141_);
lean_ctor_set(v___x_3168_, 2, v_v_2567_);
lean_ctor_set(v___x_3168_, 1, v_k_2566_);
lean_ctor_set(v___x_3168_, 0, v___x_3051_);
v___x_3172_ = v___x_3168_;
goto v_reusejp_3171_;
}
else
{
lean_object* v_reuseFailAlloc_3179_; 
v_reuseFailAlloc_3179_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3179_, 0, v___x_3051_);
lean_ctor_set(v_reuseFailAlloc_3179_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_3179_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_3179_, 3, v_r_3141_);
lean_ctor_set(v_reuseFailAlloc_3179_, 4, v_r_3141_);
v___x_3172_ = v_reuseFailAlloc_3179_;
goto v_reusejp_3171_;
}
v_reusejp_3171_:
{
lean_object* v___x_3174_; 
if (v_isShared_3164_ == 0)
{
lean_ctor_set(v___x_3163_, 3, v_r_3141_);
lean_ctor_set(v___x_3163_, 0, v___x_3051_);
v___x_3174_ = v___x_3163_;
goto v_reusejp_3173_;
}
else
{
lean_object* v_reuseFailAlloc_3178_; 
v_reuseFailAlloc_3178_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3178_, 0, v___x_3051_);
lean_ctor_set(v_reuseFailAlloc_3178_, 1, v_k_3160_);
lean_ctor_set(v_reuseFailAlloc_3178_, 2, v_v_3161_);
lean_ctor_set(v_reuseFailAlloc_3178_, 3, v_r_3141_);
lean_ctor_set(v_reuseFailAlloc_3178_, 4, v_r_3141_);
v___x_3174_ = v_reuseFailAlloc_3178_;
goto v_reusejp_3173_;
}
v_reusejp_3173_:
{
lean_object* v___x_3176_; 
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 4, v___x_3174_);
lean_ctor_set(v___x_2571_, 3, v___x_3172_);
lean_ctor_set(v___x_2571_, 2, v_v_3166_);
lean_ctor_set(v___x_2571_, 1, v_k_3165_);
lean_ctor_set(v___x_2571_, 0, v___x_3170_);
v___x_3176_ = v___x_2571_;
goto v_reusejp_3175_;
}
else
{
lean_object* v_reuseFailAlloc_3177_; 
v_reuseFailAlloc_3177_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3177_, 0, v___x_3170_);
lean_ctor_set(v_reuseFailAlloc_3177_, 1, v_k_3165_);
lean_ctor_set(v_reuseFailAlloc_3177_, 2, v_v_3166_);
lean_ctor_set(v_reuseFailAlloc_3177_, 3, v___x_3172_);
lean_ctor_set(v_reuseFailAlloc_3177_, 4, v___x_3174_);
v___x_3176_ = v_reuseFailAlloc_3177_;
goto v_reusejp_3175_;
}
v_reusejp_3175_:
{
return v___x_3176_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_3188_; 
v_r_3188_ = lean_ctor_get(v_r_2569_, 4);
lean_inc(v_r_3188_);
if (lean_obj_tag(v_r_3188_) == 0)
{
lean_object* v_k_3189_; lean_object* v_v_3190_; lean_object* v___x_3192_; uint8_t v_isShared_3193_; uint8_t v_isSharedCheck_3201_; 
v_k_3189_ = lean_ctor_get(v_r_2569_, 1);
v_v_3190_ = lean_ctor_get(v_r_2569_, 2);
v_isSharedCheck_3201_ = !lean_is_exclusive(v_r_2569_);
if (v_isSharedCheck_3201_ == 0)
{
lean_object* v_unused_3202_; lean_object* v_unused_3203_; lean_object* v_unused_3204_; 
v_unused_3202_ = lean_ctor_get(v_r_2569_, 4);
lean_dec(v_unused_3202_);
v_unused_3203_ = lean_ctor_get(v_r_2569_, 3);
lean_dec(v_unused_3203_);
v_unused_3204_ = lean_ctor_get(v_r_2569_, 0);
lean_dec(v_unused_3204_);
v___x_3192_ = v_r_2569_;
v_isShared_3193_ = v_isSharedCheck_3201_;
goto v_resetjp_3191_;
}
else
{
lean_inc(v_v_3190_);
lean_inc(v_k_3189_);
lean_dec(v_r_2569_);
v___x_3192_ = lean_box(0);
v_isShared_3193_ = v_isSharedCheck_3201_;
goto v_resetjp_3191_;
}
v_resetjp_3191_:
{
lean_object* v___x_3194_; lean_object* v___x_3196_; 
v___x_3194_ = lean_unsigned_to_nat(3u);
if (v_isShared_3193_ == 0)
{
lean_ctor_set(v___x_3192_, 4, v_l_3140_);
lean_ctor_set(v___x_3192_, 2, v_v_2567_);
lean_ctor_set(v___x_3192_, 1, v_k_2566_);
lean_ctor_set(v___x_3192_, 0, v___x_3051_);
v___x_3196_ = v___x_3192_;
goto v_reusejp_3195_;
}
else
{
lean_object* v_reuseFailAlloc_3200_; 
v_reuseFailAlloc_3200_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3200_, 0, v___x_3051_);
lean_ctor_set(v_reuseFailAlloc_3200_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_3200_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_3200_, 3, v_l_3140_);
lean_ctor_set(v_reuseFailAlloc_3200_, 4, v_l_3140_);
v___x_3196_ = v_reuseFailAlloc_3200_;
goto v_reusejp_3195_;
}
v_reusejp_3195_:
{
lean_object* v___x_3198_; 
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 4, v_r_3188_);
lean_ctor_set(v___x_2571_, 3, v___x_3196_);
lean_ctor_set(v___x_2571_, 2, v_v_3190_);
lean_ctor_set(v___x_2571_, 1, v_k_3189_);
lean_ctor_set(v___x_2571_, 0, v___x_3194_);
v___x_3198_ = v___x_2571_;
goto v_reusejp_3197_;
}
else
{
lean_object* v_reuseFailAlloc_3199_; 
v_reuseFailAlloc_3199_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3199_, 0, v___x_3194_);
lean_ctor_set(v_reuseFailAlloc_3199_, 1, v_k_3189_);
lean_ctor_set(v_reuseFailAlloc_3199_, 2, v_v_3190_);
lean_ctor_set(v_reuseFailAlloc_3199_, 3, v___x_3196_);
lean_ctor_set(v_reuseFailAlloc_3199_, 4, v_r_3188_);
v___x_3198_ = v_reuseFailAlloc_3199_;
goto v_reusejp_3197_;
}
v_reusejp_3197_:
{
return v___x_3198_;
}
}
}
}
else
{
lean_object* v_size_3205_; lean_object* v_k_3206_; lean_object* v_v_3207_; lean_object* v___x_3209_; uint8_t v_isShared_3210_; uint8_t v_isSharedCheck_3218_; 
v_size_3205_ = lean_ctor_get(v_r_2569_, 0);
v_k_3206_ = lean_ctor_get(v_r_2569_, 1);
v_v_3207_ = lean_ctor_get(v_r_2569_, 2);
v_isSharedCheck_3218_ = !lean_is_exclusive(v_r_2569_);
if (v_isSharedCheck_3218_ == 0)
{
lean_object* v_unused_3219_; lean_object* v_unused_3220_; 
v_unused_3219_ = lean_ctor_get(v_r_2569_, 4);
lean_dec(v_unused_3219_);
v_unused_3220_ = lean_ctor_get(v_r_2569_, 3);
lean_dec(v_unused_3220_);
v___x_3209_ = v_r_2569_;
v_isShared_3210_ = v_isSharedCheck_3218_;
goto v_resetjp_3208_;
}
else
{
lean_inc(v_v_3207_);
lean_inc(v_k_3206_);
lean_inc(v_size_3205_);
lean_dec(v_r_2569_);
v___x_3209_ = lean_box(0);
v_isShared_3210_ = v_isSharedCheck_3218_;
goto v_resetjp_3208_;
}
v_resetjp_3208_:
{
lean_object* v___x_3212_; 
if (v_isShared_3210_ == 0)
{
lean_ctor_set(v___x_3209_, 3, v_r_3188_);
v___x_3212_ = v___x_3209_;
goto v_reusejp_3211_;
}
else
{
lean_object* v_reuseFailAlloc_3217_; 
v_reuseFailAlloc_3217_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3217_, 0, v_size_3205_);
lean_ctor_set(v_reuseFailAlloc_3217_, 1, v_k_3206_);
lean_ctor_set(v_reuseFailAlloc_3217_, 2, v_v_3207_);
lean_ctor_set(v_reuseFailAlloc_3217_, 3, v_r_3188_);
lean_ctor_set(v_reuseFailAlloc_3217_, 4, v_r_3188_);
v___x_3212_ = v_reuseFailAlloc_3217_;
goto v_reusejp_3211_;
}
v_reusejp_3211_:
{
lean_object* v___x_3213_; lean_object* v___x_3215_; 
v___x_3213_ = lean_unsigned_to_nat(2u);
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 4, v___x_3212_);
lean_ctor_set(v___x_2571_, 3, v_r_3188_);
lean_ctor_set(v___x_2571_, 0, v___x_3213_);
v___x_3215_ = v___x_2571_;
goto v_reusejp_3214_;
}
else
{
lean_object* v_reuseFailAlloc_3216_; 
v_reuseFailAlloc_3216_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3216_, 0, v___x_3213_);
lean_ctor_set(v_reuseFailAlloc_3216_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_3216_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_3216_, 3, v_r_3188_);
lean_ctor_set(v_reuseFailAlloc_3216_, 4, v___x_3212_);
v___x_3215_ = v_reuseFailAlloc_3216_;
goto v_reusejp_3214_;
}
v_reusejp_3214_:
{
return v___x_3215_;
}
}
}
}
}
}
else
{
lean_object* v___x_3222_; 
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 3, v_r_2569_);
lean_ctor_set(v___x_2571_, 0, v___x_3051_);
v___x_3222_ = v___x_2571_;
goto v_reusejp_3221_;
}
else
{
lean_object* v_reuseFailAlloc_3223_; 
v_reuseFailAlloc_3223_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3223_, 0, v___x_3051_);
lean_ctor_set(v_reuseFailAlloc_3223_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_3223_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_3223_, 3, v_r_2569_);
lean_ctor_set(v_reuseFailAlloc_3223_, 4, v_r_2569_);
v___x_3222_ = v_reuseFailAlloc_3223_;
goto v_reusejp_3221_;
}
v_reusejp_3221_:
{
return v___x_3222_;
}
}
}
}
}
}
else
{
return v_t_2565_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg___boxed(lean_object* v_k_3226_, lean_object* v_t_3227_){
_start:
{
lean_object* v_res_3228_; 
v_res_3228_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_3226_, v_t_3227_);
lean_dec(v_k_3226_);
return v_res_3228_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_eraseJoinPointDecl(lean_object* v_ctx_3229_, lean_object* v_j_3230_){
_start:
{
lean_object* v_vars_3231_; lean_object* v_jps_3232_; lean_object* v___x_3234_; uint8_t v_isShared_3235_; uint8_t v_isSharedCheck_3240_; 
v_vars_3231_ = lean_ctor_get(v_ctx_3229_, 0);
v_jps_3232_ = lean_ctor_get(v_ctx_3229_, 1);
v_isSharedCheck_3240_ = !lean_is_exclusive(v_ctx_3229_);
if (v_isSharedCheck_3240_ == 0)
{
v___x_3234_ = v_ctx_3229_;
v_isShared_3235_ = v_isSharedCheck_3240_;
goto v_resetjp_3233_;
}
else
{
lean_inc(v_jps_3232_);
lean_inc(v_vars_3231_);
lean_dec(v_ctx_3229_);
v___x_3234_ = lean_box(0);
v_isShared_3235_ = v_isSharedCheck_3240_;
goto v_resetjp_3233_;
}
v_resetjp_3233_:
{
lean_object* v___x_3236_; lean_object* v___x_3238_; 
v___x_3236_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_j_3230_, v_jps_3232_);
if (v_isShared_3235_ == 0)
{
lean_ctor_set(v___x_3234_, 1, v___x_3236_);
v___x_3238_ = v___x_3234_;
goto v_reusejp_3237_;
}
else
{
lean_object* v_reuseFailAlloc_3239_; 
v_reuseFailAlloc_3239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3239_, 0, v_vars_3231_);
lean_ctor_set(v_reuseFailAlloc_3239_, 1, v___x_3236_);
v___x_3238_ = v_reuseFailAlloc_3239_;
goto v_reusejp_3237_;
}
v_reusejp_3237_:
{
return v___x_3238_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_eraseJoinPointDecl___boxed(lean_object* v_ctx_3241_, lean_object* v_j_3242_){
_start:
{
lean_object* v_res_3243_; 
v_res_3243_ = l_Lean_IR_LocalContext_eraseJoinPointDecl(v_ctx_3241_, v_j_3242_);
lean_dec(v_j_3242_);
return v_res_3243_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0(lean_object* v_00_u03b2_3244_, lean_object* v_k_3245_, lean_object* v_t_3246_, lean_object* v_h_3247_){
_start:
{
lean_object* v___x_3248_; 
v___x_3248_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_3245_, v_t_3246_);
return v___x_3248_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___boxed(lean_object* v_00_u03b2_3249_, lean_object* v_k_3250_, lean_object* v_t_3251_, lean_object* v_h_3252_){
_start:
{
lean_object* v_res_3253_; 
v_res_3253_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0(v_00_u03b2_3249_, v_k_3250_, v_t_3251_, v_h_3252_);
lean_dec(v_k_3250_);
return v_res_3253_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getType(lean_object* v_ctx_3254_, lean_object* v_x_3255_){
_start:
{
lean_object* v_vars_3256_; lean_object* v___x_3257_; 
v_vars_3256_ = lean_ctor_get(v_ctx_3254_, 0);
v___x_3257_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_3256_, v_x_3255_);
if (lean_obj_tag(v___x_3257_) == 1)
{
lean_object* v_val_3258_; lean_object* v___x_3260_; uint8_t v_isShared_3261_; uint8_t v_isSharedCheck_3266_; 
v_val_3258_ = lean_ctor_get(v___x_3257_, 0);
v_isSharedCheck_3266_ = !lean_is_exclusive(v___x_3257_);
if (v_isSharedCheck_3266_ == 0)
{
v___x_3260_ = v___x_3257_;
v_isShared_3261_ = v_isSharedCheck_3266_;
goto v_resetjp_3259_;
}
else
{
lean_inc(v_val_3258_);
lean_dec(v___x_3257_);
v___x_3260_ = lean_box(0);
v_isShared_3261_ = v_isSharedCheck_3266_;
goto v_resetjp_3259_;
}
v_resetjp_3259_:
{
lean_object* v_a_3262_; lean_object* v___x_3264_; 
v_a_3262_ = lean_ctor_get(v_val_3258_, 0);
lean_inc(v_a_3262_);
lean_dec(v_val_3258_);
if (v_isShared_3261_ == 0)
{
lean_ctor_set(v___x_3260_, 0, v_a_3262_);
v___x_3264_ = v___x_3260_;
goto v_reusejp_3263_;
}
else
{
lean_object* v_reuseFailAlloc_3265_; 
v_reuseFailAlloc_3265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3265_, 0, v_a_3262_);
v___x_3264_ = v_reuseFailAlloc_3265_;
goto v_reusejp_3263_;
}
v_reusejp_3263_:
{
return v___x_3264_;
}
}
}
else
{
lean_object* v___x_3267_; 
lean_dec(v___x_3257_);
v___x_3267_ = lean_box(0);
return v___x_3267_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getType___boxed(lean_object* v_ctx_3268_, lean_object* v_x_3269_){
_start:
{
lean_object* v_res_3270_; 
v_res_3270_ = l_Lean_IR_LocalContext_getType(v_ctx_3268_, v_x_3269_);
lean_dec(v_x_3269_);
lean_dec_ref(v_ctx_3268_);
return v_res_3270_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getValue(lean_object* v_ctx_3271_, lean_object* v_x_3272_){
_start:
{
lean_object* v_vars_3273_; lean_object* v___x_3274_; 
v_vars_3273_ = lean_ctor_get(v_ctx_3271_, 0);
v___x_3274_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_3273_, v_x_3272_);
if (lean_obj_tag(v___x_3274_) == 1)
{
lean_object* v_val_3275_; lean_object* v___x_3277_; uint8_t v_isShared_3278_; uint8_t v_isSharedCheck_3284_; 
v_val_3275_ = lean_ctor_get(v___x_3274_, 0);
v_isSharedCheck_3284_ = !lean_is_exclusive(v___x_3274_);
if (v_isSharedCheck_3284_ == 0)
{
v___x_3277_ = v___x_3274_;
v_isShared_3278_ = v_isSharedCheck_3284_;
goto v_resetjp_3276_;
}
else
{
lean_inc(v_val_3275_);
lean_dec(v___x_3274_);
v___x_3277_ = lean_box(0);
v_isShared_3278_ = v_isSharedCheck_3284_;
goto v_resetjp_3276_;
}
v_resetjp_3276_:
{
if (lean_obj_tag(v_val_3275_) == 1)
{
lean_object* v_a_3279_; lean_object* v___x_3281_; 
v_a_3279_ = lean_ctor_get(v_val_3275_, 1);
lean_inc_ref(v_a_3279_);
lean_dec_ref_known(v_val_3275_, 2);
if (v_isShared_3278_ == 0)
{
lean_ctor_set(v___x_3277_, 0, v_a_3279_);
v___x_3281_ = v___x_3277_;
goto v_reusejp_3280_;
}
else
{
lean_object* v_reuseFailAlloc_3282_; 
v_reuseFailAlloc_3282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3282_, 0, v_a_3279_);
v___x_3281_ = v_reuseFailAlloc_3282_;
goto v_reusejp_3280_;
}
v_reusejp_3280_:
{
return v___x_3281_;
}
}
else
{
lean_object* v___x_3283_; 
lean_del_object(v___x_3277_);
lean_dec(v_val_3275_);
v___x_3283_ = lean_box(0);
return v___x_3283_;
}
}
}
else
{
lean_object* v___x_3285_; 
lean_dec(v___x_3274_);
v___x_3285_ = lean_box(0);
return v___x_3285_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getValue___boxed(lean_object* v_ctx_3286_, lean_object* v_x_3287_){
_start:
{
lean_object* v_res_3288_; 
v_res_3288_ = l_Lean_IR_LocalContext_getValue(v_ctx_3286_, v_x_3287_);
lean_dec(v_x_3287_);
lean_dec_ref(v_ctx_3286_);
return v_res_3288_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_VarId_alphaEqv(lean_object* v_00_u03c1_3289_, lean_object* v_v_u2081_3290_, lean_object* v_v_u2082_3291_){
_start:
{
lean_object* v___x_3292_; 
v___x_3292_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_00_u03c1_3289_, v_v_u2081_3290_);
if (lean_obj_tag(v___x_3292_) == 0)
{
uint8_t v___x_3293_; 
v___x_3293_ = lean_nat_dec_eq(v_v_u2081_3290_, v_v_u2082_3291_);
return v___x_3293_;
}
else
{
lean_object* v_val_3294_; uint8_t v___x_3295_; 
v_val_3294_ = lean_ctor_get(v___x_3292_, 0);
lean_inc(v_val_3294_);
lean_dec_ref_known(v___x_3292_, 1);
v___x_3295_ = lean_nat_dec_eq(v_val_3294_, v_v_u2082_3291_);
lean_dec(v_val_3294_);
return v___x_3295_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_VarId_alphaEqv___boxed(lean_object* v_00_u03c1_3296_, lean_object* v_v_u2081_3297_, lean_object* v_v_u2082_3298_){
_start:
{
uint8_t v_res_3299_; lean_object* v_r_3300_; 
v_res_3299_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3296_, v_v_u2081_3297_, v_v_u2082_3298_);
lean_dec(v_v_u2082_3298_);
lean_dec(v_v_u2081_3297_);
lean_dec(v_00_u03c1_3296_);
v_r_3300_ = lean_box(v_res_3299_);
return v_r_3300_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Arg_alphaEqv(lean_object* v_00_u03c1_3303_, lean_object* v_x_3304_, lean_object* v_x_3305_){
_start:
{
if (lean_obj_tag(v_x_3304_) == 0)
{
if (lean_obj_tag(v_x_3305_) == 0)
{
lean_object* v_id_3306_; lean_object* v_id_3307_; uint8_t v___x_3308_; 
v_id_3306_ = lean_ctor_get(v_x_3304_, 0);
v_id_3307_ = lean_ctor_get(v_x_3305_, 0);
v___x_3308_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3303_, v_id_3306_, v_id_3307_);
return v___x_3308_;
}
else
{
uint8_t v___x_3309_; 
v___x_3309_ = 0;
return v___x_3309_;
}
}
else
{
if (lean_obj_tag(v_x_3305_) == 1)
{
uint8_t v___x_3310_; 
v___x_3310_ = 1;
return v___x_3310_;
}
else
{
uint8_t v___x_3311_; 
v___x_3311_ = 0;
return v___x_3311_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_alphaEqv___boxed(lean_object* v_00_u03c1_3312_, lean_object* v_x_3313_, lean_object* v_x_3314_){
_start:
{
uint8_t v_res_3315_; lean_object* v_r_3316_; 
v_res_3315_ = l_Lean_IR_Arg_alphaEqv(v_00_u03c1_3312_, v_x_3313_, v_x_3314_);
lean_dec(v_x_3314_);
lean_dec(v_x_3313_);
lean_dec(v_00_u03c1_3312_);
v_r_3316_ = lean_box(v_res_3315_);
return v_r_3316_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(lean_object* v_00_u03c1_3319_, lean_object* v_xs_3320_, lean_object* v_ys_3321_, lean_object* v_x_3322_){
_start:
{
lean_object* v_zero_3323_; uint8_t v_isZero_3324_; 
v_zero_3323_ = lean_unsigned_to_nat(0u);
v_isZero_3324_ = lean_nat_dec_eq(v_x_3322_, v_zero_3323_);
if (v_isZero_3324_ == 1)
{
lean_dec(v_x_3322_);
return v_isZero_3324_;
}
else
{
lean_object* v_one_3325_; lean_object* v_n_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; uint8_t v___x_3329_; 
v_one_3325_ = lean_unsigned_to_nat(1u);
v_n_3326_ = lean_nat_sub(v_x_3322_, v_one_3325_);
lean_dec(v_x_3322_);
v___x_3327_ = lean_array_fget_borrowed(v_xs_3320_, v_n_3326_);
v___x_3328_ = lean_array_fget_borrowed(v_ys_3321_, v_n_3326_);
v___x_3329_ = l_Lean_IR_Arg_alphaEqv(v_00_u03c1_3319_, v___x_3327_, v___x_3328_);
if (v___x_3329_ == 0)
{
lean_dec(v_n_3326_);
return v___x_3329_;
}
else
{
v_x_3322_ = v_n_3326_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg___boxed(lean_object* v_00_u03c1_3331_, lean_object* v_xs_3332_, lean_object* v_ys_3333_, lean_object* v_x_3334_){
_start:
{
uint8_t v_res_3335_; lean_object* v_r_3336_; 
v_res_3335_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(v_00_u03c1_3331_, v_xs_3332_, v_ys_3333_, v_x_3334_);
lean_dec_ref(v_ys_3333_);
lean_dec_ref(v_xs_3332_);
lean_dec(v_00_u03c1_3331_);
v_r_3336_ = lean_box(v_res_3335_);
return v_r_3336_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_args_alphaEqv(lean_object* v_00_u03c1_3337_, lean_object* v_args_u2081_3338_, lean_object* v_args_u2082_3339_){
_start:
{
lean_object* v___x_3340_; lean_object* v___x_3341_; uint8_t v___x_3342_; 
v___x_3340_ = lean_array_get_size(v_args_u2081_3338_);
v___x_3341_ = lean_array_get_size(v_args_u2082_3339_);
v___x_3342_ = lean_nat_dec_eq(v___x_3340_, v___x_3341_);
if (v___x_3342_ == 0)
{
return v___x_3342_;
}
else
{
uint8_t v___x_3343_; 
v___x_3343_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(v_00_u03c1_3337_, v_args_u2081_3338_, v_args_u2082_3339_, v___x_3340_);
return v___x_3343_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_args_alphaEqv___boxed(lean_object* v_00_u03c1_3344_, lean_object* v_args_u2081_3345_, lean_object* v_args_u2082_3346_){
_start:
{
uint8_t v_res_3347_; lean_object* v_r_3348_; 
v_res_3347_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3344_, v_args_u2081_3345_, v_args_u2082_3346_);
lean_dec_ref(v_args_u2082_3346_);
lean_dec_ref(v_args_u2081_3345_);
lean_dec(v_00_u03c1_3344_);
v_r_3348_ = lean_box(v_res_3347_);
return v_r_3348_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0(lean_object* v_00_u03c1_3349_, lean_object* v_xs_3350_, lean_object* v_ys_3351_, lean_object* v_hsz_3352_, lean_object* v_x_3353_, lean_object* v_x_3354_){
_start:
{
uint8_t v___x_3355_; 
v___x_3355_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(v_00_u03c1_3349_, v_xs_3350_, v_ys_3351_, v_x_3353_);
return v___x_3355_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___boxed(lean_object* v_00_u03c1_3356_, lean_object* v_xs_3357_, lean_object* v_ys_3358_, lean_object* v_hsz_3359_, lean_object* v_x_3360_, lean_object* v_x_3361_){
_start:
{
uint8_t v_res_3362_; lean_object* v_r_3363_; 
v_res_3362_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0(v_00_u03c1_3356_, v_xs_3357_, v_ys_3358_, v_hsz_3359_, v_x_3360_, v_x_3361_);
lean_dec_ref(v_ys_3358_);
lean_dec_ref(v_xs_3357_);
lean_dec(v_00_u03c1_3356_);
v_r_3363_ = lean_box(v_res_3362_);
return v_r_3363_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Expr_alphaEqv(lean_object* v_00_u03c1_3366_, lean_object* v_x_3367_, lean_object* v_x_3368_){
_start:
{
lean_object* v_n_u2081_3370_; lean_object* v_x_u2081_3371_; lean_object* v_n_u2082_3372_; lean_object* v_x_u2082_3373_; lean_object* v_c_u2081_3377_; lean_object* v_ys_u2081_3378_; lean_object* v_c_u2082_3379_; lean_object* v_ys_u2082_3380_; 
switch(lean_obj_tag(v_x_3367_))
{
case 0:
{
if (lean_obj_tag(v_x_3368_) == 0)
{
lean_object* v_i_3383_; lean_object* v_ys_3384_; lean_object* v_i_3385_; lean_object* v_ys_3386_; uint8_t v___x_3387_; 
v_i_3383_ = lean_ctor_get(v_x_3367_, 0);
v_ys_3384_ = lean_ctor_get(v_x_3367_, 1);
v_i_3385_ = lean_ctor_get(v_x_3368_, 0);
v_ys_3386_ = lean_ctor_get(v_x_3368_, 1);
v___x_3387_ = l_Lean_IR_instBEqCtorInfo_beq(v_i_3383_, v_i_3385_);
if (v___x_3387_ == 0)
{
return v___x_3387_;
}
else
{
uint8_t v___x_3388_; 
v___x_3388_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3366_, v_ys_3384_, v_ys_3386_);
return v___x_3388_;
}
}
else
{
uint8_t v___x_3389_; 
v___x_3389_ = 0;
return v___x_3389_;
}
}
case 1:
{
if (lean_obj_tag(v_x_3368_) == 1)
{
lean_object* v_n_3390_; lean_object* v_x_3391_; lean_object* v_n_3392_; lean_object* v_x_3393_; 
v_n_3390_ = lean_ctor_get(v_x_3367_, 0);
v_x_3391_ = lean_ctor_get(v_x_3367_, 1);
v_n_3392_ = lean_ctor_get(v_x_3368_, 0);
v_x_3393_ = lean_ctor_get(v_x_3368_, 1);
v_n_u2081_3370_ = v_n_3390_;
v_x_u2081_3371_ = v_x_3391_;
v_n_u2082_3372_ = v_n_3392_;
v_x_u2082_3373_ = v_x_3393_;
goto v___jp_3369_;
}
else
{
uint8_t v___x_3394_; 
v___x_3394_ = 0;
return v___x_3394_;
}
}
case 2:
{
if (lean_obj_tag(v_x_3368_) == 2)
{
lean_object* v_x_3395_; lean_object* v_i_3396_; uint8_t v_updtHeader_3397_; lean_object* v_ys_3398_; lean_object* v_x_3399_; lean_object* v_i_3400_; uint8_t v_updtHeader_3401_; lean_object* v_ys_3402_; uint8_t v___x_3403_; 
v_x_3395_ = lean_ctor_get(v_x_3367_, 0);
v_i_3396_ = lean_ctor_get(v_x_3367_, 1);
v_updtHeader_3397_ = lean_ctor_get_uint8(v_x_3367_, sizeof(void*)*3);
v_ys_3398_ = lean_ctor_get(v_x_3367_, 2);
v_x_3399_ = lean_ctor_get(v_x_3368_, 0);
v_i_3400_ = lean_ctor_get(v_x_3368_, 1);
v_updtHeader_3401_ = lean_ctor_get_uint8(v_x_3368_, sizeof(void*)*3);
v_ys_3402_ = lean_ctor_get(v_x_3368_, 2);
v___x_3403_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3366_, v_x_3395_, v_x_3399_);
if (v___x_3403_ == 0)
{
return v___x_3403_;
}
else
{
uint8_t v___x_3404_; 
v___x_3404_ = l_Lean_IR_instBEqCtorInfo_beq(v_i_3396_, v_i_3400_);
if (v___x_3404_ == 0)
{
return v___x_3404_;
}
else
{
if (v_updtHeader_3401_ == 0)
{
if (v_updtHeader_3397_ == 0)
{
uint8_t v___x_3405_; 
v___x_3405_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3366_, v_ys_3398_, v_ys_3402_);
return v___x_3405_;
}
else
{
return v_updtHeader_3401_;
}
}
else
{
if (v_updtHeader_3397_ == 0)
{
return v_updtHeader_3397_;
}
else
{
uint8_t v___x_3406_; 
v___x_3406_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3366_, v_ys_3398_, v_ys_3402_);
return v___x_3406_;
}
}
}
}
}
else
{
uint8_t v___x_3407_; 
v___x_3407_ = 0;
return v___x_3407_;
}
}
case 3:
{
if (lean_obj_tag(v_x_3368_) == 3)
{
lean_object* v_i_3408_; lean_object* v_x_3409_; lean_object* v_i_3410_; lean_object* v_x_3411_; 
v_i_3408_ = lean_ctor_get(v_x_3367_, 0);
v_x_3409_ = lean_ctor_get(v_x_3367_, 1);
v_i_3410_ = lean_ctor_get(v_x_3368_, 0);
v_x_3411_ = lean_ctor_get(v_x_3368_, 1);
v_n_u2081_3370_ = v_i_3408_;
v_x_u2081_3371_ = v_x_3409_;
v_n_u2082_3372_ = v_i_3410_;
v_x_u2082_3373_ = v_x_3411_;
goto v___jp_3369_;
}
else
{
uint8_t v___x_3412_; 
v___x_3412_ = 0;
return v___x_3412_;
}
}
case 4:
{
if (lean_obj_tag(v_x_3368_) == 4)
{
lean_object* v_i_3413_; lean_object* v_x_3414_; lean_object* v_i_3415_; lean_object* v_x_3416_; 
v_i_3413_ = lean_ctor_get(v_x_3367_, 0);
v_x_3414_ = lean_ctor_get(v_x_3367_, 1);
v_i_3415_ = lean_ctor_get(v_x_3368_, 0);
v_x_3416_ = lean_ctor_get(v_x_3368_, 1);
v_n_u2081_3370_ = v_i_3413_;
v_x_u2081_3371_ = v_x_3414_;
v_n_u2082_3372_ = v_i_3415_;
v_x_u2082_3373_ = v_x_3416_;
goto v___jp_3369_;
}
else
{
uint8_t v___x_3417_; 
v___x_3417_ = 0;
return v___x_3417_;
}
}
case 5:
{
if (lean_obj_tag(v_x_3368_) == 5)
{
lean_object* v_n_3418_; lean_object* v_offset_3419_; lean_object* v_x_3420_; lean_object* v_n_3421_; lean_object* v_offset_3422_; lean_object* v_x_3423_; uint8_t v___x_3424_; 
v_n_3418_ = lean_ctor_get(v_x_3367_, 0);
v_offset_3419_ = lean_ctor_get(v_x_3367_, 1);
v_x_3420_ = lean_ctor_get(v_x_3367_, 2);
v_n_3421_ = lean_ctor_get(v_x_3368_, 0);
v_offset_3422_ = lean_ctor_get(v_x_3368_, 1);
v_x_3423_ = lean_ctor_get(v_x_3368_, 2);
v___x_3424_ = lean_nat_dec_eq(v_n_3418_, v_n_3421_);
if (v___x_3424_ == 0)
{
return v___x_3424_;
}
else
{
uint8_t v___x_3425_; 
v___x_3425_ = lean_nat_dec_eq(v_offset_3419_, v_offset_3422_);
if (v___x_3425_ == 0)
{
return v___x_3425_;
}
else
{
uint8_t v___x_3426_; 
v___x_3426_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3366_, v_x_3420_, v_x_3423_);
return v___x_3426_;
}
}
}
else
{
uint8_t v___x_3427_; 
v___x_3427_ = 0;
return v___x_3427_;
}
}
case 6:
{
if (lean_obj_tag(v_x_3368_) == 6)
{
lean_object* v_c_3428_; lean_object* v_ys_3429_; lean_object* v_c_3430_; lean_object* v_ys_3431_; 
v_c_3428_ = lean_ctor_get(v_x_3367_, 0);
v_ys_3429_ = lean_ctor_get(v_x_3367_, 1);
v_c_3430_ = lean_ctor_get(v_x_3368_, 0);
v_ys_3431_ = lean_ctor_get(v_x_3368_, 1);
v_c_u2081_3377_ = v_c_3428_;
v_ys_u2081_3378_ = v_ys_3429_;
v_c_u2082_3379_ = v_c_3430_;
v_ys_u2082_3380_ = v_ys_3431_;
goto v___jp_3376_;
}
else
{
uint8_t v___x_3432_; 
v___x_3432_ = 0;
return v___x_3432_;
}
}
case 7:
{
if (lean_obj_tag(v_x_3368_) == 7)
{
lean_object* v_c_3433_; lean_object* v_ys_3434_; lean_object* v_c_3435_; lean_object* v_ys_3436_; 
v_c_3433_ = lean_ctor_get(v_x_3367_, 0);
v_ys_3434_ = lean_ctor_get(v_x_3367_, 1);
v_c_3435_ = lean_ctor_get(v_x_3368_, 0);
v_ys_3436_ = lean_ctor_get(v_x_3368_, 1);
v_c_u2081_3377_ = v_c_3433_;
v_ys_u2081_3378_ = v_ys_3434_;
v_c_u2082_3379_ = v_c_3435_;
v_ys_u2082_3380_ = v_ys_3436_;
goto v___jp_3376_;
}
else
{
uint8_t v___x_3437_; 
v___x_3437_ = 0;
return v___x_3437_;
}
}
case 8:
{
if (lean_obj_tag(v_x_3368_) == 8)
{
lean_object* v_x_3438_; lean_object* v_ys_3439_; lean_object* v_x_3440_; lean_object* v_ys_3441_; uint8_t v___x_3442_; 
v_x_3438_ = lean_ctor_get(v_x_3367_, 0);
v_ys_3439_ = lean_ctor_get(v_x_3367_, 1);
v_x_3440_ = lean_ctor_get(v_x_3368_, 0);
v_ys_3441_ = lean_ctor_get(v_x_3368_, 1);
v___x_3442_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3366_, v_x_3438_, v_x_3440_);
if (v___x_3442_ == 0)
{
return v___x_3442_;
}
else
{
uint8_t v___x_3443_; 
v___x_3443_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3366_, v_ys_3439_, v_ys_3441_);
return v___x_3443_;
}
}
else
{
uint8_t v___x_3444_; 
v___x_3444_ = 0;
return v___x_3444_;
}
}
case 9:
{
if (lean_obj_tag(v_x_3368_) == 9)
{
lean_object* v_ty_3445_; lean_object* v_x_3446_; lean_object* v_ty_3447_; lean_object* v_x_3448_; uint8_t v___x_3449_; 
v_ty_3445_ = lean_ctor_get(v_x_3367_, 0);
v_x_3446_ = lean_ctor_get(v_x_3367_, 1);
v_ty_3447_ = lean_ctor_get(v_x_3368_, 0);
v_x_3448_ = lean_ctor_get(v_x_3368_, 1);
v___x_3449_ = l_Lean_IR_instBEqIRType_beq(v_ty_3445_, v_ty_3447_);
if (v___x_3449_ == 0)
{
return v___x_3449_;
}
else
{
uint8_t v___x_3450_; 
v___x_3450_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3366_, v_x_3446_, v_x_3448_);
return v___x_3450_;
}
}
else
{
uint8_t v___x_3451_; 
v___x_3451_ = 0;
return v___x_3451_;
}
}
case 10:
{
if (lean_obj_tag(v_x_3368_) == 10)
{
lean_object* v_x_3452_; lean_object* v_x_3453_; uint8_t v___x_3454_; 
v_x_3452_ = lean_ctor_get(v_x_3367_, 0);
v_x_3453_ = lean_ctor_get(v_x_3368_, 0);
v___x_3454_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3366_, v_x_3452_, v_x_3453_);
return v___x_3454_;
}
else
{
uint8_t v___x_3455_; 
v___x_3455_ = 0;
return v___x_3455_;
}
}
case 11:
{
if (lean_obj_tag(v_x_3368_) == 11)
{
lean_object* v_v_3456_; lean_object* v_v_3457_; uint8_t v___x_3458_; 
v_v_3456_ = lean_ctor_get(v_x_3367_, 0);
v_v_3457_ = lean_ctor_get(v_x_3368_, 0);
v___x_3458_ = l_Lean_IR_instBEqLitVal_beq(v_v_3456_, v_v_3457_);
return v___x_3458_;
}
else
{
uint8_t v___x_3459_; 
v___x_3459_ = 0;
return v___x_3459_;
}
}
default: 
{
if (lean_obj_tag(v_x_3368_) == 12)
{
lean_object* v_x_3460_; lean_object* v_x_3461_; uint8_t v___x_3462_; 
v_x_3460_ = lean_ctor_get(v_x_3367_, 0);
v_x_3461_ = lean_ctor_get(v_x_3368_, 0);
v___x_3462_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3366_, v_x_3460_, v_x_3461_);
return v___x_3462_;
}
else
{
uint8_t v___x_3463_; 
v___x_3463_ = 0;
return v___x_3463_;
}
}
}
v___jp_3369_:
{
uint8_t v___x_3374_; 
v___x_3374_ = lean_nat_dec_eq(v_n_u2081_3370_, v_n_u2082_3372_);
if (v___x_3374_ == 0)
{
return v___x_3374_;
}
else
{
uint8_t v___x_3375_; 
v___x_3375_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3366_, v_x_u2081_3371_, v_x_u2082_3373_);
return v___x_3375_;
}
}
v___jp_3376_:
{
uint8_t v___x_3381_; 
v___x_3381_ = lean_name_eq(v_c_u2081_3377_, v_c_u2082_3379_);
if (v___x_3381_ == 0)
{
return v___x_3381_;
}
else
{
uint8_t v___x_3382_; 
v___x_3382_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3366_, v_ys_u2081_3378_, v_ys_u2082_3380_);
return v___x_3382_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_alphaEqv___boxed(lean_object* v_00_u03c1_3464_, lean_object* v_x_3465_, lean_object* v_x_3466_){
_start:
{
uint8_t v_res_3467_; lean_object* v_r_3468_; 
v_res_3467_ = l_Lean_IR_Expr_alphaEqv(v_00_u03c1_3464_, v_x_3465_, v_x_3466_);
lean_dec_ref(v_x_3466_);
lean_dec_ref(v_x_3465_);
lean_dec(v_00_u03c1_3464_);
v_r_3468_ = lean_box(v_res_3467_);
return v_r_3468_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addVarRename(lean_object* v_00_u03c1_3471_, lean_object* v_x_u2081_3472_, lean_object* v_x_u2082_3473_){
_start:
{
uint8_t v___x_3474_; 
v___x_3474_ = lean_nat_dec_eq(v_x_u2081_3472_, v_x_u2082_3473_);
if (v___x_3474_ == 0)
{
lean_object* v___x_3475_; 
v___x_3475_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_x_u2081_3472_, v_x_u2082_3473_, v_00_u03c1_3471_);
return v___x_3475_;
}
else
{
lean_dec(v_x_u2082_3473_);
lean_dec(v_x_u2081_3472_);
return v_00_u03c1_3471_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addParamRename(lean_object* v_00_u03c1_3476_, lean_object* v_p_u2081_3477_, lean_object* v_p_u2082_3478_){
_start:
{
lean_object* v_x_3479_; uint8_t v_borrow_3480_; lean_object* v_ty_3481_; lean_object* v_x_3482_; uint8_t v_borrow_3483_; lean_object* v_ty_3484_; uint8_t v___x_3488_; 
v_x_3479_ = lean_ctor_get(v_p_u2081_3477_, 0);
lean_inc(v_x_3479_);
v_borrow_3480_ = lean_ctor_get_uint8(v_p_u2081_3477_, sizeof(void*)*2);
v_ty_3481_ = lean_ctor_get(v_p_u2081_3477_, 1);
lean_inc(v_ty_3481_);
lean_dec_ref(v_p_u2081_3477_);
v_x_3482_ = lean_ctor_get(v_p_u2082_3478_, 0);
lean_inc(v_x_3482_);
v_borrow_3483_ = lean_ctor_get_uint8(v_p_u2082_3478_, sizeof(void*)*2);
v_ty_3484_ = lean_ctor_get(v_p_u2082_3478_, 1);
lean_inc(v_ty_3484_);
lean_dec_ref(v_p_u2082_3478_);
v___x_3488_ = l_Lean_IR_instBEqIRType_beq(v_ty_3481_, v_ty_3484_);
lean_dec(v_ty_3484_);
lean_dec(v_ty_3481_);
if (v___x_3488_ == 0)
{
lean_object* v___x_3489_; 
lean_dec(v_x_3482_);
lean_dec(v_x_3479_);
lean_dec(v_00_u03c1_3476_);
v___x_3489_ = lean_box(0);
return v___x_3489_;
}
else
{
if (v_borrow_3483_ == 0)
{
if (v_borrow_3480_ == 0)
{
goto v___jp_3485_;
}
else
{
lean_object* v___x_3490_; 
lean_dec(v_x_3482_);
lean_dec(v_x_3479_);
lean_dec(v_00_u03c1_3476_);
v___x_3490_ = lean_box(0);
return v___x_3490_;
}
}
else
{
if (v_borrow_3480_ == 0)
{
lean_object* v___x_3491_; 
lean_dec(v_x_3482_);
lean_dec(v_x_3479_);
lean_dec(v_00_u03c1_3476_);
v___x_3491_ = lean_box(0);
return v___x_3491_;
}
else
{
goto v___jp_3485_;
}
}
}
v___jp_3485_:
{
lean_object* v___x_3486_; lean_object* v___x_3487_; 
v___x_3486_ = l_Lean_IR_addVarRename(v_00_u03c1_3476_, v_x_3479_, v_x_3482_);
v___x_3487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3487_, 0, v___x_3486_);
return v___x_3487_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(lean_object* v_upperBound_3492_, lean_object* v_ps_u2081_3493_, lean_object* v_ps_u2082_3494_, lean_object* v_a_3495_, lean_object* v_b_3496_){
_start:
{
uint8_t v___x_3497_; 
v___x_3497_ = lean_nat_dec_lt(v_a_3495_, v_upperBound_3492_);
if (v___x_3497_ == 0)
{
lean_object* v___x_3498_; 
lean_dec(v_a_3495_);
v___x_3498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3498_, 0, v_b_3496_);
return v___x_3498_;
}
else
{
lean_object* v___x_3499_; lean_object* v___x_3500_; lean_object* v___x_3501_; lean_object* v___x_3502_; 
v___x_3499_ = ((lean_object*)(l_Lean_IR_instInhabitedParam_default));
v___x_3500_ = lean_array_get_borrowed(v___x_3499_, v_ps_u2081_3493_, v_a_3495_);
v___x_3501_ = lean_array_get_borrowed(v___x_3499_, v_ps_u2082_3494_, v_a_3495_);
lean_inc(v___x_3501_);
lean_inc(v___x_3500_);
v___x_3502_ = l_Lean_IR_addParamRename(v_b_3496_, v___x_3500_, v___x_3501_);
if (lean_obj_tag(v___x_3502_) == 0)
{
lean_dec(v_a_3495_);
return v___x_3502_;
}
else
{
lean_object* v_val_3503_; lean_object* v___x_3504_; lean_object* v___x_3505_; 
v_val_3503_ = lean_ctor_get(v___x_3502_, 0);
lean_inc(v_val_3503_);
lean_dec_ref_known(v___x_3502_, 1);
v___x_3504_ = lean_unsigned_to_nat(1u);
v___x_3505_ = lean_nat_add(v_a_3495_, v___x_3504_);
lean_dec(v_a_3495_);
v_a_3495_ = v___x_3505_;
v_b_3496_ = v_val_3503_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg___boxed(lean_object* v_upperBound_3507_, lean_object* v_ps_u2081_3508_, lean_object* v_ps_u2082_3509_, lean_object* v_a_3510_, lean_object* v_b_3511_){
_start:
{
lean_object* v_res_3512_; 
v_res_3512_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(v_upperBound_3507_, v_ps_u2081_3508_, v_ps_u2082_3509_, v_a_3510_, v_b_3511_);
lean_dec_ref(v_ps_u2082_3509_);
lean_dec_ref(v_ps_u2081_3508_);
lean_dec(v_upperBound_3507_);
return v_res_3512_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addParamsRename(lean_object* v_00_u03c1_3513_, lean_object* v_ps_u2081_3514_, lean_object* v_ps_u2082_3515_){
_start:
{
lean_object* v___x_3516_; lean_object* v___x_3517_; uint8_t v___x_3518_; 
v___x_3516_ = lean_array_get_size(v_ps_u2081_3514_);
v___x_3517_ = lean_array_get_size(v_ps_u2082_3515_);
v___x_3518_ = lean_nat_dec_eq(v___x_3516_, v___x_3517_);
if (v___x_3518_ == 0)
{
lean_object* v___x_3519_; 
lean_dec(v_00_u03c1_3513_);
v___x_3519_ = lean_box(0);
return v___x_3519_;
}
else
{
lean_object* v___x_3520_; lean_object* v___x_3521_; 
v___x_3520_ = lean_unsigned_to_nat(0u);
v___x_3521_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(v___x_3516_, v_ps_u2081_3514_, v_ps_u2082_3515_, v___x_3520_, v_00_u03c1_3513_);
return v___x_3521_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addParamsRename___boxed(lean_object* v_00_u03c1_3522_, lean_object* v_ps_u2081_3523_, lean_object* v_ps_u2082_3524_){
_start:
{
lean_object* v_res_3525_; 
v_res_3525_ = l_Lean_IR_addParamsRename(v_00_u03c1_3522_, v_ps_u2081_3523_, v_ps_u2082_3524_);
lean_dec_ref(v_ps_u2082_3524_);
lean_dec_ref(v_ps_u2081_3523_);
return v_res_3525_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0(lean_object* v_upperBound_3526_, lean_object* v_ps_u2081_3527_, lean_object* v_ps_u2082_3528_, lean_object* v_inst_3529_, lean_object* v_R_3530_, lean_object* v_a_3531_, lean_object* v_b_3532_, lean_object* v_c_3533_){
_start:
{
lean_object* v___x_3534_; 
v___x_3534_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(v_upperBound_3526_, v_ps_u2081_3527_, v_ps_u2082_3528_, v_a_3531_, v_b_3532_);
return v___x_3534_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___boxed(lean_object* v_upperBound_3535_, lean_object* v_ps_u2081_3536_, lean_object* v_ps_u2082_3537_, lean_object* v_inst_3538_, lean_object* v_R_3539_, lean_object* v_a_3540_, lean_object* v_b_3541_, lean_object* v_c_3542_){
_start:
{
lean_object* v_res_3543_; 
v_res_3543_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0(v_upperBound_3535_, v_ps_u2081_3536_, v_ps_u2082_3537_, v_inst_3538_, v_R_3539_, v_a_3540_, v_b_3541_, v_c_3542_);
lean_dec_ref(v_ps_u2082_3537_);
lean_dec_ref(v_ps_u2081_3536_);
lean_dec(v_upperBound_3535_);
return v_res_3543_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_alphaEqv(lean_object* v_x_3544_, lean_object* v_x_3545_, lean_object* v_x_3546_){
_start:
{
uint8_t v___y_3548_; lean_object* v___y_3549_; lean_object* v___y_3550_; uint8_t v___y_3551_; lean_object* v___y_3552_; lean_object* v_00_u03c1_3556_; lean_object* v_x_u2081_3557_; lean_object* v_n_u2081_3558_; uint8_t v_c_u2081_3559_; uint8_t v_p_u2081_3560_; lean_object* v_b_u2081_3561_; lean_object* v_x_u2082_3562_; lean_object* v_n_u2082_3563_; uint8_t v_c_u2082_3564_; uint8_t v_p_u2082_3565_; lean_object* v_b_u2082_3566_; 
switch(lean_obj_tag(v_x_3545_))
{
case 0:
{
if (lean_obj_tag(v_x_3546_) == 0)
{
lean_object* v_x_3569_; lean_object* v_ty_3570_; lean_object* v_e_3571_; lean_object* v_b_3572_; lean_object* v_x_3573_; lean_object* v_ty_3574_; lean_object* v_e_3575_; lean_object* v_b_3576_; uint8_t v___x_3577_; 
v_x_3569_ = lean_ctor_get(v_x_3545_, 0);
lean_inc(v_x_3569_);
v_ty_3570_ = lean_ctor_get(v_x_3545_, 1);
lean_inc(v_ty_3570_);
v_e_3571_ = lean_ctor_get(v_x_3545_, 2);
lean_inc_ref(v_e_3571_);
v_b_3572_ = lean_ctor_get(v_x_3545_, 3);
lean_inc(v_b_3572_);
lean_dec_ref_known(v_x_3545_, 4);
v_x_3573_ = lean_ctor_get(v_x_3546_, 0);
lean_inc(v_x_3573_);
v_ty_3574_ = lean_ctor_get(v_x_3546_, 1);
lean_inc(v_ty_3574_);
v_e_3575_ = lean_ctor_get(v_x_3546_, 2);
lean_inc_ref(v_e_3575_);
v_b_3576_ = lean_ctor_get(v_x_3546_, 3);
lean_inc(v_b_3576_);
lean_dec_ref_known(v_x_3546_, 4);
v___x_3577_ = l_Lean_IR_instBEqIRType_beq(v_ty_3570_, v_ty_3574_);
lean_dec(v_ty_3574_);
lean_dec(v_ty_3570_);
if (v___x_3577_ == 0)
{
lean_dec(v_b_3576_);
lean_dec_ref(v_e_3575_);
lean_dec(v_x_3573_);
lean_dec(v_b_3572_);
lean_dec_ref(v_e_3571_);
lean_dec(v_x_3569_);
lean_dec(v_x_3544_);
return v___x_3577_;
}
else
{
uint8_t v___x_3578_; 
v___x_3578_ = l_Lean_IR_Expr_alphaEqv(v_x_3544_, v_e_3571_, v_e_3575_);
lean_dec_ref(v_e_3575_);
lean_dec_ref(v_e_3571_);
if (v___x_3578_ == 0)
{
lean_dec(v_b_3576_);
lean_dec(v_x_3573_);
lean_dec(v_b_3572_);
lean_dec(v_x_3569_);
lean_dec(v_x_3544_);
return v___x_3578_;
}
else
{
lean_object* v___x_3579_; 
v___x_3579_ = l_Lean_IR_addVarRename(v_x_3544_, v_x_3569_, v_x_3573_);
v_x_3544_ = v___x_3579_;
v_x_3545_ = v_b_3572_;
v_x_3546_ = v_b_3576_;
goto _start;
}
}
}
else
{
uint8_t v___x_3581_; 
lean_dec_ref_known(v_x_3545_, 4);
lean_dec(v_x_3546_);
lean_dec(v_x_3544_);
v___x_3581_ = 0;
return v___x_3581_;
}
}
case 1:
{
if (lean_obj_tag(v_x_3546_) == 1)
{
lean_object* v_j_3582_; lean_object* v_xs_3583_; lean_object* v_v_3584_; lean_object* v_b_3585_; lean_object* v_j_3586_; lean_object* v_xs_3587_; lean_object* v_v_3588_; lean_object* v_b_3589_; lean_object* v___x_3590_; 
v_j_3582_ = lean_ctor_get(v_x_3545_, 0);
lean_inc(v_j_3582_);
v_xs_3583_ = lean_ctor_get(v_x_3545_, 1);
lean_inc_ref(v_xs_3583_);
v_v_3584_ = lean_ctor_get(v_x_3545_, 2);
lean_inc(v_v_3584_);
v_b_3585_ = lean_ctor_get(v_x_3545_, 3);
lean_inc(v_b_3585_);
lean_dec_ref_known(v_x_3545_, 4);
v_j_3586_ = lean_ctor_get(v_x_3546_, 0);
lean_inc(v_j_3586_);
v_xs_3587_ = lean_ctor_get(v_x_3546_, 1);
lean_inc_ref(v_xs_3587_);
v_v_3588_ = lean_ctor_get(v_x_3546_, 2);
lean_inc(v_v_3588_);
v_b_3589_ = lean_ctor_get(v_x_3546_, 3);
lean_inc(v_b_3589_);
lean_dec_ref_known(v_x_3546_, 4);
lean_inc(v_x_3544_);
v___x_3590_ = l_Lean_IR_addParamsRename(v_x_3544_, v_xs_3583_, v_xs_3587_);
lean_dec_ref(v_xs_3587_);
lean_dec_ref(v_xs_3583_);
if (lean_obj_tag(v___x_3590_) == 0)
{
uint8_t v___x_3591_; 
lean_dec(v_b_3589_);
lean_dec(v_v_3588_);
lean_dec(v_j_3586_);
lean_dec(v_b_3585_);
lean_dec(v_v_3584_);
lean_dec(v_j_3582_);
lean_dec(v_x_3544_);
v___x_3591_ = 0;
return v___x_3591_;
}
else
{
lean_object* v_val_3592_; uint8_t v___x_3593_; 
v_val_3592_ = lean_ctor_get(v___x_3590_, 0);
lean_inc(v_val_3592_);
lean_dec_ref_known(v___x_3590_, 1);
v___x_3593_ = l_Lean_IR_FnBody_alphaEqv(v_val_3592_, v_v_3584_, v_v_3588_);
if (v___x_3593_ == 0)
{
lean_dec(v_b_3589_);
lean_dec(v_j_3586_);
lean_dec(v_b_3585_);
lean_dec(v_j_3582_);
lean_dec(v_x_3544_);
return v___x_3593_;
}
else
{
lean_object* v___x_3594_; 
v___x_3594_ = l_Lean_IR_addVarRename(v_x_3544_, v_j_3582_, v_j_3586_);
v_x_3544_ = v___x_3594_;
v_x_3545_ = v_b_3585_;
v_x_3546_ = v_b_3589_;
goto _start;
}
}
}
else
{
uint8_t v___x_3596_; 
lean_dec_ref_known(v_x_3545_, 4);
lean_dec(v_x_3546_);
lean_dec(v_x_3544_);
v___x_3596_ = 0;
return v___x_3596_;
}
}
case 2:
{
if (lean_obj_tag(v_x_3546_) == 2)
{
lean_object* v_x_3597_; lean_object* v_i_3598_; lean_object* v_y_3599_; lean_object* v_b_3600_; lean_object* v_x_3601_; lean_object* v_i_3602_; lean_object* v_y_3603_; lean_object* v_b_3604_; uint8_t v___x_3605_; 
v_x_3597_ = lean_ctor_get(v_x_3545_, 0);
lean_inc(v_x_3597_);
v_i_3598_ = lean_ctor_get(v_x_3545_, 1);
lean_inc(v_i_3598_);
v_y_3599_ = lean_ctor_get(v_x_3545_, 2);
lean_inc(v_y_3599_);
v_b_3600_ = lean_ctor_get(v_x_3545_, 3);
lean_inc(v_b_3600_);
lean_dec_ref_known(v_x_3545_, 4);
v_x_3601_ = lean_ctor_get(v_x_3546_, 0);
lean_inc(v_x_3601_);
v_i_3602_ = lean_ctor_get(v_x_3546_, 1);
lean_inc(v_i_3602_);
v_y_3603_ = lean_ctor_get(v_x_3546_, 2);
lean_inc(v_y_3603_);
v_b_3604_ = lean_ctor_get(v_x_3546_, 3);
lean_inc(v_b_3604_);
lean_dec_ref_known(v_x_3546_, 4);
v___x_3605_ = l_Lean_IR_VarId_alphaEqv(v_x_3544_, v_x_3597_, v_x_3601_);
lean_dec(v_x_3601_);
lean_dec(v_x_3597_);
if (v___x_3605_ == 0)
{
lean_dec(v_b_3604_);
lean_dec(v_y_3603_);
lean_dec(v_i_3602_);
lean_dec(v_b_3600_);
lean_dec(v_y_3599_);
lean_dec(v_i_3598_);
lean_dec(v_x_3544_);
return v___x_3605_;
}
else
{
uint8_t v___x_3606_; 
v___x_3606_ = lean_nat_dec_eq(v_i_3598_, v_i_3602_);
lean_dec(v_i_3602_);
lean_dec(v_i_3598_);
if (v___x_3606_ == 0)
{
lean_dec(v_b_3604_);
lean_dec(v_y_3603_);
lean_dec(v_b_3600_);
lean_dec(v_y_3599_);
lean_dec(v_x_3544_);
return v___x_3606_;
}
else
{
uint8_t v___x_3607_; 
v___x_3607_ = l_Lean_IR_Arg_alphaEqv(v_x_3544_, v_y_3599_, v_y_3603_);
lean_dec(v_y_3603_);
lean_dec(v_y_3599_);
if (v___x_3607_ == 0)
{
lean_dec(v_b_3604_);
lean_dec(v_b_3600_);
lean_dec(v_x_3544_);
return v___x_3607_;
}
else
{
v_x_3545_ = v_b_3600_;
v_x_3546_ = v_b_3604_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_3609_; 
lean_dec_ref_known(v_x_3545_, 4);
lean_dec(v_x_3546_);
lean_dec(v_x_3544_);
v___x_3609_ = 0;
return v___x_3609_;
}
}
case 3:
{
if (lean_obj_tag(v_x_3546_) == 3)
{
lean_object* v_x_3610_; lean_object* v_cidx_3611_; lean_object* v_b_3612_; lean_object* v_x_3613_; lean_object* v_cidx_3614_; lean_object* v_b_3615_; uint8_t v___x_3616_; 
v_x_3610_ = lean_ctor_get(v_x_3545_, 0);
lean_inc(v_x_3610_);
v_cidx_3611_ = lean_ctor_get(v_x_3545_, 1);
lean_inc(v_cidx_3611_);
v_b_3612_ = lean_ctor_get(v_x_3545_, 2);
lean_inc(v_b_3612_);
lean_dec_ref_known(v_x_3545_, 3);
v_x_3613_ = lean_ctor_get(v_x_3546_, 0);
lean_inc(v_x_3613_);
v_cidx_3614_ = lean_ctor_get(v_x_3546_, 1);
lean_inc(v_cidx_3614_);
v_b_3615_ = lean_ctor_get(v_x_3546_, 2);
lean_inc(v_b_3615_);
lean_dec_ref_known(v_x_3546_, 3);
v___x_3616_ = l_Lean_IR_VarId_alphaEqv(v_x_3544_, v_x_3610_, v_x_3613_);
lean_dec(v_x_3613_);
lean_dec(v_x_3610_);
if (v___x_3616_ == 0)
{
lean_dec(v_b_3615_);
lean_dec(v_cidx_3614_);
lean_dec(v_b_3612_);
lean_dec(v_cidx_3611_);
lean_dec(v_x_3544_);
return v___x_3616_;
}
else
{
uint8_t v___x_3617_; 
v___x_3617_ = lean_nat_dec_eq(v_cidx_3611_, v_cidx_3614_);
lean_dec(v_cidx_3614_);
lean_dec(v_cidx_3611_);
if (v___x_3617_ == 0)
{
lean_dec(v_b_3615_);
lean_dec(v_b_3612_);
lean_dec(v_x_3544_);
return v___x_3617_;
}
else
{
v_x_3545_ = v_b_3612_;
v_x_3546_ = v_b_3615_;
goto _start;
}
}
}
else
{
uint8_t v___x_3619_; 
lean_dec_ref_known(v_x_3545_, 3);
lean_dec(v_x_3546_);
lean_dec(v_x_3544_);
v___x_3619_ = 0;
return v___x_3619_;
}
}
case 4:
{
if (lean_obj_tag(v_x_3546_) == 4)
{
lean_object* v_x_3620_; lean_object* v_i_3621_; lean_object* v_y_3622_; lean_object* v_b_3623_; lean_object* v_x_3624_; lean_object* v_i_3625_; lean_object* v_y_3626_; lean_object* v_b_3627_; uint8_t v___x_3628_; 
v_x_3620_ = lean_ctor_get(v_x_3545_, 0);
lean_inc(v_x_3620_);
v_i_3621_ = lean_ctor_get(v_x_3545_, 1);
lean_inc(v_i_3621_);
v_y_3622_ = lean_ctor_get(v_x_3545_, 2);
lean_inc(v_y_3622_);
v_b_3623_ = lean_ctor_get(v_x_3545_, 3);
lean_inc(v_b_3623_);
lean_dec_ref_known(v_x_3545_, 4);
v_x_3624_ = lean_ctor_get(v_x_3546_, 0);
lean_inc(v_x_3624_);
v_i_3625_ = lean_ctor_get(v_x_3546_, 1);
lean_inc(v_i_3625_);
v_y_3626_ = lean_ctor_get(v_x_3546_, 2);
lean_inc(v_y_3626_);
v_b_3627_ = lean_ctor_get(v_x_3546_, 3);
lean_inc(v_b_3627_);
lean_dec_ref_known(v_x_3546_, 4);
v___x_3628_ = l_Lean_IR_VarId_alphaEqv(v_x_3544_, v_x_3620_, v_x_3624_);
lean_dec(v_x_3624_);
lean_dec(v_x_3620_);
if (v___x_3628_ == 0)
{
lean_dec(v_b_3627_);
lean_dec(v_y_3626_);
lean_dec(v_i_3625_);
lean_dec(v_b_3623_);
lean_dec(v_y_3622_);
lean_dec(v_i_3621_);
lean_dec(v_x_3544_);
return v___x_3628_;
}
else
{
uint8_t v___x_3629_; 
v___x_3629_ = lean_nat_dec_eq(v_i_3621_, v_i_3625_);
lean_dec(v_i_3625_);
lean_dec(v_i_3621_);
if (v___x_3629_ == 0)
{
lean_dec(v_b_3627_);
lean_dec(v_y_3626_);
lean_dec(v_b_3623_);
lean_dec(v_y_3622_);
lean_dec(v_x_3544_);
return v___x_3629_;
}
else
{
uint8_t v___x_3630_; 
v___x_3630_ = l_Lean_IR_VarId_alphaEqv(v_x_3544_, v_y_3622_, v_y_3626_);
lean_dec(v_y_3626_);
lean_dec(v_y_3622_);
if (v___x_3630_ == 0)
{
lean_dec(v_b_3627_);
lean_dec(v_b_3623_);
lean_dec(v_x_3544_);
return v___x_3630_;
}
else
{
v_x_3545_ = v_b_3623_;
v_x_3546_ = v_b_3627_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_3632_; 
lean_dec_ref_known(v_x_3545_, 4);
lean_dec(v_x_3546_);
lean_dec(v_x_3544_);
v___x_3632_ = 0;
return v___x_3632_;
}
}
case 5:
{
if (lean_obj_tag(v_x_3546_) == 5)
{
lean_object* v_x_3633_; lean_object* v_i_3634_; lean_object* v_offset_3635_; lean_object* v_y_3636_; lean_object* v_ty_3637_; lean_object* v_b_3638_; lean_object* v_x_3639_; lean_object* v_i_3640_; lean_object* v_offset_3641_; lean_object* v_y_3642_; lean_object* v_ty_3643_; lean_object* v_b_3644_; uint8_t v___x_3645_; 
v_x_3633_ = lean_ctor_get(v_x_3545_, 0);
lean_inc(v_x_3633_);
v_i_3634_ = lean_ctor_get(v_x_3545_, 1);
lean_inc(v_i_3634_);
v_offset_3635_ = lean_ctor_get(v_x_3545_, 2);
lean_inc(v_offset_3635_);
v_y_3636_ = lean_ctor_get(v_x_3545_, 3);
lean_inc(v_y_3636_);
v_ty_3637_ = lean_ctor_get(v_x_3545_, 4);
lean_inc(v_ty_3637_);
v_b_3638_ = lean_ctor_get(v_x_3545_, 5);
lean_inc(v_b_3638_);
lean_dec_ref_known(v_x_3545_, 6);
v_x_3639_ = lean_ctor_get(v_x_3546_, 0);
lean_inc(v_x_3639_);
v_i_3640_ = lean_ctor_get(v_x_3546_, 1);
lean_inc(v_i_3640_);
v_offset_3641_ = lean_ctor_get(v_x_3546_, 2);
lean_inc(v_offset_3641_);
v_y_3642_ = lean_ctor_get(v_x_3546_, 3);
lean_inc(v_y_3642_);
v_ty_3643_ = lean_ctor_get(v_x_3546_, 4);
lean_inc(v_ty_3643_);
v_b_3644_ = lean_ctor_get(v_x_3546_, 5);
lean_inc(v_b_3644_);
lean_dec_ref_known(v_x_3546_, 6);
v___x_3645_ = l_Lean_IR_VarId_alphaEqv(v_x_3544_, v_x_3633_, v_x_3639_);
lean_dec(v_x_3639_);
lean_dec(v_x_3633_);
if (v___x_3645_ == 0)
{
lean_dec(v_b_3644_);
lean_dec(v_ty_3643_);
lean_dec(v_y_3642_);
lean_dec(v_offset_3641_);
lean_dec(v_i_3640_);
lean_dec(v_b_3638_);
lean_dec(v_ty_3637_);
lean_dec(v_y_3636_);
lean_dec(v_offset_3635_);
lean_dec(v_i_3634_);
lean_dec(v_x_3544_);
return v___x_3645_;
}
else
{
uint8_t v___x_3646_; 
v___x_3646_ = lean_nat_dec_eq(v_i_3634_, v_i_3640_);
lean_dec(v_i_3640_);
lean_dec(v_i_3634_);
if (v___x_3646_ == 0)
{
lean_dec(v_b_3644_);
lean_dec(v_ty_3643_);
lean_dec(v_y_3642_);
lean_dec(v_offset_3641_);
lean_dec(v_b_3638_);
lean_dec(v_ty_3637_);
lean_dec(v_y_3636_);
lean_dec(v_offset_3635_);
lean_dec(v_x_3544_);
return v___x_3646_;
}
else
{
uint8_t v___x_3647_; 
v___x_3647_ = lean_nat_dec_eq(v_offset_3635_, v_offset_3641_);
lean_dec(v_offset_3641_);
lean_dec(v_offset_3635_);
if (v___x_3647_ == 0)
{
lean_dec(v_b_3644_);
lean_dec(v_ty_3643_);
lean_dec(v_y_3642_);
lean_dec(v_b_3638_);
lean_dec(v_ty_3637_);
lean_dec(v_y_3636_);
lean_dec(v_x_3544_);
return v___x_3647_;
}
else
{
uint8_t v___x_3648_; 
v___x_3648_ = l_Lean_IR_VarId_alphaEqv(v_x_3544_, v_y_3636_, v_y_3642_);
lean_dec(v_y_3642_);
lean_dec(v_y_3636_);
if (v___x_3648_ == 0)
{
lean_dec(v_b_3644_);
lean_dec(v_ty_3643_);
lean_dec(v_b_3638_);
lean_dec(v_ty_3637_);
lean_dec(v_x_3544_);
return v___x_3648_;
}
else
{
uint8_t v___x_3649_; 
v___x_3649_ = l_Lean_IR_instBEqIRType_beq(v_ty_3637_, v_ty_3643_);
lean_dec(v_ty_3643_);
lean_dec(v_ty_3637_);
if (v___x_3649_ == 0)
{
lean_dec(v_b_3644_);
lean_dec(v_b_3638_);
lean_dec(v_x_3544_);
return v___x_3649_;
}
else
{
v_x_3545_ = v_b_3638_;
v_x_3546_ = v_b_3644_;
goto _start;
}
}
}
}
}
}
else
{
uint8_t v___x_3651_; 
lean_dec_ref_known(v_x_3545_, 6);
lean_dec(v_x_3546_);
lean_dec(v_x_3544_);
v___x_3651_ = 0;
return v___x_3651_;
}
}
case 6:
{
if (lean_obj_tag(v_x_3546_) == 6)
{
lean_object* v_x_3652_; lean_object* v_n_3653_; uint8_t v_c_3654_; uint8_t v_persistent_3655_; lean_object* v_b_3656_; lean_object* v_x_3657_; lean_object* v_n_3658_; uint8_t v_c_3659_; uint8_t v_persistent_3660_; lean_object* v_b_3661_; 
v_x_3652_ = lean_ctor_get(v_x_3545_, 0);
lean_inc(v_x_3652_);
v_n_3653_ = lean_ctor_get(v_x_3545_, 1);
lean_inc(v_n_3653_);
v_c_3654_ = lean_ctor_get_uint8(v_x_3545_, sizeof(void*)*3);
v_persistent_3655_ = lean_ctor_get_uint8(v_x_3545_, sizeof(void*)*3 + 1);
v_b_3656_ = lean_ctor_get(v_x_3545_, 2);
lean_inc(v_b_3656_);
lean_dec_ref_known(v_x_3545_, 3);
v_x_3657_ = lean_ctor_get(v_x_3546_, 0);
lean_inc(v_x_3657_);
v_n_3658_ = lean_ctor_get(v_x_3546_, 1);
lean_inc(v_n_3658_);
v_c_3659_ = lean_ctor_get_uint8(v_x_3546_, sizeof(void*)*3);
v_persistent_3660_ = lean_ctor_get_uint8(v_x_3546_, sizeof(void*)*3 + 1);
v_b_3661_ = lean_ctor_get(v_x_3546_, 2);
lean_inc(v_b_3661_);
lean_dec_ref_known(v_x_3546_, 3);
v_00_u03c1_3556_ = v_x_3544_;
v_x_u2081_3557_ = v_x_3652_;
v_n_u2081_3558_ = v_n_3653_;
v_c_u2081_3559_ = v_c_3654_;
v_p_u2081_3560_ = v_persistent_3655_;
v_b_u2081_3561_ = v_b_3656_;
v_x_u2082_3562_ = v_x_3657_;
v_n_u2082_3563_ = v_n_3658_;
v_c_u2082_3564_ = v_c_3659_;
v_p_u2082_3565_ = v_persistent_3660_;
v_b_u2082_3566_ = v_b_3661_;
goto v___jp_3555_;
}
else
{
uint8_t v___x_3662_; 
lean_dec_ref_known(v_x_3545_, 3);
lean_dec(v_x_3546_);
lean_dec(v_x_3544_);
v___x_3662_ = 0;
return v___x_3662_;
}
}
case 7:
{
if (lean_obj_tag(v_x_3546_) == 7)
{
lean_object* v_x_3663_; lean_object* v_n_3664_; uint8_t v_c_3665_; uint8_t v_persistent_3666_; lean_object* v_b_3667_; lean_object* v_x_3668_; lean_object* v_n_3669_; uint8_t v_c_3670_; uint8_t v_persistent_3671_; lean_object* v_b_3672_; 
v_x_3663_ = lean_ctor_get(v_x_3545_, 0);
lean_inc(v_x_3663_);
v_n_3664_ = lean_ctor_get(v_x_3545_, 1);
lean_inc(v_n_3664_);
v_c_3665_ = lean_ctor_get_uint8(v_x_3545_, sizeof(void*)*3);
v_persistent_3666_ = lean_ctor_get_uint8(v_x_3545_, sizeof(void*)*3 + 1);
v_b_3667_ = lean_ctor_get(v_x_3545_, 2);
lean_inc(v_b_3667_);
lean_dec_ref_known(v_x_3545_, 3);
v_x_3668_ = lean_ctor_get(v_x_3546_, 0);
lean_inc(v_x_3668_);
v_n_3669_ = lean_ctor_get(v_x_3546_, 1);
lean_inc(v_n_3669_);
v_c_3670_ = lean_ctor_get_uint8(v_x_3546_, sizeof(void*)*3);
v_persistent_3671_ = lean_ctor_get_uint8(v_x_3546_, sizeof(void*)*3 + 1);
v_b_3672_ = lean_ctor_get(v_x_3546_, 2);
lean_inc(v_b_3672_);
lean_dec_ref_known(v_x_3546_, 3);
v_00_u03c1_3556_ = v_x_3544_;
v_x_u2081_3557_ = v_x_3663_;
v_n_u2081_3558_ = v_n_3664_;
v_c_u2081_3559_ = v_c_3665_;
v_p_u2081_3560_ = v_persistent_3666_;
v_b_u2081_3561_ = v_b_3667_;
v_x_u2082_3562_ = v_x_3668_;
v_n_u2082_3563_ = v_n_3669_;
v_c_u2082_3564_ = v_c_3670_;
v_p_u2082_3565_ = v_persistent_3671_;
v_b_u2082_3566_ = v_b_3672_;
goto v___jp_3555_;
}
else
{
uint8_t v___x_3673_; 
lean_dec_ref_known(v_x_3545_, 3);
lean_dec(v_x_3546_);
lean_dec(v_x_3544_);
v___x_3673_ = 0;
return v___x_3673_;
}
}
case 8:
{
if (lean_obj_tag(v_x_3546_) == 8)
{
lean_object* v_x_3674_; lean_object* v_b_3675_; lean_object* v_x_3676_; lean_object* v_b_3677_; uint8_t v___x_3678_; 
v_x_3674_ = lean_ctor_get(v_x_3545_, 0);
lean_inc(v_x_3674_);
v_b_3675_ = lean_ctor_get(v_x_3545_, 1);
lean_inc(v_b_3675_);
lean_dec_ref_known(v_x_3545_, 2);
v_x_3676_ = lean_ctor_get(v_x_3546_, 0);
lean_inc(v_x_3676_);
v_b_3677_ = lean_ctor_get(v_x_3546_, 1);
lean_inc(v_b_3677_);
lean_dec_ref_known(v_x_3546_, 2);
v___x_3678_ = l_Lean_IR_VarId_alphaEqv(v_x_3544_, v_x_3674_, v_x_3676_);
lean_dec(v_x_3676_);
lean_dec(v_x_3674_);
if (v___x_3678_ == 0)
{
lean_dec(v_b_3677_);
lean_dec(v_b_3675_);
lean_dec(v_x_3544_);
return v___x_3678_;
}
else
{
v_x_3545_ = v_b_3675_;
v_x_3546_ = v_b_3677_;
goto _start;
}
}
else
{
uint8_t v___x_3680_; 
lean_dec_ref_known(v_x_3545_, 2);
lean_dec(v_x_3546_);
lean_dec(v_x_3544_);
v___x_3680_ = 0;
return v___x_3680_;
}
}
case 9:
{
if (lean_obj_tag(v_x_3546_) == 9)
{
lean_object* v_tid_3681_; lean_object* v_x_3682_; lean_object* v_cs_3683_; lean_object* v_tid_3684_; lean_object* v_x_3685_; lean_object* v_cs_3686_; uint8_t v___x_3687_; 
v_tid_3681_ = lean_ctor_get(v_x_3545_, 0);
lean_inc(v_tid_3681_);
v_x_3682_ = lean_ctor_get(v_x_3545_, 1);
lean_inc(v_x_3682_);
v_cs_3683_ = lean_ctor_get(v_x_3545_, 3);
lean_inc_ref(v_cs_3683_);
lean_dec_ref_known(v_x_3545_, 4);
v_tid_3684_ = lean_ctor_get(v_x_3546_, 0);
lean_inc(v_tid_3684_);
v_x_3685_ = lean_ctor_get(v_x_3546_, 1);
lean_inc(v_x_3685_);
v_cs_3686_ = lean_ctor_get(v_x_3546_, 3);
lean_inc_ref(v_cs_3686_);
lean_dec_ref_known(v_x_3546_, 4);
v___x_3687_ = lean_name_eq(v_tid_3681_, v_tid_3684_);
lean_dec(v_tid_3684_);
lean_dec(v_tid_3681_);
if (v___x_3687_ == 0)
{
lean_dec_ref(v_cs_3686_);
lean_dec(v_x_3685_);
lean_dec_ref(v_cs_3683_);
lean_dec(v_x_3682_);
lean_dec(v_x_3544_);
return v___x_3687_;
}
else
{
uint8_t v___x_3688_; 
v___x_3688_ = l_Lean_IR_VarId_alphaEqv(v_x_3544_, v_x_3682_, v_x_3685_);
lean_dec(v_x_3685_);
lean_dec(v_x_3682_);
if (v___x_3688_ == 0)
{
lean_dec_ref(v_cs_3686_);
lean_dec_ref(v_cs_3683_);
lean_dec(v_x_3544_);
return v___x_3688_;
}
else
{
lean_object* v___x_3689_; lean_object* v___x_3690_; uint8_t v___x_3691_; 
v___x_3689_ = lean_array_get_size(v_cs_3683_);
v___x_3690_ = lean_array_get_size(v_cs_3686_);
v___x_3691_ = lean_nat_dec_eq(v___x_3689_, v___x_3690_);
if (v___x_3691_ == 0)
{
lean_dec_ref(v_cs_3686_);
lean_dec_ref(v_cs_3683_);
lean_dec(v_x_3544_);
return v___x_3691_;
}
else
{
uint8_t v___x_3692_; 
v___x_3692_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(v_x_3544_, v_cs_3683_, v_cs_3686_, v___x_3689_);
lean_dec_ref(v_cs_3686_);
lean_dec_ref(v_cs_3683_);
return v___x_3692_;
}
}
}
}
else
{
uint8_t v___x_3693_; 
lean_dec_ref_known(v_x_3545_, 4);
lean_dec(v_x_3546_);
lean_dec(v_x_3544_);
v___x_3693_ = 0;
return v___x_3693_;
}
}
case 10:
{
if (lean_obj_tag(v_x_3546_) == 10)
{
lean_object* v_x_3694_; lean_object* v_x_3695_; uint8_t v___x_3696_; 
v_x_3694_ = lean_ctor_get(v_x_3545_, 0);
lean_inc(v_x_3694_);
lean_dec_ref_known(v_x_3545_, 1);
v_x_3695_ = lean_ctor_get(v_x_3546_, 0);
lean_inc(v_x_3695_);
lean_dec_ref_known(v_x_3546_, 1);
v___x_3696_ = l_Lean_IR_Arg_alphaEqv(v_x_3544_, v_x_3694_, v_x_3695_);
lean_dec(v_x_3695_);
lean_dec(v_x_3694_);
lean_dec(v_x_3544_);
return v___x_3696_;
}
else
{
uint8_t v___x_3697_; 
lean_dec_ref_known(v_x_3545_, 1);
lean_dec(v_x_3546_);
lean_dec(v_x_3544_);
v___x_3697_ = 0;
return v___x_3697_;
}
}
case 11:
{
if (lean_obj_tag(v_x_3546_) == 11)
{
lean_object* v_j_3698_; lean_object* v_ys_3699_; lean_object* v_j_3700_; lean_object* v_ys_3701_; uint8_t v___x_3702_; 
v_j_3698_ = lean_ctor_get(v_x_3545_, 0);
lean_inc(v_j_3698_);
v_ys_3699_ = lean_ctor_get(v_x_3545_, 1);
lean_inc_ref(v_ys_3699_);
lean_dec_ref_known(v_x_3545_, 2);
v_j_3700_ = lean_ctor_get(v_x_3546_, 0);
lean_inc(v_j_3700_);
v_ys_3701_ = lean_ctor_get(v_x_3546_, 1);
lean_inc_ref(v_ys_3701_);
lean_dec_ref_known(v_x_3546_, 2);
v___x_3702_ = lean_nat_dec_eq(v_j_3698_, v_j_3700_);
lean_dec(v_j_3700_);
lean_dec(v_j_3698_);
if (v___x_3702_ == 0)
{
lean_dec_ref(v_ys_3701_);
lean_dec_ref(v_ys_3699_);
lean_dec(v_x_3544_);
return v___x_3702_;
}
else
{
uint8_t v___x_3703_; 
v___x_3703_ = l_Lean_IR_args_alphaEqv(v_x_3544_, v_ys_3699_, v_ys_3701_);
lean_dec_ref(v_ys_3701_);
lean_dec_ref(v_ys_3699_);
lean_dec(v_x_3544_);
return v___x_3703_;
}
}
else
{
uint8_t v___x_3704_; 
lean_dec_ref_known(v_x_3545_, 2);
lean_dec(v_x_3546_);
lean_dec(v_x_3544_);
v___x_3704_ = 0;
return v___x_3704_;
}
}
default: 
{
lean_dec(v_x_3544_);
if (lean_obj_tag(v_x_3546_) == 12)
{
uint8_t v___x_3705_; 
v___x_3705_ = 1;
return v___x_3705_;
}
else
{
uint8_t v___x_3706_; 
lean_dec(v_x_3546_);
v___x_3706_ = 0;
return v___x_3706_;
}
}
}
v___jp_3547_:
{
if (v___y_3551_ == 0)
{
if (v___y_3548_ == 0)
{
v_x_3544_ = v___y_3552_;
v_x_3545_ = v___y_3550_;
v_x_3546_ = v___y_3549_;
goto _start;
}
else
{
lean_dec(v___y_3552_);
lean_dec(v___y_3550_);
lean_dec(v___y_3549_);
return v___y_3551_;
}
}
else
{
if (v___y_3548_ == 0)
{
lean_dec(v___y_3552_);
lean_dec(v___y_3550_);
lean_dec(v___y_3549_);
return v___y_3548_;
}
else
{
v_x_3544_ = v___y_3552_;
v_x_3545_ = v___y_3550_;
v_x_3546_ = v___y_3549_;
goto _start;
}
}
}
v___jp_3555_:
{
uint8_t v___x_3567_; 
v___x_3567_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3556_, v_x_u2081_3557_, v_x_u2082_3562_);
lean_dec(v_x_u2082_3562_);
lean_dec(v_x_u2081_3557_);
if (v___x_3567_ == 0)
{
lean_dec(v_b_u2082_3566_);
lean_dec(v_n_u2082_3563_);
lean_dec(v_b_u2081_3561_);
lean_dec(v_n_u2081_3558_);
lean_dec(v_00_u03c1_3556_);
return v___x_3567_;
}
else
{
uint8_t v___x_3568_; 
v___x_3568_ = lean_nat_dec_eq(v_n_u2081_3558_, v_n_u2082_3563_);
lean_dec(v_n_u2082_3563_);
lean_dec(v_n_u2081_3558_);
if (v___x_3568_ == 0)
{
lean_dec(v_b_u2082_3566_);
lean_dec(v_b_u2081_3561_);
lean_dec(v_00_u03c1_3556_);
return v___x_3568_;
}
else
{
if (v_c_u2082_3564_ == 0)
{
if (v_c_u2081_3559_ == 0)
{
v___y_3548_ = v_p_u2081_3560_;
v___y_3549_ = v_b_u2082_3566_;
v___y_3550_ = v_b_u2081_3561_;
v___y_3551_ = v_p_u2082_3565_;
v___y_3552_ = v_00_u03c1_3556_;
goto v___jp_3547_;
}
else
{
lean_dec(v_b_u2082_3566_);
lean_dec(v_b_u2081_3561_);
lean_dec(v_00_u03c1_3556_);
return v_c_u2082_3564_;
}
}
else
{
if (v_c_u2081_3559_ == 0)
{
lean_dec(v_b_u2082_3566_);
lean_dec(v_b_u2081_3561_);
lean_dec(v_00_u03c1_3556_);
return v_c_u2081_3559_;
}
else
{
v___y_3548_ = v_p_u2081_3560_;
v___y_3549_ = v_b_u2082_3566_;
v___y_3550_ = v_b_u2081_3561_;
v___y_3551_ = v_p_u2082_3565_;
v___y_3552_ = v_00_u03c1_3556_;
goto v___jp_3547_;
}
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(lean_object* v_x_3707_, lean_object* v_xs_3708_, lean_object* v_ys_3709_, lean_object* v_x_3710_){
_start:
{
lean_object* v_zero_3711_; uint8_t v_isZero_3712_; 
v_zero_3711_ = lean_unsigned_to_nat(0u);
v_isZero_3712_ = lean_nat_dec_eq(v_x_3710_, v_zero_3711_);
if (v_isZero_3712_ == 1)
{
lean_dec(v_x_3710_);
lean_dec(v_x_3707_);
return v_isZero_3712_;
}
else
{
lean_object* v_one_3713_; lean_object* v_n_3714_; uint8_t v___y_3716_; lean_object* v___x_3718_; lean_object* v___x_3719_; 
v_one_3713_ = lean_unsigned_to_nat(1u);
v_n_3714_ = lean_nat_sub(v_x_3710_, v_one_3713_);
lean_dec(v_x_3710_);
v___x_3718_ = lean_array_fget_borrowed(v_xs_3708_, v_n_3714_);
v___x_3719_ = lean_array_fget_borrowed(v_ys_3709_, v_n_3714_);
if (lean_obj_tag(v___x_3718_) == 0)
{
if (lean_obj_tag(v___x_3719_) == 0)
{
lean_object* v_info_3720_; lean_object* v_b_3721_; lean_object* v_info_3722_; lean_object* v_b_3723_; uint8_t v___x_3724_; 
v_info_3720_ = lean_ctor_get(v___x_3718_, 0);
v_b_3721_ = lean_ctor_get(v___x_3718_, 1);
v_info_3722_ = lean_ctor_get(v___x_3719_, 0);
v_b_3723_ = lean_ctor_get(v___x_3719_, 1);
v___x_3724_ = l_Lean_IR_instBEqCtorInfo_beq(v_info_3720_, v_info_3722_);
if (v___x_3724_ == 0)
{
lean_dec(v_n_3714_);
lean_dec(v_x_3707_);
return v___x_3724_;
}
else
{
uint8_t v___x_3725_; 
lean_inc(v_b_3723_);
lean_inc(v_b_3721_);
lean_inc(v_x_3707_);
v___x_3725_ = l_Lean_IR_FnBody_alphaEqv(v_x_3707_, v_b_3721_, v_b_3723_);
v___y_3716_ = v___x_3725_;
goto v___jp_3715_;
}
}
else
{
lean_dec(v_n_3714_);
lean_dec(v_x_3707_);
return v_isZero_3712_;
}
}
else
{
if (lean_obj_tag(v___x_3719_) == 1)
{
lean_object* v_b_3726_; lean_object* v_b_3727_; uint8_t v___x_3728_; 
v_b_3726_ = lean_ctor_get(v___x_3718_, 0);
v_b_3727_ = lean_ctor_get(v___x_3719_, 0);
lean_inc(v_b_3727_);
lean_inc(v_b_3726_);
lean_inc(v_x_3707_);
v___x_3728_ = l_Lean_IR_FnBody_alphaEqv(v_x_3707_, v_b_3726_, v_b_3727_);
v___y_3716_ = v___x_3728_;
goto v___jp_3715_;
}
else
{
lean_dec(v_n_3714_);
lean_dec(v_x_3707_);
return v_isZero_3712_;
}
}
v___jp_3715_:
{
if (v___y_3716_ == 0)
{
lean_dec(v_n_3714_);
lean_dec(v_x_3707_);
return v___y_3716_;
}
else
{
v_x_3710_ = v_n_3714_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg___boxed(lean_object* v_x_3729_, lean_object* v_xs_3730_, lean_object* v_ys_3731_, lean_object* v_x_3732_){
_start:
{
uint8_t v_res_3733_; lean_object* v_r_3734_; 
v_res_3733_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(v_x_3729_, v_xs_3730_, v_ys_3731_, v_x_3732_);
lean_dec_ref(v_ys_3731_);
lean_dec_ref(v_xs_3730_);
v_r_3734_ = lean_box(v_res_3733_);
return v_r_3734_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_alphaEqv___boxed(lean_object* v_x_3735_, lean_object* v_x_3736_, lean_object* v_x_3737_){
_start:
{
uint8_t v_res_3738_; lean_object* v_r_3739_; 
v_res_3738_ = l_Lean_IR_FnBody_alphaEqv(v_x_3735_, v_x_3736_, v_x_3737_);
v_r_3739_ = lean_box(v_res_3738_);
return v_r_3739_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0(lean_object* v_x_3740_, lean_object* v_xs_3741_, lean_object* v_ys_3742_, lean_object* v_hsz_3743_, lean_object* v_x_3744_, lean_object* v_x_3745_){
_start:
{
uint8_t v___x_3746_; 
v___x_3746_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(v_x_3740_, v_xs_3741_, v_ys_3742_, v_x_3744_);
return v___x_3746_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___boxed(lean_object* v_x_3747_, lean_object* v_xs_3748_, lean_object* v_ys_3749_, lean_object* v_hsz_3750_, lean_object* v_x_3751_, lean_object* v_x_3752_){
_start:
{
uint8_t v_res_3753_; lean_object* v_r_3754_; 
v_res_3753_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0(v_x_3747_, v_xs_3748_, v_ys_3749_, v_hsz_3750_, v_x_3751_, v_x_3752_);
lean_dec_ref(v_ys_3749_);
lean_dec_ref(v_xs_3748_);
v_r_3754_ = lean_box(v_res_3753_);
return v_r_3754_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_beq(lean_object* v_b_u2081_3755_, lean_object* v_b_u2082_3756_){
_start:
{
lean_object* v___x_3757_; uint8_t v___x_3758_; 
v___x_3757_ = lean_box(1);
v___x_3758_ = l_Lean_IR_FnBody_alphaEqv(v___x_3757_, v_b_u2081_3755_, v_b_u2082_3756_);
return v___x_3758_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_beq___boxed(lean_object* v_b_u2081_3759_, lean_object* v_b_u2082_3760_){
_start:
{
uint8_t v_res_3761_; lean_object* v_r_3762_; 
v_res_3761_ = l_Lean_IR_FnBody_beq(v_b_u2081_3759_, v_b_u2082_3760_);
v_r_3762_ = lean_box(v_res_3761_);
return v_r_3762_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkIf(lean_object* v_x_3783_, lean_object* v_t_3784_, lean_object* v_e_3785_){
_start:
{
lean_object* v___x_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; 
v___x_3786_ = ((lean_object*)(l_Lean_IR_mkIf___closed__1));
v___x_3787_ = lean_box(1);
v___x_3788_ = ((lean_object*)(l_Lean_IR_mkIf___closed__4));
v___x_3789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3789_, 0, v___x_3788_);
lean_ctor_set(v___x_3789_, 1, v_e_3785_);
v___x_3790_ = ((lean_object*)(l_Lean_IR_mkIf___closed__7));
v___x_3791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3791_, 0, v___x_3790_);
lean_ctor_set(v___x_3791_, 1, v_t_3784_);
v___x_3792_ = lean_unsigned_to_nat(2u);
v___x_3793_ = lean_mk_empty_array_with_capacity(v___x_3792_);
v___x_3794_ = lean_array_push(v___x_3793_, v___x_3789_);
v___x_3795_ = lean_array_push(v___x_3794_, v___x_3791_);
v___x_3796_ = lean_alloc_ctor(9, 4, 0);
lean_ctor_set(v___x_3796_, 0, v___x_3786_);
lean_ctor_set(v___x_3796_, 1, v_x_3783_);
lean_ctor_set(v___x_3796_, 2, v___x_3787_);
lean_ctor_set(v___x_3796_, 3, v___x_3795_);
return v___x_3796_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getUnboxOpName(lean_object* v_t_3803_){
_start:
{
switch(lean_obj_tag(v_t_3803_))
{
case 5:
{
lean_object* v___x_3804_; 
v___x_3804_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__0));
return v___x_3804_;
}
case 3:
{
lean_object* v___x_3805_; 
v___x_3805_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__1));
return v___x_3805_;
}
case 4:
{
lean_object* v___x_3806_; 
v___x_3806_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__2));
return v___x_3806_;
}
case 0:
{
lean_object* v___x_3807_; 
v___x_3807_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__3));
return v___x_3807_;
}
case 9:
{
lean_object* v___x_3808_; 
v___x_3808_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__4));
return v___x_3808_;
}
default: 
{
lean_object* v___x_3809_; 
v___x_3809_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__5));
return v___x_3809_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getUnboxOpName___boxed(lean_object* v_t_3810_){
_start:
{
lean_object* v_res_3811_; 
v_res_3811_ = l_Lean_IR_getUnboxOpName(v_t_3810_);
lean_dec(v_t_3810_);
return v_res_3811_;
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
