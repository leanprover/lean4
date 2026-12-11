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
lean_object* v_c_1088_; lean_object* v_ys_1089_; lean_object* v___x_1090_; 
v_c_1088_ = lean_ctor_get(v_t_1073_, 0);
lean_inc(v_c_1088_);
v_ys_1089_ = lean_ctor_get(v_t_1073_, 1);
lean_inc_ref(v_ys_1089_);
lean_dec_ref_known(v_t_1073_, 2);
v___x_1090_ = lean_apply_2(v_k_1074_, v_c_1088_, v_ys_1089_);
return v___x_1090_;
}
case 7:
{
lean_object* v_c_1091_; lean_object* v_ys_1092_; lean_object* v___x_1093_; 
v_c_1091_ = lean_ctor_get(v_t_1073_, 0);
lean_inc(v_c_1091_);
v_ys_1092_ = lean_ctor_get(v_t_1073_, 1);
lean_inc_ref(v_ys_1092_);
lean_dec_ref_known(v_t_1073_, 2);
v___x_1093_ = lean_apply_2(v_k_1074_, v_c_1091_, v_ys_1092_);
return v___x_1093_;
}
case 8:
{
lean_object* v_x_1094_; lean_object* v_ys_1095_; lean_object* v___x_1096_; 
v_x_1094_ = lean_ctor_get(v_t_1073_, 0);
lean_inc(v_x_1094_);
v_ys_1095_ = lean_ctor_get(v_t_1073_, 1);
lean_inc_ref(v_ys_1095_);
lean_dec_ref_known(v_t_1073_, 2);
v___x_1096_ = lean_apply_2(v_k_1074_, v_x_1094_, v_ys_1095_);
return v___x_1096_;
}
case 10:
{
lean_object* v_x_1097_; lean_object* v___x_1098_; 
v_x_1097_ = lean_ctor_get(v_t_1073_, 0);
lean_inc(v_x_1097_);
lean_dec_ref_known(v_t_1073_, 1);
v___x_1098_ = lean_apply_1(v_k_1074_, v_x_1097_);
return v___x_1098_;
}
case 11:
{
lean_object* v_v_1099_; lean_object* v___x_1100_; 
v_v_1099_ = lean_ctor_get(v_t_1073_, 0);
lean_inc_ref(v_v_1099_);
lean_dec_ref_known(v_t_1073_, 1);
v___x_1100_ = lean_apply_1(v_k_1074_, v_v_1099_);
return v___x_1100_;
}
case 12:
{
lean_object* v_x_1101_; lean_object* v___x_1102_; 
v_x_1101_ = lean_ctor_get(v_t_1073_, 0);
lean_inc(v_x_1101_);
lean_dec_ref_known(v_t_1073_, 1);
v___x_1102_ = lean_apply_1(v_k_1074_, v_x_1101_);
return v___x_1102_;
}
default: 
{
lean_object* v_n_1103_; lean_object* v_x_1104_; lean_object* v___x_1105_; 
v_n_1103_ = lean_ctor_get(v_t_1073_, 0);
lean_inc(v_n_1103_);
v_x_1104_ = lean_ctor_get(v_t_1073_, 1);
lean_inc(v_x_1104_);
lean_dec_ref(v_t_1073_);
v___x_1105_ = lean_apply_2(v_k_1074_, v_n_1103_, v_x_1104_);
return v___x_1105_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim(lean_object* v_motive_1106_, lean_object* v_ctorIdx_1107_, lean_object* v_t_1108_, lean_object* v_h_1109_, lean_object* v_k_1110_){
_start:
{
lean_object* v___x_1111_; 
v___x_1111_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1108_, v_k_1110_);
return v___x_1111_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim___boxed(lean_object* v_motive_1112_, lean_object* v_ctorIdx_1113_, lean_object* v_t_1114_, lean_object* v_h_1115_, lean_object* v_k_1116_){
_start:
{
lean_object* v_res_1117_; 
v_res_1117_ = l_Lean_IR_Expr_ctorElim(v_motive_1112_, v_ctorIdx_1113_, v_t_1114_, v_h_1115_, v_k_1116_);
lean_dec(v_ctorIdx_1113_);
return v_res_1117_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctor_elim___redArg(lean_object* v_t_1118_, lean_object* v_ctor_1119_){
_start:
{
lean_object* v___x_1120_; 
v___x_1120_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1118_, v_ctor_1119_);
return v___x_1120_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctor_elim(lean_object* v_motive_1121_, lean_object* v_t_1122_, lean_object* v_h_1123_, lean_object* v_ctor_1124_){
_start:
{
lean_object* v___x_1125_; 
v___x_1125_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1122_, v_ctor_1124_);
return v___x_1125_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reset_elim___redArg(lean_object* v_t_1126_, lean_object* v_reset_1127_){
_start:
{
lean_object* v___x_1128_; 
v___x_1128_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1126_, v_reset_1127_);
return v___x_1128_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reset_elim(lean_object* v_motive_1129_, lean_object* v_t_1130_, lean_object* v_h_1131_, lean_object* v_reset_1132_){
_start:
{
lean_object* v___x_1133_; 
v___x_1133_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1130_, v_reset_1132_);
return v___x_1133_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reuse_elim___redArg(lean_object* v_t_1134_, lean_object* v_reuse_1135_){
_start:
{
lean_object* v___x_1136_; 
v___x_1136_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1134_, v_reuse_1135_);
return v___x_1136_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reuse_elim(lean_object* v_motive_1137_, lean_object* v_t_1138_, lean_object* v_h_1139_, lean_object* v_reuse_1140_){
_start:
{
lean_object* v___x_1141_; 
v___x_1141_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1138_, v_reuse_1140_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_proj_elim___redArg(lean_object* v_t_1142_, lean_object* v_proj_1143_){
_start:
{
lean_object* v___x_1144_; 
v___x_1144_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1142_, v_proj_1143_);
return v___x_1144_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_proj_elim(lean_object* v_motive_1145_, lean_object* v_t_1146_, lean_object* v_h_1147_, lean_object* v_proj_1148_){
_start:
{
lean_object* v___x_1149_; 
v___x_1149_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1146_, v_proj_1148_);
return v___x_1149_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_uproj_elim___redArg(lean_object* v_t_1150_, lean_object* v_uproj_1151_){
_start:
{
lean_object* v___x_1152_; 
v___x_1152_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1150_, v_uproj_1151_);
return v___x_1152_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_uproj_elim(lean_object* v_motive_1153_, lean_object* v_t_1154_, lean_object* v_h_1155_, lean_object* v_uproj_1156_){
_start:
{
lean_object* v___x_1157_; 
v___x_1157_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1154_, v_uproj_1156_);
return v___x_1157_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_sproj_elim___redArg(lean_object* v_t_1158_, lean_object* v_sproj_1159_){
_start:
{
lean_object* v___x_1160_; 
v___x_1160_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1158_, v_sproj_1159_);
return v___x_1160_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_sproj_elim(lean_object* v_motive_1161_, lean_object* v_t_1162_, lean_object* v_h_1163_, lean_object* v_sproj_1164_){
_start:
{
lean_object* v___x_1165_; 
v___x_1165_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1162_, v_sproj_1164_);
return v___x_1165_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_fap_elim___redArg(lean_object* v_t_1166_, lean_object* v_fap_1167_){
_start:
{
lean_object* v___x_1168_; 
v___x_1168_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1166_, v_fap_1167_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_fap_elim(lean_object* v_motive_1169_, lean_object* v_t_1170_, lean_object* v_h_1171_, lean_object* v_fap_1172_){
_start:
{
lean_object* v___x_1173_; 
v___x_1173_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1170_, v_fap_1172_);
return v___x_1173_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_pap_elim___redArg(lean_object* v_t_1174_, lean_object* v_pap_1175_){
_start:
{
lean_object* v___x_1176_; 
v___x_1176_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1174_, v_pap_1175_);
return v___x_1176_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_pap_elim(lean_object* v_motive_1177_, lean_object* v_t_1178_, lean_object* v_h_1179_, lean_object* v_pap_1180_){
_start:
{
lean_object* v___x_1181_; 
v___x_1181_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1178_, v_pap_1180_);
return v___x_1181_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ap_elim___redArg(lean_object* v_t_1182_, lean_object* v_ap_1183_){
_start:
{
lean_object* v___x_1184_; 
v___x_1184_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1182_, v_ap_1183_);
return v___x_1184_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ap_elim(lean_object* v_motive_1185_, lean_object* v_t_1186_, lean_object* v_h_1187_, lean_object* v_ap_1188_){
_start:
{
lean_object* v___x_1189_; 
v___x_1189_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1186_, v_ap_1188_);
return v___x_1189_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_box_elim___redArg(lean_object* v_t_1190_, lean_object* v_box_1191_){
_start:
{
lean_object* v___x_1192_; 
v___x_1192_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1190_, v_box_1191_);
return v___x_1192_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_box_elim(lean_object* v_motive_1193_, lean_object* v_t_1194_, lean_object* v_h_1195_, lean_object* v_box_1196_){
_start:
{
lean_object* v___x_1197_; 
v___x_1197_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1194_, v_box_1196_);
return v___x_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_unbox_elim___redArg(lean_object* v_t_1198_, lean_object* v_unbox_1199_){
_start:
{
lean_object* v___x_1200_; 
v___x_1200_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1198_, v_unbox_1199_);
return v___x_1200_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_unbox_elim(lean_object* v_motive_1201_, lean_object* v_t_1202_, lean_object* v_h_1203_, lean_object* v_unbox_1204_){
_start:
{
lean_object* v___x_1205_; 
v___x_1205_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1202_, v_unbox_1204_);
return v___x_1205_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_lit_elim___redArg(lean_object* v_t_1206_, lean_object* v_lit_1207_){
_start:
{
lean_object* v___x_1208_; 
v___x_1208_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1206_, v_lit_1207_);
return v___x_1208_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_lit_elim(lean_object* v_motive_1209_, lean_object* v_t_1210_, lean_object* v_h_1211_, lean_object* v_lit_1212_){
_start:
{
lean_object* v___x_1213_; 
v___x_1213_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1210_, v_lit_1212_);
return v___x_1213_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_isShared_elim___redArg(lean_object* v_t_1214_, lean_object* v_isShared_1215_){
_start:
{
lean_object* v___x_1216_; 
v___x_1216_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1214_, v_isShared_1215_);
return v___x_1216_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_isShared_elim(lean_object* v_motive_1217_, lean_object* v_t_1218_, lean_object* v_h_1219_, lean_object* v_isShared_1220_){
_start:
{
lean_object* v___x_1221_; 
v___x_1221_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1218_, v_isShared_1220_);
return v___x_1221_;
}
}
static lean_object* _init_l_Lean_IR_instReprParam_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1244_; lean_object* v___x_1245_; 
v___x_1244_ = lean_unsigned_to_nat(5u);
v___x_1245_ = lean_nat_to_int(v___x_1244_);
return v___x_1245_;
}
}
static lean_object* _init_l_Lean_IR_instReprParam_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_1249_; lean_object* v___x_1250_; 
v___x_1249_ = lean_unsigned_to_nat(10u);
v___x_1250_ = lean_nat_to_int(v___x_1249_);
return v___x_1250_;
}
}
static lean_object* _init_l_Lean_IR_instReprParam_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_1254_; lean_object* v___x_1255_; 
v___x_1254_ = lean_unsigned_to_nat(6u);
v___x_1255_ = lean_nat_to_int(v___x_1254_);
return v___x_1255_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr___redArg(lean_object* v_x_1256_){
_start:
{
lean_object* v_x_1257_; uint8_t v_borrow_1258_; lean_object* v_ty_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; uint8_t v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; 
v_x_1257_ = lean_ctor_get(v_x_1256_, 0);
lean_inc(v_x_1257_);
v_borrow_1258_ = lean_ctor_get_uint8(v_x_1256_, sizeof(void*)*2);
v_ty_1259_ = lean_ctor_get(v_x_1256_, 1);
lean_inc(v_ty_1259_);
lean_dec_ref(v_x_1256_);
v___x_1260_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__5));
v___x_1261_ = ((lean_object*)(l_Lean_IR_instReprParam_repr___redArg___closed__3));
v___x_1262_ = lean_obj_once(&l_Lean_IR_instReprParam_repr___redArg___closed__4, &l_Lean_IR_instReprParam_repr___redArg___closed__4_once, _init_l_Lean_IR_instReprParam_repr___redArg___closed__4);
v___x_1263_ = lean_unsigned_to_nat(0u);
v___x_1264_ = l_Lean_IR_instReprVarId_repr___redArg(v_x_1257_);
lean_dec(v_x_1257_);
v___x_1265_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1265_, 0, v___x_1262_);
lean_ctor_set(v___x_1265_, 1, v___x_1264_);
v___x_1266_ = 0;
v___x_1267_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1267_, 0, v___x_1265_);
lean_ctor_set_uint8(v___x_1267_, sizeof(void*)*1, v___x_1266_);
v___x_1268_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1268_, 0, v___x_1261_);
lean_ctor_set(v___x_1268_, 1, v___x_1267_);
v___x_1269_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__2));
v___x_1270_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1270_, 0, v___x_1268_);
lean_ctor_set(v___x_1270_, 1, v___x_1269_);
v___x_1271_ = lean_box(1);
v___x_1272_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1272_, 0, v___x_1270_);
lean_ctor_set(v___x_1272_, 1, v___x_1271_);
v___x_1273_ = ((lean_object*)(l_Lean_IR_instReprParam_repr___redArg___closed__6));
v___x_1274_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1272_);
lean_ctor_set(v___x_1274_, 1, v___x_1273_);
v___x_1275_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1275_, 0, v___x_1274_);
lean_ctor_set(v___x_1275_, 1, v___x_1260_);
v___x_1276_ = lean_obj_once(&l_Lean_IR_instReprParam_repr___redArg___closed__7, &l_Lean_IR_instReprParam_repr___redArg___closed__7_once, _init_l_Lean_IR_instReprParam_repr___redArg___closed__7);
v___x_1277_ = l_Bool_repr___redArg(v_borrow_1258_);
v___x_1278_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1278_, 0, v___x_1276_);
lean_ctor_set(v___x_1278_, 1, v___x_1277_);
v___x_1279_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1279_, 0, v___x_1278_);
lean_ctor_set_uint8(v___x_1279_, sizeof(void*)*1, v___x_1266_);
v___x_1280_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1280_, 0, v___x_1275_);
lean_ctor_set(v___x_1280_, 1, v___x_1279_);
v___x_1281_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1281_, 0, v___x_1280_);
lean_ctor_set(v___x_1281_, 1, v___x_1269_);
v___x_1282_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1282_, 0, v___x_1281_);
lean_ctor_set(v___x_1282_, 1, v___x_1271_);
v___x_1283_ = ((lean_object*)(l_Lean_IR_instReprParam_repr___redArg___closed__9));
v___x_1284_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1284_, 0, v___x_1282_);
lean_ctor_set(v___x_1284_, 1, v___x_1283_);
v___x_1285_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1285_, 0, v___x_1284_);
lean_ctor_set(v___x_1285_, 1, v___x_1260_);
v___x_1286_ = lean_obj_once(&l_Lean_IR_instReprParam_repr___redArg___closed__10, &l_Lean_IR_instReprParam_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprParam_repr___redArg___closed__10);
v___x_1287_ = l_Lean_IR_instReprIRType_repr(v_ty_1259_, v___x_1263_);
v___x_1288_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1288_, 0, v___x_1286_);
lean_ctor_set(v___x_1288_, 1, v___x_1287_);
v___x_1289_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1289_, 0, v___x_1288_);
lean_ctor_set_uint8(v___x_1289_, sizeof(void*)*1, v___x_1266_);
v___x_1290_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1290_, 0, v___x_1285_);
lean_ctor_set(v___x_1290_, 1, v___x_1289_);
v___x_1291_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__10, &l_Lean_IR_instReprVarId_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__10);
v___x_1292_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__11));
v___x_1293_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1293_, 0, v___x_1292_);
lean_ctor_set(v___x_1293_, 1, v___x_1290_);
v___x_1294_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__12));
v___x_1295_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1295_, 0, v___x_1293_);
lean_ctor_set(v___x_1295_, 1, v___x_1294_);
v___x_1296_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1296_, 0, v___x_1291_);
lean_ctor_set(v___x_1296_, 1, v___x_1295_);
v___x_1297_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1297_, 0, v___x_1296_);
lean_ctor_set_uint8(v___x_1297_, sizeof(void*)*1, v___x_1266_);
return v___x_1297_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr(lean_object* v_x_1298_, lean_object* v_prec_1299_){
_start:
{
lean_object* v___x_1300_; 
v___x_1300_ = l_Lean_IR_instReprParam_repr___redArg(v_x_1298_);
return v___x_1300_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr___boxed(lean_object* v_x_1301_, lean_object* v_prec_1302_){
_start:
{
lean_object* v_res_1303_; 
v_res_1303_ = l_Lean_IR_instReprParam_repr(v_x_1301_, v_prec_1302_);
lean_dec(v_prec_1302_);
return v_res_1303_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorIdx___impl(lean_object* v_x_1306_){
_start:
{
lean_object* v___x_1307_; 
v___x_1307_ = lean_obj_tag_nat(v_x_1306_);
return v___x_1307_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorIdx___impl___boxed(lean_object* v_x_1308_){
_start:
{
lean_object* v_res_1309_; 
v_res_1309_ = l_Lean_IR_Alt_ctorIdx___impl(v_x_1308_);
lean_dec_ref(v_x_1308_);
return v_res_1309_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim___redArg(lean_object* v_t_1310_, lean_object* v_k_1311_){
_start:
{
if (lean_obj_tag(v_t_1310_) == 0)
{
lean_object* v_info_1312_; lean_object* v_b_1313_; lean_object* v___x_1314_; 
v_info_1312_ = lean_ctor_get(v_t_1310_, 0);
lean_inc_ref(v_info_1312_);
v_b_1313_ = lean_ctor_get(v_t_1310_, 1);
lean_inc(v_b_1313_);
lean_dec_ref_known(v_t_1310_, 2);
v___x_1314_ = lean_apply_2(v_k_1311_, v_info_1312_, v_b_1313_);
return v___x_1314_;
}
else
{
lean_object* v_b_1315_; lean_object* v___x_1316_; 
v_b_1315_ = lean_ctor_get(v_t_1310_, 0);
lean_inc(v_b_1315_);
lean_dec_ref_known(v_t_1310_, 1);
v___x_1316_ = lean_apply_1(v_k_1311_, v_b_1315_);
return v___x_1316_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim(lean_object* v_motive__1_1317_, lean_object* v_ctorIdx_1318_, lean_object* v_t_1319_, lean_object* v_h_1320_, lean_object* v_k_1321_){
_start:
{
lean_object* v___x_1322_; 
v___x_1322_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1319_, v_k_1321_);
return v___x_1322_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim___boxed(lean_object* v_motive__1_1323_, lean_object* v_ctorIdx_1324_, lean_object* v_t_1325_, lean_object* v_h_1326_, lean_object* v_k_1327_){
_start:
{
lean_object* v_res_1328_; 
v_res_1328_ = l_Lean_IR_Alt_ctorElim(v_motive__1_1323_, v_ctorIdx_1324_, v_t_1325_, v_h_1326_, v_k_1327_);
lean_dec(v_ctorIdx_1324_);
return v_res_1328_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctor_elim___redArg(lean_object* v_t_1329_, lean_object* v_ctor_1330_){
_start:
{
lean_object* v___x_1331_; 
v___x_1331_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1329_, v_ctor_1330_);
return v___x_1331_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctor_elim(lean_object* v_motive__1_1332_, lean_object* v_t_1333_, lean_object* v_h_1334_, lean_object* v_ctor_1335_){
_start:
{
lean_object* v___x_1336_; 
v___x_1336_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1333_, v_ctor_1335_);
return v___x_1336_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_default_elim___redArg(lean_object* v_t_1337_, lean_object* v_default_1338_){
_start:
{
lean_object* v___x_1339_; 
v___x_1339_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1337_, v_default_1338_);
return v___x_1339_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_default_elim(lean_object* v_motive__1_1340_, lean_object* v_t_1341_, lean_object* v_h_1342_, lean_object* v_default_1343_){
_start:
{
lean_object* v___x_1344_; 
v___x_1344_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1341_, v_default_1343_);
return v___x_1344_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorIdx___impl(lean_object* v_x_1345_){
_start:
{
lean_object* v___x_1346_; 
v___x_1346_ = lean_obj_tag_nat(v_x_1345_);
return v___x_1346_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorIdx___impl___boxed(lean_object* v_x_1347_){
_start:
{
lean_object* v_res_1348_; 
v_res_1348_ = l_Lean_IR_FnBody_ctorIdx___impl(v_x_1347_);
lean_dec(v_x_1347_);
return v_res_1348_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim___redArg(lean_object* v_t_1349_, lean_object* v_k_1350_){
_start:
{
switch(lean_obj_tag(v_t_1349_))
{
case 0:
{
lean_object* v_x_1351_; lean_object* v_ty_1352_; lean_object* v_e_1353_; lean_object* v_b_1354_; lean_object* v___x_1355_; 
v_x_1351_ = lean_ctor_get(v_t_1349_, 0);
lean_inc(v_x_1351_);
v_ty_1352_ = lean_ctor_get(v_t_1349_, 1);
lean_inc(v_ty_1352_);
v_e_1353_ = lean_ctor_get(v_t_1349_, 2);
lean_inc_ref(v_e_1353_);
v_b_1354_ = lean_ctor_get(v_t_1349_, 3);
lean_inc(v_b_1354_);
lean_dec_ref_known(v_t_1349_, 4);
v___x_1355_ = lean_apply_4(v_k_1350_, v_x_1351_, v_ty_1352_, v_e_1353_, v_b_1354_);
return v___x_1355_;
}
case 1:
{
lean_object* v_j_1356_; lean_object* v_xs_1357_; lean_object* v_v_1358_; lean_object* v_b_1359_; lean_object* v___x_1360_; 
v_j_1356_ = lean_ctor_get(v_t_1349_, 0);
lean_inc(v_j_1356_);
v_xs_1357_ = lean_ctor_get(v_t_1349_, 1);
lean_inc_ref(v_xs_1357_);
v_v_1358_ = lean_ctor_get(v_t_1349_, 2);
lean_inc(v_v_1358_);
v_b_1359_ = lean_ctor_get(v_t_1349_, 3);
lean_inc(v_b_1359_);
lean_dec_ref_known(v_t_1349_, 4);
v___x_1360_ = lean_apply_4(v_k_1350_, v_j_1356_, v_xs_1357_, v_v_1358_, v_b_1359_);
return v___x_1360_;
}
case 3:
{
lean_object* v_x_1361_; lean_object* v_cidx_1362_; lean_object* v_b_1363_; lean_object* v___x_1364_; 
v_x_1361_ = lean_ctor_get(v_t_1349_, 0);
lean_inc(v_x_1361_);
v_cidx_1362_ = lean_ctor_get(v_t_1349_, 1);
lean_inc(v_cidx_1362_);
v_b_1363_ = lean_ctor_get(v_t_1349_, 2);
lean_inc(v_b_1363_);
lean_dec_ref_known(v_t_1349_, 3);
v___x_1364_ = lean_apply_3(v_k_1350_, v_x_1361_, v_cidx_1362_, v_b_1363_);
return v___x_1364_;
}
case 5:
{
lean_object* v_x_1365_; lean_object* v_i_1366_; lean_object* v_offset_1367_; lean_object* v_y_1368_; lean_object* v_ty_1369_; lean_object* v_b_1370_; lean_object* v___x_1371_; 
v_x_1365_ = lean_ctor_get(v_t_1349_, 0);
lean_inc(v_x_1365_);
v_i_1366_ = lean_ctor_get(v_t_1349_, 1);
lean_inc(v_i_1366_);
v_offset_1367_ = lean_ctor_get(v_t_1349_, 2);
lean_inc(v_offset_1367_);
v_y_1368_ = lean_ctor_get(v_t_1349_, 3);
lean_inc(v_y_1368_);
v_ty_1369_ = lean_ctor_get(v_t_1349_, 4);
lean_inc(v_ty_1369_);
v_b_1370_ = lean_ctor_get(v_t_1349_, 5);
lean_inc(v_b_1370_);
lean_dec_ref_known(v_t_1349_, 6);
v___x_1371_ = lean_apply_6(v_k_1350_, v_x_1365_, v_i_1366_, v_offset_1367_, v_y_1368_, v_ty_1369_, v_b_1370_);
return v___x_1371_;
}
case 6:
{
lean_object* v_x_1372_; lean_object* v_n_1373_; uint8_t v_c_1374_; uint8_t v_persistent_1375_; lean_object* v_b_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; 
v_x_1372_ = lean_ctor_get(v_t_1349_, 0);
lean_inc(v_x_1372_);
v_n_1373_ = lean_ctor_get(v_t_1349_, 1);
lean_inc(v_n_1373_);
v_c_1374_ = lean_ctor_get_uint8(v_t_1349_, sizeof(void*)*3);
v_persistent_1375_ = lean_ctor_get_uint8(v_t_1349_, sizeof(void*)*3 + 1);
v_b_1376_ = lean_ctor_get(v_t_1349_, 2);
lean_inc(v_b_1376_);
lean_dec_ref_known(v_t_1349_, 3);
v___x_1377_ = lean_box(v_c_1374_);
v___x_1378_ = lean_box(v_persistent_1375_);
v___x_1379_ = lean_apply_5(v_k_1350_, v_x_1372_, v_n_1373_, v___x_1377_, v___x_1378_, v_b_1376_);
return v___x_1379_;
}
case 7:
{
lean_object* v_x_1380_; lean_object* v_n_1381_; uint8_t v_c_1382_; uint8_t v_persistent_1383_; lean_object* v_b_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
v_x_1380_ = lean_ctor_get(v_t_1349_, 0);
lean_inc(v_x_1380_);
v_n_1381_ = lean_ctor_get(v_t_1349_, 1);
lean_inc(v_n_1381_);
v_c_1382_ = lean_ctor_get_uint8(v_t_1349_, sizeof(void*)*3);
v_persistent_1383_ = lean_ctor_get_uint8(v_t_1349_, sizeof(void*)*3 + 1);
v_b_1384_ = lean_ctor_get(v_t_1349_, 2);
lean_inc(v_b_1384_);
lean_dec_ref_known(v_t_1349_, 3);
v___x_1385_ = lean_box(v_c_1382_);
v___x_1386_ = lean_box(v_persistent_1383_);
v___x_1387_ = lean_apply_5(v_k_1350_, v_x_1380_, v_n_1381_, v___x_1385_, v___x_1386_, v_b_1384_);
return v___x_1387_;
}
case 8:
{
lean_object* v_x_1388_; lean_object* v_b_1389_; lean_object* v___x_1390_; 
v_x_1388_ = lean_ctor_get(v_t_1349_, 0);
lean_inc(v_x_1388_);
v_b_1389_ = lean_ctor_get(v_t_1349_, 1);
lean_inc(v_b_1389_);
lean_dec_ref_known(v_t_1349_, 2);
v___x_1390_ = lean_apply_2(v_k_1350_, v_x_1388_, v_b_1389_);
return v___x_1390_;
}
case 9:
{
lean_object* v_tid_1391_; lean_object* v_x_1392_; lean_object* v_xType_1393_; lean_object* v_cs_1394_; lean_object* v___x_1395_; 
v_tid_1391_ = lean_ctor_get(v_t_1349_, 0);
lean_inc(v_tid_1391_);
v_x_1392_ = lean_ctor_get(v_t_1349_, 1);
lean_inc(v_x_1392_);
v_xType_1393_ = lean_ctor_get(v_t_1349_, 2);
lean_inc(v_xType_1393_);
v_cs_1394_ = lean_ctor_get(v_t_1349_, 3);
lean_inc_ref(v_cs_1394_);
lean_dec_ref_known(v_t_1349_, 4);
v___x_1395_ = lean_apply_4(v_k_1350_, v_tid_1391_, v_x_1392_, v_xType_1393_, v_cs_1394_);
return v___x_1395_;
}
case 10:
{
lean_object* v_x_1396_; lean_object* v___x_1397_; 
v_x_1396_ = lean_ctor_get(v_t_1349_, 0);
lean_inc(v_x_1396_);
lean_dec_ref_known(v_t_1349_, 1);
v___x_1397_ = lean_apply_1(v_k_1350_, v_x_1396_);
return v___x_1397_;
}
case 11:
{
lean_object* v_j_1398_; lean_object* v_ys_1399_; lean_object* v___x_1400_; 
v_j_1398_ = lean_ctor_get(v_t_1349_, 0);
lean_inc(v_j_1398_);
v_ys_1399_ = lean_ctor_get(v_t_1349_, 1);
lean_inc_ref(v_ys_1399_);
lean_dec_ref_known(v_t_1349_, 2);
v___x_1400_ = lean_apply_2(v_k_1350_, v_j_1398_, v_ys_1399_);
return v___x_1400_;
}
case 12:
{
return v_k_1350_;
}
default: 
{
lean_object* v_x_1401_; lean_object* v_i_1402_; lean_object* v_y_1403_; lean_object* v_b_1404_; lean_object* v___x_1405_; 
v_x_1401_ = lean_ctor_get(v_t_1349_, 0);
lean_inc(v_x_1401_);
v_i_1402_ = lean_ctor_get(v_t_1349_, 1);
lean_inc(v_i_1402_);
v_y_1403_ = lean_ctor_get(v_t_1349_, 2);
lean_inc(v_y_1403_);
v_b_1404_ = lean_ctor_get(v_t_1349_, 3);
lean_inc(v_b_1404_);
lean_dec(v_t_1349_);
v___x_1405_ = lean_apply_4(v_k_1350_, v_x_1401_, v_i_1402_, v_y_1403_, v_b_1404_);
return v___x_1405_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim(lean_object* v_motive__2_1406_, lean_object* v_ctorIdx_1407_, lean_object* v_t_1408_, lean_object* v_h_1409_, lean_object* v_k_1410_){
_start:
{
lean_object* v___x_1411_; 
v___x_1411_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1408_, v_k_1410_);
return v___x_1411_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim___boxed(lean_object* v_motive__2_1412_, lean_object* v_ctorIdx_1413_, lean_object* v_t_1414_, lean_object* v_h_1415_, lean_object* v_k_1416_){
_start:
{
lean_object* v_res_1417_; 
v_res_1417_ = l_Lean_IR_FnBody_ctorElim(v_motive__2_1412_, v_ctorIdx_1413_, v_t_1414_, v_h_1415_, v_k_1416_);
lean_dec(v_ctorIdx_1413_);
return v_res_1417_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_vdecl_elim___redArg(lean_object* v_t_1418_, lean_object* v_vdecl_1419_){
_start:
{
lean_object* v___x_1420_; 
v___x_1420_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1418_, v_vdecl_1419_);
return v___x_1420_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_vdecl_elim(lean_object* v_motive__2_1421_, lean_object* v_t_1422_, lean_object* v_h_1423_, lean_object* v_vdecl_1424_){
_start:
{
lean_object* v___x_1425_; 
v___x_1425_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1422_, v_vdecl_1424_);
return v___x_1425_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jdecl_elim___redArg(lean_object* v_t_1426_, lean_object* v_jdecl_1427_){
_start:
{
lean_object* v___x_1428_; 
v___x_1428_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1426_, v_jdecl_1427_);
return v___x_1428_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jdecl_elim(lean_object* v_motive__2_1429_, lean_object* v_t_1430_, lean_object* v_h_1431_, lean_object* v_jdecl_1432_){
_start:
{
lean_object* v___x_1433_; 
v___x_1433_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1430_, v_jdecl_1432_);
return v___x_1433_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_set_elim___redArg(lean_object* v_t_1434_, lean_object* v_set_1435_){
_start:
{
lean_object* v___x_1436_; 
v___x_1436_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1434_, v_set_1435_);
return v___x_1436_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_set_elim(lean_object* v_motive__2_1437_, lean_object* v_t_1438_, lean_object* v_h_1439_, lean_object* v_set_1440_){
_start:
{
lean_object* v___x_1441_; 
v___x_1441_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1438_, v_set_1440_);
return v___x_1441_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setTag_elim___redArg(lean_object* v_t_1442_, lean_object* v_setTag_1443_){
_start:
{
lean_object* v___x_1444_; 
v___x_1444_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1442_, v_setTag_1443_);
return v___x_1444_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setTag_elim(lean_object* v_motive__2_1445_, lean_object* v_t_1446_, lean_object* v_h_1447_, lean_object* v_setTag_1448_){
_start:
{
lean_object* v___x_1449_; 
v___x_1449_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1446_, v_setTag_1448_);
return v___x_1449_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_uset_elim___redArg(lean_object* v_t_1450_, lean_object* v_uset_1451_){
_start:
{
lean_object* v___x_1452_; 
v___x_1452_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1450_, v_uset_1451_);
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_uset_elim(lean_object* v_motive__2_1453_, lean_object* v_t_1454_, lean_object* v_h_1455_, lean_object* v_uset_1456_){
_start:
{
lean_object* v___x_1457_; 
v___x_1457_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1454_, v_uset_1456_);
return v___x_1457_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_sset_elim___redArg(lean_object* v_t_1458_, lean_object* v_sset_1459_){
_start:
{
lean_object* v___x_1460_; 
v___x_1460_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1458_, v_sset_1459_);
return v___x_1460_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_sset_elim(lean_object* v_motive__2_1461_, lean_object* v_t_1462_, lean_object* v_h_1463_, lean_object* v_sset_1464_){
_start:
{
lean_object* v___x_1465_; 
v___x_1465_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1462_, v_sset_1464_);
return v___x_1465_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_inc_elim___redArg(lean_object* v_t_1466_, lean_object* v_inc_1467_){
_start:
{
lean_object* v___x_1468_; 
v___x_1468_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1466_, v_inc_1467_);
return v___x_1468_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_inc_elim(lean_object* v_motive__2_1469_, lean_object* v_t_1470_, lean_object* v_h_1471_, lean_object* v_inc_1472_){
_start:
{
lean_object* v___x_1473_; 
v___x_1473_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1470_, v_inc_1472_);
return v___x_1473_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_dec_elim___redArg(lean_object* v_t_1474_, lean_object* v_dec_1475_){
_start:
{
lean_object* v___x_1476_; 
v___x_1476_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1474_, v_dec_1475_);
return v___x_1476_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_dec_elim(lean_object* v_motive__2_1477_, lean_object* v_t_1478_, lean_object* v_h_1479_, lean_object* v_dec_1480_){
_start:
{
lean_object* v___x_1481_; 
v___x_1481_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1478_, v_dec_1480_);
return v___x_1481_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_del_elim___redArg(lean_object* v_t_1482_, lean_object* v_del_1483_){
_start:
{
lean_object* v___x_1484_; 
v___x_1484_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1482_, v_del_1483_);
return v___x_1484_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_del_elim(lean_object* v_motive__2_1485_, lean_object* v_t_1486_, lean_object* v_h_1487_, lean_object* v_del_1488_){
_start:
{
lean_object* v___x_1489_; 
v___x_1489_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1486_, v_del_1488_);
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_case_elim___redArg(lean_object* v_t_1490_, lean_object* v_case_1491_){
_start:
{
lean_object* v___x_1492_; 
v___x_1492_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1490_, v_case_1491_);
return v___x_1492_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_case_elim(lean_object* v_motive__2_1493_, lean_object* v_t_1494_, lean_object* v_h_1495_, lean_object* v_case_1496_){
_start:
{
lean_object* v___x_1497_; 
v___x_1497_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1494_, v_case_1496_);
return v___x_1497_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ret_elim___redArg(lean_object* v_t_1498_, lean_object* v_ret_1499_){
_start:
{
lean_object* v___x_1500_; 
v___x_1500_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1498_, v_ret_1499_);
return v___x_1500_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ret_elim(lean_object* v_motive__2_1501_, lean_object* v_t_1502_, lean_object* v_h_1503_, lean_object* v_ret_1504_){
_start:
{
lean_object* v___x_1505_; 
v___x_1505_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1502_, v_ret_1504_);
return v___x_1505_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jmp_elim___redArg(lean_object* v_t_1506_, lean_object* v_jmp_1507_){
_start:
{
lean_object* v___x_1508_; 
v___x_1508_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1506_, v_jmp_1507_);
return v___x_1508_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jmp_elim(lean_object* v_motive__2_1509_, lean_object* v_t_1510_, lean_object* v_h_1511_, lean_object* v_jmp_1512_){
_start:
{
lean_object* v___x_1513_; 
v___x_1513_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1510_, v_jmp_1512_);
return v___x_1513_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_unreachable_elim___redArg(lean_object* v_t_1514_, lean_object* v_unreachable_1515_){
_start:
{
lean_object* v___x_1516_; 
v___x_1516_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1514_, v_unreachable_1515_);
return v___x_1516_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_unreachable_elim(lean_object* v_motive__2_1517_, lean_object* v_t_1518_, lean_object* v_h_1519_, lean_object* v_unreachable_1520_){
_start:
{
lean_object* v___x_1521_; 
v___x_1521_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1518_, v_unreachable_1520_);
return v___x_1521_;
}
}
static lean_object* _init_l_Lean_IR_FnBody_nil(void){
_start:
{
lean_object* v___x_1536_; 
v___x_1536_ = lean_box(12);
return v___x_1536_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_isTerminal(lean_object* v_x_1537_){
_start:
{
switch(lean_obj_tag(v_x_1537_))
{
case 9:
{
uint8_t v___x_1538_; 
v___x_1538_ = 1;
return v___x_1538_;
}
case 10:
{
uint8_t v___x_1539_; 
v___x_1539_ = 1;
return v___x_1539_;
}
case 11:
{
uint8_t v___x_1540_; 
v___x_1540_ = 1;
return v___x_1540_;
}
case 12:
{
uint8_t v___x_1541_; 
v___x_1541_ = 1;
return v___x_1541_;
}
default: 
{
uint8_t v___x_1542_; 
v___x_1542_ = 0;
return v___x_1542_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_isTerminal___boxed(lean_object* v_x_1543_){
_start:
{
uint8_t v_res_1544_; lean_object* v_r_1545_; 
v_res_1544_ = l_Lean_IR_FnBody_isTerminal(v_x_1543_);
lean_dec(v_x_1543_);
v_r_1545_ = lean_box(v_res_1544_);
return v_r_1545_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_body(lean_object* v_x_1546_){
_start:
{
switch(lean_obj_tag(v_x_1546_))
{
case 0:
{
lean_object* v_b_1547_; 
v_b_1547_ = lean_ctor_get(v_x_1546_, 3);
lean_inc(v_b_1547_);
return v_b_1547_;
}
case 1:
{
lean_object* v_b_1548_; 
v_b_1548_ = lean_ctor_get(v_x_1546_, 3);
lean_inc(v_b_1548_);
return v_b_1548_;
}
case 2:
{
lean_object* v_b_1549_; 
v_b_1549_ = lean_ctor_get(v_x_1546_, 3);
lean_inc(v_b_1549_);
return v_b_1549_;
}
case 4:
{
lean_object* v_b_1550_; 
v_b_1550_ = lean_ctor_get(v_x_1546_, 3);
lean_inc(v_b_1550_);
return v_b_1550_;
}
case 5:
{
lean_object* v_b_1551_; 
v_b_1551_ = lean_ctor_get(v_x_1546_, 5);
lean_inc(v_b_1551_);
return v_b_1551_;
}
case 3:
{
lean_object* v_b_1552_; 
v_b_1552_ = lean_ctor_get(v_x_1546_, 2);
lean_inc(v_b_1552_);
return v_b_1552_;
}
case 6:
{
lean_object* v_b_1553_; 
v_b_1553_ = lean_ctor_get(v_x_1546_, 2);
lean_inc(v_b_1553_);
return v_b_1553_;
}
case 7:
{
lean_object* v_b_1554_; 
v_b_1554_ = lean_ctor_get(v_x_1546_, 2);
lean_inc(v_b_1554_);
return v_b_1554_;
}
case 8:
{
lean_object* v_b_1555_; 
v_b_1555_ = lean_ctor_get(v_x_1546_, 1);
lean_inc(v_b_1555_);
return v_b_1555_;
}
default: 
{
lean_inc(v_x_1546_);
return v_x_1546_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_body___boxed(lean_object* v_x_1556_){
_start:
{
lean_object* v_res_1557_; 
v_res_1557_ = l_Lean_IR_FnBody_body(v_x_1556_);
lean_dec(v_x_1556_);
return v_res_1557_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setBody(lean_object* v_x_1558_, lean_object* v_x_1559_){
_start:
{
switch(lean_obj_tag(v_x_1558_))
{
case 0:
{
lean_object* v_x_1560_; lean_object* v_ty_1561_; lean_object* v_e_1562_; lean_object* v___x_1564_; uint8_t v_isShared_1565_; uint8_t v_isSharedCheck_1569_; 
v_x_1560_ = lean_ctor_get(v_x_1558_, 0);
v_ty_1561_ = lean_ctor_get(v_x_1558_, 1);
v_e_1562_ = lean_ctor_get(v_x_1558_, 2);
v_isSharedCheck_1569_ = !lean_is_exclusive(v_x_1558_);
if (v_isSharedCheck_1569_ == 0)
{
lean_object* v_unused_1570_; 
v_unused_1570_ = lean_ctor_get(v_x_1558_, 3);
lean_dec(v_unused_1570_);
v___x_1564_ = v_x_1558_;
v_isShared_1565_ = v_isSharedCheck_1569_;
goto v_resetjp_1563_;
}
else
{
lean_inc(v_e_1562_);
lean_inc(v_ty_1561_);
lean_inc(v_x_1560_);
lean_dec(v_x_1558_);
v___x_1564_ = lean_box(0);
v_isShared_1565_ = v_isSharedCheck_1569_;
goto v_resetjp_1563_;
}
v_resetjp_1563_:
{
lean_object* v___x_1567_; 
if (v_isShared_1565_ == 0)
{
lean_ctor_set(v___x_1564_, 3, v_x_1559_);
v___x_1567_ = v___x_1564_;
goto v_reusejp_1566_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v_x_1560_);
lean_ctor_set(v_reuseFailAlloc_1568_, 1, v_ty_1561_);
lean_ctor_set(v_reuseFailAlloc_1568_, 2, v_e_1562_);
lean_ctor_set(v_reuseFailAlloc_1568_, 3, v_x_1559_);
v___x_1567_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1566_;
}
v_reusejp_1566_:
{
return v___x_1567_;
}
}
}
case 1:
{
lean_object* v_j_1571_; lean_object* v_xs_1572_; lean_object* v_v_1573_; lean_object* v___x_1575_; uint8_t v_isShared_1576_; uint8_t v_isSharedCheck_1580_; 
v_j_1571_ = lean_ctor_get(v_x_1558_, 0);
v_xs_1572_ = lean_ctor_get(v_x_1558_, 1);
v_v_1573_ = lean_ctor_get(v_x_1558_, 2);
v_isSharedCheck_1580_ = !lean_is_exclusive(v_x_1558_);
if (v_isSharedCheck_1580_ == 0)
{
lean_object* v_unused_1581_; 
v_unused_1581_ = lean_ctor_get(v_x_1558_, 3);
lean_dec(v_unused_1581_);
v___x_1575_ = v_x_1558_;
v_isShared_1576_ = v_isSharedCheck_1580_;
goto v_resetjp_1574_;
}
else
{
lean_inc(v_v_1573_);
lean_inc(v_xs_1572_);
lean_inc(v_j_1571_);
lean_dec(v_x_1558_);
v___x_1575_ = lean_box(0);
v_isShared_1576_ = v_isSharedCheck_1580_;
goto v_resetjp_1574_;
}
v_resetjp_1574_:
{
lean_object* v___x_1578_; 
if (v_isShared_1576_ == 0)
{
lean_ctor_set(v___x_1575_, 3, v_x_1559_);
v___x_1578_ = v___x_1575_;
goto v_reusejp_1577_;
}
else
{
lean_object* v_reuseFailAlloc_1579_; 
v_reuseFailAlloc_1579_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1579_, 0, v_j_1571_);
lean_ctor_set(v_reuseFailAlloc_1579_, 1, v_xs_1572_);
lean_ctor_set(v_reuseFailAlloc_1579_, 2, v_v_1573_);
lean_ctor_set(v_reuseFailAlloc_1579_, 3, v_x_1559_);
v___x_1578_ = v_reuseFailAlloc_1579_;
goto v_reusejp_1577_;
}
v_reusejp_1577_:
{
return v___x_1578_;
}
}
}
case 2:
{
lean_object* v_x_1582_; lean_object* v_i_1583_; lean_object* v_y_1584_; lean_object* v___x_1586_; uint8_t v_isShared_1587_; uint8_t v_isSharedCheck_1591_; 
v_x_1582_ = lean_ctor_get(v_x_1558_, 0);
v_i_1583_ = lean_ctor_get(v_x_1558_, 1);
v_y_1584_ = lean_ctor_get(v_x_1558_, 2);
v_isSharedCheck_1591_ = !lean_is_exclusive(v_x_1558_);
if (v_isSharedCheck_1591_ == 0)
{
lean_object* v_unused_1592_; 
v_unused_1592_ = lean_ctor_get(v_x_1558_, 3);
lean_dec(v_unused_1592_);
v___x_1586_ = v_x_1558_;
v_isShared_1587_ = v_isSharedCheck_1591_;
goto v_resetjp_1585_;
}
else
{
lean_inc(v_y_1584_);
lean_inc(v_i_1583_);
lean_inc(v_x_1582_);
lean_dec(v_x_1558_);
v___x_1586_ = lean_box(0);
v_isShared_1587_ = v_isSharedCheck_1591_;
goto v_resetjp_1585_;
}
v_resetjp_1585_:
{
lean_object* v___x_1589_; 
if (v_isShared_1587_ == 0)
{
lean_ctor_set(v___x_1586_, 3, v_x_1559_);
v___x_1589_ = v___x_1586_;
goto v_reusejp_1588_;
}
else
{
lean_object* v_reuseFailAlloc_1590_; 
v_reuseFailAlloc_1590_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1590_, 0, v_x_1582_);
lean_ctor_set(v_reuseFailAlloc_1590_, 1, v_i_1583_);
lean_ctor_set(v_reuseFailAlloc_1590_, 2, v_y_1584_);
lean_ctor_set(v_reuseFailAlloc_1590_, 3, v_x_1559_);
v___x_1589_ = v_reuseFailAlloc_1590_;
goto v_reusejp_1588_;
}
v_reusejp_1588_:
{
return v___x_1589_;
}
}
}
case 4:
{
lean_object* v_x_1593_; lean_object* v_i_1594_; lean_object* v_y_1595_; lean_object* v___x_1597_; uint8_t v_isShared_1598_; uint8_t v_isSharedCheck_1602_; 
v_x_1593_ = lean_ctor_get(v_x_1558_, 0);
v_i_1594_ = lean_ctor_get(v_x_1558_, 1);
v_y_1595_ = lean_ctor_get(v_x_1558_, 2);
v_isSharedCheck_1602_ = !lean_is_exclusive(v_x_1558_);
if (v_isSharedCheck_1602_ == 0)
{
lean_object* v_unused_1603_; 
v_unused_1603_ = lean_ctor_get(v_x_1558_, 3);
lean_dec(v_unused_1603_);
v___x_1597_ = v_x_1558_;
v_isShared_1598_ = v_isSharedCheck_1602_;
goto v_resetjp_1596_;
}
else
{
lean_inc(v_y_1595_);
lean_inc(v_i_1594_);
lean_inc(v_x_1593_);
lean_dec(v_x_1558_);
v___x_1597_ = lean_box(0);
v_isShared_1598_ = v_isSharedCheck_1602_;
goto v_resetjp_1596_;
}
v_resetjp_1596_:
{
lean_object* v___x_1600_; 
if (v_isShared_1598_ == 0)
{
lean_ctor_set(v___x_1597_, 3, v_x_1559_);
v___x_1600_ = v___x_1597_;
goto v_reusejp_1599_;
}
else
{
lean_object* v_reuseFailAlloc_1601_; 
v_reuseFailAlloc_1601_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1601_, 0, v_x_1593_);
lean_ctor_set(v_reuseFailAlloc_1601_, 1, v_i_1594_);
lean_ctor_set(v_reuseFailAlloc_1601_, 2, v_y_1595_);
lean_ctor_set(v_reuseFailAlloc_1601_, 3, v_x_1559_);
v___x_1600_ = v_reuseFailAlloc_1601_;
goto v_reusejp_1599_;
}
v_reusejp_1599_:
{
return v___x_1600_;
}
}
}
case 5:
{
lean_object* v_x_1604_; lean_object* v_i_1605_; lean_object* v_offset_1606_; lean_object* v_y_1607_; lean_object* v_ty_1608_; lean_object* v___x_1610_; uint8_t v_isShared_1611_; uint8_t v_isSharedCheck_1615_; 
v_x_1604_ = lean_ctor_get(v_x_1558_, 0);
v_i_1605_ = lean_ctor_get(v_x_1558_, 1);
v_offset_1606_ = lean_ctor_get(v_x_1558_, 2);
v_y_1607_ = lean_ctor_get(v_x_1558_, 3);
v_ty_1608_ = lean_ctor_get(v_x_1558_, 4);
v_isSharedCheck_1615_ = !lean_is_exclusive(v_x_1558_);
if (v_isSharedCheck_1615_ == 0)
{
lean_object* v_unused_1616_; 
v_unused_1616_ = lean_ctor_get(v_x_1558_, 5);
lean_dec(v_unused_1616_);
v___x_1610_ = v_x_1558_;
v_isShared_1611_ = v_isSharedCheck_1615_;
goto v_resetjp_1609_;
}
else
{
lean_inc(v_ty_1608_);
lean_inc(v_y_1607_);
lean_inc(v_offset_1606_);
lean_inc(v_i_1605_);
lean_inc(v_x_1604_);
lean_dec(v_x_1558_);
v___x_1610_ = lean_box(0);
v_isShared_1611_ = v_isSharedCheck_1615_;
goto v_resetjp_1609_;
}
v_resetjp_1609_:
{
lean_object* v___x_1613_; 
if (v_isShared_1611_ == 0)
{
lean_ctor_set(v___x_1610_, 5, v_x_1559_);
v___x_1613_ = v___x_1610_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1614_; 
v_reuseFailAlloc_1614_ = lean_alloc_ctor(5, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1614_, 0, v_x_1604_);
lean_ctor_set(v_reuseFailAlloc_1614_, 1, v_i_1605_);
lean_ctor_set(v_reuseFailAlloc_1614_, 2, v_offset_1606_);
lean_ctor_set(v_reuseFailAlloc_1614_, 3, v_y_1607_);
lean_ctor_set(v_reuseFailAlloc_1614_, 4, v_ty_1608_);
lean_ctor_set(v_reuseFailAlloc_1614_, 5, v_x_1559_);
v___x_1613_ = v_reuseFailAlloc_1614_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
return v___x_1613_;
}
}
}
case 3:
{
lean_object* v_x_1617_; lean_object* v_cidx_1618_; lean_object* v___x_1620_; uint8_t v_isShared_1621_; uint8_t v_isSharedCheck_1625_; 
v_x_1617_ = lean_ctor_get(v_x_1558_, 0);
v_cidx_1618_ = lean_ctor_get(v_x_1558_, 1);
v_isSharedCheck_1625_ = !lean_is_exclusive(v_x_1558_);
if (v_isSharedCheck_1625_ == 0)
{
lean_object* v_unused_1626_; 
v_unused_1626_ = lean_ctor_get(v_x_1558_, 2);
lean_dec(v_unused_1626_);
v___x_1620_ = v_x_1558_;
v_isShared_1621_ = v_isSharedCheck_1625_;
goto v_resetjp_1619_;
}
else
{
lean_inc(v_cidx_1618_);
lean_inc(v_x_1617_);
lean_dec(v_x_1558_);
v___x_1620_ = lean_box(0);
v_isShared_1621_ = v_isSharedCheck_1625_;
goto v_resetjp_1619_;
}
v_resetjp_1619_:
{
lean_object* v___x_1623_; 
if (v_isShared_1621_ == 0)
{
lean_ctor_set(v___x_1620_, 2, v_x_1559_);
v___x_1623_ = v___x_1620_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1624_; 
v_reuseFailAlloc_1624_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1624_, 0, v_x_1617_);
lean_ctor_set(v_reuseFailAlloc_1624_, 1, v_cidx_1618_);
lean_ctor_set(v_reuseFailAlloc_1624_, 2, v_x_1559_);
v___x_1623_ = v_reuseFailAlloc_1624_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
return v___x_1623_;
}
}
}
case 6:
{
lean_object* v_x_1627_; lean_object* v_n_1628_; uint8_t v_c_1629_; uint8_t v_persistent_1630_; lean_object* v___x_1632_; uint8_t v_isShared_1633_; uint8_t v_isSharedCheck_1637_; 
v_x_1627_ = lean_ctor_get(v_x_1558_, 0);
v_n_1628_ = lean_ctor_get(v_x_1558_, 1);
v_c_1629_ = lean_ctor_get_uint8(v_x_1558_, sizeof(void*)*3);
v_persistent_1630_ = lean_ctor_get_uint8(v_x_1558_, sizeof(void*)*3 + 1);
v_isSharedCheck_1637_ = !lean_is_exclusive(v_x_1558_);
if (v_isSharedCheck_1637_ == 0)
{
lean_object* v_unused_1638_; 
v_unused_1638_ = lean_ctor_get(v_x_1558_, 2);
lean_dec(v_unused_1638_);
v___x_1632_ = v_x_1558_;
v_isShared_1633_ = v_isSharedCheck_1637_;
goto v_resetjp_1631_;
}
else
{
lean_inc(v_n_1628_);
lean_inc(v_x_1627_);
lean_dec(v_x_1558_);
v___x_1632_ = lean_box(0);
v_isShared_1633_ = v_isSharedCheck_1637_;
goto v_resetjp_1631_;
}
v_resetjp_1631_:
{
lean_object* v___x_1635_; 
if (v_isShared_1633_ == 0)
{
lean_ctor_set(v___x_1632_, 2, v_x_1559_);
v___x_1635_ = v___x_1632_;
goto v_reusejp_1634_;
}
else
{
lean_object* v_reuseFailAlloc_1636_; 
v_reuseFailAlloc_1636_ = lean_alloc_ctor(6, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1636_, 0, v_x_1627_);
lean_ctor_set(v_reuseFailAlloc_1636_, 1, v_n_1628_);
lean_ctor_set(v_reuseFailAlloc_1636_, 2, v_x_1559_);
lean_ctor_set_uint8(v_reuseFailAlloc_1636_, sizeof(void*)*3, v_c_1629_);
lean_ctor_set_uint8(v_reuseFailAlloc_1636_, sizeof(void*)*3 + 1, v_persistent_1630_);
v___x_1635_ = v_reuseFailAlloc_1636_;
goto v_reusejp_1634_;
}
v_reusejp_1634_:
{
return v___x_1635_;
}
}
}
case 7:
{
lean_object* v_x_1639_; lean_object* v_n_1640_; uint8_t v_c_1641_; uint8_t v_persistent_1642_; lean_object* v___x_1644_; uint8_t v_isShared_1645_; uint8_t v_isSharedCheck_1649_; 
v_x_1639_ = lean_ctor_get(v_x_1558_, 0);
v_n_1640_ = lean_ctor_get(v_x_1558_, 1);
v_c_1641_ = lean_ctor_get_uint8(v_x_1558_, sizeof(void*)*3);
v_persistent_1642_ = lean_ctor_get_uint8(v_x_1558_, sizeof(void*)*3 + 1);
v_isSharedCheck_1649_ = !lean_is_exclusive(v_x_1558_);
if (v_isSharedCheck_1649_ == 0)
{
lean_object* v_unused_1650_; 
v_unused_1650_ = lean_ctor_get(v_x_1558_, 2);
lean_dec(v_unused_1650_);
v___x_1644_ = v_x_1558_;
v_isShared_1645_ = v_isSharedCheck_1649_;
goto v_resetjp_1643_;
}
else
{
lean_inc(v_n_1640_);
lean_inc(v_x_1639_);
lean_dec(v_x_1558_);
v___x_1644_ = lean_box(0);
v_isShared_1645_ = v_isSharedCheck_1649_;
goto v_resetjp_1643_;
}
v_resetjp_1643_:
{
lean_object* v___x_1647_; 
if (v_isShared_1645_ == 0)
{
lean_ctor_set(v___x_1644_, 2, v_x_1559_);
v___x_1647_ = v___x_1644_;
goto v_reusejp_1646_;
}
else
{
lean_object* v_reuseFailAlloc_1648_; 
v_reuseFailAlloc_1648_ = lean_alloc_ctor(7, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1648_, 0, v_x_1639_);
lean_ctor_set(v_reuseFailAlloc_1648_, 1, v_n_1640_);
lean_ctor_set(v_reuseFailAlloc_1648_, 2, v_x_1559_);
lean_ctor_set_uint8(v_reuseFailAlloc_1648_, sizeof(void*)*3, v_c_1641_);
lean_ctor_set_uint8(v_reuseFailAlloc_1648_, sizeof(void*)*3 + 1, v_persistent_1642_);
v___x_1647_ = v_reuseFailAlloc_1648_;
goto v_reusejp_1646_;
}
v_reusejp_1646_:
{
return v___x_1647_;
}
}
}
case 8:
{
lean_object* v_x_1651_; lean_object* v___x_1653_; uint8_t v_isShared_1654_; uint8_t v_isSharedCheck_1658_; 
v_x_1651_ = lean_ctor_get(v_x_1558_, 0);
v_isSharedCheck_1658_ = !lean_is_exclusive(v_x_1558_);
if (v_isSharedCheck_1658_ == 0)
{
lean_object* v_unused_1659_; 
v_unused_1659_ = lean_ctor_get(v_x_1558_, 1);
lean_dec(v_unused_1659_);
v___x_1653_ = v_x_1558_;
v_isShared_1654_ = v_isSharedCheck_1658_;
goto v_resetjp_1652_;
}
else
{
lean_inc(v_x_1651_);
lean_dec(v_x_1558_);
v___x_1653_ = lean_box(0);
v_isShared_1654_ = v_isSharedCheck_1658_;
goto v_resetjp_1652_;
}
v_resetjp_1652_:
{
lean_object* v___x_1656_; 
if (v_isShared_1654_ == 0)
{
lean_ctor_set(v___x_1653_, 1, v_x_1559_);
v___x_1656_ = v___x_1653_;
goto v_reusejp_1655_;
}
else
{
lean_object* v_reuseFailAlloc_1657_; 
v_reuseFailAlloc_1657_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1657_, 0, v_x_1651_);
lean_ctor_set(v_reuseFailAlloc_1657_, 1, v_x_1559_);
v___x_1656_ = v_reuseFailAlloc_1657_;
goto v_reusejp_1655_;
}
v_reusejp_1655_:
{
return v___x_1656_;
}
}
}
default: 
{
lean_dec(v_x_1559_);
return v_x_1558_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_resetBody(lean_object* v_b_1660_){
_start:
{
lean_object* v___x_1661_; lean_object* v___x_1662_; 
v___x_1661_ = lean_box(12);
v___x_1662_ = l_Lean_IR_FnBody_setBody(v_b_1660_, v___x_1661_);
return v___x_1662_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_split(lean_object* v_b_1663_){
_start:
{
lean_object* v___y_1665_; 
switch(lean_obj_tag(v_b_1663_))
{
case 0:
{
lean_object* v_b_1669_; 
v_b_1669_ = lean_ctor_get(v_b_1663_, 3);
lean_inc(v_b_1669_);
v___y_1665_ = v_b_1669_;
goto v___jp_1664_;
}
case 1:
{
lean_object* v_b_1670_; 
v_b_1670_ = lean_ctor_get(v_b_1663_, 3);
lean_inc(v_b_1670_);
v___y_1665_ = v_b_1670_;
goto v___jp_1664_;
}
case 2:
{
lean_object* v_b_1671_; 
v_b_1671_ = lean_ctor_get(v_b_1663_, 3);
lean_inc(v_b_1671_);
v___y_1665_ = v_b_1671_;
goto v___jp_1664_;
}
case 4:
{
lean_object* v_b_1672_; 
v_b_1672_ = lean_ctor_get(v_b_1663_, 3);
lean_inc(v_b_1672_);
v___y_1665_ = v_b_1672_;
goto v___jp_1664_;
}
case 5:
{
lean_object* v_b_1673_; 
v_b_1673_ = lean_ctor_get(v_b_1663_, 5);
lean_inc(v_b_1673_);
v___y_1665_ = v_b_1673_;
goto v___jp_1664_;
}
case 3:
{
lean_object* v_b_1674_; 
v_b_1674_ = lean_ctor_get(v_b_1663_, 2);
lean_inc(v_b_1674_);
v___y_1665_ = v_b_1674_;
goto v___jp_1664_;
}
case 6:
{
lean_object* v_b_1675_; 
v_b_1675_ = lean_ctor_get(v_b_1663_, 2);
lean_inc(v_b_1675_);
v___y_1665_ = v_b_1675_;
goto v___jp_1664_;
}
case 7:
{
lean_object* v_b_1676_; 
v_b_1676_ = lean_ctor_get(v_b_1663_, 2);
lean_inc(v_b_1676_);
v___y_1665_ = v_b_1676_;
goto v___jp_1664_;
}
case 8:
{
lean_object* v_b_1677_; 
v_b_1677_ = lean_ctor_get(v_b_1663_, 1);
lean_inc(v_b_1677_);
v___y_1665_ = v_b_1677_;
goto v___jp_1664_;
}
default: 
{
lean_inc(v_b_1663_);
v___y_1665_ = v_b_1663_;
goto v___jp_1664_;
}
}
v___jp_1664_:
{
lean_object* v___x_1666_; lean_object* v_c_1667_; lean_object* v___x_1668_; 
v___x_1666_ = lean_box(12);
v_c_1667_ = l_Lean_IR_FnBody_setBody(v_b_1663_, v___x_1666_);
v___x_1668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1668_, 0, v_c_1667_);
lean_ctor_set(v___x_1668_, 1, v___y_1665_);
return v___x_1668_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_body(lean_object* v_x_1678_){
_start:
{
if (lean_obj_tag(v_x_1678_) == 0)
{
lean_object* v_b_1679_; 
v_b_1679_ = lean_ctor_get(v_x_1678_, 1);
lean_inc(v_b_1679_);
return v_b_1679_;
}
else
{
lean_object* v_b_1680_; 
v_b_1680_ = lean_ctor_get(v_x_1678_, 0);
lean_inc(v_b_1680_);
return v_b_1680_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_body___boxed(lean_object* v_x_1681_){
_start:
{
lean_object* v_res_1682_; 
v_res_1682_ = l_Lean_IR_Alt_body(v_x_1681_);
lean_dec_ref(v_x_1681_);
return v_res_1682_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_setBody(lean_object* v_x_1683_, lean_object* v_x_1684_){
_start:
{
if (lean_obj_tag(v_x_1683_) == 0)
{
lean_object* v_info_1685_; lean_object* v___x_1687_; uint8_t v_isShared_1688_; uint8_t v_isSharedCheck_1692_; 
v_info_1685_ = lean_ctor_get(v_x_1683_, 0);
v_isSharedCheck_1692_ = !lean_is_exclusive(v_x_1683_);
if (v_isSharedCheck_1692_ == 0)
{
lean_object* v_unused_1693_; 
v_unused_1693_ = lean_ctor_get(v_x_1683_, 1);
lean_dec(v_unused_1693_);
v___x_1687_ = v_x_1683_;
v_isShared_1688_ = v_isSharedCheck_1692_;
goto v_resetjp_1686_;
}
else
{
lean_inc(v_info_1685_);
lean_dec(v_x_1683_);
v___x_1687_ = lean_box(0);
v_isShared_1688_ = v_isSharedCheck_1692_;
goto v_resetjp_1686_;
}
v_resetjp_1686_:
{
lean_object* v___x_1690_; 
if (v_isShared_1688_ == 0)
{
lean_ctor_set(v___x_1687_, 1, v_x_1684_);
v___x_1690_ = v___x_1687_;
goto v_reusejp_1689_;
}
else
{
lean_object* v_reuseFailAlloc_1691_; 
v_reuseFailAlloc_1691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1691_, 0, v_info_1685_);
lean_ctor_set(v_reuseFailAlloc_1691_, 1, v_x_1684_);
v___x_1690_ = v_reuseFailAlloc_1691_;
goto v_reusejp_1689_;
}
v_reusejp_1689_:
{
return v___x_1690_;
}
}
}
else
{
lean_object* v___x_1695_; uint8_t v_isShared_1696_; uint8_t v_isSharedCheck_1700_; 
v_isSharedCheck_1700_ = !lean_is_exclusive(v_x_1683_);
if (v_isSharedCheck_1700_ == 0)
{
lean_object* v_unused_1701_; 
v_unused_1701_ = lean_ctor_get(v_x_1683_, 0);
lean_dec(v_unused_1701_);
v___x_1695_ = v_x_1683_;
v_isShared_1696_ = v_isSharedCheck_1700_;
goto v_resetjp_1694_;
}
else
{
lean_dec(v_x_1683_);
v___x_1695_ = lean_box(0);
v_isShared_1696_ = v_isSharedCheck_1700_;
goto v_resetjp_1694_;
}
v_resetjp_1694_:
{
lean_object* v___x_1698_; 
if (v_isShared_1696_ == 0)
{
lean_ctor_set(v___x_1695_, 0, v_x_1684_);
v___x_1698_ = v___x_1695_;
goto v_reusejp_1697_;
}
else
{
lean_object* v_reuseFailAlloc_1699_; 
v_reuseFailAlloc_1699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1699_, 0, v_x_1684_);
v___x_1698_ = v_reuseFailAlloc_1699_;
goto v_reusejp_1697_;
}
v_reusejp_1697_:
{
return v___x_1698_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBody(lean_object* v_f_1702_, lean_object* v_x_1703_){
_start:
{
if (lean_obj_tag(v_x_1703_) == 0)
{
lean_object* v_info_1704_; lean_object* v_b_1705_; lean_object* v___x_1707_; uint8_t v_isShared_1708_; uint8_t v_isSharedCheck_1713_; 
v_info_1704_ = lean_ctor_get(v_x_1703_, 0);
v_b_1705_ = lean_ctor_get(v_x_1703_, 1);
v_isSharedCheck_1713_ = !lean_is_exclusive(v_x_1703_);
if (v_isSharedCheck_1713_ == 0)
{
v___x_1707_ = v_x_1703_;
v_isShared_1708_ = v_isSharedCheck_1713_;
goto v_resetjp_1706_;
}
else
{
lean_inc(v_b_1705_);
lean_inc(v_info_1704_);
lean_dec(v_x_1703_);
v___x_1707_ = lean_box(0);
v_isShared_1708_ = v_isSharedCheck_1713_;
goto v_resetjp_1706_;
}
v_resetjp_1706_:
{
lean_object* v___x_1709_; lean_object* v___x_1711_; 
v___x_1709_ = lean_apply_1(v_f_1702_, v_b_1705_);
if (v_isShared_1708_ == 0)
{
lean_ctor_set(v___x_1707_, 1, v___x_1709_);
v___x_1711_ = v___x_1707_;
goto v_reusejp_1710_;
}
else
{
lean_object* v_reuseFailAlloc_1712_; 
v_reuseFailAlloc_1712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1712_, 0, v_info_1704_);
lean_ctor_set(v_reuseFailAlloc_1712_, 1, v___x_1709_);
v___x_1711_ = v_reuseFailAlloc_1712_;
goto v_reusejp_1710_;
}
v_reusejp_1710_:
{
return v___x_1711_;
}
}
}
else
{
lean_object* v_b_1714_; lean_object* v___x_1716_; uint8_t v_isShared_1717_; uint8_t v_isSharedCheck_1722_; 
v_b_1714_ = lean_ctor_get(v_x_1703_, 0);
v_isSharedCheck_1722_ = !lean_is_exclusive(v_x_1703_);
if (v_isSharedCheck_1722_ == 0)
{
v___x_1716_ = v_x_1703_;
v_isShared_1717_ = v_isSharedCheck_1722_;
goto v_resetjp_1715_;
}
else
{
lean_inc(v_b_1714_);
lean_dec(v_x_1703_);
v___x_1716_ = lean_box(0);
v_isShared_1717_ = v_isSharedCheck_1722_;
goto v_resetjp_1715_;
}
v_resetjp_1715_:
{
lean_object* v___x_1718_; lean_object* v___x_1720_; 
v___x_1718_ = lean_apply_1(v_f_1702_, v_b_1714_);
if (v_isShared_1717_ == 0)
{
lean_ctor_set(v___x_1716_, 0, v___x_1718_);
v___x_1720_ = v___x_1716_;
goto v_reusejp_1719_;
}
else
{
lean_object* v_reuseFailAlloc_1721_; 
v_reuseFailAlloc_1721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1721_, 0, v___x_1718_);
v___x_1720_ = v_reuseFailAlloc_1721_;
goto v_reusejp_1719_;
}
v_reusejp_1719_:
{
return v___x_1720_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg___lam__0(lean_object* v_info_1723_, lean_object* v_b_1724_){
_start:
{
lean_object* v___x_1725_; 
v___x_1725_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1725_, 0, v_info_1723_);
lean_ctor_set(v___x_1725_, 1, v_b_1724_);
return v___x_1725_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg___lam__1(lean_object* v_b_1726_){
_start:
{
lean_object* v___x_1727_; 
v___x_1727_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1727_, 0, v_b_1726_);
return v___x_1727_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg(lean_object* v_inst_1729_, lean_object* v_f_1730_, lean_object* v_x_1731_){
_start:
{
lean_object* v_toApplicative_1732_; 
v_toApplicative_1732_ = lean_ctor_get(v_inst_1729_, 0);
lean_inc_ref(v_toApplicative_1732_);
lean_dec_ref(v_inst_1729_);
if (lean_obj_tag(v_x_1731_) == 0)
{
lean_object* v_toFunctor_1733_; lean_object* v_info_1734_; lean_object* v_b_1735_; lean_object* v_map_1736_; lean_object* v___f_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; 
v_toFunctor_1733_ = lean_ctor_get(v_toApplicative_1732_, 0);
lean_inc_ref(v_toFunctor_1733_);
lean_dec_ref(v_toApplicative_1732_);
v_info_1734_ = lean_ctor_get(v_x_1731_, 0);
lean_inc_ref(v_info_1734_);
v_b_1735_ = lean_ctor_get(v_x_1731_, 1);
lean_inc(v_b_1735_);
lean_dec_ref_known(v_x_1731_, 2);
v_map_1736_ = lean_ctor_get(v_toFunctor_1733_, 0);
lean_inc(v_map_1736_);
lean_dec_ref(v_toFunctor_1733_);
v___f_1737_ = lean_alloc_closure((void*)(l_Lean_IR_Alt_modifyBodyM___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1737_, 0, v_info_1734_);
v___x_1738_ = lean_apply_1(v_f_1730_, v_b_1735_);
v___x_1739_ = lean_apply_4(v_map_1736_, lean_box(0), lean_box(0), v___f_1737_, v___x_1738_);
return v___x_1739_;
}
else
{
lean_object* v_toFunctor_1740_; lean_object* v_b_1741_; lean_object* v_map_1742_; lean_object* v___f_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; 
v_toFunctor_1740_ = lean_ctor_get(v_toApplicative_1732_, 0);
lean_inc_ref(v_toFunctor_1740_);
lean_dec_ref(v_toApplicative_1732_);
v_b_1741_ = lean_ctor_get(v_x_1731_, 0);
lean_inc(v_b_1741_);
lean_dec_ref_known(v_x_1731_, 1);
v_map_1742_ = lean_ctor_get(v_toFunctor_1740_, 0);
lean_inc(v_map_1742_);
lean_dec_ref(v_toFunctor_1740_);
v___f_1743_ = ((lean_object*)(l_Lean_IR_Alt_modifyBodyM___redArg___closed__0));
v___x_1744_ = lean_apply_1(v_f_1730_, v_b_1741_);
v___x_1745_ = lean_apply_4(v_map_1742_, lean_box(0), lean_box(0), v___f_1743_, v___x_1744_);
return v___x_1745_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM(lean_object* v_m_1746_, lean_object* v_inst_1747_, lean_object* v_f_1748_, lean_object* v_x_1749_){
_start:
{
lean_object* v_toApplicative_1750_; 
v_toApplicative_1750_ = lean_ctor_get(v_inst_1747_, 0);
lean_inc_ref(v_toApplicative_1750_);
lean_dec_ref(v_inst_1747_);
if (lean_obj_tag(v_x_1749_) == 0)
{
lean_object* v_toFunctor_1751_; lean_object* v_info_1752_; lean_object* v_b_1753_; lean_object* v_map_1754_; lean_object* v___f_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; 
v_toFunctor_1751_ = lean_ctor_get(v_toApplicative_1750_, 0);
lean_inc_ref(v_toFunctor_1751_);
lean_dec_ref(v_toApplicative_1750_);
v_info_1752_ = lean_ctor_get(v_x_1749_, 0);
lean_inc_ref(v_info_1752_);
v_b_1753_ = lean_ctor_get(v_x_1749_, 1);
lean_inc(v_b_1753_);
lean_dec_ref_known(v_x_1749_, 2);
v_map_1754_ = lean_ctor_get(v_toFunctor_1751_, 0);
lean_inc(v_map_1754_);
lean_dec_ref(v_toFunctor_1751_);
v___f_1755_ = lean_alloc_closure((void*)(l_Lean_IR_Alt_modifyBodyM___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1755_, 0, v_info_1752_);
v___x_1756_ = lean_apply_1(v_f_1748_, v_b_1753_);
v___x_1757_ = lean_apply_4(v_map_1754_, lean_box(0), lean_box(0), v___f_1755_, v___x_1756_);
return v___x_1757_;
}
else
{
lean_object* v_toFunctor_1758_; lean_object* v_b_1759_; lean_object* v_map_1760_; lean_object* v___f_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; 
v_toFunctor_1758_ = lean_ctor_get(v_toApplicative_1750_, 0);
lean_inc_ref(v_toFunctor_1758_);
lean_dec_ref(v_toApplicative_1750_);
v_b_1759_ = lean_ctor_get(v_x_1749_, 0);
lean_inc(v_b_1759_);
lean_dec_ref_known(v_x_1749_, 1);
v_map_1760_ = lean_ctor_get(v_toFunctor_1758_, 0);
lean_inc(v_map_1760_);
lean_dec_ref(v_toFunctor_1758_);
v___f_1761_ = ((lean_object*)(l_Lean_IR_Alt_modifyBodyM___redArg___closed__0));
v___x_1762_ = lean_apply_1(v_f_1748_, v_b_1759_);
v___x_1763_ = lean_apply_4(v_map_1760_, lean_box(0), lean_box(0), v___f_1761_, v___x_1762_);
return v___x_1763_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Alt_isDefault(lean_object* v_x_1764_){
_start:
{
if (lean_obj_tag(v_x_1764_) == 0)
{
uint8_t v___x_1765_; 
v___x_1765_ = 0;
return v___x_1765_;
}
else
{
uint8_t v___x_1766_; 
v___x_1766_ = 1;
return v___x_1766_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_isDefault___boxed(lean_object* v_x_1767_){
_start:
{
uint8_t v_res_1768_; lean_object* v_r_1769_; 
v_res_1768_ = l_Lean_IR_Alt_isDefault(v_x_1767_);
lean_dec_ref(v_x_1767_);
v_r_1769_ = lean_box(v_res_1768_);
return v_r_1769_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_push(lean_object* v_bs_1770_, lean_object* v_b_1771_){
_start:
{
lean_object* v___x_1772_; lean_object* v_b_1773_; lean_object* v___x_1774_; 
v___x_1772_ = lean_box(12);
v_b_1773_ = l_Lean_IR_FnBody_setBody(v_b_1771_, v___x_1772_);
v___x_1774_ = lean_array_push(v_bs_1770_, v_b_1773_);
return v___x_1774_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_flattenAux(lean_object* v_b_1775_, lean_object* v_r_1776_){
_start:
{
lean_object* v___y_1778_; uint8_t v___x_1781_; 
v___x_1781_ = l_Lean_IR_FnBody_isTerminal(v_b_1775_);
if (v___x_1781_ == 0)
{
switch(lean_obj_tag(v_b_1775_))
{
case 0:
{
lean_object* v_b_1782_; 
v_b_1782_ = lean_ctor_get(v_b_1775_, 3);
lean_inc(v_b_1782_);
v___y_1778_ = v_b_1782_;
goto v___jp_1777_;
}
case 1:
{
lean_object* v_b_1783_; 
v_b_1783_ = lean_ctor_get(v_b_1775_, 3);
lean_inc(v_b_1783_);
v___y_1778_ = v_b_1783_;
goto v___jp_1777_;
}
case 2:
{
lean_object* v_b_1784_; 
v_b_1784_ = lean_ctor_get(v_b_1775_, 3);
lean_inc(v_b_1784_);
v___y_1778_ = v_b_1784_;
goto v___jp_1777_;
}
case 4:
{
lean_object* v_b_1785_; 
v_b_1785_ = lean_ctor_get(v_b_1775_, 3);
lean_inc(v_b_1785_);
v___y_1778_ = v_b_1785_;
goto v___jp_1777_;
}
case 5:
{
lean_object* v_b_1786_; 
v_b_1786_ = lean_ctor_get(v_b_1775_, 5);
lean_inc(v_b_1786_);
v___y_1778_ = v_b_1786_;
goto v___jp_1777_;
}
case 3:
{
lean_object* v_b_1787_; 
v_b_1787_ = lean_ctor_get(v_b_1775_, 2);
lean_inc(v_b_1787_);
v___y_1778_ = v_b_1787_;
goto v___jp_1777_;
}
case 6:
{
lean_object* v_b_1788_; 
v_b_1788_ = lean_ctor_get(v_b_1775_, 2);
lean_inc(v_b_1788_);
v___y_1778_ = v_b_1788_;
goto v___jp_1777_;
}
case 7:
{
lean_object* v_b_1789_; 
v_b_1789_ = lean_ctor_get(v_b_1775_, 2);
lean_inc(v_b_1789_);
v___y_1778_ = v_b_1789_;
goto v___jp_1777_;
}
case 8:
{
lean_object* v_b_1790_; 
v_b_1790_ = lean_ctor_get(v_b_1775_, 1);
lean_inc(v_b_1790_);
v___y_1778_ = v_b_1790_;
goto v___jp_1777_;
}
default: 
{
lean_inc(v_b_1775_);
v___y_1778_ = v_b_1775_;
goto v___jp_1777_;
}
}
}
else
{
lean_object* v___x_1791_; 
v___x_1791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1791_, 0, v_r_1776_);
lean_ctor_set(v___x_1791_, 1, v_b_1775_);
return v___x_1791_;
}
v___jp_1777_:
{
lean_object* v___x_1779_; 
v___x_1779_ = l_Lean_IR_push(v_r_1776_, v_b_1775_);
v_b_1775_ = v___y_1778_;
v_r_1776_ = v___x_1779_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_flatten(lean_object* v_b_1794_){
_start:
{
lean_object* v___x_1795_; lean_object* v___x_1796_; 
v___x_1795_ = ((lean_object*)(l_Lean_IR_FnBody_flatten___closed__0));
v___x_1796_ = l_Lean_IR_flattenAux(v_b_1794_, v___x_1795_);
return v___x_1796_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_reshapeAux_spec__0(lean_object* v___x_1797_, lean_object* v_msg_1798_){
_start:
{
lean_object* v___x_1799_; 
v___x_1799_ = lean_panic_fn_borrowed(v___x_1797_, v_msg_1798_);
return v___x_1799_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_reshapeAux_spec__0___boxed(lean_object* v___x_1800_, lean_object* v_msg_1801_){
_start:
{
lean_object* v_res_1802_; 
v_res_1802_ = l_panic___at___00Lean_IR_reshapeAux_spec__0(v___x_1800_, v_msg_1801_);
lean_dec_ref(v___x_1800_);
return v_res_1802_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_reshapeAux(lean_object* v_a_1807_, lean_object* v_i_1808_, lean_object* v_b_1809_){
_start:
{
lean_object* v___x_1810_; uint8_t v___x_1811_; 
v___x_1810_ = lean_unsigned_to_nat(0u);
v___x_1811_ = lean_nat_dec_eq(v_i_1808_, v___x_1810_);
if (v___x_1811_ == 0)
{
lean_object* v___x_1812_; lean_object* v_i_1813_; lean_object* v_fst_1815_; lean_object* v_snd_1816_; lean_object* v___x_1819_; lean_object* v___x_1820_; uint8_t v___x_1821_; 
v___x_1812_ = lean_unsigned_to_nat(1u);
v_i_1813_ = lean_nat_sub(v_i_1808_, v___x_1812_);
lean_dec(v_i_1808_);
v___x_1819_ = ((lean_object*)(l_Lean_IR_instInhabitedFnBody_default__1));
v___x_1820_ = lean_array_get_size(v_a_1807_);
v___x_1821_ = lean_nat_dec_lt(v_i_1813_, v___x_1820_);
if (v___x_1821_ == 0)
{
lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v_fst_1834_; lean_object* v_snd_1835_; 
v___x_1822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1822_, 0, v___x_1819_);
lean_ctor_set(v___x_1822_, 1, v_a_1807_);
v___x_1823_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__0));
v___x_1824_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__1));
v___x_1825_ = lean_unsigned_to_nat(463u);
v___x_1826_ = lean_unsigned_to_nat(4u);
v___x_1827_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__2));
v___x_1828_ = l_Nat_reprFast(v_i_1813_);
v___x_1829_ = lean_string_append(v___x_1827_, v___x_1828_);
lean_dec_ref(v___x_1828_);
v___x_1830_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__3));
v___x_1831_ = lean_string_append(v___x_1829_, v___x_1830_);
v___x_1832_ = l_mkPanicMessageWithDecl(v___x_1823_, v___x_1824_, v___x_1825_, v___x_1826_, v___x_1831_);
lean_dec_ref(v___x_1831_);
v___x_1833_ = lean_panic_fn_borrowed(v___x_1822_, v___x_1832_);
lean_dec_ref_known(v___x_1822_, 2);
v_fst_1834_ = lean_ctor_get(v___x_1833_, 0);
lean_inc(v_fst_1834_);
v_snd_1835_ = lean_ctor_get(v___x_1833_, 1);
lean_inc(v_snd_1835_);
lean_dec(v___x_1833_);
v_fst_1815_ = v_fst_1834_;
v_snd_1816_ = v_snd_1835_;
goto v___jp_1814_;
}
else
{
lean_object* v_e_1836_; lean_object* v_xs_x27_1837_; 
v_e_1836_ = lean_array_fget(v_a_1807_, v_i_1813_);
v_xs_x27_1837_ = lean_array_fset(v_a_1807_, v_i_1813_, v___x_1819_);
v_fst_1815_ = v_e_1836_;
v_snd_1816_ = v_xs_x27_1837_;
goto v___jp_1814_;
}
v___jp_1814_:
{
lean_object* v_b_1817_; 
v_b_1817_ = l_Lean_IR_FnBody_setBody(v_fst_1815_, v_b_1809_);
v_a_1807_ = v_snd_1816_;
v_i_1808_ = v_i_1813_;
v_b_1809_ = v_b_1817_;
goto _start;
}
}
else
{
lean_dec(v_i_1808_);
lean_dec_ref(v_a_1807_);
return v_b_1809_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_reshape(lean_object* v_bs_1838_, lean_object* v_term_1839_){
_start:
{
lean_object* v___x_1840_; lean_object* v___x_1841_; 
v___x_1840_ = lean_array_get_size(v_bs_1838_);
v___x_1841_ = l_Lean_IR_reshapeAux(v_bs_1838_, v___x_1840_, v_term_1839_);
return v___x_1841_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPs___lam__0(lean_object* v_f_1842_, lean_object* v_x_1843_){
_start:
{
if (lean_obj_tag(v_x_1843_) == 1)
{
lean_object* v_j_1844_; lean_object* v_xs_1845_; lean_object* v_v_1846_; lean_object* v_b_1847_; lean_object* v___x_1849_; uint8_t v_isShared_1850_; uint8_t v_isSharedCheck_1855_; 
v_j_1844_ = lean_ctor_get(v_x_1843_, 0);
v_xs_1845_ = lean_ctor_get(v_x_1843_, 1);
v_v_1846_ = lean_ctor_get(v_x_1843_, 2);
v_b_1847_ = lean_ctor_get(v_x_1843_, 3);
v_isSharedCheck_1855_ = !lean_is_exclusive(v_x_1843_);
if (v_isSharedCheck_1855_ == 0)
{
v___x_1849_ = v_x_1843_;
v_isShared_1850_ = v_isSharedCheck_1855_;
goto v_resetjp_1848_;
}
else
{
lean_inc(v_b_1847_);
lean_inc(v_v_1846_);
lean_inc(v_xs_1845_);
lean_inc(v_j_1844_);
lean_dec(v_x_1843_);
v___x_1849_ = lean_box(0);
v_isShared_1850_ = v_isSharedCheck_1855_;
goto v_resetjp_1848_;
}
v_resetjp_1848_:
{
lean_object* v___x_1851_; lean_object* v___x_1853_; 
v___x_1851_ = lean_apply_1(v_f_1842_, v_v_1846_);
if (v_isShared_1850_ == 0)
{
lean_ctor_set(v___x_1849_, 2, v___x_1851_);
v___x_1853_ = v___x_1849_;
goto v_reusejp_1852_;
}
else
{
lean_object* v_reuseFailAlloc_1854_; 
v_reuseFailAlloc_1854_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1854_, 0, v_j_1844_);
lean_ctor_set(v_reuseFailAlloc_1854_, 1, v_xs_1845_);
lean_ctor_set(v_reuseFailAlloc_1854_, 2, v___x_1851_);
lean_ctor_set(v_reuseFailAlloc_1854_, 3, v_b_1847_);
v___x_1853_ = v_reuseFailAlloc_1854_;
goto v_reusejp_1852_;
}
v_reusejp_1852_:
{
return v___x_1853_;
}
}
}
else
{
lean_dec_ref(v_f_1842_);
return v_x_1843_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPs(lean_object* v_bs_1875_, lean_object* v_f_1876_){
_start:
{
lean_object* v___f_1877_; lean_object* v___x_1878_; size_t v_sz_1879_; size_t v___x_1880_; lean_object* v___x_1881_; 
v___f_1877_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPs___lam__0), 2, 1);
lean_closure_set(v___f_1877_, 0, v_f_1876_);
v___x_1878_ = ((lean_object*)(l_Lean_IR_modifyJPs___closed__9));
v_sz_1879_ = lean_array_size(v_bs_1875_);
v___x_1880_ = ((size_t)0ULL);
v___x_1881_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1878_, v___f_1877_, v_sz_1879_, v___x_1880_, v_bs_1875_);
return v___x_1881_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg___lam__0(lean_object* v_j_1882_, lean_object* v_xs_1883_, lean_object* v_b_1884_, lean_object* v_toPure_1885_, lean_object* v_____do__lift_1886_){
_start:
{
lean_object* v___x_1887_; lean_object* v___x_1888_; 
v___x_1887_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1887_, 0, v_j_1882_);
lean_ctor_set(v___x_1887_, 1, v_xs_1883_);
lean_ctor_set(v___x_1887_, 2, v_____do__lift_1886_);
lean_ctor_set(v___x_1887_, 3, v_b_1884_);
v___x_1888_ = lean_apply_2(v_toPure_1885_, lean_box(0), v___x_1887_);
return v___x_1888_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg___lam__1(lean_object* v_toPure_1889_, lean_object* v_f_1890_, lean_object* v_toBind_1891_, lean_object* v_b_1892_){
_start:
{
if (lean_obj_tag(v_b_1892_) == 1)
{
lean_object* v_j_1893_; lean_object* v_xs_1894_; lean_object* v_v_1895_; lean_object* v_b_1896_; lean_object* v___f_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; 
v_j_1893_ = lean_ctor_get(v_b_1892_, 0);
lean_inc(v_j_1893_);
v_xs_1894_ = lean_ctor_get(v_b_1892_, 1);
lean_inc_ref(v_xs_1894_);
v_v_1895_ = lean_ctor_get(v_b_1892_, 2);
lean_inc(v_v_1895_);
v_b_1896_ = lean_ctor_get(v_b_1892_, 3);
lean_inc(v_b_1896_);
lean_dec_ref_known(v_b_1892_, 4);
v___f_1897_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPsM___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1897_, 0, v_j_1893_);
lean_closure_set(v___f_1897_, 1, v_xs_1894_);
lean_closure_set(v___f_1897_, 2, v_b_1896_);
lean_closure_set(v___f_1897_, 3, v_toPure_1889_);
v___x_1898_ = lean_apply_1(v_f_1890_, v_v_1895_);
v___x_1899_ = lean_apply_4(v_toBind_1891_, lean_box(0), lean_box(0), v___x_1898_, v___f_1897_);
return v___x_1899_;
}
else
{
lean_object* v___x_1900_; 
lean_dec(v_toBind_1891_);
lean_dec(v_f_1890_);
v___x_1900_ = lean_apply_2(v_toPure_1889_, lean_box(0), v_b_1892_);
return v___x_1900_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg(lean_object* v_inst_1901_, lean_object* v_bs_1902_, lean_object* v_f_1903_){
_start:
{
lean_object* v_toApplicative_1904_; lean_object* v_toBind_1905_; lean_object* v_toPure_1906_; lean_object* v___f_1907_; size_t v_sz_1908_; size_t v___x_1909_; lean_object* v___x_1910_; 
v_toApplicative_1904_ = lean_ctor_get(v_inst_1901_, 0);
v_toBind_1905_ = lean_ctor_get(v_inst_1901_, 1);
v_toPure_1906_ = lean_ctor_get(v_toApplicative_1904_, 1);
lean_inc(v_toBind_1905_);
lean_inc(v_toPure_1906_);
v___f_1907_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPsM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1907_, 0, v_toPure_1906_);
lean_closure_set(v___f_1907_, 1, v_f_1903_);
lean_closure_set(v___f_1907_, 2, v_toBind_1905_);
v_sz_1908_ = lean_array_size(v_bs_1902_);
v___x_1909_ = ((size_t)0ULL);
v___x_1910_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1901_, v___f_1907_, v_sz_1908_, v___x_1909_, v_bs_1902_);
return v___x_1910_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM(lean_object* v_m_1911_, lean_object* v_inst_1912_, lean_object* v_bs_1913_, lean_object* v_f_1914_){
_start:
{
lean_object* v_toApplicative_1915_; lean_object* v_toBind_1916_; lean_object* v_toPure_1917_; lean_object* v___f_1918_; size_t v_sz_1919_; size_t v___x_1920_; lean_object* v___x_1921_; 
v_toApplicative_1915_ = lean_ctor_get(v_inst_1912_, 0);
v_toBind_1916_ = lean_ctor_get(v_inst_1912_, 1);
v_toPure_1917_ = lean_ctor_get(v_toApplicative_1915_, 1);
lean_inc(v_toBind_1916_);
lean_inc(v_toPure_1917_);
v___f_1918_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPsM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1918_, 0, v_toPure_1917_);
lean_closure_set(v___f_1918_, 1, v_f_1914_);
lean_closure_set(v___f_1918_, 2, v_toBind_1916_);
v_sz_1919_ = lean_array_size(v_bs_1913_);
v___x_1920_ = ((size_t)0ULL);
v___x_1921_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1912_, v___f_1918_, v_sz_1919_, v___x_1920_, v_bs_1913_);
return v___x_1921_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorIdx___impl(lean_object* v_x_1922_){
_start:
{
lean_object* v___x_1923_; 
v___x_1923_ = lean_obj_tag_nat(v_x_1922_);
return v___x_1923_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorIdx___impl___boxed(lean_object* v_x_1924_){
_start:
{
lean_object* v_res_1925_; 
v_res_1925_ = l_Lean_IR_Decl_ctorIdx___impl(v_x_1924_);
lean_dec_ref(v_x_1924_);
return v_res_1925_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim___redArg(lean_object* v_t_1926_, lean_object* v_k_1927_){
_start:
{
if (lean_obj_tag(v_t_1926_) == 0)
{
lean_object* v_f_1928_; lean_object* v_xs_1929_; lean_object* v_type_1930_; lean_object* v_body_1931_; lean_object* v_info_1932_; lean_object* v___x_1933_; 
v_f_1928_ = lean_ctor_get(v_t_1926_, 0);
lean_inc(v_f_1928_);
v_xs_1929_ = lean_ctor_get(v_t_1926_, 1);
lean_inc_ref(v_xs_1929_);
v_type_1930_ = lean_ctor_get(v_t_1926_, 2);
lean_inc(v_type_1930_);
v_body_1931_ = lean_ctor_get(v_t_1926_, 3);
lean_inc(v_body_1931_);
v_info_1932_ = lean_ctor_get(v_t_1926_, 4);
lean_inc_ref(v_info_1932_);
lean_dec_ref_known(v_t_1926_, 5);
v___x_1933_ = lean_apply_5(v_k_1927_, v_f_1928_, v_xs_1929_, v_type_1930_, v_body_1931_, v_info_1932_);
return v___x_1933_;
}
else
{
lean_object* v_f_1934_; lean_object* v_xs_1935_; lean_object* v_type_1936_; lean_object* v_ext_1937_; lean_object* v___x_1938_; 
v_f_1934_ = lean_ctor_get(v_t_1926_, 0);
lean_inc(v_f_1934_);
v_xs_1935_ = lean_ctor_get(v_t_1926_, 1);
lean_inc_ref(v_xs_1935_);
v_type_1936_ = lean_ctor_get(v_t_1926_, 2);
lean_inc(v_type_1936_);
v_ext_1937_ = lean_ctor_get(v_t_1926_, 3);
lean_inc(v_ext_1937_);
lean_dec_ref_known(v_t_1926_, 4);
v___x_1938_ = lean_apply_4(v_k_1927_, v_f_1934_, v_xs_1935_, v_type_1936_, v_ext_1937_);
return v___x_1938_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim(lean_object* v_motive_1939_, lean_object* v_ctorIdx_1940_, lean_object* v_t_1941_, lean_object* v_h_1942_, lean_object* v_k_1943_){
_start:
{
lean_object* v___x_1944_; 
v___x_1944_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1941_, v_k_1943_);
return v___x_1944_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim___boxed(lean_object* v_motive_1945_, lean_object* v_ctorIdx_1946_, lean_object* v_t_1947_, lean_object* v_h_1948_, lean_object* v_k_1949_){
_start:
{
lean_object* v_res_1950_; 
v_res_1950_ = l_Lean_IR_Decl_ctorElim(v_motive_1945_, v_ctorIdx_1946_, v_t_1947_, v_h_1948_, v_k_1949_);
lean_dec(v_ctorIdx_1946_);
return v_res_1950_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_fdecl_elim___redArg(lean_object* v_t_1951_, lean_object* v_fdecl_1952_){
_start:
{
lean_object* v___x_1953_; 
v___x_1953_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1951_, v_fdecl_1952_);
return v___x_1953_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_fdecl_elim(lean_object* v_motive_1954_, lean_object* v_t_1955_, lean_object* v_h_1956_, lean_object* v_fdecl_1957_){
_start:
{
lean_object* v___x_1958_; 
v___x_1958_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1955_, v_fdecl_1957_);
return v___x_1958_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_extern_elim___redArg(lean_object* v_t_1959_, lean_object* v_extern_1960_){
_start:
{
lean_object* v___x_1961_; 
v___x_1961_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1959_, v_extern_1960_);
return v___x_1961_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_extern_elim(lean_object* v_motive_1962_, lean_object* v_t_1963_, lean_object* v_h_1964_, lean_object* v_extern_1965_){
_start:
{
lean_object* v___x_1966_; 
v___x_1966_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1963_, v_extern_1965_);
return v___x_1966_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_name(lean_object* v_x_1976_){
_start:
{
lean_object* v_f_1977_; 
v_f_1977_ = lean_ctor_get(v_x_1976_, 0);
lean_inc(v_f_1977_);
return v_f_1977_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_name___boxed(lean_object* v_x_1978_){
_start:
{
lean_object* v_res_1979_; 
v_res_1979_ = l_Lean_IR_Decl_name(v_x_1978_);
lean_dec_ref(v_x_1978_);
return v_res_1979_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_params(lean_object* v_x_1980_){
_start:
{
lean_object* v_xs_1981_; 
v_xs_1981_ = lean_ctor_get(v_x_1980_, 1);
lean_inc_ref(v_xs_1981_);
return v_xs_1981_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_params___boxed(lean_object* v_x_1982_){
_start:
{
lean_object* v_res_1983_; 
v_res_1983_ = l_Lean_IR_Decl_params(v_x_1982_);
lean_dec_ref(v_x_1982_);
return v_res_1983_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_resultType(lean_object* v_x_1984_){
_start:
{
lean_object* v_type_1985_; 
v_type_1985_ = lean_ctor_get(v_x_1984_, 2);
lean_inc(v_type_1985_);
return v_type_1985_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_resultType___boxed(lean_object* v_x_1986_){
_start:
{
lean_object* v_res_1987_; 
v_res_1987_ = l_Lean_IR_Decl_resultType(v_x_1986_);
lean_dec_ref(v_x_1986_);
return v_res_1987_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Decl_isExtern(lean_object* v_x_1988_){
_start:
{
if (lean_obj_tag(v_x_1988_) == 1)
{
uint8_t v___x_1989_; 
v___x_1989_ = 1;
return v___x_1989_;
}
else
{
uint8_t v___x_1990_; 
v___x_1990_ = 0;
return v___x_1990_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_isExtern___boxed(lean_object* v_x_1991_){
_start:
{
uint8_t v_res_1992_; lean_object* v_r_1993_; 
v_res_1992_ = l_Lean_IR_Decl_isExtern(v_x_1991_);
lean_dec_ref(v_x_1991_);
v_r_1993_ = lean_box(v_res_1992_);
return v_r_1993_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_getInfo(lean_object* v_x_1997_){
_start:
{
if (lean_obj_tag(v_x_1997_) == 0)
{
lean_object* v_info_1998_; 
v_info_1998_ = lean_ctor_get(v_x_1997_, 4);
lean_inc_ref(v_info_1998_);
return v_info_1998_;
}
else
{
lean_object* v___x_1999_; 
v___x_1999_ = ((lean_object*)(l_Lean_IR_Decl_getInfo___closed__0));
return v___x_1999_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_getInfo___boxed(lean_object* v_x_2000_){
_start:
{
lean_object* v_res_2001_; 
v_res_2001_ = l_Lean_IR_Decl_getInfo(v_x_2000_);
lean_dec_ref(v_x_2000_);
return v_res_2001_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_Decl_updateBody_x21_spec__0(lean_object* v_msg_2002_){
_start:
{
lean_object* v___x_2003_; lean_object* v___x_2004_; 
v___x_2003_ = ((lean_object*)(l_Lean_IR_instInhabitedDecl_default));
v___x_2004_ = lean_panic_fn_borrowed(v___x_2003_, v_msg_2002_);
return v___x_2004_;
}
}
static lean_object* _init_l_Lean_IR_Decl_updateBody_x21___closed__3(void){
_start:
{
lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; 
v___x_2008_ = ((lean_object*)(l_Lean_IR_Decl_updateBody_x21___closed__2));
v___x_2009_ = lean_unsigned_to_nat(9u);
v___x_2010_ = lean_unsigned_to_nat(385u);
v___x_2011_ = ((lean_object*)(l_Lean_IR_Decl_updateBody_x21___closed__1));
v___x_2012_ = ((lean_object*)(l_Lean_IR_Decl_updateBody_x21___closed__0));
v___x_2013_ = l_mkPanicMessageWithDecl(v___x_2012_, v___x_2011_, v___x_2010_, v___x_2009_, v___x_2008_);
return v___x_2013_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_updateBody_x21(lean_object* v_d_2014_, lean_object* v_bNew_2015_){
_start:
{
if (lean_obj_tag(v_d_2014_) == 0)
{
lean_object* v_f_2016_; lean_object* v_xs_2017_; lean_object* v_type_2018_; lean_object* v_info_2019_; lean_object* v___x_2021_; uint8_t v_isShared_2022_; uint8_t v_isSharedCheck_2026_; 
v_f_2016_ = lean_ctor_get(v_d_2014_, 0);
v_xs_2017_ = lean_ctor_get(v_d_2014_, 1);
v_type_2018_ = lean_ctor_get(v_d_2014_, 2);
v_info_2019_ = lean_ctor_get(v_d_2014_, 4);
v_isSharedCheck_2026_ = !lean_is_exclusive(v_d_2014_);
if (v_isSharedCheck_2026_ == 0)
{
lean_object* v_unused_2027_; 
v_unused_2027_ = lean_ctor_get(v_d_2014_, 3);
lean_dec(v_unused_2027_);
v___x_2021_ = v_d_2014_;
v_isShared_2022_ = v_isSharedCheck_2026_;
goto v_resetjp_2020_;
}
else
{
lean_inc(v_info_2019_);
lean_inc(v_type_2018_);
lean_inc(v_xs_2017_);
lean_inc(v_f_2016_);
lean_dec(v_d_2014_);
v___x_2021_ = lean_box(0);
v_isShared_2022_ = v_isSharedCheck_2026_;
goto v_resetjp_2020_;
}
v_resetjp_2020_:
{
lean_object* v___x_2024_; 
if (v_isShared_2022_ == 0)
{
lean_ctor_set(v___x_2021_, 3, v_bNew_2015_);
v___x_2024_ = v___x_2021_;
goto v_reusejp_2023_;
}
else
{
lean_object* v_reuseFailAlloc_2025_; 
v_reuseFailAlloc_2025_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2025_, 0, v_f_2016_);
lean_ctor_set(v_reuseFailAlloc_2025_, 1, v_xs_2017_);
lean_ctor_set(v_reuseFailAlloc_2025_, 2, v_type_2018_);
lean_ctor_set(v_reuseFailAlloc_2025_, 3, v_bNew_2015_);
lean_ctor_set(v_reuseFailAlloc_2025_, 4, v_info_2019_);
v___x_2024_ = v_reuseFailAlloc_2025_;
goto v_reusejp_2023_;
}
v_reusejp_2023_:
{
return v___x_2024_;
}
}
}
else
{
lean_object* v___x_2028_; lean_object* v___x_2029_; 
lean_dec(v_bNew_2015_);
lean_dec_ref(v_d_2014_);
v___x_2028_ = lean_obj_once(&l_Lean_IR_Decl_updateBody_x21___closed__3, &l_Lean_IR_Decl_updateBody_x21___closed__3_once, _init_l_Lean_IR_Decl_updateBody_x21___closed__3);
v___x_2029_ = l_panic___at___00Lean_IR_Decl_updateBody_x21_spec__0(v___x_2028_);
return v___x_2029_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkDummyExternDecl(lean_object* v_f_2030_, lean_object* v_xs_2031_, lean_object* v_ty_2032_){
_start:
{
lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; 
v___x_2033_ = lean_box(12);
v___x_2034_ = ((lean_object*)(l_Lean_IR_Decl_getInfo___closed__0));
v___x_2035_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2035_, 0, v_f_2030_);
lean_ctor_set(v___x_2035_, 1, v_xs_2031_);
lean_ctor_set(v___x_2035_, 2, v_ty_2032_);
lean_ctor_set(v___x_2035_, 3, v___x_2033_);
lean_ctor_set(v___x_2035_, 4, v___x_2034_);
return v___x_2035_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(lean_object* v_k_2036_, lean_object* v_v_2037_, lean_object* v_t_2038_){
_start:
{
if (lean_obj_tag(v_t_2038_) == 0)
{
lean_object* v_size_2039_; lean_object* v_k_2040_; lean_object* v_v_2041_; lean_object* v_l_2042_; lean_object* v_r_2043_; lean_object* v___x_2045_; uint8_t v_isShared_2046_; uint8_t v_isSharedCheck_2324_; 
v_size_2039_ = lean_ctor_get(v_t_2038_, 0);
v_k_2040_ = lean_ctor_get(v_t_2038_, 1);
v_v_2041_ = lean_ctor_get(v_t_2038_, 2);
v_l_2042_ = lean_ctor_get(v_t_2038_, 3);
v_r_2043_ = lean_ctor_get(v_t_2038_, 4);
v_isSharedCheck_2324_ = !lean_is_exclusive(v_t_2038_);
if (v_isSharedCheck_2324_ == 0)
{
v___x_2045_ = v_t_2038_;
v_isShared_2046_ = v_isSharedCheck_2324_;
goto v_resetjp_2044_;
}
else
{
lean_inc(v_r_2043_);
lean_inc(v_l_2042_);
lean_inc(v_v_2041_);
lean_inc(v_k_2040_);
lean_inc(v_size_2039_);
lean_dec(v_t_2038_);
v___x_2045_ = lean_box(0);
v_isShared_2046_ = v_isSharedCheck_2324_;
goto v_resetjp_2044_;
}
v_resetjp_2044_:
{
uint8_t v___x_2047_; 
v___x_2047_ = lean_nat_dec_lt(v_k_2036_, v_k_2040_);
if (v___x_2047_ == 0)
{
uint8_t v___x_2048_; 
v___x_2048_ = lean_nat_dec_eq(v_k_2036_, v_k_2040_);
if (v___x_2048_ == 0)
{
lean_object* v_impl_2049_; lean_object* v___x_2050_; 
lean_dec(v_size_2039_);
v_impl_2049_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_k_2036_, v_v_2037_, v_r_2043_);
v___x_2050_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_2042_) == 0)
{
lean_object* v_size_2051_; lean_object* v_size_2052_; lean_object* v_k_2053_; lean_object* v_v_2054_; lean_object* v_l_2055_; lean_object* v_r_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; uint8_t v___x_2059_; 
v_size_2051_ = lean_ctor_get(v_l_2042_, 0);
v_size_2052_ = lean_ctor_get(v_impl_2049_, 0);
v_k_2053_ = lean_ctor_get(v_impl_2049_, 1);
v_v_2054_ = lean_ctor_get(v_impl_2049_, 2);
v_l_2055_ = lean_ctor_get(v_impl_2049_, 3);
lean_inc(v_l_2055_);
v_r_2056_ = lean_ctor_get(v_impl_2049_, 4);
v___x_2057_ = lean_unsigned_to_nat(3u);
v___x_2058_ = lean_nat_mul(v___x_2057_, v_size_2051_);
v___x_2059_ = lean_nat_dec_lt(v___x_2058_, v_size_2052_);
lean_dec(v___x_2058_);
if (v___x_2059_ == 0)
{
lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2063_; 
lean_dec(v_l_2055_);
v___x_2060_ = lean_nat_add(v___x_2050_, v_size_2051_);
v___x_2061_ = lean_nat_add(v___x_2060_, v_size_2052_);
lean_dec(v___x_2060_);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v_impl_2049_);
lean_ctor_set(v___x_2045_, 0, v___x_2061_);
v___x_2063_ = v___x_2045_;
goto v_reusejp_2062_;
}
else
{
lean_object* v_reuseFailAlloc_2064_; 
v_reuseFailAlloc_2064_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2064_, 0, v___x_2061_);
lean_ctor_set(v_reuseFailAlloc_2064_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2064_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2064_, 3, v_l_2042_);
lean_ctor_set(v_reuseFailAlloc_2064_, 4, v_impl_2049_);
v___x_2063_ = v_reuseFailAlloc_2064_;
goto v_reusejp_2062_;
}
v_reusejp_2062_:
{
return v___x_2063_;
}
}
else
{
lean_object* v___x_2066_; uint8_t v_isShared_2067_; uint8_t v_isSharedCheck_2128_; 
lean_inc(v_r_2056_);
lean_inc(v_v_2054_);
lean_inc(v_k_2053_);
lean_inc(v_size_2052_);
v_isSharedCheck_2128_ = !lean_is_exclusive(v_impl_2049_);
if (v_isSharedCheck_2128_ == 0)
{
lean_object* v_unused_2129_; lean_object* v_unused_2130_; lean_object* v_unused_2131_; lean_object* v_unused_2132_; lean_object* v_unused_2133_; 
v_unused_2129_ = lean_ctor_get(v_impl_2049_, 4);
lean_dec(v_unused_2129_);
v_unused_2130_ = lean_ctor_get(v_impl_2049_, 3);
lean_dec(v_unused_2130_);
v_unused_2131_ = lean_ctor_get(v_impl_2049_, 2);
lean_dec(v_unused_2131_);
v_unused_2132_ = lean_ctor_get(v_impl_2049_, 1);
lean_dec(v_unused_2132_);
v_unused_2133_ = lean_ctor_get(v_impl_2049_, 0);
lean_dec(v_unused_2133_);
v___x_2066_ = v_impl_2049_;
v_isShared_2067_ = v_isSharedCheck_2128_;
goto v_resetjp_2065_;
}
else
{
lean_dec(v_impl_2049_);
v___x_2066_ = lean_box(0);
v_isShared_2067_ = v_isSharedCheck_2128_;
goto v_resetjp_2065_;
}
v_resetjp_2065_:
{
lean_object* v_size_2068_; lean_object* v_k_2069_; lean_object* v_v_2070_; lean_object* v_l_2071_; lean_object* v_r_2072_; lean_object* v_size_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; uint8_t v___x_2076_; 
v_size_2068_ = lean_ctor_get(v_l_2055_, 0);
v_k_2069_ = lean_ctor_get(v_l_2055_, 1);
v_v_2070_ = lean_ctor_get(v_l_2055_, 2);
v_l_2071_ = lean_ctor_get(v_l_2055_, 3);
v_r_2072_ = lean_ctor_get(v_l_2055_, 4);
v_size_2073_ = lean_ctor_get(v_r_2056_, 0);
v___x_2074_ = lean_unsigned_to_nat(2u);
v___x_2075_ = lean_nat_mul(v___x_2074_, v_size_2073_);
v___x_2076_ = lean_nat_dec_lt(v_size_2068_, v___x_2075_);
lean_dec(v___x_2075_);
if (v___x_2076_ == 0)
{
lean_object* v___x_2078_; uint8_t v_isShared_2079_; uint8_t v_isSharedCheck_2104_; 
lean_inc(v_r_2072_);
lean_inc(v_l_2071_);
lean_inc(v_v_2070_);
lean_inc(v_k_2069_);
v_isSharedCheck_2104_ = !lean_is_exclusive(v_l_2055_);
if (v_isSharedCheck_2104_ == 0)
{
lean_object* v_unused_2105_; lean_object* v_unused_2106_; lean_object* v_unused_2107_; lean_object* v_unused_2108_; lean_object* v_unused_2109_; 
v_unused_2105_ = lean_ctor_get(v_l_2055_, 4);
lean_dec(v_unused_2105_);
v_unused_2106_ = lean_ctor_get(v_l_2055_, 3);
lean_dec(v_unused_2106_);
v_unused_2107_ = lean_ctor_get(v_l_2055_, 2);
lean_dec(v_unused_2107_);
v_unused_2108_ = lean_ctor_get(v_l_2055_, 1);
lean_dec(v_unused_2108_);
v_unused_2109_ = lean_ctor_get(v_l_2055_, 0);
lean_dec(v_unused_2109_);
v___x_2078_ = v_l_2055_;
v_isShared_2079_ = v_isSharedCheck_2104_;
goto v_resetjp_2077_;
}
else
{
lean_dec(v_l_2055_);
v___x_2078_ = lean_box(0);
v_isShared_2079_ = v_isSharedCheck_2104_;
goto v_resetjp_2077_;
}
v_resetjp_2077_:
{
lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___y_2083_; lean_object* v___y_2084_; lean_object* v___y_2085_; lean_object* v___y_2094_; 
v___x_2080_ = lean_nat_add(v___x_2050_, v_size_2051_);
v___x_2081_ = lean_nat_add(v___x_2080_, v_size_2052_);
lean_dec(v_size_2052_);
if (lean_obj_tag(v_l_2071_) == 0)
{
lean_object* v_size_2102_; 
v_size_2102_ = lean_ctor_get(v_l_2071_, 0);
lean_inc(v_size_2102_);
v___y_2094_ = v_size_2102_;
goto v___jp_2093_;
}
else
{
lean_object* v___x_2103_; 
v___x_2103_ = lean_unsigned_to_nat(0u);
v___y_2094_ = v___x_2103_;
goto v___jp_2093_;
}
v___jp_2082_:
{
lean_object* v___x_2086_; lean_object* v___x_2088_; 
v___x_2086_ = lean_nat_add(v___y_2084_, v___y_2085_);
lean_dec(v___y_2085_);
lean_dec(v___y_2084_);
if (v_isShared_2079_ == 0)
{
lean_ctor_set(v___x_2078_, 4, v_r_2056_);
lean_ctor_set(v___x_2078_, 3, v_r_2072_);
lean_ctor_set(v___x_2078_, 2, v_v_2054_);
lean_ctor_set(v___x_2078_, 1, v_k_2053_);
lean_ctor_set(v___x_2078_, 0, v___x_2086_);
v___x_2088_ = v___x_2078_;
goto v_reusejp_2087_;
}
else
{
lean_object* v_reuseFailAlloc_2092_; 
v_reuseFailAlloc_2092_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2092_, 0, v___x_2086_);
lean_ctor_set(v_reuseFailAlloc_2092_, 1, v_k_2053_);
lean_ctor_set(v_reuseFailAlloc_2092_, 2, v_v_2054_);
lean_ctor_set(v_reuseFailAlloc_2092_, 3, v_r_2072_);
lean_ctor_set(v_reuseFailAlloc_2092_, 4, v_r_2056_);
v___x_2088_ = v_reuseFailAlloc_2092_;
goto v_reusejp_2087_;
}
v_reusejp_2087_:
{
lean_object* v___x_2090_; 
if (v_isShared_2067_ == 0)
{
lean_ctor_set(v___x_2066_, 4, v___x_2088_);
lean_ctor_set(v___x_2066_, 3, v___y_2083_);
lean_ctor_set(v___x_2066_, 2, v_v_2070_);
lean_ctor_set(v___x_2066_, 1, v_k_2069_);
lean_ctor_set(v___x_2066_, 0, v___x_2081_);
v___x_2090_ = v___x_2066_;
goto v_reusejp_2089_;
}
else
{
lean_object* v_reuseFailAlloc_2091_; 
v_reuseFailAlloc_2091_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2091_, 0, v___x_2081_);
lean_ctor_set(v_reuseFailAlloc_2091_, 1, v_k_2069_);
lean_ctor_set(v_reuseFailAlloc_2091_, 2, v_v_2070_);
lean_ctor_set(v_reuseFailAlloc_2091_, 3, v___y_2083_);
lean_ctor_set(v_reuseFailAlloc_2091_, 4, v___x_2088_);
v___x_2090_ = v_reuseFailAlloc_2091_;
goto v_reusejp_2089_;
}
v_reusejp_2089_:
{
return v___x_2090_;
}
}
}
v___jp_2093_:
{
lean_object* v___x_2095_; lean_object* v___x_2097_; 
v___x_2095_ = lean_nat_add(v___x_2080_, v___y_2094_);
lean_dec(v___y_2094_);
lean_dec(v___x_2080_);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v_l_2071_);
lean_ctor_set(v___x_2045_, 0, v___x_2095_);
v___x_2097_ = v___x_2045_;
goto v_reusejp_2096_;
}
else
{
lean_object* v_reuseFailAlloc_2101_; 
v_reuseFailAlloc_2101_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2101_, 0, v___x_2095_);
lean_ctor_set(v_reuseFailAlloc_2101_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2101_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2101_, 3, v_l_2042_);
lean_ctor_set(v_reuseFailAlloc_2101_, 4, v_l_2071_);
v___x_2097_ = v_reuseFailAlloc_2101_;
goto v_reusejp_2096_;
}
v_reusejp_2096_:
{
lean_object* v___x_2098_; 
v___x_2098_ = lean_nat_add(v___x_2050_, v_size_2073_);
if (lean_obj_tag(v_r_2072_) == 0)
{
lean_object* v_size_2099_; 
v_size_2099_ = lean_ctor_get(v_r_2072_, 0);
lean_inc(v_size_2099_);
v___y_2083_ = v___x_2097_;
v___y_2084_ = v___x_2098_;
v___y_2085_ = v_size_2099_;
goto v___jp_2082_;
}
else
{
lean_object* v___x_2100_; 
v___x_2100_ = lean_unsigned_to_nat(0u);
v___y_2083_ = v___x_2097_;
v___y_2084_ = v___x_2098_;
v___y_2085_ = v___x_2100_;
goto v___jp_2082_;
}
}
}
}
}
else
{
lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2114_; 
lean_del_object(v___x_2045_);
v___x_2110_ = lean_nat_add(v___x_2050_, v_size_2051_);
v___x_2111_ = lean_nat_add(v___x_2110_, v_size_2052_);
lean_dec(v_size_2052_);
v___x_2112_ = lean_nat_add(v___x_2110_, v_size_2068_);
lean_dec(v___x_2110_);
lean_inc_ref(v_l_2042_);
if (v_isShared_2067_ == 0)
{
lean_ctor_set(v___x_2066_, 4, v_l_2055_);
lean_ctor_set(v___x_2066_, 3, v_l_2042_);
lean_ctor_set(v___x_2066_, 2, v_v_2041_);
lean_ctor_set(v___x_2066_, 1, v_k_2040_);
lean_ctor_set(v___x_2066_, 0, v___x_2112_);
v___x_2114_ = v___x_2066_;
goto v_reusejp_2113_;
}
else
{
lean_object* v_reuseFailAlloc_2127_; 
v_reuseFailAlloc_2127_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2127_, 0, v___x_2112_);
lean_ctor_set(v_reuseFailAlloc_2127_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2127_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2127_, 3, v_l_2042_);
lean_ctor_set(v_reuseFailAlloc_2127_, 4, v_l_2055_);
v___x_2114_ = v_reuseFailAlloc_2127_;
goto v_reusejp_2113_;
}
v_reusejp_2113_:
{
lean_object* v___x_2116_; uint8_t v_isShared_2117_; uint8_t v_isSharedCheck_2121_; 
v_isSharedCheck_2121_ = !lean_is_exclusive(v_l_2042_);
if (v_isSharedCheck_2121_ == 0)
{
lean_object* v_unused_2122_; lean_object* v_unused_2123_; lean_object* v_unused_2124_; lean_object* v_unused_2125_; lean_object* v_unused_2126_; 
v_unused_2122_ = lean_ctor_get(v_l_2042_, 4);
lean_dec(v_unused_2122_);
v_unused_2123_ = lean_ctor_get(v_l_2042_, 3);
lean_dec(v_unused_2123_);
v_unused_2124_ = lean_ctor_get(v_l_2042_, 2);
lean_dec(v_unused_2124_);
v_unused_2125_ = lean_ctor_get(v_l_2042_, 1);
lean_dec(v_unused_2125_);
v_unused_2126_ = lean_ctor_get(v_l_2042_, 0);
lean_dec(v_unused_2126_);
v___x_2116_ = v_l_2042_;
v_isShared_2117_ = v_isSharedCheck_2121_;
goto v_resetjp_2115_;
}
else
{
lean_dec(v_l_2042_);
v___x_2116_ = lean_box(0);
v_isShared_2117_ = v_isSharedCheck_2121_;
goto v_resetjp_2115_;
}
v_resetjp_2115_:
{
lean_object* v___x_2119_; 
if (v_isShared_2117_ == 0)
{
lean_ctor_set(v___x_2116_, 4, v_r_2056_);
lean_ctor_set(v___x_2116_, 3, v___x_2114_);
lean_ctor_set(v___x_2116_, 2, v_v_2054_);
lean_ctor_set(v___x_2116_, 1, v_k_2053_);
lean_ctor_set(v___x_2116_, 0, v___x_2111_);
v___x_2119_ = v___x_2116_;
goto v_reusejp_2118_;
}
else
{
lean_object* v_reuseFailAlloc_2120_; 
v_reuseFailAlloc_2120_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2120_, 0, v___x_2111_);
lean_ctor_set(v_reuseFailAlloc_2120_, 1, v_k_2053_);
lean_ctor_set(v_reuseFailAlloc_2120_, 2, v_v_2054_);
lean_ctor_set(v_reuseFailAlloc_2120_, 3, v___x_2114_);
lean_ctor_set(v_reuseFailAlloc_2120_, 4, v_r_2056_);
v___x_2119_ = v_reuseFailAlloc_2120_;
goto v_reusejp_2118_;
}
v_reusejp_2118_:
{
return v___x_2119_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2134_; 
v_l_2134_ = lean_ctor_get(v_impl_2049_, 3);
lean_inc(v_l_2134_);
if (lean_obj_tag(v_l_2134_) == 0)
{
lean_object* v_r_2135_; lean_object* v_k_2136_; lean_object* v_v_2137_; lean_object* v___x_2139_; uint8_t v_isShared_2140_; uint8_t v_isSharedCheck_2160_; 
v_r_2135_ = lean_ctor_get(v_impl_2049_, 4);
v_k_2136_ = lean_ctor_get(v_impl_2049_, 1);
v_v_2137_ = lean_ctor_get(v_impl_2049_, 2);
v_isSharedCheck_2160_ = !lean_is_exclusive(v_impl_2049_);
if (v_isSharedCheck_2160_ == 0)
{
lean_object* v_unused_2161_; lean_object* v_unused_2162_; 
v_unused_2161_ = lean_ctor_get(v_impl_2049_, 3);
lean_dec(v_unused_2161_);
v_unused_2162_ = lean_ctor_get(v_impl_2049_, 0);
lean_dec(v_unused_2162_);
v___x_2139_ = v_impl_2049_;
v_isShared_2140_ = v_isSharedCheck_2160_;
goto v_resetjp_2138_;
}
else
{
lean_inc(v_r_2135_);
lean_inc(v_v_2137_);
lean_inc(v_k_2136_);
lean_dec(v_impl_2049_);
v___x_2139_ = lean_box(0);
v_isShared_2140_ = v_isSharedCheck_2160_;
goto v_resetjp_2138_;
}
v_resetjp_2138_:
{
lean_object* v_k_2141_; lean_object* v_v_2142_; lean_object* v___x_2144_; uint8_t v_isShared_2145_; uint8_t v_isSharedCheck_2156_; 
v_k_2141_ = lean_ctor_get(v_l_2134_, 1);
v_v_2142_ = lean_ctor_get(v_l_2134_, 2);
v_isSharedCheck_2156_ = !lean_is_exclusive(v_l_2134_);
if (v_isSharedCheck_2156_ == 0)
{
lean_object* v_unused_2157_; lean_object* v_unused_2158_; lean_object* v_unused_2159_; 
v_unused_2157_ = lean_ctor_get(v_l_2134_, 4);
lean_dec(v_unused_2157_);
v_unused_2158_ = lean_ctor_get(v_l_2134_, 3);
lean_dec(v_unused_2158_);
v_unused_2159_ = lean_ctor_get(v_l_2134_, 0);
lean_dec(v_unused_2159_);
v___x_2144_ = v_l_2134_;
v_isShared_2145_ = v_isSharedCheck_2156_;
goto v_resetjp_2143_;
}
else
{
lean_inc(v_v_2142_);
lean_inc(v_k_2141_);
lean_dec(v_l_2134_);
v___x_2144_ = lean_box(0);
v_isShared_2145_ = v_isSharedCheck_2156_;
goto v_resetjp_2143_;
}
v_resetjp_2143_:
{
lean_object* v___x_2146_; lean_object* v___x_2148_; 
v___x_2146_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2135_, 2);
if (v_isShared_2145_ == 0)
{
lean_ctor_set(v___x_2144_, 4, v_r_2135_);
lean_ctor_set(v___x_2144_, 3, v_r_2135_);
lean_ctor_set(v___x_2144_, 2, v_v_2041_);
lean_ctor_set(v___x_2144_, 1, v_k_2040_);
lean_ctor_set(v___x_2144_, 0, v___x_2050_);
v___x_2148_ = v___x_2144_;
goto v_reusejp_2147_;
}
else
{
lean_object* v_reuseFailAlloc_2155_; 
v_reuseFailAlloc_2155_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2155_, 0, v___x_2050_);
lean_ctor_set(v_reuseFailAlloc_2155_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2155_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2155_, 3, v_r_2135_);
lean_ctor_set(v_reuseFailAlloc_2155_, 4, v_r_2135_);
v___x_2148_ = v_reuseFailAlloc_2155_;
goto v_reusejp_2147_;
}
v_reusejp_2147_:
{
lean_object* v___x_2150_; 
lean_inc(v_r_2135_);
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 3, v_r_2135_);
lean_ctor_set(v___x_2139_, 0, v___x_2050_);
v___x_2150_ = v___x_2139_;
goto v_reusejp_2149_;
}
else
{
lean_object* v_reuseFailAlloc_2154_; 
v_reuseFailAlloc_2154_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2154_, 0, v___x_2050_);
lean_ctor_set(v_reuseFailAlloc_2154_, 1, v_k_2136_);
lean_ctor_set(v_reuseFailAlloc_2154_, 2, v_v_2137_);
lean_ctor_set(v_reuseFailAlloc_2154_, 3, v_r_2135_);
lean_ctor_set(v_reuseFailAlloc_2154_, 4, v_r_2135_);
v___x_2150_ = v_reuseFailAlloc_2154_;
goto v_reusejp_2149_;
}
v_reusejp_2149_:
{
lean_object* v___x_2152_; 
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v___x_2150_);
lean_ctor_set(v___x_2045_, 3, v___x_2148_);
lean_ctor_set(v___x_2045_, 2, v_v_2142_);
lean_ctor_set(v___x_2045_, 1, v_k_2141_);
lean_ctor_set(v___x_2045_, 0, v___x_2146_);
v___x_2152_ = v___x_2045_;
goto v_reusejp_2151_;
}
else
{
lean_object* v_reuseFailAlloc_2153_; 
v_reuseFailAlloc_2153_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2153_, 0, v___x_2146_);
lean_ctor_set(v_reuseFailAlloc_2153_, 1, v_k_2141_);
lean_ctor_set(v_reuseFailAlloc_2153_, 2, v_v_2142_);
lean_ctor_set(v_reuseFailAlloc_2153_, 3, v___x_2148_);
lean_ctor_set(v_reuseFailAlloc_2153_, 4, v___x_2150_);
v___x_2152_ = v_reuseFailAlloc_2153_;
goto v_reusejp_2151_;
}
v_reusejp_2151_:
{
return v___x_2152_;
}
}
}
}
}
}
else
{
lean_object* v_r_2163_; 
v_r_2163_ = lean_ctor_get(v_impl_2049_, 4);
lean_inc(v_r_2163_);
if (lean_obj_tag(v_r_2163_) == 0)
{
lean_object* v_k_2164_; lean_object* v_v_2165_; lean_object* v___x_2167_; uint8_t v_isShared_2168_; uint8_t v_isSharedCheck_2176_; 
v_k_2164_ = lean_ctor_get(v_impl_2049_, 1);
v_v_2165_ = lean_ctor_get(v_impl_2049_, 2);
v_isSharedCheck_2176_ = !lean_is_exclusive(v_impl_2049_);
if (v_isSharedCheck_2176_ == 0)
{
lean_object* v_unused_2177_; lean_object* v_unused_2178_; lean_object* v_unused_2179_; 
v_unused_2177_ = lean_ctor_get(v_impl_2049_, 4);
lean_dec(v_unused_2177_);
v_unused_2178_ = lean_ctor_get(v_impl_2049_, 3);
lean_dec(v_unused_2178_);
v_unused_2179_ = lean_ctor_get(v_impl_2049_, 0);
lean_dec(v_unused_2179_);
v___x_2167_ = v_impl_2049_;
v_isShared_2168_ = v_isSharedCheck_2176_;
goto v_resetjp_2166_;
}
else
{
lean_inc(v_v_2165_);
lean_inc(v_k_2164_);
lean_dec(v_impl_2049_);
v___x_2167_ = lean_box(0);
v_isShared_2168_ = v_isSharedCheck_2176_;
goto v_resetjp_2166_;
}
v_resetjp_2166_:
{
lean_object* v___x_2169_; lean_object* v___x_2171_; 
v___x_2169_ = lean_unsigned_to_nat(3u);
if (v_isShared_2168_ == 0)
{
lean_ctor_set(v___x_2167_, 4, v_l_2134_);
lean_ctor_set(v___x_2167_, 2, v_v_2041_);
lean_ctor_set(v___x_2167_, 1, v_k_2040_);
lean_ctor_set(v___x_2167_, 0, v___x_2050_);
v___x_2171_ = v___x_2167_;
goto v_reusejp_2170_;
}
else
{
lean_object* v_reuseFailAlloc_2175_; 
v_reuseFailAlloc_2175_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2175_, 0, v___x_2050_);
lean_ctor_set(v_reuseFailAlloc_2175_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2175_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2175_, 3, v_l_2134_);
lean_ctor_set(v_reuseFailAlloc_2175_, 4, v_l_2134_);
v___x_2171_ = v_reuseFailAlloc_2175_;
goto v_reusejp_2170_;
}
v_reusejp_2170_:
{
lean_object* v___x_2173_; 
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v_r_2163_);
lean_ctor_set(v___x_2045_, 3, v___x_2171_);
lean_ctor_set(v___x_2045_, 2, v_v_2165_);
lean_ctor_set(v___x_2045_, 1, v_k_2164_);
lean_ctor_set(v___x_2045_, 0, v___x_2169_);
v___x_2173_ = v___x_2045_;
goto v_reusejp_2172_;
}
else
{
lean_object* v_reuseFailAlloc_2174_; 
v_reuseFailAlloc_2174_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2174_, 0, v___x_2169_);
lean_ctor_set(v_reuseFailAlloc_2174_, 1, v_k_2164_);
lean_ctor_set(v_reuseFailAlloc_2174_, 2, v_v_2165_);
lean_ctor_set(v_reuseFailAlloc_2174_, 3, v___x_2171_);
lean_ctor_set(v_reuseFailAlloc_2174_, 4, v_r_2163_);
v___x_2173_ = v_reuseFailAlloc_2174_;
goto v_reusejp_2172_;
}
v_reusejp_2172_:
{
return v___x_2173_;
}
}
}
}
else
{
lean_object* v___x_2180_; lean_object* v___x_2182_; 
v___x_2180_ = lean_unsigned_to_nat(2u);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v_impl_2049_);
lean_ctor_set(v___x_2045_, 3, v_r_2163_);
lean_ctor_set(v___x_2045_, 0, v___x_2180_);
v___x_2182_ = v___x_2045_;
goto v_reusejp_2181_;
}
else
{
lean_object* v_reuseFailAlloc_2183_; 
v_reuseFailAlloc_2183_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2183_, 0, v___x_2180_);
lean_ctor_set(v_reuseFailAlloc_2183_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2183_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2183_, 3, v_r_2163_);
lean_ctor_set(v_reuseFailAlloc_2183_, 4, v_impl_2049_);
v___x_2182_ = v_reuseFailAlloc_2183_;
goto v_reusejp_2181_;
}
v_reusejp_2181_:
{
return v___x_2182_;
}
}
}
}
}
else
{
lean_object* v___x_2185_; 
lean_dec(v_v_2041_);
lean_dec(v_k_2040_);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 2, v_v_2037_);
lean_ctor_set(v___x_2045_, 1, v_k_2036_);
v___x_2185_ = v___x_2045_;
goto v_reusejp_2184_;
}
else
{
lean_object* v_reuseFailAlloc_2186_; 
v_reuseFailAlloc_2186_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2186_, 0, v_size_2039_);
lean_ctor_set(v_reuseFailAlloc_2186_, 1, v_k_2036_);
lean_ctor_set(v_reuseFailAlloc_2186_, 2, v_v_2037_);
lean_ctor_set(v_reuseFailAlloc_2186_, 3, v_l_2042_);
lean_ctor_set(v_reuseFailAlloc_2186_, 4, v_r_2043_);
v___x_2185_ = v_reuseFailAlloc_2186_;
goto v_reusejp_2184_;
}
v_reusejp_2184_:
{
return v___x_2185_;
}
}
}
else
{
lean_object* v_impl_2187_; lean_object* v___x_2188_; 
lean_dec(v_size_2039_);
v_impl_2187_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_k_2036_, v_v_2037_, v_l_2042_);
v___x_2188_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_2043_) == 0)
{
lean_object* v_size_2189_; lean_object* v_size_2190_; lean_object* v_k_2191_; lean_object* v_v_2192_; lean_object* v_l_2193_; lean_object* v_r_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; uint8_t v___x_2197_; 
v_size_2189_ = lean_ctor_get(v_r_2043_, 0);
v_size_2190_ = lean_ctor_get(v_impl_2187_, 0);
v_k_2191_ = lean_ctor_get(v_impl_2187_, 1);
v_v_2192_ = lean_ctor_get(v_impl_2187_, 2);
v_l_2193_ = lean_ctor_get(v_impl_2187_, 3);
v_r_2194_ = lean_ctor_get(v_impl_2187_, 4);
lean_inc(v_r_2194_);
v___x_2195_ = lean_unsigned_to_nat(3u);
v___x_2196_ = lean_nat_mul(v___x_2195_, v_size_2189_);
v___x_2197_ = lean_nat_dec_lt(v___x_2196_, v_size_2190_);
lean_dec(v___x_2196_);
if (v___x_2197_ == 0)
{
lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2201_; 
lean_dec(v_r_2194_);
v___x_2198_ = lean_nat_add(v___x_2188_, v_size_2190_);
v___x_2199_ = lean_nat_add(v___x_2198_, v_size_2189_);
lean_dec(v___x_2198_);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 3, v_impl_2187_);
lean_ctor_set(v___x_2045_, 0, v___x_2199_);
v___x_2201_ = v___x_2045_;
goto v_reusejp_2200_;
}
else
{
lean_object* v_reuseFailAlloc_2202_; 
v_reuseFailAlloc_2202_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2202_, 0, v___x_2199_);
lean_ctor_set(v_reuseFailAlloc_2202_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2202_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2202_, 3, v_impl_2187_);
lean_ctor_set(v_reuseFailAlloc_2202_, 4, v_r_2043_);
v___x_2201_ = v_reuseFailAlloc_2202_;
goto v_reusejp_2200_;
}
v_reusejp_2200_:
{
return v___x_2201_;
}
}
else
{
lean_object* v___x_2204_; uint8_t v_isShared_2205_; uint8_t v_isSharedCheck_2268_; 
lean_inc(v_l_2193_);
lean_inc(v_v_2192_);
lean_inc(v_k_2191_);
lean_inc(v_size_2190_);
v_isSharedCheck_2268_ = !lean_is_exclusive(v_impl_2187_);
if (v_isSharedCheck_2268_ == 0)
{
lean_object* v_unused_2269_; lean_object* v_unused_2270_; lean_object* v_unused_2271_; lean_object* v_unused_2272_; lean_object* v_unused_2273_; 
v_unused_2269_ = lean_ctor_get(v_impl_2187_, 4);
lean_dec(v_unused_2269_);
v_unused_2270_ = lean_ctor_get(v_impl_2187_, 3);
lean_dec(v_unused_2270_);
v_unused_2271_ = lean_ctor_get(v_impl_2187_, 2);
lean_dec(v_unused_2271_);
v_unused_2272_ = lean_ctor_get(v_impl_2187_, 1);
lean_dec(v_unused_2272_);
v_unused_2273_ = lean_ctor_get(v_impl_2187_, 0);
lean_dec(v_unused_2273_);
v___x_2204_ = v_impl_2187_;
v_isShared_2205_ = v_isSharedCheck_2268_;
goto v_resetjp_2203_;
}
else
{
lean_dec(v_impl_2187_);
v___x_2204_ = lean_box(0);
v_isShared_2205_ = v_isSharedCheck_2268_;
goto v_resetjp_2203_;
}
v_resetjp_2203_:
{
lean_object* v_size_2206_; lean_object* v_size_2207_; lean_object* v_k_2208_; lean_object* v_v_2209_; lean_object* v_l_2210_; lean_object* v_r_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; uint8_t v___x_2214_; 
v_size_2206_ = lean_ctor_get(v_l_2193_, 0);
v_size_2207_ = lean_ctor_get(v_r_2194_, 0);
v_k_2208_ = lean_ctor_get(v_r_2194_, 1);
v_v_2209_ = lean_ctor_get(v_r_2194_, 2);
v_l_2210_ = lean_ctor_get(v_r_2194_, 3);
v_r_2211_ = lean_ctor_get(v_r_2194_, 4);
v___x_2212_ = lean_unsigned_to_nat(2u);
v___x_2213_ = lean_nat_mul(v___x_2212_, v_size_2206_);
v___x_2214_ = lean_nat_dec_lt(v_size_2207_, v___x_2213_);
lean_dec(v___x_2213_);
if (v___x_2214_ == 0)
{
lean_object* v___x_2216_; uint8_t v_isShared_2217_; uint8_t v_isSharedCheck_2243_; 
lean_inc(v_r_2211_);
lean_inc(v_l_2210_);
lean_inc(v_v_2209_);
lean_inc(v_k_2208_);
v_isSharedCheck_2243_ = !lean_is_exclusive(v_r_2194_);
if (v_isSharedCheck_2243_ == 0)
{
lean_object* v_unused_2244_; lean_object* v_unused_2245_; lean_object* v_unused_2246_; lean_object* v_unused_2247_; lean_object* v_unused_2248_; 
v_unused_2244_ = lean_ctor_get(v_r_2194_, 4);
lean_dec(v_unused_2244_);
v_unused_2245_ = lean_ctor_get(v_r_2194_, 3);
lean_dec(v_unused_2245_);
v_unused_2246_ = lean_ctor_get(v_r_2194_, 2);
lean_dec(v_unused_2246_);
v_unused_2247_ = lean_ctor_get(v_r_2194_, 1);
lean_dec(v_unused_2247_);
v_unused_2248_ = lean_ctor_get(v_r_2194_, 0);
lean_dec(v_unused_2248_);
v___x_2216_ = v_r_2194_;
v_isShared_2217_ = v_isSharedCheck_2243_;
goto v_resetjp_2215_;
}
else
{
lean_dec(v_r_2194_);
v___x_2216_ = lean_box(0);
v_isShared_2217_ = v_isSharedCheck_2243_;
goto v_resetjp_2215_;
}
v_resetjp_2215_:
{
lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___y_2221_; lean_object* v___y_2222_; lean_object* v___y_2223_; lean_object* v___x_2231_; lean_object* v___y_2233_; 
v___x_2218_ = lean_nat_add(v___x_2188_, v_size_2190_);
lean_dec(v_size_2190_);
v___x_2219_ = lean_nat_add(v___x_2218_, v_size_2189_);
lean_dec(v___x_2218_);
v___x_2231_ = lean_nat_add(v___x_2188_, v_size_2206_);
if (lean_obj_tag(v_l_2210_) == 0)
{
lean_object* v_size_2241_; 
v_size_2241_ = lean_ctor_get(v_l_2210_, 0);
lean_inc(v_size_2241_);
v___y_2233_ = v_size_2241_;
goto v___jp_2232_;
}
else
{
lean_object* v___x_2242_; 
v___x_2242_ = lean_unsigned_to_nat(0u);
v___y_2233_ = v___x_2242_;
goto v___jp_2232_;
}
v___jp_2220_:
{
lean_object* v___x_2224_; lean_object* v___x_2226_; 
v___x_2224_ = lean_nat_add(v___y_2222_, v___y_2223_);
lean_dec(v___y_2223_);
lean_dec(v___y_2222_);
if (v_isShared_2217_ == 0)
{
lean_ctor_set(v___x_2216_, 4, v_r_2043_);
lean_ctor_set(v___x_2216_, 3, v_r_2211_);
lean_ctor_set(v___x_2216_, 2, v_v_2041_);
lean_ctor_set(v___x_2216_, 1, v_k_2040_);
lean_ctor_set(v___x_2216_, 0, v___x_2224_);
v___x_2226_ = v___x_2216_;
goto v_reusejp_2225_;
}
else
{
lean_object* v_reuseFailAlloc_2230_; 
v_reuseFailAlloc_2230_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2230_, 0, v___x_2224_);
lean_ctor_set(v_reuseFailAlloc_2230_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2230_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2230_, 3, v_r_2211_);
lean_ctor_set(v_reuseFailAlloc_2230_, 4, v_r_2043_);
v___x_2226_ = v_reuseFailAlloc_2230_;
goto v_reusejp_2225_;
}
v_reusejp_2225_:
{
lean_object* v___x_2228_; 
if (v_isShared_2205_ == 0)
{
lean_ctor_set(v___x_2204_, 4, v___x_2226_);
lean_ctor_set(v___x_2204_, 3, v___y_2221_);
lean_ctor_set(v___x_2204_, 2, v_v_2209_);
lean_ctor_set(v___x_2204_, 1, v_k_2208_);
lean_ctor_set(v___x_2204_, 0, v___x_2219_);
v___x_2228_ = v___x_2204_;
goto v_reusejp_2227_;
}
else
{
lean_object* v_reuseFailAlloc_2229_; 
v_reuseFailAlloc_2229_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2229_, 0, v___x_2219_);
lean_ctor_set(v_reuseFailAlloc_2229_, 1, v_k_2208_);
lean_ctor_set(v_reuseFailAlloc_2229_, 2, v_v_2209_);
lean_ctor_set(v_reuseFailAlloc_2229_, 3, v___y_2221_);
lean_ctor_set(v_reuseFailAlloc_2229_, 4, v___x_2226_);
v___x_2228_ = v_reuseFailAlloc_2229_;
goto v_reusejp_2227_;
}
v_reusejp_2227_:
{
return v___x_2228_;
}
}
}
v___jp_2232_:
{
lean_object* v___x_2234_; lean_object* v___x_2236_; 
v___x_2234_ = lean_nat_add(v___x_2231_, v___y_2233_);
lean_dec(v___y_2233_);
lean_dec(v___x_2231_);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v_l_2210_);
lean_ctor_set(v___x_2045_, 3, v_l_2193_);
lean_ctor_set(v___x_2045_, 2, v_v_2192_);
lean_ctor_set(v___x_2045_, 1, v_k_2191_);
lean_ctor_set(v___x_2045_, 0, v___x_2234_);
v___x_2236_ = v___x_2045_;
goto v_reusejp_2235_;
}
else
{
lean_object* v_reuseFailAlloc_2240_; 
v_reuseFailAlloc_2240_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2240_, 0, v___x_2234_);
lean_ctor_set(v_reuseFailAlloc_2240_, 1, v_k_2191_);
lean_ctor_set(v_reuseFailAlloc_2240_, 2, v_v_2192_);
lean_ctor_set(v_reuseFailAlloc_2240_, 3, v_l_2193_);
lean_ctor_set(v_reuseFailAlloc_2240_, 4, v_l_2210_);
v___x_2236_ = v_reuseFailAlloc_2240_;
goto v_reusejp_2235_;
}
v_reusejp_2235_:
{
lean_object* v___x_2237_; 
v___x_2237_ = lean_nat_add(v___x_2188_, v_size_2189_);
if (lean_obj_tag(v_r_2211_) == 0)
{
lean_object* v_size_2238_; 
v_size_2238_ = lean_ctor_get(v_r_2211_, 0);
lean_inc(v_size_2238_);
v___y_2221_ = v___x_2236_;
v___y_2222_ = v___x_2237_;
v___y_2223_ = v_size_2238_;
goto v___jp_2220_;
}
else
{
lean_object* v___x_2239_; 
v___x_2239_ = lean_unsigned_to_nat(0u);
v___y_2221_ = v___x_2236_;
v___y_2222_ = v___x_2237_;
v___y_2223_ = v___x_2239_;
goto v___jp_2220_;
}
}
}
}
}
else
{
lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2254_; 
lean_del_object(v___x_2045_);
v___x_2249_ = lean_nat_add(v___x_2188_, v_size_2190_);
lean_dec(v_size_2190_);
v___x_2250_ = lean_nat_add(v___x_2249_, v_size_2189_);
lean_dec(v___x_2249_);
v___x_2251_ = lean_nat_add(v___x_2188_, v_size_2189_);
v___x_2252_ = lean_nat_add(v___x_2251_, v_size_2207_);
lean_dec(v___x_2251_);
lean_inc_ref(v_r_2043_);
if (v_isShared_2205_ == 0)
{
lean_ctor_set(v___x_2204_, 4, v_r_2043_);
lean_ctor_set(v___x_2204_, 3, v_r_2194_);
lean_ctor_set(v___x_2204_, 2, v_v_2041_);
lean_ctor_set(v___x_2204_, 1, v_k_2040_);
lean_ctor_set(v___x_2204_, 0, v___x_2252_);
v___x_2254_ = v___x_2204_;
goto v_reusejp_2253_;
}
else
{
lean_object* v_reuseFailAlloc_2267_; 
v_reuseFailAlloc_2267_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2267_, 0, v___x_2252_);
lean_ctor_set(v_reuseFailAlloc_2267_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2267_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2267_, 3, v_r_2194_);
lean_ctor_set(v_reuseFailAlloc_2267_, 4, v_r_2043_);
v___x_2254_ = v_reuseFailAlloc_2267_;
goto v_reusejp_2253_;
}
v_reusejp_2253_:
{
lean_object* v___x_2256_; uint8_t v_isShared_2257_; uint8_t v_isSharedCheck_2261_; 
v_isSharedCheck_2261_ = !lean_is_exclusive(v_r_2043_);
if (v_isSharedCheck_2261_ == 0)
{
lean_object* v_unused_2262_; lean_object* v_unused_2263_; lean_object* v_unused_2264_; lean_object* v_unused_2265_; lean_object* v_unused_2266_; 
v_unused_2262_ = lean_ctor_get(v_r_2043_, 4);
lean_dec(v_unused_2262_);
v_unused_2263_ = lean_ctor_get(v_r_2043_, 3);
lean_dec(v_unused_2263_);
v_unused_2264_ = lean_ctor_get(v_r_2043_, 2);
lean_dec(v_unused_2264_);
v_unused_2265_ = lean_ctor_get(v_r_2043_, 1);
lean_dec(v_unused_2265_);
v_unused_2266_ = lean_ctor_get(v_r_2043_, 0);
lean_dec(v_unused_2266_);
v___x_2256_ = v_r_2043_;
v_isShared_2257_ = v_isSharedCheck_2261_;
goto v_resetjp_2255_;
}
else
{
lean_dec(v_r_2043_);
v___x_2256_ = lean_box(0);
v_isShared_2257_ = v_isSharedCheck_2261_;
goto v_resetjp_2255_;
}
v_resetjp_2255_:
{
lean_object* v___x_2259_; 
if (v_isShared_2257_ == 0)
{
lean_ctor_set(v___x_2256_, 4, v___x_2254_);
lean_ctor_set(v___x_2256_, 3, v_l_2193_);
lean_ctor_set(v___x_2256_, 2, v_v_2192_);
lean_ctor_set(v___x_2256_, 1, v_k_2191_);
lean_ctor_set(v___x_2256_, 0, v___x_2250_);
v___x_2259_ = v___x_2256_;
goto v_reusejp_2258_;
}
else
{
lean_object* v_reuseFailAlloc_2260_; 
v_reuseFailAlloc_2260_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2260_, 0, v___x_2250_);
lean_ctor_set(v_reuseFailAlloc_2260_, 1, v_k_2191_);
lean_ctor_set(v_reuseFailAlloc_2260_, 2, v_v_2192_);
lean_ctor_set(v_reuseFailAlloc_2260_, 3, v_l_2193_);
lean_ctor_set(v_reuseFailAlloc_2260_, 4, v___x_2254_);
v___x_2259_ = v_reuseFailAlloc_2260_;
goto v_reusejp_2258_;
}
v_reusejp_2258_:
{
return v___x_2259_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2274_; 
v_l_2274_ = lean_ctor_get(v_impl_2187_, 3);
if (lean_obj_tag(v_l_2274_) == 0)
{
lean_object* v_r_2275_; lean_object* v_k_2276_; lean_object* v_v_2277_; lean_object* v___x_2279_; uint8_t v_isShared_2280_; uint8_t v_isSharedCheck_2288_; 
lean_inc_ref(v_l_2274_);
v_r_2275_ = lean_ctor_get(v_impl_2187_, 4);
v_k_2276_ = lean_ctor_get(v_impl_2187_, 1);
v_v_2277_ = lean_ctor_get(v_impl_2187_, 2);
v_isSharedCheck_2288_ = !lean_is_exclusive(v_impl_2187_);
if (v_isSharedCheck_2288_ == 0)
{
lean_object* v_unused_2289_; lean_object* v_unused_2290_; 
v_unused_2289_ = lean_ctor_get(v_impl_2187_, 3);
lean_dec(v_unused_2289_);
v_unused_2290_ = lean_ctor_get(v_impl_2187_, 0);
lean_dec(v_unused_2290_);
v___x_2279_ = v_impl_2187_;
v_isShared_2280_ = v_isSharedCheck_2288_;
goto v_resetjp_2278_;
}
else
{
lean_inc(v_r_2275_);
lean_inc(v_v_2277_);
lean_inc(v_k_2276_);
lean_dec(v_impl_2187_);
v___x_2279_ = lean_box(0);
v_isShared_2280_ = v_isSharedCheck_2288_;
goto v_resetjp_2278_;
}
v_resetjp_2278_:
{
lean_object* v___x_2281_; lean_object* v___x_2283_; 
v___x_2281_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2275_);
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 3, v_r_2275_);
lean_ctor_set(v___x_2279_, 2, v_v_2041_);
lean_ctor_set(v___x_2279_, 1, v_k_2040_);
lean_ctor_set(v___x_2279_, 0, v___x_2188_);
v___x_2283_ = v___x_2279_;
goto v_reusejp_2282_;
}
else
{
lean_object* v_reuseFailAlloc_2287_; 
v_reuseFailAlloc_2287_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2287_, 0, v___x_2188_);
lean_ctor_set(v_reuseFailAlloc_2287_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2287_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2287_, 3, v_r_2275_);
lean_ctor_set(v_reuseFailAlloc_2287_, 4, v_r_2275_);
v___x_2283_ = v_reuseFailAlloc_2287_;
goto v_reusejp_2282_;
}
v_reusejp_2282_:
{
lean_object* v___x_2285_; 
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v___x_2283_);
lean_ctor_set(v___x_2045_, 3, v_l_2274_);
lean_ctor_set(v___x_2045_, 2, v_v_2277_);
lean_ctor_set(v___x_2045_, 1, v_k_2276_);
lean_ctor_set(v___x_2045_, 0, v___x_2281_);
v___x_2285_ = v___x_2045_;
goto v_reusejp_2284_;
}
else
{
lean_object* v_reuseFailAlloc_2286_; 
v_reuseFailAlloc_2286_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2286_, 0, v___x_2281_);
lean_ctor_set(v_reuseFailAlloc_2286_, 1, v_k_2276_);
lean_ctor_set(v_reuseFailAlloc_2286_, 2, v_v_2277_);
lean_ctor_set(v_reuseFailAlloc_2286_, 3, v_l_2274_);
lean_ctor_set(v_reuseFailAlloc_2286_, 4, v___x_2283_);
v___x_2285_ = v_reuseFailAlloc_2286_;
goto v_reusejp_2284_;
}
v_reusejp_2284_:
{
return v___x_2285_;
}
}
}
}
else
{
lean_object* v_r_2291_; 
v_r_2291_ = lean_ctor_get(v_impl_2187_, 4);
lean_inc(v_r_2291_);
if (lean_obj_tag(v_r_2291_) == 0)
{
lean_object* v_k_2292_; lean_object* v_v_2293_; lean_object* v___x_2295_; uint8_t v_isShared_2296_; uint8_t v_isSharedCheck_2316_; 
lean_inc(v_l_2274_);
v_k_2292_ = lean_ctor_get(v_impl_2187_, 1);
v_v_2293_ = lean_ctor_get(v_impl_2187_, 2);
v_isSharedCheck_2316_ = !lean_is_exclusive(v_impl_2187_);
if (v_isSharedCheck_2316_ == 0)
{
lean_object* v_unused_2317_; lean_object* v_unused_2318_; lean_object* v_unused_2319_; 
v_unused_2317_ = lean_ctor_get(v_impl_2187_, 4);
lean_dec(v_unused_2317_);
v_unused_2318_ = lean_ctor_get(v_impl_2187_, 3);
lean_dec(v_unused_2318_);
v_unused_2319_ = lean_ctor_get(v_impl_2187_, 0);
lean_dec(v_unused_2319_);
v___x_2295_ = v_impl_2187_;
v_isShared_2296_ = v_isSharedCheck_2316_;
goto v_resetjp_2294_;
}
else
{
lean_inc(v_v_2293_);
lean_inc(v_k_2292_);
lean_dec(v_impl_2187_);
v___x_2295_ = lean_box(0);
v_isShared_2296_ = v_isSharedCheck_2316_;
goto v_resetjp_2294_;
}
v_resetjp_2294_:
{
lean_object* v_k_2297_; lean_object* v_v_2298_; lean_object* v___x_2300_; uint8_t v_isShared_2301_; uint8_t v_isSharedCheck_2312_; 
v_k_2297_ = lean_ctor_get(v_r_2291_, 1);
v_v_2298_ = lean_ctor_get(v_r_2291_, 2);
v_isSharedCheck_2312_ = !lean_is_exclusive(v_r_2291_);
if (v_isSharedCheck_2312_ == 0)
{
lean_object* v_unused_2313_; lean_object* v_unused_2314_; lean_object* v_unused_2315_; 
v_unused_2313_ = lean_ctor_get(v_r_2291_, 4);
lean_dec(v_unused_2313_);
v_unused_2314_ = lean_ctor_get(v_r_2291_, 3);
lean_dec(v_unused_2314_);
v_unused_2315_ = lean_ctor_get(v_r_2291_, 0);
lean_dec(v_unused_2315_);
v___x_2300_ = v_r_2291_;
v_isShared_2301_ = v_isSharedCheck_2312_;
goto v_resetjp_2299_;
}
else
{
lean_inc(v_v_2298_);
lean_inc(v_k_2297_);
lean_dec(v_r_2291_);
v___x_2300_ = lean_box(0);
v_isShared_2301_ = v_isSharedCheck_2312_;
goto v_resetjp_2299_;
}
v_resetjp_2299_:
{
lean_object* v___x_2302_; lean_object* v___x_2304_; 
v___x_2302_ = lean_unsigned_to_nat(3u);
if (v_isShared_2301_ == 0)
{
lean_ctor_set(v___x_2300_, 4, v_l_2274_);
lean_ctor_set(v___x_2300_, 3, v_l_2274_);
lean_ctor_set(v___x_2300_, 2, v_v_2293_);
lean_ctor_set(v___x_2300_, 1, v_k_2292_);
lean_ctor_set(v___x_2300_, 0, v___x_2188_);
v___x_2304_ = v___x_2300_;
goto v_reusejp_2303_;
}
else
{
lean_object* v_reuseFailAlloc_2311_; 
v_reuseFailAlloc_2311_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2311_, 0, v___x_2188_);
lean_ctor_set(v_reuseFailAlloc_2311_, 1, v_k_2292_);
lean_ctor_set(v_reuseFailAlloc_2311_, 2, v_v_2293_);
lean_ctor_set(v_reuseFailAlloc_2311_, 3, v_l_2274_);
lean_ctor_set(v_reuseFailAlloc_2311_, 4, v_l_2274_);
v___x_2304_ = v_reuseFailAlloc_2311_;
goto v_reusejp_2303_;
}
v_reusejp_2303_:
{
lean_object* v___x_2306_; 
if (v_isShared_2296_ == 0)
{
lean_ctor_set(v___x_2295_, 4, v_l_2274_);
lean_ctor_set(v___x_2295_, 2, v_v_2041_);
lean_ctor_set(v___x_2295_, 1, v_k_2040_);
lean_ctor_set(v___x_2295_, 0, v___x_2188_);
v___x_2306_ = v___x_2295_;
goto v_reusejp_2305_;
}
else
{
lean_object* v_reuseFailAlloc_2310_; 
v_reuseFailAlloc_2310_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2310_, 0, v___x_2188_);
lean_ctor_set(v_reuseFailAlloc_2310_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2310_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2310_, 3, v_l_2274_);
lean_ctor_set(v_reuseFailAlloc_2310_, 4, v_l_2274_);
v___x_2306_ = v_reuseFailAlloc_2310_;
goto v_reusejp_2305_;
}
v_reusejp_2305_:
{
lean_object* v___x_2308_; 
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v___x_2306_);
lean_ctor_set(v___x_2045_, 3, v___x_2304_);
lean_ctor_set(v___x_2045_, 2, v_v_2298_);
lean_ctor_set(v___x_2045_, 1, v_k_2297_);
lean_ctor_set(v___x_2045_, 0, v___x_2302_);
v___x_2308_ = v___x_2045_;
goto v_reusejp_2307_;
}
else
{
lean_object* v_reuseFailAlloc_2309_; 
v_reuseFailAlloc_2309_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2309_, 0, v___x_2302_);
lean_ctor_set(v_reuseFailAlloc_2309_, 1, v_k_2297_);
lean_ctor_set(v_reuseFailAlloc_2309_, 2, v_v_2298_);
lean_ctor_set(v_reuseFailAlloc_2309_, 3, v___x_2304_);
lean_ctor_set(v_reuseFailAlloc_2309_, 4, v___x_2306_);
v___x_2308_ = v_reuseFailAlloc_2309_;
goto v_reusejp_2307_;
}
v_reusejp_2307_:
{
return v___x_2308_;
}
}
}
}
}
}
else
{
lean_object* v___x_2320_; lean_object* v___x_2322_; 
v___x_2320_ = lean_unsigned_to_nat(2u);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v_r_2291_);
lean_ctor_set(v___x_2045_, 3, v_impl_2187_);
lean_ctor_set(v___x_2045_, 0, v___x_2320_);
v___x_2322_ = v___x_2045_;
goto v_reusejp_2321_;
}
else
{
lean_object* v_reuseFailAlloc_2323_; 
v_reuseFailAlloc_2323_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2323_, 0, v___x_2320_);
lean_ctor_set(v_reuseFailAlloc_2323_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2323_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2323_, 3, v_impl_2187_);
lean_ctor_set(v_reuseFailAlloc_2323_, 4, v_r_2291_);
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
}
else
{
lean_object* v___x_2325_; lean_object* v___x_2326_; 
v___x_2325_ = lean_unsigned_to_nat(1u);
v___x_2326_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2326_, 0, v___x_2325_);
lean_ctor_set(v___x_2326_, 1, v_k_2036_);
lean_ctor_set(v___x_2326_, 2, v_v_2037_);
lean_ctor_set(v___x_2326_, 3, v_t_2038_);
lean_ctor_set(v___x_2326_, 4, v_t_2038_);
return v___x_2326_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(lean_object* v_k_2327_, lean_object* v_t_2328_){
_start:
{
if (lean_obj_tag(v_t_2328_) == 0)
{
lean_object* v_k_2329_; lean_object* v_l_2330_; lean_object* v_r_2331_; uint8_t v___x_2332_; 
v_k_2329_ = lean_ctor_get(v_t_2328_, 1);
v_l_2330_ = lean_ctor_get(v_t_2328_, 3);
v_r_2331_ = lean_ctor_get(v_t_2328_, 4);
v___x_2332_ = lean_nat_dec_lt(v_k_2327_, v_k_2329_);
if (v___x_2332_ == 0)
{
uint8_t v___x_2333_; 
v___x_2333_ = lean_nat_dec_eq(v_k_2327_, v_k_2329_);
if (v___x_2333_ == 0)
{
v_t_2328_ = v_r_2331_;
goto _start;
}
else
{
return v___x_2333_;
}
}
else
{
v_t_2328_ = v_l_2330_;
goto _start;
}
}
else
{
uint8_t v___x_2336_; 
v___x_2336_ = 0;
return v___x_2336_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg___boxed(lean_object* v_k_2337_, lean_object* v_t_2338_){
_start:
{
uint8_t v_res_2339_; lean_object* v_r_2340_; 
v_res_2339_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_k_2337_, v_t_2338_);
lean_dec(v_t_2338_);
lean_dec(v_k_2337_);
v_r_2340_ = lean_box(v_res_2339_);
return v_r_2340_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkIndexSet(lean_object* v_idx_2341_){
_start:
{
lean_object* v___x_2342_; uint8_t v___x_2343_; 
v___x_2342_ = lean_box(1);
v___x_2343_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_idx_2341_, v___x_2342_);
if (v___x_2343_ == 0)
{
lean_object* v___x_2344_; lean_object* v___x_2345_; 
v___x_2344_ = lean_box(0);
v___x_2345_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_idx_2341_, v___x_2344_, v___x_2342_);
return v___x_2345_;
}
else
{
lean_dec(v_idx_2341_);
return v___x_2342_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0(lean_object* v_00_u03b2_2346_, lean_object* v_k_2347_, lean_object* v_t_2348_){
_start:
{
uint8_t v___x_2349_; 
v___x_2349_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_k_2347_, v_t_2348_);
return v___x_2349_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___boxed(lean_object* v_00_u03b2_2350_, lean_object* v_k_2351_, lean_object* v_t_2352_){
_start:
{
uint8_t v_res_2353_; lean_object* v_r_2354_; 
v_res_2353_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0(v_00_u03b2_2350_, v_k_2351_, v_t_2352_);
lean_dec(v_t_2352_);
lean_dec(v_k_2351_);
v_r_2354_ = lean_box(v_res_2353_);
return v_r_2354_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1(lean_object* v_00_u03b2_2355_, lean_object* v_k_2356_, lean_object* v_v_2357_, lean_object* v_t_2358_, lean_object* v_hl_2359_){
_start:
{
lean_object* v___x_2360_; 
v___x_2360_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_k_2356_, v_v_2357_, v_t_2358_);
return v___x_2360_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorIdx___impl(lean_object* v_x_2361_){
_start:
{
lean_object* v___x_2362_; 
v___x_2362_ = lean_obj_tag_nat(v_x_2361_);
return v___x_2362_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorIdx___impl___boxed(lean_object* v_x_2363_){
_start:
{
lean_object* v_res_2364_; 
v_res_2364_ = l_Lean_IR_LocalContextEntry_ctorIdx___impl(v_x_2363_);
lean_dec_ref(v_x_2363_);
return v_res_2364_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim___redArg(lean_object* v_t_2365_, lean_object* v_k_2366_){
_start:
{
if (lean_obj_tag(v_t_2365_) == 0)
{
lean_object* v_a_2367_; lean_object* v___x_2368_; 
v_a_2367_ = lean_ctor_get(v_t_2365_, 0);
lean_inc(v_a_2367_);
lean_dec_ref_known(v_t_2365_, 1);
v___x_2368_ = lean_apply_1(v_k_2366_, v_a_2367_);
return v___x_2368_;
}
else
{
lean_object* v_a_2369_; lean_object* v_a_2370_; lean_object* v___x_2371_; 
v_a_2369_ = lean_ctor_get(v_t_2365_, 0);
lean_inc(v_a_2369_);
v_a_2370_ = lean_ctor_get(v_t_2365_, 1);
lean_inc_ref(v_a_2370_);
lean_dec_ref_known(v_t_2365_, 2);
v___x_2371_ = lean_apply_2(v_k_2366_, v_a_2369_, v_a_2370_);
return v___x_2371_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim(lean_object* v_motive_2372_, lean_object* v_ctorIdx_2373_, lean_object* v_t_2374_, lean_object* v_h_2375_, lean_object* v_k_2376_){
_start:
{
lean_object* v___x_2377_; 
v___x_2377_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2374_, v_k_2376_);
return v___x_2377_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim___boxed(lean_object* v_motive_2378_, lean_object* v_ctorIdx_2379_, lean_object* v_t_2380_, lean_object* v_h_2381_, lean_object* v_k_2382_){
_start:
{
lean_object* v_res_2383_; 
v_res_2383_ = l_Lean_IR_LocalContextEntry_ctorElim(v_motive_2378_, v_ctorIdx_2379_, v_t_2380_, v_h_2381_, v_k_2382_);
lean_dec(v_ctorIdx_2379_);
return v_res_2383_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_param_elim___redArg(lean_object* v_t_2384_, lean_object* v_param_2385_){
_start:
{
lean_object* v___x_2386_; 
v___x_2386_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2384_, v_param_2385_);
return v___x_2386_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_param_elim(lean_object* v_motive_2387_, lean_object* v_t_2388_, lean_object* v_h_2389_, lean_object* v_param_2390_){
_start:
{
lean_object* v___x_2391_; 
v___x_2391_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2388_, v_param_2390_);
return v___x_2391_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_localVar_elim___redArg(lean_object* v_t_2392_, lean_object* v_localVar_2393_){
_start:
{
lean_object* v___x_2394_; 
v___x_2394_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2392_, v_localVar_2393_);
return v___x_2394_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_localVar_elim(lean_object* v_motive_2395_, lean_object* v_t_2396_, lean_object* v_h_2397_, lean_object* v_localVar_2398_){
_start:
{
lean_object* v___x_2399_; 
v___x_2399_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2396_, v_localVar_2398_);
return v___x_2399_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addLocal(lean_object* v_ctx_2400_, lean_object* v_x_2401_, lean_object* v_t_2402_, lean_object* v_v_2403_){
_start:
{
lean_object* v_vars_2404_; lean_object* v_jps_2405_; lean_object* v___x_2407_; uint8_t v_isShared_2408_; uint8_t v_isSharedCheck_2414_; 
v_vars_2404_ = lean_ctor_get(v_ctx_2400_, 0);
v_jps_2405_ = lean_ctor_get(v_ctx_2400_, 1);
v_isSharedCheck_2414_ = !lean_is_exclusive(v_ctx_2400_);
if (v_isSharedCheck_2414_ == 0)
{
v___x_2407_ = v_ctx_2400_;
v_isShared_2408_ = v_isSharedCheck_2414_;
goto v_resetjp_2406_;
}
else
{
lean_inc(v_jps_2405_);
lean_inc(v_vars_2404_);
lean_dec(v_ctx_2400_);
v___x_2407_ = lean_box(0);
v_isShared_2408_ = v_isSharedCheck_2414_;
goto v_resetjp_2406_;
}
v_resetjp_2406_:
{
lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2412_; 
v___x_2409_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2409_, 0, v_t_2402_);
lean_ctor_set(v___x_2409_, 1, v_v_2403_);
v___x_2410_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_x_2401_, v___x_2409_, v_vars_2404_);
if (v_isShared_2408_ == 0)
{
lean_ctor_set(v___x_2407_, 0, v___x_2410_);
v___x_2412_ = v___x_2407_;
goto v_reusejp_2411_;
}
else
{
lean_object* v_reuseFailAlloc_2413_; 
v_reuseFailAlloc_2413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2413_, 0, v___x_2410_);
lean_ctor_set(v_reuseFailAlloc_2413_, 1, v_jps_2405_);
v___x_2412_ = v_reuseFailAlloc_2413_;
goto v_reusejp_2411_;
}
v_reusejp_2411_:
{
return v___x_2412_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addJP(lean_object* v_ctx_2415_, lean_object* v_j_2416_, lean_object* v_xs_2417_, lean_object* v_b_2418_){
_start:
{
lean_object* v_vars_2419_; lean_object* v_jps_2420_; lean_object* v___x_2422_; uint8_t v_isShared_2423_; uint8_t v_isSharedCheck_2429_; 
v_vars_2419_ = lean_ctor_get(v_ctx_2415_, 0);
v_jps_2420_ = lean_ctor_get(v_ctx_2415_, 1);
v_isSharedCheck_2429_ = !lean_is_exclusive(v_ctx_2415_);
if (v_isSharedCheck_2429_ == 0)
{
v___x_2422_ = v_ctx_2415_;
v_isShared_2423_ = v_isSharedCheck_2429_;
goto v_resetjp_2421_;
}
else
{
lean_inc(v_jps_2420_);
lean_inc(v_vars_2419_);
lean_dec(v_ctx_2415_);
v___x_2422_ = lean_box(0);
v_isShared_2423_ = v_isSharedCheck_2429_;
goto v_resetjp_2421_;
}
v_resetjp_2421_:
{
lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2427_; 
v___x_2424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2424_, 0, v_xs_2417_);
lean_ctor_set(v___x_2424_, 1, v_b_2418_);
v___x_2425_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_j_2416_, v___x_2424_, v_jps_2420_);
if (v_isShared_2423_ == 0)
{
lean_ctor_set(v___x_2422_, 1, v___x_2425_);
v___x_2427_ = v___x_2422_;
goto v_reusejp_2426_;
}
else
{
lean_object* v_reuseFailAlloc_2428_; 
v_reuseFailAlloc_2428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2428_, 0, v_vars_2419_);
lean_ctor_set(v_reuseFailAlloc_2428_, 1, v___x_2425_);
v___x_2427_ = v_reuseFailAlloc_2428_;
goto v_reusejp_2426_;
}
v_reusejp_2426_:
{
return v___x_2427_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParam(lean_object* v_ctx_2430_, lean_object* v_p_2431_){
_start:
{
lean_object* v_vars_2432_; lean_object* v_jps_2433_; lean_object* v___x_2435_; uint8_t v_isShared_2436_; uint8_t v_isSharedCheck_2444_; 
v_vars_2432_ = lean_ctor_get(v_ctx_2430_, 0);
v_jps_2433_ = lean_ctor_get(v_ctx_2430_, 1);
v_isSharedCheck_2444_ = !lean_is_exclusive(v_ctx_2430_);
if (v_isSharedCheck_2444_ == 0)
{
v___x_2435_ = v_ctx_2430_;
v_isShared_2436_ = v_isSharedCheck_2444_;
goto v_resetjp_2434_;
}
else
{
lean_inc(v_jps_2433_);
lean_inc(v_vars_2432_);
lean_dec(v_ctx_2430_);
v___x_2435_ = lean_box(0);
v_isShared_2436_ = v_isSharedCheck_2444_;
goto v_resetjp_2434_;
}
v_resetjp_2434_:
{
lean_object* v_x_2437_; lean_object* v_ty_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2442_; 
v_x_2437_ = lean_ctor_get(v_p_2431_, 0);
lean_inc(v_x_2437_);
v_ty_2438_ = lean_ctor_get(v_p_2431_, 1);
lean_inc(v_ty_2438_);
lean_dec_ref(v_p_2431_);
v___x_2439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2439_, 0, v_ty_2438_);
v___x_2440_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_x_2437_, v___x_2439_, v_vars_2432_);
if (v_isShared_2436_ == 0)
{
lean_ctor_set(v___x_2435_, 0, v___x_2440_);
v___x_2442_ = v___x_2435_;
goto v_reusejp_2441_;
}
else
{
lean_object* v_reuseFailAlloc_2443_; 
v_reuseFailAlloc_2443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2443_, 0, v___x_2440_);
lean_ctor_set(v_reuseFailAlloc_2443_, 1, v_jps_2433_);
v___x_2442_ = v_reuseFailAlloc_2443_;
goto v_reusejp_2441_;
}
v_reusejp_2441_:
{
return v___x_2442_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(lean_object* v_as_2445_, size_t v_i_2446_, size_t v_stop_2447_, lean_object* v_b_2448_){
_start:
{
uint8_t v___x_2449_; 
v___x_2449_ = lean_usize_dec_eq(v_i_2446_, v_stop_2447_);
if (v___x_2449_ == 0)
{
lean_object* v___x_2450_; lean_object* v___x_2451_; size_t v___x_2452_; size_t v___x_2453_; 
v___x_2450_ = lean_array_uget_borrowed(v_as_2445_, v_i_2446_);
lean_inc(v___x_2450_);
v___x_2451_ = l_Lean_IR_LocalContext_addParam(v_b_2448_, v___x_2450_);
v___x_2452_ = ((size_t)1ULL);
v___x_2453_ = lean_usize_add(v_i_2446_, v___x_2452_);
v_i_2446_ = v___x_2453_;
v_b_2448_ = v___x_2451_;
goto _start;
}
else
{
return v_b_2448_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0___boxed(lean_object* v_as_2455_, lean_object* v_i_2456_, lean_object* v_stop_2457_, lean_object* v_b_2458_){
_start:
{
size_t v_i_boxed_2459_; size_t v_stop_boxed_2460_; lean_object* v_res_2461_; 
v_i_boxed_2459_ = lean_unbox_usize(v_i_2456_);
lean_dec(v_i_2456_);
v_stop_boxed_2460_ = lean_unbox_usize(v_stop_2457_);
lean_dec(v_stop_2457_);
v_res_2461_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(v_as_2455_, v_i_boxed_2459_, v_stop_boxed_2460_, v_b_2458_);
lean_dec_ref(v_as_2455_);
return v_res_2461_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParams(lean_object* v_ctx_2462_, lean_object* v_ps_2463_){
_start:
{
lean_object* v___x_2464_; lean_object* v___x_2465_; uint8_t v___x_2466_; 
v___x_2464_ = lean_unsigned_to_nat(0u);
v___x_2465_ = lean_array_get_size(v_ps_2463_);
v___x_2466_ = lean_nat_dec_lt(v___x_2464_, v___x_2465_);
if (v___x_2466_ == 0)
{
return v_ctx_2462_;
}
else
{
size_t v___x_2467_; size_t v___x_2468_; lean_object* v___x_2469_; 
v___x_2467_ = ((size_t)0ULL);
v___x_2468_ = lean_usize_of_nat(v___x_2465_);
v___x_2469_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(v_ps_2463_, v___x_2467_, v___x_2468_, v_ctx_2462_);
return v___x_2469_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParams___boxed(lean_object* v_ctx_2470_, lean_object* v_ps_2471_){
_start:
{
lean_object* v_res_2472_; 
v_res_2472_ = l_Lean_IR_LocalContext_addParams(v_ctx_2470_, v_ps_2471_);
lean_dec_ref(v_ps_2471_);
return v_res_2472_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isJP(lean_object* v_ctx_2473_, lean_object* v_j_2474_){
_start:
{
lean_object* v_jps_2475_; uint8_t v___x_2476_; 
v_jps_2475_ = lean_ctor_get(v_ctx_2473_, 1);
v___x_2476_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_j_2474_, v_jps_2475_);
return v___x_2476_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isJP___boxed(lean_object* v_ctx_2477_, lean_object* v_j_2478_){
_start:
{
uint8_t v_res_2479_; lean_object* v_r_2480_; 
v_res_2479_ = l_Lean_IR_LocalContext_isJP(v_ctx_2477_, v_j_2478_);
lean_dec(v_j_2478_);
lean_dec_ref(v_ctx_2477_);
v_r_2480_ = lean_box(v_res_2479_);
return v_r_2480_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(lean_object* v_t_2481_, lean_object* v_k_2482_){
_start:
{
if (lean_obj_tag(v_t_2481_) == 0)
{
lean_object* v_k_2483_; lean_object* v_v_2484_; lean_object* v_l_2485_; lean_object* v_r_2486_; uint8_t v___x_2487_; 
v_k_2483_ = lean_ctor_get(v_t_2481_, 1);
v_v_2484_ = lean_ctor_get(v_t_2481_, 2);
v_l_2485_ = lean_ctor_get(v_t_2481_, 3);
v_r_2486_ = lean_ctor_get(v_t_2481_, 4);
v___x_2487_ = lean_nat_dec_lt(v_k_2482_, v_k_2483_);
if (v___x_2487_ == 0)
{
uint8_t v___x_2488_; 
v___x_2488_ = lean_nat_dec_eq(v_k_2482_, v_k_2483_);
if (v___x_2488_ == 0)
{
v_t_2481_ = v_r_2486_;
goto _start;
}
else
{
lean_object* v___x_2490_; 
lean_inc(v_v_2484_);
v___x_2490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2490_, 0, v_v_2484_);
return v___x_2490_;
}
}
else
{
v_t_2481_ = v_l_2485_;
goto _start;
}
}
else
{
lean_object* v___x_2492_; 
v___x_2492_ = lean_box(0);
return v___x_2492_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg___boxed(lean_object* v_t_2493_, lean_object* v_k_2494_){
_start:
{
lean_object* v_res_2495_; 
v_res_2495_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_t_2493_, v_k_2494_);
lean_dec(v_k_2494_);
lean_dec(v_t_2493_);
return v_res_2495_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPBody(lean_object* v_ctx_2496_, lean_object* v_j_2497_){
_start:
{
lean_object* v_jps_2498_; lean_object* v___x_2499_; 
v_jps_2498_ = lean_ctor_get(v_ctx_2496_, 1);
v___x_2499_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_jps_2498_, v_j_2497_);
if (lean_obj_tag(v___x_2499_) == 0)
{
lean_object* v___x_2500_; 
v___x_2500_ = lean_box(0);
return v___x_2500_;
}
else
{
lean_object* v_val_2501_; lean_object* v___x_2503_; uint8_t v_isShared_2504_; uint8_t v_isSharedCheck_2509_; 
v_val_2501_ = lean_ctor_get(v___x_2499_, 0);
v_isSharedCheck_2509_ = !lean_is_exclusive(v___x_2499_);
if (v_isSharedCheck_2509_ == 0)
{
v___x_2503_ = v___x_2499_;
v_isShared_2504_ = v_isSharedCheck_2509_;
goto v_resetjp_2502_;
}
else
{
lean_inc(v_val_2501_);
lean_dec(v___x_2499_);
v___x_2503_ = lean_box(0);
v_isShared_2504_ = v_isSharedCheck_2509_;
goto v_resetjp_2502_;
}
v_resetjp_2502_:
{
lean_object* v_snd_2505_; lean_object* v___x_2507_; 
v_snd_2505_ = lean_ctor_get(v_val_2501_, 1);
lean_inc(v_snd_2505_);
lean_dec(v_val_2501_);
if (v_isShared_2504_ == 0)
{
lean_ctor_set(v___x_2503_, 0, v_snd_2505_);
v___x_2507_ = v___x_2503_;
goto v_reusejp_2506_;
}
else
{
lean_object* v_reuseFailAlloc_2508_; 
v_reuseFailAlloc_2508_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2508_, 0, v_snd_2505_);
v___x_2507_ = v_reuseFailAlloc_2508_;
goto v_reusejp_2506_;
}
v_reusejp_2506_:
{
return v___x_2507_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPBody___boxed(lean_object* v_ctx_2510_, lean_object* v_j_2511_){
_start:
{
lean_object* v_res_2512_; 
v_res_2512_ = l_Lean_IR_LocalContext_getJPBody(v_ctx_2510_, v_j_2511_);
lean_dec(v_j_2511_);
lean_dec_ref(v_ctx_2510_);
return v_res_2512_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0(lean_object* v_00_u03b4_2513_, lean_object* v_t_2514_, lean_object* v_k_2515_){
_start:
{
lean_object* v___x_2516_; 
v___x_2516_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_t_2514_, v_k_2515_);
return v___x_2516_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___boxed(lean_object* v_00_u03b4_2517_, lean_object* v_t_2518_, lean_object* v_k_2519_){
_start:
{
lean_object* v_res_2520_; 
v_res_2520_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0(v_00_u03b4_2517_, v_t_2518_, v_k_2519_);
lean_dec(v_k_2519_);
lean_dec(v_t_2518_);
return v_res_2520_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPParams(lean_object* v_ctx_2521_, lean_object* v_j_2522_){
_start:
{
lean_object* v_jps_2523_; lean_object* v___x_2524_; 
v_jps_2523_ = lean_ctor_get(v_ctx_2521_, 1);
v___x_2524_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_jps_2523_, v_j_2522_);
if (lean_obj_tag(v___x_2524_) == 0)
{
lean_object* v___x_2525_; 
v___x_2525_ = lean_box(0);
return v___x_2525_;
}
else
{
lean_object* v_val_2526_; lean_object* v___x_2528_; uint8_t v_isShared_2529_; uint8_t v_isSharedCheck_2534_; 
v_val_2526_ = lean_ctor_get(v___x_2524_, 0);
v_isSharedCheck_2534_ = !lean_is_exclusive(v___x_2524_);
if (v_isSharedCheck_2534_ == 0)
{
v___x_2528_ = v___x_2524_;
v_isShared_2529_ = v_isSharedCheck_2534_;
goto v_resetjp_2527_;
}
else
{
lean_inc(v_val_2526_);
lean_dec(v___x_2524_);
v___x_2528_ = lean_box(0);
v_isShared_2529_ = v_isSharedCheck_2534_;
goto v_resetjp_2527_;
}
v_resetjp_2527_:
{
lean_object* v_fst_2530_; lean_object* v___x_2532_; 
v_fst_2530_ = lean_ctor_get(v_val_2526_, 0);
lean_inc(v_fst_2530_);
lean_dec(v_val_2526_);
if (v_isShared_2529_ == 0)
{
lean_ctor_set(v___x_2528_, 0, v_fst_2530_);
v___x_2532_ = v___x_2528_;
goto v_reusejp_2531_;
}
else
{
lean_object* v_reuseFailAlloc_2533_; 
v_reuseFailAlloc_2533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2533_, 0, v_fst_2530_);
v___x_2532_ = v_reuseFailAlloc_2533_;
goto v_reusejp_2531_;
}
v_reusejp_2531_:
{
return v___x_2532_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPParams___boxed(lean_object* v_ctx_2535_, lean_object* v_j_2536_){
_start:
{
lean_object* v_res_2537_; 
v_res_2537_ = l_Lean_IR_LocalContext_getJPParams(v_ctx_2535_, v_j_2536_);
lean_dec(v_j_2536_);
lean_dec_ref(v_ctx_2535_);
return v_res_2537_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isParam(lean_object* v_ctx_2538_, lean_object* v_x_2539_){
_start:
{
lean_object* v_vars_2540_; lean_object* v___x_2541_; 
v_vars_2540_ = lean_ctor_get(v_ctx_2538_, 0);
v___x_2541_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_2540_, v_x_2539_);
if (lean_obj_tag(v___x_2541_) == 1)
{
lean_object* v_val_2542_; 
v_val_2542_ = lean_ctor_get(v___x_2541_, 0);
lean_inc(v_val_2542_);
lean_dec_ref_known(v___x_2541_, 1);
if (lean_obj_tag(v_val_2542_) == 0)
{
uint8_t v___x_2543_; 
lean_dec_ref_known(v_val_2542_, 1);
v___x_2543_ = 1;
return v___x_2543_;
}
else
{
uint8_t v___x_2544_; 
lean_dec(v_val_2542_);
v___x_2544_ = 0;
return v___x_2544_;
}
}
else
{
uint8_t v___x_2545_; 
lean_dec(v___x_2541_);
v___x_2545_ = 0;
return v___x_2545_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isParam___boxed(lean_object* v_ctx_2546_, lean_object* v_x_2547_){
_start:
{
uint8_t v_res_2548_; lean_object* v_r_2549_; 
v_res_2548_ = l_Lean_IR_LocalContext_isParam(v_ctx_2546_, v_x_2547_);
lean_dec(v_x_2547_);
lean_dec_ref(v_ctx_2546_);
v_r_2549_ = lean_box(v_res_2548_);
return v_r_2549_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isLocalVar(lean_object* v_ctx_2550_, lean_object* v_x_2551_){
_start:
{
lean_object* v_vars_2552_; lean_object* v___x_2553_; 
v_vars_2552_ = lean_ctor_get(v_ctx_2550_, 0);
v___x_2553_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_2552_, v_x_2551_);
if (lean_obj_tag(v___x_2553_) == 1)
{
lean_object* v_val_2554_; 
v_val_2554_ = lean_ctor_get(v___x_2553_, 0);
lean_inc(v_val_2554_);
lean_dec_ref_known(v___x_2553_, 1);
if (lean_obj_tag(v_val_2554_) == 1)
{
uint8_t v___x_2555_; 
lean_dec_ref_known(v_val_2554_, 2);
v___x_2555_ = 1;
return v___x_2555_;
}
else
{
uint8_t v___x_2556_; 
lean_dec(v_val_2554_);
v___x_2556_ = 0;
return v___x_2556_;
}
}
else
{
uint8_t v___x_2557_; 
lean_dec(v___x_2553_);
v___x_2557_ = 0;
return v___x_2557_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isLocalVar___boxed(lean_object* v_ctx_2558_, lean_object* v_x_2559_){
_start:
{
uint8_t v_res_2560_; lean_object* v_r_2561_; 
v_res_2560_ = l_Lean_IR_LocalContext_isLocalVar(v_ctx_2558_, v_x_2559_);
lean_dec(v_x_2559_);
lean_dec_ref(v_ctx_2558_);
v_r_2561_ = lean_box(v_res_2560_);
return v_r_2561_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(lean_object* v_k_2562_, lean_object* v_t_2563_){
_start:
{
if (lean_obj_tag(v_t_2563_) == 0)
{
lean_object* v_k_2564_; lean_object* v_v_2565_; lean_object* v_l_2566_; lean_object* v_r_2567_; lean_object* v___x_2569_; uint8_t v_isShared_2570_; uint8_t v_isSharedCheck_3222_; 
v_k_2564_ = lean_ctor_get(v_t_2563_, 1);
v_v_2565_ = lean_ctor_get(v_t_2563_, 2);
v_l_2566_ = lean_ctor_get(v_t_2563_, 3);
v_r_2567_ = lean_ctor_get(v_t_2563_, 4);
v_isSharedCheck_3222_ = !lean_is_exclusive(v_t_2563_);
if (v_isSharedCheck_3222_ == 0)
{
lean_object* v_unused_3223_; 
v_unused_3223_ = lean_ctor_get(v_t_2563_, 0);
lean_dec(v_unused_3223_);
v___x_2569_ = v_t_2563_;
v_isShared_2570_ = v_isSharedCheck_3222_;
goto v_resetjp_2568_;
}
else
{
lean_inc(v_r_2567_);
lean_inc(v_l_2566_);
lean_inc(v_v_2565_);
lean_inc(v_k_2564_);
lean_dec(v_t_2563_);
v___x_2569_ = lean_box(0);
v_isShared_2570_ = v_isSharedCheck_3222_;
goto v_resetjp_2568_;
}
v_resetjp_2568_:
{
uint8_t v___x_2571_; 
v___x_2571_ = lean_nat_dec_lt(v_k_2562_, v_k_2564_);
if (v___x_2571_ == 0)
{
uint8_t v___x_2572_; 
v___x_2572_ = lean_nat_dec_eq(v_k_2562_, v_k_2564_);
if (v___x_2572_ == 0)
{
lean_object* v_impl_2573_; lean_object* v___x_2574_; 
v_impl_2573_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_2562_, v_r_2567_);
v___x_2574_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_2573_) == 0)
{
if (lean_obj_tag(v_l_2566_) == 0)
{
lean_object* v_size_2575_; lean_object* v_size_2576_; lean_object* v_k_2577_; lean_object* v_v_2578_; lean_object* v_l_2579_; lean_object* v_r_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; uint8_t v___x_2583_; 
v_size_2575_ = lean_ctor_get(v_impl_2573_, 0);
v_size_2576_ = lean_ctor_get(v_l_2566_, 0);
v_k_2577_ = lean_ctor_get(v_l_2566_, 1);
v_v_2578_ = lean_ctor_get(v_l_2566_, 2);
v_l_2579_ = lean_ctor_get(v_l_2566_, 3);
v_r_2580_ = lean_ctor_get(v_l_2566_, 4);
lean_inc(v_r_2580_);
v___x_2581_ = lean_unsigned_to_nat(3u);
v___x_2582_ = lean_nat_mul(v___x_2581_, v_size_2575_);
v___x_2583_ = lean_nat_dec_lt(v___x_2582_, v_size_2576_);
lean_dec(v___x_2582_);
if (v___x_2583_ == 0)
{
lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2587_; 
lean_dec(v_r_2580_);
v___x_2584_ = lean_nat_add(v___x_2574_, v_size_2576_);
v___x_2585_ = lean_nat_add(v___x_2584_, v_size_2575_);
lean_dec(v___x_2584_);
if (v_isShared_2570_ == 0)
{
lean_ctor_set(v___x_2569_, 4, v_impl_2573_);
lean_ctor_set(v___x_2569_, 0, v___x_2585_);
v___x_2587_ = v___x_2569_;
goto v_reusejp_2586_;
}
else
{
lean_object* v_reuseFailAlloc_2588_; 
v_reuseFailAlloc_2588_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2588_, 0, v___x_2585_);
lean_ctor_set(v_reuseFailAlloc_2588_, 1, v_k_2564_);
lean_ctor_set(v_reuseFailAlloc_2588_, 2, v_v_2565_);
lean_ctor_set(v_reuseFailAlloc_2588_, 3, v_l_2566_);
lean_ctor_set(v_reuseFailAlloc_2588_, 4, v_impl_2573_);
v___x_2587_ = v_reuseFailAlloc_2588_;
goto v_reusejp_2586_;
}
v_reusejp_2586_:
{
return v___x_2587_;
}
}
else
{
lean_object* v___x_2590_; uint8_t v_isShared_2591_; uint8_t v_isSharedCheck_2654_; 
lean_inc(v_l_2579_);
lean_inc(v_v_2578_);
lean_inc(v_k_2577_);
lean_inc(v_size_2576_);
v_isSharedCheck_2654_ = !lean_is_exclusive(v_l_2566_);
if (v_isSharedCheck_2654_ == 0)
{
lean_object* v_unused_2655_; lean_object* v_unused_2656_; lean_object* v_unused_2657_; lean_object* v_unused_2658_; lean_object* v_unused_2659_; 
v_unused_2655_ = lean_ctor_get(v_l_2566_, 4);
lean_dec(v_unused_2655_);
v_unused_2656_ = lean_ctor_get(v_l_2566_, 3);
lean_dec(v_unused_2656_);
v_unused_2657_ = lean_ctor_get(v_l_2566_, 2);
lean_dec(v_unused_2657_);
v_unused_2658_ = lean_ctor_get(v_l_2566_, 1);
lean_dec(v_unused_2658_);
v_unused_2659_ = lean_ctor_get(v_l_2566_, 0);
lean_dec(v_unused_2659_);
v___x_2590_ = v_l_2566_;
v_isShared_2591_ = v_isSharedCheck_2654_;
goto v_resetjp_2589_;
}
else
{
lean_dec(v_l_2566_);
v___x_2590_ = lean_box(0);
v_isShared_2591_ = v_isSharedCheck_2654_;
goto v_resetjp_2589_;
}
v_resetjp_2589_:
{
lean_object* v_size_2592_; lean_object* v_size_2593_; lean_object* v_k_2594_; lean_object* v_v_2595_; lean_object* v_l_2596_; lean_object* v_r_2597_; lean_object* v___x_2598_; lean_object* v___x_2599_; uint8_t v___x_2600_; 
v_size_2592_ = lean_ctor_get(v_l_2579_, 0);
v_size_2593_ = lean_ctor_get(v_r_2580_, 0);
v_k_2594_ = lean_ctor_get(v_r_2580_, 1);
v_v_2595_ = lean_ctor_get(v_r_2580_, 2);
v_l_2596_ = lean_ctor_get(v_r_2580_, 3);
v_r_2597_ = lean_ctor_get(v_r_2580_, 4);
v___x_2598_ = lean_unsigned_to_nat(2u);
v___x_2599_ = lean_nat_mul(v___x_2598_, v_size_2592_);
v___x_2600_ = lean_nat_dec_lt(v_size_2593_, v___x_2599_);
lean_dec(v___x_2599_);
if (v___x_2600_ == 0)
{
lean_object* v___x_2602_; uint8_t v_isShared_2603_; uint8_t v_isSharedCheck_2629_; 
lean_inc(v_r_2597_);
lean_inc(v_l_2596_);
lean_inc(v_v_2595_);
lean_inc(v_k_2594_);
v_isSharedCheck_2629_ = !lean_is_exclusive(v_r_2580_);
if (v_isSharedCheck_2629_ == 0)
{
lean_object* v_unused_2630_; lean_object* v_unused_2631_; lean_object* v_unused_2632_; lean_object* v_unused_2633_; lean_object* v_unused_2634_; 
v_unused_2630_ = lean_ctor_get(v_r_2580_, 4);
lean_dec(v_unused_2630_);
v_unused_2631_ = lean_ctor_get(v_r_2580_, 3);
lean_dec(v_unused_2631_);
v_unused_2632_ = lean_ctor_get(v_r_2580_, 2);
lean_dec(v_unused_2632_);
v_unused_2633_ = lean_ctor_get(v_r_2580_, 1);
lean_dec(v_unused_2633_);
v_unused_2634_ = lean_ctor_get(v_r_2580_, 0);
lean_dec(v_unused_2634_);
v___x_2602_ = v_r_2580_;
v_isShared_2603_ = v_isSharedCheck_2629_;
goto v_resetjp_2601_;
}
else
{
lean_dec(v_r_2580_);
v___x_2602_ = lean_box(0);
v_isShared_2603_ = v_isSharedCheck_2629_;
goto v_resetjp_2601_;
}
v_resetjp_2601_:
{
lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___y_2607_; lean_object* v___y_2608_; lean_object* v___y_2609_; lean_object* v___x_2617_; lean_object* v___y_2619_; 
v___x_2604_ = lean_nat_add(v___x_2574_, v_size_2576_);
lean_dec(v_size_2576_);
v___x_2605_ = lean_nat_add(v___x_2604_, v_size_2575_);
lean_dec(v___x_2604_);
v___x_2617_ = lean_nat_add(v___x_2574_, v_size_2592_);
if (lean_obj_tag(v_l_2596_) == 0)
{
lean_object* v_size_2627_; 
v_size_2627_ = lean_ctor_get(v_l_2596_, 0);
lean_inc(v_size_2627_);
v___y_2619_ = v_size_2627_;
goto v___jp_2618_;
}
else
{
lean_object* v___x_2628_; 
v___x_2628_ = lean_unsigned_to_nat(0u);
v___y_2619_ = v___x_2628_;
goto v___jp_2618_;
}
v___jp_2606_:
{
lean_object* v___x_2610_; lean_object* v___x_2612_; 
v___x_2610_ = lean_nat_add(v___y_2607_, v___y_2609_);
lean_dec(v___y_2609_);
lean_dec(v___y_2607_);
if (v_isShared_2603_ == 0)
{
lean_ctor_set(v___x_2602_, 4, v_impl_2573_);
lean_ctor_set(v___x_2602_, 3, v_r_2597_);
lean_ctor_set(v___x_2602_, 2, v_v_2565_);
lean_ctor_set(v___x_2602_, 1, v_k_2564_);
lean_ctor_set(v___x_2602_, 0, v___x_2610_);
v___x_2612_ = v___x_2602_;
goto v_reusejp_2611_;
}
else
{
lean_object* v_reuseFailAlloc_2616_; 
v_reuseFailAlloc_2616_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2616_, 0, v___x_2610_);
lean_ctor_set(v_reuseFailAlloc_2616_, 1, v_k_2564_);
lean_ctor_set(v_reuseFailAlloc_2616_, 2, v_v_2565_);
lean_ctor_set(v_reuseFailAlloc_2616_, 3, v_r_2597_);
lean_ctor_set(v_reuseFailAlloc_2616_, 4, v_impl_2573_);
v___x_2612_ = v_reuseFailAlloc_2616_;
goto v_reusejp_2611_;
}
v_reusejp_2611_:
{
lean_object* v___x_2614_; 
if (v_isShared_2591_ == 0)
{
lean_ctor_set(v___x_2590_, 4, v___x_2612_);
lean_ctor_set(v___x_2590_, 3, v___y_2608_);
lean_ctor_set(v___x_2590_, 2, v_v_2595_);
lean_ctor_set(v___x_2590_, 1, v_k_2594_);
lean_ctor_set(v___x_2590_, 0, v___x_2605_);
v___x_2614_ = v___x_2590_;
goto v_reusejp_2613_;
}
else
{
lean_object* v_reuseFailAlloc_2615_; 
v_reuseFailAlloc_2615_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2615_, 0, v___x_2605_);
lean_ctor_set(v_reuseFailAlloc_2615_, 1, v_k_2594_);
lean_ctor_set(v_reuseFailAlloc_2615_, 2, v_v_2595_);
lean_ctor_set(v_reuseFailAlloc_2615_, 3, v___y_2608_);
lean_ctor_set(v_reuseFailAlloc_2615_, 4, v___x_2612_);
v___x_2614_ = v_reuseFailAlloc_2615_;
goto v_reusejp_2613_;
}
v_reusejp_2613_:
{
return v___x_2614_;
}
}
}
v___jp_2618_:
{
lean_object* v___x_2620_; lean_object* v___x_2622_; 
v___x_2620_ = lean_nat_add(v___x_2617_, v___y_2619_);
lean_dec(v___y_2619_);
lean_dec(v___x_2617_);
if (v_isShared_2570_ == 0)
{
lean_ctor_set(v___x_2569_, 4, v_l_2596_);
lean_ctor_set(v___x_2569_, 3, v_l_2579_);
lean_ctor_set(v___x_2569_, 2, v_v_2578_);
lean_ctor_set(v___x_2569_, 1, v_k_2577_);
lean_ctor_set(v___x_2569_, 0, v___x_2620_);
v___x_2622_ = v___x_2569_;
goto v_reusejp_2621_;
}
else
{
lean_object* v_reuseFailAlloc_2626_; 
v_reuseFailAlloc_2626_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2626_, 0, v___x_2620_);
lean_ctor_set(v_reuseFailAlloc_2626_, 1, v_k_2577_);
lean_ctor_set(v_reuseFailAlloc_2626_, 2, v_v_2578_);
lean_ctor_set(v_reuseFailAlloc_2626_, 3, v_l_2579_);
lean_ctor_set(v_reuseFailAlloc_2626_, 4, v_l_2596_);
v___x_2622_ = v_reuseFailAlloc_2626_;
goto v_reusejp_2621_;
}
v_reusejp_2621_:
{
lean_object* v___x_2623_; 
v___x_2623_ = lean_nat_add(v___x_2574_, v_size_2575_);
if (lean_obj_tag(v_r_2597_) == 0)
{
lean_object* v_size_2624_; 
v_size_2624_ = lean_ctor_get(v_r_2597_, 0);
lean_inc(v_size_2624_);
v___y_2607_ = v___x_2623_;
v___y_2608_ = v___x_2622_;
v___y_2609_ = v_size_2624_;
goto v___jp_2606_;
}
else
{
lean_object* v___x_2625_; 
v___x_2625_ = lean_unsigned_to_nat(0u);
v___y_2607_ = v___x_2623_;
v___y_2608_ = v___x_2622_;
v___y_2609_ = v___x_2625_;
goto v___jp_2606_;
}
}
}
}
}
else
{
lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2640_; 
lean_del_object(v___x_2569_);
v___x_2635_ = lean_nat_add(v___x_2574_, v_size_2576_);
lean_dec(v_size_2576_);
v___x_2636_ = lean_nat_add(v___x_2635_, v_size_2575_);
lean_dec(v___x_2635_);
v___x_2637_ = lean_nat_add(v___x_2574_, v_size_2575_);
v___x_2638_ = lean_nat_add(v___x_2637_, v_size_2593_);
lean_dec(v___x_2637_);
lean_inc_ref(v_impl_2573_);
if (v_isShared_2591_ == 0)
{
lean_ctor_set(v___x_2590_, 4, v_impl_2573_);
lean_ctor_set(v___x_2590_, 3, v_r_2580_);
lean_ctor_set(v___x_2590_, 2, v_v_2565_);
lean_ctor_set(v___x_2590_, 1, v_k_2564_);
lean_ctor_set(v___x_2590_, 0, v___x_2638_);
v___x_2640_ = v___x_2590_;
goto v_reusejp_2639_;
}
else
{
lean_object* v_reuseFailAlloc_2653_; 
v_reuseFailAlloc_2653_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2653_, 0, v___x_2638_);
lean_ctor_set(v_reuseFailAlloc_2653_, 1, v_k_2564_);
lean_ctor_set(v_reuseFailAlloc_2653_, 2, v_v_2565_);
lean_ctor_set(v_reuseFailAlloc_2653_, 3, v_r_2580_);
lean_ctor_set(v_reuseFailAlloc_2653_, 4, v_impl_2573_);
v___x_2640_ = v_reuseFailAlloc_2653_;
goto v_reusejp_2639_;
}
v_reusejp_2639_:
{
lean_object* v___x_2642_; uint8_t v_isShared_2643_; uint8_t v_isSharedCheck_2647_; 
v_isSharedCheck_2647_ = !lean_is_exclusive(v_impl_2573_);
if (v_isSharedCheck_2647_ == 0)
{
lean_object* v_unused_2648_; lean_object* v_unused_2649_; lean_object* v_unused_2650_; lean_object* v_unused_2651_; lean_object* v_unused_2652_; 
v_unused_2648_ = lean_ctor_get(v_impl_2573_, 4);
lean_dec(v_unused_2648_);
v_unused_2649_ = lean_ctor_get(v_impl_2573_, 3);
lean_dec(v_unused_2649_);
v_unused_2650_ = lean_ctor_get(v_impl_2573_, 2);
lean_dec(v_unused_2650_);
v_unused_2651_ = lean_ctor_get(v_impl_2573_, 1);
lean_dec(v_unused_2651_);
v_unused_2652_ = lean_ctor_get(v_impl_2573_, 0);
lean_dec(v_unused_2652_);
v___x_2642_ = v_impl_2573_;
v_isShared_2643_ = v_isSharedCheck_2647_;
goto v_resetjp_2641_;
}
else
{
lean_dec(v_impl_2573_);
v___x_2642_ = lean_box(0);
v_isShared_2643_ = v_isSharedCheck_2647_;
goto v_resetjp_2641_;
}
v_resetjp_2641_:
{
lean_object* v___x_2645_; 
if (v_isShared_2643_ == 0)
{
lean_ctor_set(v___x_2642_, 4, v___x_2640_);
lean_ctor_set(v___x_2642_, 3, v_l_2579_);
lean_ctor_set(v___x_2642_, 2, v_v_2578_);
lean_ctor_set(v___x_2642_, 1, v_k_2577_);
lean_ctor_set(v___x_2642_, 0, v___x_2636_);
v___x_2645_ = v___x_2642_;
goto v_reusejp_2644_;
}
else
{
lean_object* v_reuseFailAlloc_2646_; 
v_reuseFailAlloc_2646_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2646_, 0, v___x_2636_);
lean_ctor_set(v_reuseFailAlloc_2646_, 1, v_k_2577_);
lean_ctor_set(v_reuseFailAlloc_2646_, 2, v_v_2578_);
lean_ctor_set(v_reuseFailAlloc_2646_, 3, v_l_2579_);
lean_ctor_set(v_reuseFailAlloc_2646_, 4, v___x_2640_);
v___x_2645_ = v_reuseFailAlloc_2646_;
goto v_reusejp_2644_;
}
v_reusejp_2644_:
{
return v___x_2645_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_2660_; lean_object* v___x_2661_; lean_object* v___x_2663_; 
v_size_2660_ = lean_ctor_get(v_impl_2573_, 0);
v___x_2661_ = lean_nat_add(v___x_2574_, v_size_2660_);
if (v_isShared_2570_ == 0)
{
lean_ctor_set(v___x_2569_, 4, v_impl_2573_);
lean_ctor_set(v___x_2569_, 0, v___x_2661_);
v___x_2663_ = v___x_2569_;
goto v_reusejp_2662_;
}
else
{
lean_object* v_reuseFailAlloc_2664_; 
v_reuseFailAlloc_2664_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2664_, 0, v___x_2661_);
lean_ctor_set(v_reuseFailAlloc_2664_, 1, v_k_2564_);
lean_ctor_set(v_reuseFailAlloc_2664_, 2, v_v_2565_);
lean_ctor_set(v_reuseFailAlloc_2664_, 3, v_l_2566_);
lean_ctor_set(v_reuseFailAlloc_2664_, 4, v_impl_2573_);
v___x_2663_ = v_reuseFailAlloc_2664_;
goto v_reusejp_2662_;
}
v_reusejp_2662_:
{
return v___x_2663_;
}
}
}
else
{
if (lean_obj_tag(v_l_2566_) == 0)
{
lean_object* v_l_2665_; 
v_l_2665_ = lean_ctor_get(v_l_2566_, 3);
if (lean_obj_tag(v_l_2665_) == 0)
{
lean_object* v_r_2666_; 
lean_inc_ref(v_l_2665_);
v_r_2666_ = lean_ctor_get(v_l_2566_, 4);
lean_inc(v_r_2666_);
if (lean_obj_tag(v_r_2666_) == 0)
{
lean_object* v_size_2667_; lean_object* v_k_2668_; lean_object* v_v_2669_; lean_object* v___x_2671_; uint8_t v_isShared_2672_; uint8_t v_isSharedCheck_2682_; 
v_size_2667_ = lean_ctor_get(v_l_2566_, 0);
v_k_2668_ = lean_ctor_get(v_l_2566_, 1);
v_v_2669_ = lean_ctor_get(v_l_2566_, 2);
v_isSharedCheck_2682_ = !lean_is_exclusive(v_l_2566_);
if (v_isSharedCheck_2682_ == 0)
{
lean_object* v_unused_2683_; lean_object* v_unused_2684_; 
v_unused_2683_ = lean_ctor_get(v_l_2566_, 4);
lean_dec(v_unused_2683_);
v_unused_2684_ = lean_ctor_get(v_l_2566_, 3);
lean_dec(v_unused_2684_);
v___x_2671_ = v_l_2566_;
v_isShared_2672_ = v_isSharedCheck_2682_;
goto v_resetjp_2670_;
}
else
{
lean_inc(v_v_2669_);
lean_inc(v_k_2668_);
lean_inc(v_size_2667_);
lean_dec(v_l_2566_);
v___x_2671_ = lean_box(0);
v_isShared_2672_ = v_isSharedCheck_2682_;
goto v_resetjp_2670_;
}
v_resetjp_2670_:
{
lean_object* v_size_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2677_; 
v_size_2673_ = lean_ctor_get(v_r_2666_, 0);
v___x_2674_ = lean_nat_add(v___x_2574_, v_size_2667_);
lean_dec(v_size_2667_);
v___x_2675_ = lean_nat_add(v___x_2574_, v_size_2673_);
if (v_isShared_2672_ == 0)
{
lean_ctor_set(v___x_2671_, 4, v_impl_2573_);
lean_ctor_set(v___x_2671_, 3, v_r_2666_);
lean_ctor_set(v___x_2671_, 2, v_v_2565_);
lean_ctor_set(v___x_2671_, 1, v_k_2564_);
lean_ctor_set(v___x_2671_, 0, v___x_2675_);
v___x_2677_ = v___x_2671_;
goto v_reusejp_2676_;
}
else
{
lean_object* v_reuseFailAlloc_2681_; 
v_reuseFailAlloc_2681_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2681_, 0, v___x_2675_);
lean_ctor_set(v_reuseFailAlloc_2681_, 1, v_k_2564_);
lean_ctor_set(v_reuseFailAlloc_2681_, 2, v_v_2565_);
lean_ctor_set(v_reuseFailAlloc_2681_, 3, v_r_2666_);
lean_ctor_set(v_reuseFailAlloc_2681_, 4, v_impl_2573_);
v___x_2677_ = v_reuseFailAlloc_2681_;
goto v_reusejp_2676_;
}
v_reusejp_2676_:
{
lean_object* v___x_2679_; 
if (v_isShared_2570_ == 0)
{
lean_ctor_set(v___x_2569_, 4, v___x_2677_);
lean_ctor_set(v___x_2569_, 3, v_l_2665_);
lean_ctor_set(v___x_2569_, 2, v_v_2669_);
lean_ctor_set(v___x_2569_, 1, v_k_2668_);
lean_ctor_set(v___x_2569_, 0, v___x_2674_);
v___x_2679_ = v___x_2569_;
goto v_reusejp_2678_;
}
else
{
lean_object* v_reuseFailAlloc_2680_; 
v_reuseFailAlloc_2680_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2680_, 0, v___x_2674_);
lean_ctor_set(v_reuseFailAlloc_2680_, 1, v_k_2668_);
lean_ctor_set(v_reuseFailAlloc_2680_, 2, v_v_2669_);
lean_ctor_set(v_reuseFailAlloc_2680_, 3, v_l_2665_);
lean_ctor_set(v_reuseFailAlloc_2680_, 4, v___x_2677_);
v___x_2679_ = v_reuseFailAlloc_2680_;
goto v_reusejp_2678_;
}
v_reusejp_2678_:
{
return v___x_2679_;
}
}
}
}
else
{
lean_object* v_k_2685_; lean_object* v_v_2686_; lean_object* v___x_2688_; uint8_t v_isShared_2689_; uint8_t v_isSharedCheck_2697_; 
v_k_2685_ = lean_ctor_get(v_l_2566_, 1);
v_v_2686_ = lean_ctor_get(v_l_2566_, 2);
v_isSharedCheck_2697_ = !lean_is_exclusive(v_l_2566_);
if (v_isSharedCheck_2697_ == 0)
{
lean_object* v_unused_2698_; lean_object* v_unused_2699_; lean_object* v_unused_2700_; 
v_unused_2698_ = lean_ctor_get(v_l_2566_, 4);
lean_dec(v_unused_2698_);
v_unused_2699_ = lean_ctor_get(v_l_2566_, 3);
lean_dec(v_unused_2699_);
v_unused_2700_ = lean_ctor_get(v_l_2566_, 0);
lean_dec(v_unused_2700_);
v___x_2688_ = v_l_2566_;
v_isShared_2689_ = v_isSharedCheck_2697_;
goto v_resetjp_2687_;
}
else
{
lean_inc(v_v_2686_);
lean_inc(v_k_2685_);
lean_dec(v_l_2566_);
v___x_2688_ = lean_box(0);
v_isShared_2689_ = v_isSharedCheck_2697_;
goto v_resetjp_2687_;
}
v_resetjp_2687_:
{
lean_object* v___x_2690_; lean_object* v___x_2692_; 
v___x_2690_ = lean_unsigned_to_nat(3u);
if (v_isShared_2689_ == 0)
{
lean_ctor_set(v___x_2688_, 3, v_r_2666_);
lean_ctor_set(v___x_2688_, 2, v_v_2565_);
lean_ctor_set(v___x_2688_, 1, v_k_2564_);
lean_ctor_set(v___x_2688_, 0, v___x_2574_);
v___x_2692_ = v___x_2688_;
goto v_reusejp_2691_;
}
else
{
lean_object* v_reuseFailAlloc_2696_; 
v_reuseFailAlloc_2696_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2696_, 0, v___x_2574_);
lean_ctor_set(v_reuseFailAlloc_2696_, 1, v_k_2564_);
lean_ctor_set(v_reuseFailAlloc_2696_, 2, v_v_2565_);
lean_ctor_set(v_reuseFailAlloc_2696_, 3, v_r_2666_);
lean_ctor_set(v_reuseFailAlloc_2696_, 4, v_r_2666_);
v___x_2692_ = v_reuseFailAlloc_2696_;
goto v_reusejp_2691_;
}
v_reusejp_2691_:
{
lean_object* v___x_2694_; 
if (v_isShared_2570_ == 0)
{
lean_ctor_set(v___x_2569_, 4, v___x_2692_);
lean_ctor_set(v___x_2569_, 3, v_l_2665_);
lean_ctor_set(v___x_2569_, 2, v_v_2686_);
lean_ctor_set(v___x_2569_, 1, v_k_2685_);
lean_ctor_set(v___x_2569_, 0, v___x_2690_);
v___x_2694_ = v___x_2569_;
goto v_reusejp_2693_;
}
else
{
lean_object* v_reuseFailAlloc_2695_; 
v_reuseFailAlloc_2695_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2695_, 0, v___x_2690_);
lean_ctor_set(v_reuseFailAlloc_2695_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_2695_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_2695_, 3, v_l_2665_);
lean_ctor_set(v_reuseFailAlloc_2695_, 4, v___x_2692_);
v___x_2694_ = v_reuseFailAlloc_2695_;
goto v_reusejp_2693_;
}
v_reusejp_2693_:
{
return v___x_2694_;
}
}
}
}
}
else
{
lean_object* v_r_2701_; 
v_r_2701_ = lean_ctor_get(v_l_2566_, 4);
lean_inc(v_r_2701_);
if (lean_obj_tag(v_r_2701_) == 0)
{
lean_object* v_k_2702_; lean_object* v_v_2703_; lean_object* v___x_2705_; uint8_t v_isShared_2706_; uint8_t v_isSharedCheck_2726_; 
lean_inc(v_l_2665_);
v_k_2702_ = lean_ctor_get(v_l_2566_, 1);
v_v_2703_ = lean_ctor_get(v_l_2566_, 2);
v_isSharedCheck_2726_ = !lean_is_exclusive(v_l_2566_);
if (v_isSharedCheck_2726_ == 0)
{
lean_object* v_unused_2727_; lean_object* v_unused_2728_; lean_object* v_unused_2729_; 
v_unused_2727_ = lean_ctor_get(v_l_2566_, 4);
lean_dec(v_unused_2727_);
v_unused_2728_ = lean_ctor_get(v_l_2566_, 3);
lean_dec(v_unused_2728_);
v_unused_2729_ = lean_ctor_get(v_l_2566_, 0);
lean_dec(v_unused_2729_);
v___x_2705_ = v_l_2566_;
v_isShared_2706_ = v_isSharedCheck_2726_;
goto v_resetjp_2704_;
}
else
{
lean_inc(v_v_2703_);
lean_inc(v_k_2702_);
lean_dec(v_l_2566_);
v___x_2705_ = lean_box(0);
v_isShared_2706_ = v_isSharedCheck_2726_;
goto v_resetjp_2704_;
}
v_resetjp_2704_:
{
lean_object* v_k_2707_; lean_object* v_v_2708_; lean_object* v___x_2710_; uint8_t v_isShared_2711_; uint8_t v_isSharedCheck_2722_; 
v_k_2707_ = lean_ctor_get(v_r_2701_, 1);
v_v_2708_ = lean_ctor_get(v_r_2701_, 2);
v_isSharedCheck_2722_ = !lean_is_exclusive(v_r_2701_);
if (v_isSharedCheck_2722_ == 0)
{
lean_object* v_unused_2723_; lean_object* v_unused_2724_; lean_object* v_unused_2725_; 
v_unused_2723_ = lean_ctor_get(v_r_2701_, 4);
lean_dec(v_unused_2723_);
v_unused_2724_ = lean_ctor_get(v_r_2701_, 3);
lean_dec(v_unused_2724_);
v_unused_2725_ = lean_ctor_get(v_r_2701_, 0);
lean_dec(v_unused_2725_);
v___x_2710_ = v_r_2701_;
v_isShared_2711_ = v_isSharedCheck_2722_;
goto v_resetjp_2709_;
}
else
{
lean_inc(v_v_2708_);
lean_inc(v_k_2707_);
lean_dec(v_r_2701_);
v___x_2710_ = lean_box(0);
v_isShared_2711_ = v_isSharedCheck_2722_;
goto v_resetjp_2709_;
}
v_resetjp_2709_:
{
lean_object* v___x_2712_; lean_object* v___x_2714_; 
v___x_2712_ = lean_unsigned_to_nat(3u);
if (v_isShared_2711_ == 0)
{
lean_ctor_set(v___x_2710_, 4, v_l_2665_);
lean_ctor_set(v___x_2710_, 3, v_l_2665_);
lean_ctor_set(v___x_2710_, 2, v_v_2703_);
lean_ctor_set(v___x_2710_, 1, v_k_2702_);
lean_ctor_set(v___x_2710_, 0, v___x_2574_);
v___x_2714_ = v___x_2710_;
goto v_reusejp_2713_;
}
else
{
lean_object* v_reuseFailAlloc_2721_; 
v_reuseFailAlloc_2721_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2721_, 0, v___x_2574_);
lean_ctor_set(v_reuseFailAlloc_2721_, 1, v_k_2702_);
lean_ctor_set(v_reuseFailAlloc_2721_, 2, v_v_2703_);
lean_ctor_set(v_reuseFailAlloc_2721_, 3, v_l_2665_);
lean_ctor_set(v_reuseFailAlloc_2721_, 4, v_l_2665_);
v___x_2714_ = v_reuseFailAlloc_2721_;
goto v_reusejp_2713_;
}
v_reusejp_2713_:
{
lean_object* v___x_2716_; 
if (v_isShared_2706_ == 0)
{
lean_ctor_set(v___x_2705_, 4, v_l_2665_);
lean_ctor_set(v___x_2705_, 2, v_v_2565_);
lean_ctor_set(v___x_2705_, 1, v_k_2564_);
lean_ctor_set(v___x_2705_, 0, v___x_2574_);
v___x_2716_ = v___x_2705_;
goto v_reusejp_2715_;
}
else
{
lean_object* v_reuseFailAlloc_2720_; 
v_reuseFailAlloc_2720_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2720_, 0, v___x_2574_);
lean_ctor_set(v_reuseFailAlloc_2720_, 1, v_k_2564_);
lean_ctor_set(v_reuseFailAlloc_2720_, 2, v_v_2565_);
lean_ctor_set(v_reuseFailAlloc_2720_, 3, v_l_2665_);
lean_ctor_set(v_reuseFailAlloc_2720_, 4, v_l_2665_);
v___x_2716_ = v_reuseFailAlloc_2720_;
goto v_reusejp_2715_;
}
v_reusejp_2715_:
{
lean_object* v___x_2718_; 
if (v_isShared_2570_ == 0)
{
lean_ctor_set(v___x_2569_, 4, v___x_2716_);
lean_ctor_set(v___x_2569_, 3, v___x_2714_);
lean_ctor_set(v___x_2569_, 2, v_v_2708_);
lean_ctor_set(v___x_2569_, 1, v_k_2707_);
lean_ctor_set(v___x_2569_, 0, v___x_2712_);
v___x_2718_ = v___x_2569_;
goto v_reusejp_2717_;
}
else
{
lean_object* v_reuseFailAlloc_2719_; 
v_reuseFailAlloc_2719_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2719_, 0, v___x_2712_);
lean_ctor_set(v_reuseFailAlloc_2719_, 1, v_k_2707_);
lean_ctor_set(v_reuseFailAlloc_2719_, 2, v_v_2708_);
lean_ctor_set(v_reuseFailAlloc_2719_, 3, v___x_2714_);
lean_ctor_set(v_reuseFailAlloc_2719_, 4, v___x_2716_);
v___x_2718_ = v_reuseFailAlloc_2719_;
goto v_reusejp_2717_;
}
v_reusejp_2717_:
{
return v___x_2718_;
}
}
}
}
}
}
else
{
lean_object* v___x_2730_; lean_object* v___x_2732_; 
v___x_2730_ = lean_unsigned_to_nat(2u);
if (v_isShared_2570_ == 0)
{
lean_ctor_set(v___x_2569_, 4, v_r_2701_);
lean_ctor_set(v___x_2569_, 0, v___x_2730_);
v___x_2732_ = v___x_2569_;
goto v_reusejp_2731_;
}
else
{
lean_object* v_reuseFailAlloc_2733_; 
v_reuseFailAlloc_2733_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2733_, 0, v___x_2730_);
lean_ctor_set(v_reuseFailAlloc_2733_, 1, v_k_2564_);
lean_ctor_set(v_reuseFailAlloc_2733_, 2, v_v_2565_);
lean_ctor_set(v_reuseFailAlloc_2733_, 3, v_l_2566_);
lean_ctor_set(v_reuseFailAlloc_2733_, 4, v_r_2701_);
v___x_2732_ = v_reuseFailAlloc_2733_;
goto v_reusejp_2731_;
}
v_reusejp_2731_:
{
return v___x_2732_;
}
}
}
}
else
{
lean_object* v___x_2735_; 
if (v_isShared_2570_ == 0)
{
lean_ctor_set(v___x_2569_, 4, v_l_2566_);
lean_ctor_set(v___x_2569_, 0, v___x_2574_);
v___x_2735_ = v___x_2569_;
goto v_reusejp_2734_;
}
else
{
lean_object* v_reuseFailAlloc_2736_; 
v_reuseFailAlloc_2736_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2736_, 0, v___x_2574_);
lean_ctor_set(v_reuseFailAlloc_2736_, 1, v_k_2564_);
lean_ctor_set(v_reuseFailAlloc_2736_, 2, v_v_2565_);
lean_ctor_set(v_reuseFailAlloc_2736_, 3, v_l_2566_);
lean_ctor_set(v_reuseFailAlloc_2736_, 4, v_l_2566_);
v___x_2735_ = v_reuseFailAlloc_2736_;
goto v_reusejp_2734_;
}
v_reusejp_2734_:
{
return v___x_2735_;
}
}
}
}
else
{
lean_del_object(v___x_2569_);
lean_dec(v_v_2565_);
lean_dec(v_k_2564_);
if (lean_obj_tag(v_l_2566_) == 0)
{
if (lean_obj_tag(v_r_2567_) == 0)
{
lean_object* v_size_2737_; lean_object* v_k_2738_; lean_object* v_v_2739_; lean_object* v_l_2740_; lean_object* v_r_2741_; lean_object* v_size_2742_; lean_object* v_k_2743_; lean_object* v_v_2744_; lean_object* v_l_2745_; lean_object* v_r_2746_; lean_object* v___x_2747_; uint8_t v___x_2748_; 
v_size_2737_ = lean_ctor_get(v_l_2566_, 0);
v_k_2738_ = lean_ctor_get(v_l_2566_, 1);
v_v_2739_ = lean_ctor_get(v_l_2566_, 2);
v_l_2740_ = lean_ctor_get(v_l_2566_, 3);
v_r_2741_ = lean_ctor_get(v_l_2566_, 4);
lean_inc(v_r_2741_);
v_size_2742_ = lean_ctor_get(v_r_2567_, 0);
v_k_2743_ = lean_ctor_get(v_r_2567_, 1);
v_v_2744_ = lean_ctor_get(v_r_2567_, 2);
v_l_2745_ = lean_ctor_get(v_r_2567_, 3);
lean_inc(v_l_2745_);
v_r_2746_ = lean_ctor_get(v_r_2567_, 4);
v___x_2747_ = lean_unsigned_to_nat(1u);
v___x_2748_ = lean_nat_dec_lt(v_size_2737_, v_size_2742_);
if (v___x_2748_ == 0)
{
lean_object* v___x_2750_; uint8_t v_isShared_2751_; uint8_t v_isSharedCheck_2884_; 
lean_inc(v_l_2740_);
lean_inc(v_v_2739_);
lean_inc(v_k_2738_);
v_isSharedCheck_2884_ = !lean_is_exclusive(v_l_2566_);
if (v_isSharedCheck_2884_ == 0)
{
lean_object* v_unused_2885_; lean_object* v_unused_2886_; lean_object* v_unused_2887_; lean_object* v_unused_2888_; lean_object* v_unused_2889_; 
v_unused_2885_ = lean_ctor_get(v_l_2566_, 4);
lean_dec(v_unused_2885_);
v_unused_2886_ = lean_ctor_get(v_l_2566_, 3);
lean_dec(v_unused_2886_);
v_unused_2887_ = lean_ctor_get(v_l_2566_, 2);
lean_dec(v_unused_2887_);
v_unused_2888_ = lean_ctor_get(v_l_2566_, 1);
lean_dec(v_unused_2888_);
v_unused_2889_ = lean_ctor_get(v_l_2566_, 0);
lean_dec(v_unused_2889_);
v___x_2750_ = v_l_2566_;
v_isShared_2751_ = v_isSharedCheck_2884_;
goto v_resetjp_2749_;
}
else
{
lean_dec(v_l_2566_);
v___x_2750_ = lean_box(0);
v_isShared_2751_ = v_isSharedCheck_2884_;
goto v_resetjp_2749_;
}
v_resetjp_2749_:
{
lean_object* v___x_2752_; lean_object* v_tree_2753_; 
v___x_2752_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_2738_, v_v_2739_, v_l_2740_, v_r_2741_);
v_tree_2753_ = lean_ctor_get(v___x_2752_, 2);
if (lean_obj_tag(v_tree_2753_) == 0)
{
lean_object* v_k_2754_; lean_object* v_v_2755_; lean_object* v_size_2756_; lean_object* v___x_2757_; lean_object* v___x_2758_; uint8_t v___x_2759_; 
lean_inc_ref(v_tree_2753_);
v_k_2754_ = lean_ctor_get(v___x_2752_, 0);
lean_inc(v_k_2754_);
v_v_2755_ = lean_ctor_get(v___x_2752_, 1);
lean_inc(v_v_2755_);
lean_dec_ref(v___x_2752_);
v_size_2756_ = lean_ctor_get(v_tree_2753_, 0);
v___x_2757_ = lean_unsigned_to_nat(3u);
v___x_2758_ = lean_nat_mul(v___x_2757_, v_size_2756_);
v___x_2759_ = lean_nat_dec_lt(v___x_2758_, v_size_2742_);
lean_dec(v___x_2758_);
if (v___x_2759_ == 0)
{
lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2763_; 
lean_dec(v_l_2745_);
v___x_2760_ = lean_nat_add(v___x_2747_, v_size_2756_);
v___x_2761_ = lean_nat_add(v___x_2760_, v_size_2742_);
lean_dec(v___x_2760_);
if (v_isShared_2751_ == 0)
{
lean_ctor_set(v___x_2750_, 4, v_r_2567_);
lean_ctor_set(v___x_2750_, 3, v_tree_2753_);
lean_ctor_set(v___x_2750_, 2, v_v_2755_);
lean_ctor_set(v___x_2750_, 1, v_k_2754_);
lean_ctor_set(v___x_2750_, 0, v___x_2761_);
v___x_2763_ = v___x_2750_;
goto v_reusejp_2762_;
}
else
{
lean_object* v_reuseFailAlloc_2764_; 
v_reuseFailAlloc_2764_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2764_, 0, v___x_2761_);
lean_ctor_set(v_reuseFailAlloc_2764_, 1, v_k_2754_);
lean_ctor_set(v_reuseFailAlloc_2764_, 2, v_v_2755_);
lean_ctor_set(v_reuseFailAlloc_2764_, 3, v_tree_2753_);
lean_ctor_set(v_reuseFailAlloc_2764_, 4, v_r_2567_);
v___x_2763_ = v_reuseFailAlloc_2764_;
goto v_reusejp_2762_;
}
v_reusejp_2762_:
{
return v___x_2763_;
}
}
else
{
lean_object* v___x_2766_; uint8_t v_isShared_2767_; uint8_t v_isSharedCheck_2819_; 
lean_inc(v_r_2746_);
lean_inc(v_v_2744_);
lean_inc(v_k_2743_);
lean_inc(v_size_2742_);
v_isSharedCheck_2819_ = !lean_is_exclusive(v_r_2567_);
if (v_isSharedCheck_2819_ == 0)
{
lean_object* v_unused_2820_; lean_object* v_unused_2821_; lean_object* v_unused_2822_; lean_object* v_unused_2823_; lean_object* v_unused_2824_; 
v_unused_2820_ = lean_ctor_get(v_r_2567_, 4);
lean_dec(v_unused_2820_);
v_unused_2821_ = lean_ctor_get(v_r_2567_, 3);
lean_dec(v_unused_2821_);
v_unused_2822_ = lean_ctor_get(v_r_2567_, 2);
lean_dec(v_unused_2822_);
v_unused_2823_ = lean_ctor_get(v_r_2567_, 1);
lean_dec(v_unused_2823_);
v_unused_2824_ = lean_ctor_get(v_r_2567_, 0);
lean_dec(v_unused_2824_);
v___x_2766_ = v_r_2567_;
v_isShared_2767_ = v_isSharedCheck_2819_;
goto v_resetjp_2765_;
}
else
{
lean_dec(v_r_2567_);
v___x_2766_ = lean_box(0);
v_isShared_2767_ = v_isSharedCheck_2819_;
goto v_resetjp_2765_;
}
v_resetjp_2765_:
{
lean_object* v_size_2768_; lean_object* v_k_2769_; lean_object* v_v_2770_; lean_object* v_l_2771_; lean_object* v_r_2772_; lean_object* v_size_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; uint8_t v___x_2776_; 
v_size_2768_ = lean_ctor_get(v_l_2745_, 0);
v_k_2769_ = lean_ctor_get(v_l_2745_, 1);
v_v_2770_ = lean_ctor_get(v_l_2745_, 2);
v_l_2771_ = lean_ctor_get(v_l_2745_, 3);
v_r_2772_ = lean_ctor_get(v_l_2745_, 4);
v_size_2773_ = lean_ctor_get(v_r_2746_, 0);
v___x_2774_ = lean_unsigned_to_nat(2u);
v___x_2775_ = lean_nat_mul(v___x_2774_, v_size_2773_);
v___x_2776_ = lean_nat_dec_lt(v_size_2768_, v___x_2775_);
lean_dec(v___x_2775_);
if (v___x_2776_ == 0)
{
lean_object* v___x_2778_; uint8_t v_isShared_2779_; uint8_t v_isSharedCheck_2804_; 
lean_inc(v_r_2772_);
lean_inc(v_l_2771_);
lean_inc(v_v_2770_);
lean_inc(v_k_2769_);
v_isSharedCheck_2804_ = !lean_is_exclusive(v_l_2745_);
if (v_isSharedCheck_2804_ == 0)
{
lean_object* v_unused_2805_; lean_object* v_unused_2806_; lean_object* v_unused_2807_; lean_object* v_unused_2808_; lean_object* v_unused_2809_; 
v_unused_2805_ = lean_ctor_get(v_l_2745_, 4);
lean_dec(v_unused_2805_);
v_unused_2806_ = lean_ctor_get(v_l_2745_, 3);
lean_dec(v_unused_2806_);
v_unused_2807_ = lean_ctor_get(v_l_2745_, 2);
lean_dec(v_unused_2807_);
v_unused_2808_ = lean_ctor_get(v_l_2745_, 1);
lean_dec(v_unused_2808_);
v_unused_2809_ = lean_ctor_get(v_l_2745_, 0);
lean_dec(v_unused_2809_);
v___x_2778_ = v_l_2745_;
v_isShared_2779_ = v_isSharedCheck_2804_;
goto v_resetjp_2777_;
}
else
{
lean_dec(v_l_2745_);
v___x_2778_ = lean_box(0);
v_isShared_2779_ = v_isSharedCheck_2804_;
goto v_resetjp_2777_;
}
v_resetjp_2777_:
{
lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___y_2783_; lean_object* v___y_2784_; lean_object* v___y_2785_; lean_object* v___y_2794_; 
v___x_2780_ = lean_nat_add(v___x_2747_, v_size_2756_);
v___x_2781_ = lean_nat_add(v___x_2780_, v_size_2742_);
lean_dec(v_size_2742_);
if (lean_obj_tag(v_l_2771_) == 0)
{
lean_object* v_size_2802_; 
v_size_2802_ = lean_ctor_get(v_l_2771_, 0);
lean_inc(v_size_2802_);
v___y_2794_ = v_size_2802_;
goto v___jp_2793_;
}
else
{
lean_object* v___x_2803_; 
v___x_2803_ = lean_unsigned_to_nat(0u);
v___y_2794_ = v___x_2803_;
goto v___jp_2793_;
}
v___jp_2782_:
{
lean_object* v___x_2786_; lean_object* v___x_2788_; 
v___x_2786_ = lean_nat_add(v___y_2784_, v___y_2785_);
lean_dec(v___y_2785_);
lean_dec(v___y_2784_);
if (v_isShared_2779_ == 0)
{
lean_ctor_set(v___x_2778_, 4, v_r_2746_);
lean_ctor_set(v___x_2778_, 3, v_r_2772_);
lean_ctor_set(v___x_2778_, 2, v_v_2744_);
lean_ctor_set(v___x_2778_, 1, v_k_2743_);
lean_ctor_set(v___x_2778_, 0, v___x_2786_);
v___x_2788_ = v___x_2778_;
goto v_reusejp_2787_;
}
else
{
lean_object* v_reuseFailAlloc_2792_; 
v_reuseFailAlloc_2792_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2792_, 0, v___x_2786_);
lean_ctor_set(v_reuseFailAlloc_2792_, 1, v_k_2743_);
lean_ctor_set(v_reuseFailAlloc_2792_, 2, v_v_2744_);
lean_ctor_set(v_reuseFailAlloc_2792_, 3, v_r_2772_);
lean_ctor_set(v_reuseFailAlloc_2792_, 4, v_r_2746_);
v___x_2788_ = v_reuseFailAlloc_2792_;
goto v_reusejp_2787_;
}
v_reusejp_2787_:
{
lean_object* v___x_2790_; 
if (v_isShared_2767_ == 0)
{
lean_ctor_set(v___x_2766_, 4, v___x_2788_);
lean_ctor_set(v___x_2766_, 3, v___y_2783_);
lean_ctor_set(v___x_2766_, 2, v_v_2770_);
lean_ctor_set(v___x_2766_, 1, v_k_2769_);
lean_ctor_set(v___x_2766_, 0, v___x_2781_);
v___x_2790_ = v___x_2766_;
goto v_reusejp_2789_;
}
else
{
lean_object* v_reuseFailAlloc_2791_; 
v_reuseFailAlloc_2791_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2791_, 0, v___x_2781_);
lean_ctor_set(v_reuseFailAlloc_2791_, 1, v_k_2769_);
lean_ctor_set(v_reuseFailAlloc_2791_, 2, v_v_2770_);
lean_ctor_set(v_reuseFailAlloc_2791_, 3, v___y_2783_);
lean_ctor_set(v_reuseFailAlloc_2791_, 4, v___x_2788_);
v___x_2790_ = v_reuseFailAlloc_2791_;
goto v_reusejp_2789_;
}
v_reusejp_2789_:
{
return v___x_2790_;
}
}
}
v___jp_2793_:
{
lean_object* v___x_2795_; lean_object* v___x_2797_; 
v___x_2795_ = lean_nat_add(v___x_2780_, v___y_2794_);
lean_dec(v___y_2794_);
lean_dec(v___x_2780_);
if (v_isShared_2751_ == 0)
{
lean_ctor_set(v___x_2750_, 4, v_l_2771_);
lean_ctor_set(v___x_2750_, 3, v_tree_2753_);
lean_ctor_set(v___x_2750_, 2, v_v_2755_);
lean_ctor_set(v___x_2750_, 1, v_k_2754_);
lean_ctor_set(v___x_2750_, 0, v___x_2795_);
v___x_2797_ = v___x_2750_;
goto v_reusejp_2796_;
}
else
{
lean_object* v_reuseFailAlloc_2801_; 
v_reuseFailAlloc_2801_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2801_, 0, v___x_2795_);
lean_ctor_set(v_reuseFailAlloc_2801_, 1, v_k_2754_);
lean_ctor_set(v_reuseFailAlloc_2801_, 2, v_v_2755_);
lean_ctor_set(v_reuseFailAlloc_2801_, 3, v_tree_2753_);
lean_ctor_set(v_reuseFailAlloc_2801_, 4, v_l_2771_);
v___x_2797_ = v_reuseFailAlloc_2801_;
goto v_reusejp_2796_;
}
v_reusejp_2796_:
{
lean_object* v___x_2798_; 
v___x_2798_ = lean_nat_add(v___x_2747_, v_size_2773_);
if (lean_obj_tag(v_r_2772_) == 0)
{
lean_object* v_size_2799_; 
v_size_2799_ = lean_ctor_get(v_r_2772_, 0);
lean_inc(v_size_2799_);
v___y_2783_ = v___x_2797_;
v___y_2784_ = v___x_2798_;
v___y_2785_ = v_size_2799_;
goto v___jp_2782_;
}
else
{
lean_object* v___x_2800_; 
v___x_2800_ = lean_unsigned_to_nat(0u);
v___y_2783_ = v___x_2797_;
v___y_2784_ = v___x_2798_;
v___y_2785_ = v___x_2800_;
goto v___jp_2782_;
}
}
}
}
}
else
{
lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2814_; 
v___x_2810_ = lean_nat_add(v___x_2747_, v_size_2756_);
v___x_2811_ = lean_nat_add(v___x_2810_, v_size_2742_);
lean_dec(v_size_2742_);
v___x_2812_ = lean_nat_add(v___x_2810_, v_size_2768_);
lean_dec(v___x_2810_);
if (v_isShared_2767_ == 0)
{
lean_ctor_set(v___x_2766_, 4, v_l_2745_);
lean_ctor_set(v___x_2766_, 3, v_tree_2753_);
lean_ctor_set(v___x_2766_, 2, v_v_2755_);
lean_ctor_set(v___x_2766_, 1, v_k_2754_);
lean_ctor_set(v___x_2766_, 0, v___x_2812_);
v___x_2814_ = v___x_2766_;
goto v_reusejp_2813_;
}
else
{
lean_object* v_reuseFailAlloc_2818_; 
v_reuseFailAlloc_2818_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2818_, 0, v___x_2812_);
lean_ctor_set(v_reuseFailAlloc_2818_, 1, v_k_2754_);
lean_ctor_set(v_reuseFailAlloc_2818_, 2, v_v_2755_);
lean_ctor_set(v_reuseFailAlloc_2818_, 3, v_tree_2753_);
lean_ctor_set(v_reuseFailAlloc_2818_, 4, v_l_2745_);
v___x_2814_ = v_reuseFailAlloc_2818_;
goto v_reusejp_2813_;
}
v_reusejp_2813_:
{
lean_object* v___x_2816_; 
if (v_isShared_2751_ == 0)
{
lean_ctor_set(v___x_2750_, 4, v_r_2746_);
lean_ctor_set(v___x_2750_, 3, v___x_2814_);
lean_ctor_set(v___x_2750_, 2, v_v_2744_);
lean_ctor_set(v___x_2750_, 1, v_k_2743_);
lean_ctor_set(v___x_2750_, 0, v___x_2811_);
v___x_2816_ = v___x_2750_;
goto v_reusejp_2815_;
}
else
{
lean_object* v_reuseFailAlloc_2817_; 
v_reuseFailAlloc_2817_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2817_, 0, v___x_2811_);
lean_ctor_set(v_reuseFailAlloc_2817_, 1, v_k_2743_);
lean_ctor_set(v_reuseFailAlloc_2817_, 2, v_v_2744_);
lean_ctor_set(v_reuseFailAlloc_2817_, 3, v___x_2814_);
lean_ctor_set(v_reuseFailAlloc_2817_, 4, v_r_2746_);
v___x_2816_ = v_reuseFailAlloc_2817_;
goto v_reusejp_2815_;
}
v_reusejp_2815_:
{
return v___x_2816_;
}
}
}
}
}
}
else
{
lean_object* v___x_2826_; uint8_t v_isShared_2827_; uint8_t v_isSharedCheck_2878_; 
lean_inc(v_r_2746_);
lean_inc(v_v_2744_);
lean_inc(v_k_2743_);
lean_inc(v_size_2742_);
v_isSharedCheck_2878_ = !lean_is_exclusive(v_r_2567_);
if (v_isSharedCheck_2878_ == 0)
{
lean_object* v_unused_2879_; lean_object* v_unused_2880_; lean_object* v_unused_2881_; lean_object* v_unused_2882_; lean_object* v_unused_2883_; 
v_unused_2879_ = lean_ctor_get(v_r_2567_, 4);
lean_dec(v_unused_2879_);
v_unused_2880_ = lean_ctor_get(v_r_2567_, 3);
lean_dec(v_unused_2880_);
v_unused_2881_ = lean_ctor_get(v_r_2567_, 2);
lean_dec(v_unused_2881_);
v_unused_2882_ = lean_ctor_get(v_r_2567_, 1);
lean_dec(v_unused_2882_);
v_unused_2883_ = lean_ctor_get(v_r_2567_, 0);
lean_dec(v_unused_2883_);
v___x_2826_ = v_r_2567_;
v_isShared_2827_ = v_isSharedCheck_2878_;
goto v_resetjp_2825_;
}
else
{
lean_dec(v_r_2567_);
v___x_2826_ = lean_box(0);
v_isShared_2827_ = v_isSharedCheck_2878_;
goto v_resetjp_2825_;
}
v_resetjp_2825_:
{
if (lean_obj_tag(v_l_2745_) == 0)
{
if (lean_obj_tag(v_r_2746_) == 0)
{
lean_object* v_k_2828_; lean_object* v_v_2829_; lean_object* v_size_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2834_; 
lean_inc(v_tree_2753_);
v_k_2828_ = lean_ctor_get(v___x_2752_, 0);
lean_inc(v_k_2828_);
v_v_2829_ = lean_ctor_get(v___x_2752_, 1);
lean_inc(v_v_2829_);
lean_dec_ref(v___x_2752_);
v_size_2830_ = lean_ctor_get(v_l_2745_, 0);
v___x_2831_ = lean_nat_add(v___x_2747_, v_size_2742_);
lean_dec(v_size_2742_);
v___x_2832_ = lean_nat_add(v___x_2747_, v_size_2830_);
if (v_isShared_2827_ == 0)
{
lean_ctor_set(v___x_2826_, 4, v_l_2745_);
lean_ctor_set(v___x_2826_, 3, v_tree_2753_);
lean_ctor_set(v___x_2826_, 2, v_v_2829_);
lean_ctor_set(v___x_2826_, 1, v_k_2828_);
lean_ctor_set(v___x_2826_, 0, v___x_2832_);
v___x_2834_ = v___x_2826_;
goto v_reusejp_2833_;
}
else
{
lean_object* v_reuseFailAlloc_2838_; 
v_reuseFailAlloc_2838_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2838_, 0, v___x_2832_);
lean_ctor_set(v_reuseFailAlloc_2838_, 1, v_k_2828_);
lean_ctor_set(v_reuseFailAlloc_2838_, 2, v_v_2829_);
lean_ctor_set(v_reuseFailAlloc_2838_, 3, v_tree_2753_);
lean_ctor_set(v_reuseFailAlloc_2838_, 4, v_l_2745_);
v___x_2834_ = v_reuseFailAlloc_2838_;
goto v_reusejp_2833_;
}
v_reusejp_2833_:
{
lean_object* v___x_2836_; 
if (v_isShared_2751_ == 0)
{
lean_ctor_set(v___x_2750_, 4, v_r_2746_);
lean_ctor_set(v___x_2750_, 3, v___x_2834_);
lean_ctor_set(v___x_2750_, 2, v_v_2744_);
lean_ctor_set(v___x_2750_, 1, v_k_2743_);
lean_ctor_set(v___x_2750_, 0, v___x_2831_);
v___x_2836_ = v___x_2750_;
goto v_reusejp_2835_;
}
else
{
lean_object* v_reuseFailAlloc_2837_; 
v_reuseFailAlloc_2837_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2837_, 0, v___x_2831_);
lean_ctor_set(v_reuseFailAlloc_2837_, 1, v_k_2743_);
lean_ctor_set(v_reuseFailAlloc_2837_, 2, v_v_2744_);
lean_ctor_set(v_reuseFailAlloc_2837_, 3, v___x_2834_);
lean_ctor_set(v_reuseFailAlloc_2837_, 4, v_r_2746_);
v___x_2836_ = v_reuseFailAlloc_2837_;
goto v_reusejp_2835_;
}
v_reusejp_2835_:
{
return v___x_2836_;
}
}
}
else
{
lean_object* v_k_2839_; lean_object* v_v_2840_; lean_object* v_k_2841_; lean_object* v_v_2842_; lean_object* v___x_2844_; uint8_t v_isShared_2845_; uint8_t v_isSharedCheck_2856_; 
lean_dec(v_size_2742_);
v_k_2839_ = lean_ctor_get(v___x_2752_, 0);
lean_inc(v_k_2839_);
v_v_2840_ = lean_ctor_get(v___x_2752_, 1);
lean_inc(v_v_2840_);
lean_dec_ref(v___x_2752_);
v_k_2841_ = lean_ctor_get(v_l_2745_, 1);
v_v_2842_ = lean_ctor_get(v_l_2745_, 2);
v_isSharedCheck_2856_ = !lean_is_exclusive(v_l_2745_);
if (v_isSharedCheck_2856_ == 0)
{
lean_object* v_unused_2857_; lean_object* v_unused_2858_; lean_object* v_unused_2859_; 
v_unused_2857_ = lean_ctor_get(v_l_2745_, 4);
lean_dec(v_unused_2857_);
v_unused_2858_ = lean_ctor_get(v_l_2745_, 3);
lean_dec(v_unused_2858_);
v_unused_2859_ = lean_ctor_get(v_l_2745_, 0);
lean_dec(v_unused_2859_);
v___x_2844_ = v_l_2745_;
v_isShared_2845_ = v_isSharedCheck_2856_;
goto v_resetjp_2843_;
}
else
{
lean_inc(v_v_2842_);
lean_inc(v_k_2841_);
lean_dec(v_l_2745_);
v___x_2844_ = lean_box(0);
v_isShared_2845_ = v_isSharedCheck_2856_;
goto v_resetjp_2843_;
}
v_resetjp_2843_:
{
lean_object* v___x_2846_; lean_object* v___x_2848_; 
v___x_2846_ = lean_unsigned_to_nat(3u);
if (v_isShared_2845_ == 0)
{
lean_ctor_set(v___x_2844_, 4, v_r_2746_);
lean_ctor_set(v___x_2844_, 3, v_r_2746_);
lean_ctor_set(v___x_2844_, 2, v_v_2840_);
lean_ctor_set(v___x_2844_, 1, v_k_2839_);
lean_ctor_set(v___x_2844_, 0, v___x_2747_);
v___x_2848_ = v___x_2844_;
goto v_reusejp_2847_;
}
else
{
lean_object* v_reuseFailAlloc_2855_; 
v_reuseFailAlloc_2855_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2855_, 0, v___x_2747_);
lean_ctor_set(v_reuseFailAlloc_2855_, 1, v_k_2839_);
lean_ctor_set(v_reuseFailAlloc_2855_, 2, v_v_2840_);
lean_ctor_set(v_reuseFailAlloc_2855_, 3, v_r_2746_);
lean_ctor_set(v_reuseFailAlloc_2855_, 4, v_r_2746_);
v___x_2848_ = v_reuseFailAlloc_2855_;
goto v_reusejp_2847_;
}
v_reusejp_2847_:
{
lean_object* v___x_2850_; 
if (v_isShared_2827_ == 0)
{
lean_ctor_set(v___x_2826_, 3, v_r_2746_);
lean_ctor_set(v___x_2826_, 0, v___x_2747_);
v___x_2850_ = v___x_2826_;
goto v_reusejp_2849_;
}
else
{
lean_object* v_reuseFailAlloc_2854_; 
v_reuseFailAlloc_2854_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2854_, 0, v___x_2747_);
lean_ctor_set(v_reuseFailAlloc_2854_, 1, v_k_2743_);
lean_ctor_set(v_reuseFailAlloc_2854_, 2, v_v_2744_);
lean_ctor_set(v_reuseFailAlloc_2854_, 3, v_r_2746_);
lean_ctor_set(v_reuseFailAlloc_2854_, 4, v_r_2746_);
v___x_2850_ = v_reuseFailAlloc_2854_;
goto v_reusejp_2849_;
}
v_reusejp_2849_:
{
lean_object* v___x_2852_; 
if (v_isShared_2751_ == 0)
{
lean_ctor_set(v___x_2750_, 4, v___x_2850_);
lean_ctor_set(v___x_2750_, 3, v___x_2848_);
lean_ctor_set(v___x_2750_, 2, v_v_2842_);
lean_ctor_set(v___x_2750_, 1, v_k_2841_);
lean_ctor_set(v___x_2750_, 0, v___x_2846_);
v___x_2852_ = v___x_2750_;
goto v_reusejp_2851_;
}
else
{
lean_object* v_reuseFailAlloc_2853_; 
v_reuseFailAlloc_2853_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2853_, 0, v___x_2846_);
lean_ctor_set(v_reuseFailAlloc_2853_, 1, v_k_2841_);
lean_ctor_set(v_reuseFailAlloc_2853_, 2, v_v_2842_);
lean_ctor_set(v_reuseFailAlloc_2853_, 3, v___x_2848_);
lean_ctor_set(v_reuseFailAlloc_2853_, 4, v___x_2850_);
v___x_2852_ = v_reuseFailAlloc_2853_;
goto v_reusejp_2851_;
}
v_reusejp_2851_:
{
return v___x_2852_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2746_) == 0)
{
lean_object* v_k_2860_; lean_object* v_v_2861_; lean_object* v___x_2862_; lean_object* v___x_2864_; 
lean_dec(v_size_2742_);
v_k_2860_ = lean_ctor_get(v___x_2752_, 0);
lean_inc(v_k_2860_);
v_v_2861_ = lean_ctor_get(v___x_2752_, 1);
lean_inc(v_v_2861_);
lean_dec_ref(v___x_2752_);
v___x_2862_ = lean_unsigned_to_nat(3u);
if (v_isShared_2827_ == 0)
{
lean_ctor_set(v___x_2826_, 4, v_l_2745_);
lean_ctor_set(v___x_2826_, 2, v_v_2861_);
lean_ctor_set(v___x_2826_, 1, v_k_2860_);
lean_ctor_set(v___x_2826_, 0, v___x_2747_);
v___x_2864_ = v___x_2826_;
goto v_reusejp_2863_;
}
else
{
lean_object* v_reuseFailAlloc_2868_; 
v_reuseFailAlloc_2868_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2868_, 0, v___x_2747_);
lean_ctor_set(v_reuseFailAlloc_2868_, 1, v_k_2860_);
lean_ctor_set(v_reuseFailAlloc_2868_, 2, v_v_2861_);
lean_ctor_set(v_reuseFailAlloc_2868_, 3, v_l_2745_);
lean_ctor_set(v_reuseFailAlloc_2868_, 4, v_l_2745_);
v___x_2864_ = v_reuseFailAlloc_2868_;
goto v_reusejp_2863_;
}
v_reusejp_2863_:
{
lean_object* v___x_2866_; 
if (v_isShared_2751_ == 0)
{
lean_ctor_set(v___x_2750_, 4, v_r_2746_);
lean_ctor_set(v___x_2750_, 3, v___x_2864_);
lean_ctor_set(v___x_2750_, 2, v_v_2744_);
lean_ctor_set(v___x_2750_, 1, v_k_2743_);
lean_ctor_set(v___x_2750_, 0, v___x_2862_);
v___x_2866_ = v___x_2750_;
goto v_reusejp_2865_;
}
else
{
lean_object* v_reuseFailAlloc_2867_; 
v_reuseFailAlloc_2867_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2867_, 0, v___x_2862_);
lean_ctor_set(v_reuseFailAlloc_2867_, 1, v_k_2743_);
lean_ctor_set(v_reuseFailAlloc_2867_, 2, v_v_2744_);
lean_ctor_set(v_reuseFailAlloc_2867_, 3, v___x_2864_);
lean_ctor_set(v_reuseFailAlloc_2867_, 4, v_r_2746_);
v___x_2866_ = v_reuseFailAlloc_2867_;
goto v_reusejp_2865_;
}
v_reusejp_2865_:
{
return v___x_2866_;
}
}
}
else
{
lean_object* v_k_2869_; lean_object* v_v_2870_; lean_object* v___x_2872_; 
v_k_2869_ = lean_ctor_get(v___x_2752_, 0);
lean_inc(v_k_2869_);
v_v_2870_ = lean_ctor_get(v___x_2752_, 1);
lean_inc(v_v_2870_);
lean_dec_ref(v___x_2752_);
if (v_isShared_2827_ == 0)
{
lean_ctor_set(v___x_2826_, 3, v_r_2746_);
v___x_2872_ = v___x_2826_;
goto v_reusejp_2871_;
}
else
{
lean_object* v_reuseFailAlloc_2877_; 
v_reuseFailAlloc_2877_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2877_, 0, v_size_2742_);
lean_ctor_set(v_reuseFailAlloc_2877_, 1, v_k_2743_);
lean_ctor_set(v_reuseFailAlloc_2877_, 2, v_v_2744_);
lean_ctor_set(v_reuseFailAlloc_2877_, 3, v_r_2746_);
lean_ctor_set(v_reuseFailAlloc_2877_, 4, v_r_2746_);
v___x_2872_ = v_reuseFailAlloc_2877_;
goto v_reusejp_2871_;
}
v_reusejp_2871_:
{
lean_object* v___x_2873_; lean_object* v___x_2875_; 
v___x_2873_ = lean_unsigned_to_nat(2u);
if (v_isShared_2751_ == 0)
{
lean_ctor_set(v___x_2750_, 4, v___x_2872_);
lean_ctor_set(v___x_2750_, 3, v_r_2746_);
lean_ctor_set(v___x_2750_, 2, v_v_2870_);
lean_ctor_set(v___x_2750_, 1, v_k_2869_);
lean_ctor_set(v___x_2750_, 0, v___x_2873_);
v___x_2875_ = v___x_2750_;
goto v_reusejp_2874_;
}
else
{
lean_object* v_reuseFailAlloc_2876_; 
v_reuseFailAlloc_2876_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2876_, 0, v___x_2873_);
lean_ctor_set(v_reuseFailAlloc_2876_, 1, v_k_2869_);
lean_ctor_set(v_reuseFailAlloc_2876_, 2, v_v_2870_);
lean_ctor_set(v_reuseFailAlloc_2876_, 3, v_r_2746_);
lean_ctor_set(v_reuseFailAlloc_2876_, 4, v___x_2872_);
v___x_2875_ = v_reuseFailAlloc_2876_;
goto v_reusejp_2874_;
}
v_reusejp_2874_:
{
return v___x_2875_;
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
lean_object* v___x_2891_; uint8_t v_isShared_2892_; uint8_t v_isSharedCheck_3042_; 
lean_inc(v_r_2746_);
lean_inc(v_v_2744_);
lean_inc(v_k_2743_);
v_isSharedCheck_3042_ = !lean_is_exclusive(v_r_2567_);
if (v_isSharedCheck_3042_ == 0)
{
lean_object* v_unused_3043_; lean_object* v_unused_3044_; lean_object* v_unused_3045_; lean_object* v_unused_3046_; lean_object* v_unused_3047_; 
v_unused_3043_ = lean_ctor_get(v_r_2567_, 4);
lean_dec(v_unused_3043_);
v_unused_3044_ = lean_ctor_get(v_r_2567_, 3);
lean_dec(v_unused_3044_);
v_unused_3045_ = lean_ctor_get(v_r_2567_, 2);
lean_dec(v_unused_3045_);
v_unused_3046_ = lean_ctor_get(v_r_2567_, 1);
lean_dec(v_unused_3046_);
v_unused_3047_ = lean_ctor_get(v_r_2567_, 0);
lean_dec(v_unused_3047_);
v___x_2891_ = v_r_2567_;
v_isShared_2892_ = v_isSharedCheck_3042_;
goto v_resetjp_2890_;
}
else
{
lean_dec(v_r_2567_);
v___x_2891_ = lean_box(0);
v_isShared_2892_ = v_isSharedCheck_3042_;
goto v_resetjp_2890_;
}
v_resetjp_2890_:
{
lean_object* v___x_2893_; lean_object* v_tree_2894_; 
v___x_2893_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_2743_, v_v_2744_, v_l_2745_, v_r_2746_);
v_tree_2894_ = lean_ctor_get(v___x_2893_, 2);
lean_inc(v_tree_2894_);
if (lean_obj_tag(v_tree_2894_) == 0)
{
lean_object* v_k_2895_; lean_object* v_v_2896_; lean_object* v_size_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; uint8_t v___x_2900_; 
v_k_2895_ = lean_ctor_get(v___x_2893_, 0);
lean_inc(v_k_2895_);
v_v_2896_ = lean_ctor_get(v___x_2893_, 1);
lean_inc(v_v_2896_);
lean_dec_ref(v___x_2893_);
v_size_2897_ = lean_ctor_get(v_tree_2894_, 0);
v___x_2898_ = lean_unsigned_to_nat(3u);
v___x_2899_ = lean_nat_mul(v___x_2898_, v_size_2897_);
v___x_2900_ = lean_nat_dec_lt(v___x_2899_, v_size_2737_);
lean_dec(v___x_2899_);
if (v___x_2900_ == 0)
{
lean_object* v___x_2901_; lean_object* v___x_2902_; lean_object* v___x_2904_; 
lean_dec(v_r_2741_);
v___x_2901_ = lean_nat_add(v___x_2747_, v_size_2737_);
v___x_2902_ = lean_nat_add(v___x_2901_, v_size_2897_);
lean_dec(v___x_2901_);
if (v_isShared_2892_ == 0)
{
lean_ctor_set(v___x_2891_, 4, v_tree_2894_);
lean_ctor_set(v___x_2891_, 3, v_l_2566_);
lean_ctor_set(v___x_2891_, 2, v_v_2896_);
lean_ctor_set(v___x_2891_, 1, v_k_2895_);
lean_ctor_set(v___x_2891_, 0, v___x_2902_);
v___x_2904_ = v___x_2891_;
goto v_reusejp_2903_;
}
else
{
lean_object* v_reuseFailAlloc_2905_; 
v_reuseFailAlloc_2905_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2905_, 0, v___x_2902_);
lean_ctor_set(v_reuseFailAlloc_2905_, 1, v_k_2895_);
lean_ctor_set(v_reuseFailAlloc_2905_, 2, v_v_2896_);
lean_ctor_set(v_reuseFailAlloc_2905_, 3, v_l_2566_);
lean_ctor_set(v_reuseFailAlloc_2905_, 4, v_tree_2894_);
v___x_2904_ = v_reuseFailAlloc_2905_;
goto v_reusejp_2903_;
}
v_reusejp_2903_:
{
return v___x_2904_;
}
}
else
{
lean_object* v___x_2907_; uint8_t v_isShared_2908_; uint8_t v_isSharedCheck_2971_; 
lean_inc(v_l_2740_);
lean_inc(v_v_2739_);
lean_inc(v_k_2738_);
lean_inc(v_size_2737_);
v_isSharedCheck_2971_ = !lean_is_exclusive(v_l_2566_);
if (v_isSharedCheck_2971_ == 0)
{
lean_object* v_unused_2972_; lean_object* v_unused_2973_; lean_object* v_unused_2974_; lean_object* v_unused_2975_; lean_object* v_unused_2976_; 
v_unused_2972_ = lean_ctor_get(v_l_2566_, 4);
lean_dec(v_unused_2972_);
v_unused_2973_ = lean_ctor_get(v_l_2566_, 3);
lean_dec(v_unused_2973_);
v_unused_2974_ = lean_ctor_get(v_l_2566_, 2);
lean_dec(v_unused_2974_);
v_unused_2975_ = lean_ctor_get(v_l_2566_, 1);
lean_dec(v_unused_2975_);
v_unused_2976_ = lean_ctor_get(v_l_2566_, 0);
lean_dec(v_unused_2976_);
v___x_2907_ = v_l_2566_;
v_isShared_2908_ = v_isSharedCheck_2971_;
goto v_resetjp_2906_;
}
else
{
lean_dec(v_l_2566_);
v___x_2907_ = lean_box(0);
v_isShared_2908_ = v_isSharedCheck_2971_;
goto v_resetjp_2906_;
}
v_resetjp_2906_:
{
lean_object* v_size_2909_; lean_object* v_size_2910_; lean_object* v_k_2911_; lean_object* v_v_2912_; lean_object* v_l_2913_; lean_object* v_r_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; uint8_t v___x_2917_; 
v_size_2909_ = lean_ctor_get(v_l_2740_, 0);
v_size_2910_ = lean_ctor_get(v_r_2741_, 0);
v_k_2911_ = lean_ctor_get(v_r_2741_, 1);
v_v_2912_ = lean_ctor_get(v_r_2741_, 2);
v_l_2913_ = lean_ctor_get(v_r_2741_, 3);
v_r_2914_ = lean_ctor_get(v_r_2741_, 4);
v___x_2915_ = lean_unsigned_to_nat(2u);
v___x_2916_ = lean_nat_mul(v___x_2915_, v_size_2909_);
v___x_2917_ = lean_nat_dec_lt(v_size_2910_, v___x_2916_);
lean_dec(v___x_2916_);
if (v___x_2917_ == 0)
{
lean_object* v___x_2919_; uint8_t v_isShared_2920_; uint8_t v_isSharedCheck_2955_; 
lean_inc(v_r_2914_);
lean_inc(v_l_2913_);
lean_inc(v_v_2912_);
lean_inc(v_k_2911_);
lean_del_object(v___x_2907_);
v_isSharedCheck_2955_ = !lean_is_exclusive(v_r_2741_);
if (v_isSharedCheck_2955_ == 0)
{
lean_object* v_unused_2956_; lean_object* v_unused_2957_; lean_object* v_unused_2958_; lean_object* v_unused_2959_; lean_object* v_unused_2960_; 
v_unused_2956_ = lean_ctor_get(v_r_2741_, 4);
lean_dec(v_unused_2956_);
v_unused_2957_ = lean_ctor_get(v_r_2741_, 3);
lean_dec(v_unused_2957_);
v_unused_2958_ = lean_ctor_get(v_r_2741_, 2);
lean_dec(v_unused_2958_);
v_unused_2959_ = lean_ctor_get(v_r_2741_, 1);
lean_dec(v_unused_2959_);
v_unused_2960_ = lean_ctor_get(v_r_2741_, 0);
lean_dec(v_unused_2960_);
v___x_2919_ = v_r_2741_;
v_isShared_2920_ = v_isSharedCheck_2955_;
goto v_resetjp_2918_;
}
else
{
lean_dec(v_r_2741_);
v___x_2919_ = lean_box(0);
v_isShared_2920_ = v_isSharedCheck_2955_;
goto v_resetjp_2918_;
}
v_resetjp_2918_:
{
lean_object* v___x_2921_; lean_object* v___x_2922_; lean_object* v___y_2924_; lean_object* v___y_2925_; lean_object* v___y_2926_; lean_object* v___x_2943_; lean_object* v___y_2945_; 
v___x_2921_ = lean_nat_add(v___x_2747_, v_size_2737_);
lean_dec(v_size_2737_);
v___x_2922_ = lean_nat_add(v___x_2921_, v_size_2897_);
lean_dec(v___x_2921_);
v___x_2943_ = lean_nat_add(v___x_2747_, v_size_2909_);
if (lean_obj_tag(v_l_2913_) == 0)
{
lean_object* v_size_2953_; 
v_size_2953_ = lean_ctor_get(v_l_2913_, 0);
lean_inc(v_size_2953_);
v___y_2945_ = v_size_2953_;
goto v___jp_2944_;
}
else
{
lean_object* v___x_2954_; 
v___x_2954_ = lean_unsigned_to_nat(0u);
v___y_2945_ = v___x_2954_;
goto v___jp_2944_;
}
v___jp_2923_:
{
lean_object* v___x_2927_; lean_object* v___x_2929_; 
v___x_2927_ = lean_nat_add(v___y_2925_, v___y_2926_);
lean_dec(v___y_2926_);
lean_dec(v___y_2925_);
lean_inc_ref(v_tree_2894_);
if (v_isShared_2920_ == 0)
{
lean_ctor_set(v___x_2919_, 4, v_tree_2894_);
lean_ctor_set(v___x_2919_, 3, v_r_2914_);
lean_ctor_set(v___x_2919_, 2, v_v_2896_);
lean_ctor_set(v___x_2919_, 1, v_k_2895_);
lean_ctor_set(v___x_2919_, 0, v___x_2927_);
v___x_2929_ = v___x_2919_;
goto v_reusejp_2928_;
}
else
{
lean_object* v_reuseFailAlloc_2942_; 
v_reuseFailAlloc_2942_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2942_, 0, v___x_2927_);
lean_ctor_set(v_reuseFailAlloc_2942_, 1, v_k_2895_);
lean_ctor_set(v_reuseFailAlloc_2942_, 2, v_v_2896_);
lean_ctor_set(v_reuseFailAlloc_2942_, 3, v_r_2914_);
lean_ctor_set(v_reuseFailAlloc_2942_, 4, v_tree_2894_);
v___x_2929_ = v_reuseFailAlloc_2942_;
goto v_reusejp_2928_;
}
v_reusejp_2928_:
{
lean_object* v___x_2931_; uint8_t v_isShared_2932_; uint8_t v_isSharedCheck_2936_; 
v_isSharedCheck_2936_ = !lean_is_exclusive(v_tree_2894_);
if (v_isSharedCheck_2936_ == 0)
{
lean_object* v_unused_2937_; lean_object* v_unused_2938_; lean_object* v_unused_2939_; lean_object* v_unused_2940_; lean_object* v_unused_2941_; 
v_unused_2937_ = lean_ctor_get(v_tree_2894_, 4);
lean_dec(v_unused_2937_);
v_unused_2938_ = lean_ctor_get(v_tree_2894_, 3);
lean_dec(v_unused_2938_);
v_unused_2939_ = lean_ctor_get(v_tree_2894_, 2);
lean_dec(v_unused_2939_);
v_unused_2940_ = lean_ctor_get(v_tree_2894_, 1);
lean_dec(v_unused_2940_);
v_unused_2941_ = lean_ctor_get(v_tree_2894_, 0);
lean_dec(v_unused_2941_);
v___x_2931_ = v_tree_2894_;
v_isShared_2932_ = v_isSharedCheck_2936_;
goto v_resetjp_2930_;
}
else
{
lean_dec(v_tree_2894_);
v___x_2931_ = lean_box(0);
v_isShared_2932_ = v_isSharedCheck_2936_;
goto v_resetjp_2930_;
}
v_resetjp_2930_:
{
lean_object* v___x_2934_; 
if (v_isShared_2932_ == 0)
{
lean_ctor_set(v___x_2931_, 4, v___x_2929_);
lean_ctor_set(v___x_2931_, 3, v___y_2924_);
lean_ctor_set(v___x_2931_, 2, v_v_2912_);
lean_ctor_set(v___x_2931_, 1, v_k_2911_);
lean_ctor_set(v___x_2931_, 0, v___x_2922_);
v___x_2934_ = v___x_2931_;
goto v_reusejp_2933_;
}
else
{
lean_object* v_reuseFailAlloc_2935_; 
v_reuseFailAlloc_2935_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2935_, 0, v___x_2922_);
lean_ctor_set(v_reuseFailAlloc_2935_, 1, v_k_2911_);
lean_ctor_set(v_reuseFailAlloc_2935_, 2, v_v_2912_);
lean_ctor_set(v_reuseFailAlloc_2935_, 3, v___y_2924_);
lean_ctor_set(v_reuseFailAlloc_2935_, 4, v___x_2929_);
v___x_2934_ = v_reuseFailAlloc_2935_;
goto v_reusejp_2933_;
}
v_reusejp_2933_:
{
return v___x_2934_;
}
}
}
}
v___jp_2944_:
{
lean_object* v___x_2946_; lean_object* v___x_2948_; 
v___x_2946_ = lean_nat_add(v___x_2943_, v___y_2945_);
lean_dec(v___y_2945_);
lean_dec(v___x_2943_);
if (v_isShared_2892_ == 0)
{
lean_ctor_set(v___x_2891_, 4, v_l_2913_);
lean_ctor_set(v___x_2891_, 3, v_l_2740_);
lean_ctor_set(v___x_2891_, 2, v_v_2739_);
lean_ctor_set(v___x_2891_, 1, v_k_2738_);
lean_ctor_set(v___x_2891_, 0, v___x_2946_);
v___x_2948_ = v___x_2891_;
goto v_reusejp_2947_;
}
else
{
lean_object* v_reuseFailAlloc_2952_; 
v_reuseFailAlloc_2952_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2952_, 0, v___x_2946_);
lean_ctor_set(v_reuseFailAlloc_2952_, 1, v_k_2738_);
lean_ctor_set(v_reuseFailAlloc_2952_, 2, v_v_2739_);
lean_ctor_set(v_reuseFailAlloc_2952_, 3, v_l_2740_);
lean_ctor_set(v_reuseFailAlloc_2952_, 4, v_l_2913_);
v___x_2948_ = v_reuseFailAlloc_2952_;
goto v_reusejp_2947_;
}
v_reusejp_2947_:
{
lean_object* v___x_2949_; 
v___x_2949_ = lean_nat_add(v___x_2747_, v_size_2897_);
if (lean_obj_tag(v_r_2914_) == 0)
{
lean_object* v_size_2950_; 
v_size_2950_ = lean_ctor_get(v_r_2914_, 0);
lean_inc(v_size_2950_);
v___y_2924_ = v___x_2948_;
v___y_2925_ = v___x_2949_;
v___y_2926_ = v_size_2950_;
goto v___jp_2923_;
}
else
{
lean_object* v___x_2951_; 
v___x_2951_ = lean_unsigned_to_nat(0u);
v___y_2924_ = v___x_2948_;
v___y_2925_ = v___x_2949_;
v___y_2926_ = v___x_2951_;
goto v___jp_2923_;
}
}
}
}
}
else
{
lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; lean_object* v___x_2966_; 
v___x_2961_ = lean_nat_add(v___x_2747_, v_size_2737_);
lean_dec(v_size_2737_);
v___x_2962_ = lean_nat_add(v___x_2961_, v_size_2897_);
lean_dec(v___x_2961_);
v___x_2963_ = lean_nat_add(v___x_2747_, v_size_2897_);
v___x_2964_ = lean_nat_add(v___x_2963_, v_size_2910_);
lean_dec(v___x_2963_);
if (v_isShared_2892_ == 0)
{
lean_ctor_set(v___x_2891_, 4, v_tree_2894_);
lean_ctor_set(v___x_2891_, 3, v_r_2741_);
lean_ctor_set(v___x_2891_, 2, v_v_2896_);
lean_ctor_set(v___x_2891_, 1, v_k_2895_);
lean_ctor_set(v___x_2891_, 0, v___x_2964_);
v___x_2966_ = v___x_2891_;
goto v_reusejp_2965_;
}
else
{
lean_object* v_reuseFailAlloc_2970_; 
v_reuseFailAlloc_2970_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2970_, 0, v___x_2964_);
lean_ctor_set(v_reuseFailAlloc_2970_, 1, v_k_2895_);
lean_ctor_set(v_reuseFailAlloc_2970_, 2, v_v_2896_);
lean_ctor_set(v_reuseFailAlloc_2970_, 3, v_r_2741_);
lean_ctor_set(v_reuseFailAlloc_2970_, 4, v_tree_2894_);
v___x_2966_ = v_reuseFailAlloc_2970_;
goto v_reusejp_2965_;
}
v_reusejp_2965_:
{
lean_object* v___x_2968_; 
if (v_isShared_2908_ == 0)
{
lean_ctor_set(v___x_2907_, 4, v___x_2966_);
lean_ctor_set(v___x_2907_, 0, v___x_2962_);
v___x_2968_ = v___x_2907_;
goto v_reusejp_2967_;
}
else
{
lean_object* v_reuseFailAlloc_2969_; 
v_reuseFailAlloc_2969_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2969_, 0, v___x_2962_);
lean_ctor_set(v_reuseFailAlloc_2969_, 1, v_k_2738_);
lean_ctor_set(v_reuseFailAlloc_2969_, 2, v_v_2739_);
lean_ctor_set(v_reuseFailAlloc_2969_, 3, v_l_2740_);
lean_ctor_set(v_reuseFailAlloc_2969_, 4, v___x_2966_);
v___x_2968_ = v_reuseFailAlloc_2969_;
goto v_reusejp_2967_;
}
v_reusejp_2967_:
{
return v___x_2968_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_2740_) == 0)
{
lean_object* v___x_2978_; uint8_t v_isShared_2979_; uint8_t v_isSharedCheck_3000_; 
lean_inc_ref(v_l_2740_);
lean_inc(v_v_2739_);
lean_inc(v_k_2738_);
lean_inc(v_size_2737_);
v_isSharedCheck_3000_ = !lean_is_exclusive(v_l_2566_);
if (v_isSharedCheck_3000_ == 0)
{
lean_object* v_unused_3001_; lean_object* v_unused_3002_; lean_object* v_unused_3003_; lean_object* v_unused_3004_; lean_object* v_unused_3005_; 
v_unused_3001_ = lean_ctor_get(v_l_2566_, 4);
lean_dec(v_unused_3001_);
v_unused_3002_ = lean_ctor_get(v_l_2566_, 3);
lean_dec(v_unused_3002_);
v_unused_3003_ = lean_ctor_get(v_l_2566_, 2);
lean_dec(v_unused_3003_);
v_unused_3004_ = lean_ctor_get(v_l_2566_, 1);
lean_dec(v_unused_3004_);
v_unused_3005_ = lean_ctor_get(v_l_2566_, 0);
lean_dec(v_unused_3005_);
v___x_2978_ = v_l_2566_;
v_isShared_2979_ = v_isSharedCheck_3000_;
goto v_resetjp_2977_;
}
else
{
lean_dec(v_l_2566_);
v___x_2978_ = lean_box(0);
v_isShared_2979_ = v_isSharedCheck_3000_;
goto v_resetjp_2977_;
}
v_resetjp_2977_:
{
if (lean_obj_tag(v_r_2741_) == 0)
{
lean_object* v_k_2980_; lean_object* v_v_2981_; lean_object* v_size_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2986_; 
v_k_2980_ = lean_ctor_get(v___x_2893_, 0);
lean_inc(v_k_2980_);
v_v_2981_ = lean_ctor_get(v___x_2893_, 1);
lean_inc(v_v_2981_);
lean_dec_ref(v___x_2893_);
v_size_2982_ = lean_ctor_get(v_r_2741_, 0);
v___x_2983_ = lean_nat_add(v___x_2747_, v_size_2737_);
lean_dec(v_size_2737_);
v___x_2984_ = lean_nat_add(v___x_2747_, v_size_2982_);
if (v_isShared_2892_ == 0)
{
lean_ctor_set(v___x_2891_, 4, v_tree_2894_);
lean_ctor_set(v___x_2891_, 3, v_r_2741_);
lean_ctor_set(v___x_2891_, 2, v_v_2981_);
lean_ctor_set(v___x_2891_, 1, v_k_2980_);
lean_ctor_set(v___x_2891_, 0, v___x_2984_);
v___x_2986_ = v___x_2891_;
goto v_reusejp_2985_;
}
else
{
lean_object* v_reuseFailAlloc_2990_; 
v_reuseFailAlloc_2990_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2990_, 0, v___x_2984_);
lean_ctor_set(v_reuseFailAlloc_2990_, 1, v_k_2980_);
lean_ctor_set(v_reuseFailAlloc_2990_, 2, v_v_2981_);
lean_ctor_set(v_reuseFailAlloc_2990_, 3, v_r_2741_);
lean_ctor_set(v_reuseFailAlloc_2990_, 4, v_tree_2894_);
v___x_2986_ = v_reuseFailAlloc_2990_;
goto v_reusejp_2985_;
}
v_reusejp_2985_:
{
lean_object* v___x_2988_; 
if (v_isShared_2979_ == 0)
{
lean_ctor_set(v___x_2978_, 4, v___x_2986_);
lean_ctor_set(v___x_2978_, 0, v___x_2983_);
v___x_2988_ = v___x_2978_;
goto v_reusejp_2987_;
}
else
{
lean_object* v_reuseFailAlloc_2989_; 
v_reuseFailAlloc_2989_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2989_, 0, v___x_2983_);
lean_ctor_set(v_reuseFailAlloc_2989_, 1, v_k_2738_);
lean_ctor_set(v_reuseFailAlloc_2989_, 2, v_v_2739_);
lean_ctor_set(v_reuseFailAlloc_2989_, 3, v_l_2740_);
lean_ctor_set(v_reuseFailAlloc_2989_, 4, v___x_2986_);
v___x_2988_ = v_reuseFailAlloc_2989_;
goto v_reusejp_2987_;
}
v_reusejp_2987_:
{
return v___x_2988_;
}
}
}
else
{
lean_object* v_k_2991_; lean_object* v_v_2992_; lean_object* v___x_2993_; lean_object* v___x_2995_; 
lean_dec(v_size_2737_);
v_k_2991_ = lean_ctor_get(v___x_2893_, 0);
lean_inc(v_k_2991_);
v_v_2992_ = lean_ctor_get(v___x_2893_, 1);
lean_inc(v_v_2992_);
lean_dec_ref(v___x_2893_);
v___x_2993_ = lean_unsigned_to_nat(3u);
if (v_isShared_2892_ == 0)
{
lean_ctor_set(v___x_2891_, 4, v_r_2741_);
lean_ctor_set(v___x_2891_, 3, v_r_2741_);
lean_ctor_set(v___x_2891_, 2, v_v_2992_);
lean_ctor_set(v___x_2891_, 1, v_k_2991_);
lean_ctor_set(v___x_2891_, 0, v___x_2747_);
v___x_2995_ = v___x_2891_;
goto v_reusejp_2994_;
}
else
{
lean_object* v_reuseFailAlloc_2999_; 
v_reuseFailAlloc_2999_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2999_, 0, v___x_2747_);
lean_ctor_set(v_reuseFailAlloc_2999_, 1, v_k_2991_);
lean_ctor_set(v_reuseFailAlloc_2999_, 2, v_v_2992_);
lean_ctor_set(v_reuseFailAlloc_2999_, 3, v_r_2741_);
lean_ctor_set(v_reuseFailAlloc_2999_, 4, v_r_2741_);
v___x_2995_ = v_reuseFailAlloc_2999_;
goto v_reusejp_2994_;
}
v_reusejp_2994_:
{
lean_object* v___x_2997_; 
if (v_isShared_2979_ == 0)
{
lean_ctor_set(v___x_2978_, 4, v___x_2995_);
lean_ctor_set(v___x_2978_, 0, v___x_2993_);
v___x_2997_ = v___x_2978_;
goto v_reusejp_2996_;
}
else
{
lean_object* v_reuseFailAlloc_2998_; 
v_reuseFailAlloc_2998_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2998_, 0, v___x_2993_);
lean_ctor_set(v_reuseFailAlloc_2998_, 1, v_k_2738_);
lean_ctor_set(v_reuseFailAlloc_2998_, 2, v_v_2739_);
lean_ctor_set(v_reuseFailAlloc_2998_, 3, v_l_2740_);
lean_ctor_set(v_reuseFailAlloc_2998_, 4, v___x_2995_);
v___x_2997_ = v_reuseFailAlloc_2998_;
goto v_reusejp_2996_;
}
v_reusejp_2996_:
{
return v___x_2997_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2741_) == 0)
{
lean_object* v___x_3007_; uint8_t v_isShared_3008_; uint8_t v_isSharedCheck_3030_; 
lean_inc(v_l_2740_);
lean_inc(v_v_2739_);
lean_inc(v_k_2738_);
v_isSharedCheck_3030_ = !lean_is_exclusive(v_l_2566_);
if (v_isSharedCheck_3030_ == 0)
{
lean_object* v_unused_3031_; lean_object* v_unused_3032_; lean_object* v_unused_3033_; lean_object* v_unused_3034_; lean_object* v_unused_3035_; 
v_unused_3031_ = lean_ctor_get(v_l_2566_, 4);
lean_dec(v_unused_3031_);
v_unused_3032_ = lean_ctor_get(v_l_2566_, 3);
lean_dec(v_unused_3032_);
v_unused_3033_ = lean_ctor_get(v_l_2566_, 2);
lean_dec(v_unused_3033_);
v_unused_3034_ = lean_ctor_get(v_l_2566_, 1);
lean_dec(v_unused_3034_);
v_unused_3035_ = lean_ctor_get(v_l_2566_, 0);
lean_dec(v_unused_3035_);
v___x_3007_ = v_l_2566_;
v_isShared_3008_ = v_isSharedCheck_3030_;
goto v_resetjp_3006_;
}
else
{
lean_dec(v_l_2566_);
v___x_3007_ = lean_box(0);
v_isShared_3008_ = v_isSharedCheck_3030_;
goto v_resetjp_3006_;
}
v_resetjp_3006_:
{
lean_object* v_k_3009_; lean_object* v_v_3010_; lean_object* v_k_3011_; lean_object* v_v_3012_; lean_object* v___x_3014_; uint8_t v_isShared_3015_; uint8_t v_isSharedCheck_3026_; 
v_k_3009_ = lean_ctor_get(v___x_2893_, 0);
lean_inc(v_k_3009_);
v_v_3010_ = lean_ctor_get(v___x_2893_, 1);
lean_inc(v_v_3010_);
lean_dec_ref(v___x_2893_);
v_k_3011_ = lean_ctor_get(v_r_2741_, 1);
v_v_3012_ = lean_ctor_get(v_r_2741_, 2);
v_isSharedCheck_3026_ = !lean_is_exclusive(v_r_2741_);
if (v_isSharedCheck_3026_ == 0)
{
lean_object* v_unused_3027_; lean_object* v_unused_3028_; lean_object* v_unused_3029_; 
v_unused_3027_ = lean_ctor_get(v_r_2741_, 4);
lean_dec(v_unused_3027_);
v_unused_3028_ = lean_ctor_get(v_r_2741_, 3);
lean_dec(v_unused_3028_);
v_unused_3029_ = lean_ctor_get(v_r_2741_, 0);
lean_dec(v_unused_3029_);
v___x_3014_ = v_r_2741_;
v_isShared_3015_ = v_isSharedCheck_3026_;
goto v_resetjp_3013_;
}
else
{
lean_inc(v_v_3012_);
lean_inc(v_k_3011_);
lean_dec(v_r_2741_);
v___x_3014_ = lean_box(0);
v_isShared_3015_ = v_isSharedCheck_3026_;
goto v_resetjp_3013_;
}
v_resetjp_3013_:
{
lean_object* v___x_3016_; lean_object* v___x_3018_; 
v___x_3016_ = lean_unsigned_to_nat(3u);
if (v_isShared_3015_ == 0)
{
lean_ctor_set(v___x_3014_, 4, v_l_2740_);
lean_ctor_set(v___x_3014_, 3, v_l_2740_);
lean_ctor_set(v___x_3014_, 2, v_v_2739_);
lean_ctor_set(v___x_3014_, 1, v_k_2738_);
lean_ctor_set(v___x_3014_, 0, v___x_2747_);
v___x_3018_ = v___x_3014_;
goto v_reusejp_3017_;
}
else
{
lean_object* v_reuseFailAlloc_3025_; 
v_reuseFailAlloc_3025_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3025_, 0, v___x_2747_);
lean_ctor_set(v_reuseFailAlloc_3025_, 1, v_k_2738_);
lean_ctor_set(v_reuseFailAlloc_3025_, 2, v_v_2739_);
lean_ctor_set(v_reuseFailAlloc_3025_, 3, v_l_2740_);
lean_ctor_set(v_reuseFailAlloc_3025_, 4, v_l_2740_);
v___x_3018_ = v_reuseFailAlloc_3025_;
goto v_reusejp_3017_;
}
v_reusejp_3017_:
{
lean_object* v___x_3020_; 
if (v_isShared_2892_ == 0)
{
lean_ctor_set(v___x_2891_, 4, v_l_2740_);
lean_ctor_set(v___x_2891_, 3, v_l_2740_);
lean_ctor_set(v___x_2891_, 2, v_v_3010_);
lean_ctor_set(v___x_2891_, 1, v_k_3009_);
lean_ctor_set(v___x_2891_, 0, v___x_2747_);
v___x_3020_ = v___x_2891_;
goto v_reusejp_3019_;
}
else
{
lean_object* v_reuseFailAlloc_3024_; 
v_reuseFailAlloc_3024_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3024_, 0, v___x_2747_);
lean_ctor_set(v_reuseFailAlloc_3024_, 1, v_k_3009_);
lean_ctor_set(v_reuseFailAlloc_3024_, 2, v_v_3010_);
lean_ctor_set(v_reuseFailAlloc_3024_, 3, v_l_2740_);
lean_ctor_set(v_reuseFailAlloc_3024_, 4, v_l_2740_);
v___x_3020_ = v_reuseFailAlloc_3024_;
goto v_reusejp_3019_;
}
v_reusejp_3019_:
{
lean_object* v___x_3022_; 
if (v_isShared_3008_ == 0)
{
lean_ctor_set(v___x_3007_, 4, v___x_3020_);
lean_ctor_set(v___x_3007_, 3, v___x_3018_);
lean_ctor_set(v___x_3007_, 2, v_v_3012_);
lean_ctor_set(v___x_3007_, 1, v_k_3011_);
lean_ctor_set(v___x_3007_, 0, v___x_3016_);
v___x_3022_ = v___x_3007_;
goto v_reusejp_3021_;
}
else
{
lean_object* v_reuseFailAlloc_3023_; 
v_reuseFailAlloc_3023_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3023_, 0, v___x_3016_);
lean_ctor_set(v_reuseFailAlloc_3023_, 1, v_k_3011_);
lean_ctor_set(v_reuseFailAlloc_3023_, 2, v_v_3012_);
lean_ctor_set(v_reuseFailAlloc_3023_, 3, v___x_3018_);
lean_ctor_set(v_reuseFailAlloc_3023_, 4, v___x_3020_);
v___x_3022_ = v_reuseFailAlloc_3023_;
goto v_reusejp_3021_;
}
v_reusejp_3021_:
{
return v___x_3022_;
}
}
}
}
}
}
else
{
lean_object* v_k_3036_; lean_object* v_v_3037_; lean_object* v___x_3038_; lean_object* v___x_3040_; 
v_k_3036_ = lean_ctor_get(v___x_2893_, 0);
lean_inc(v_k_3036_);
v_v_3037_ = lean_ctor_get(v___x_2893_, 1);
lean_inc(v_v_3037_);
lean_dec_ref(v___x_2893_);
v___x_3038_ = lean_unsigned_to_nat(2u);
if (v_isShared_2892_ == 0)
{
lean_ctor_set(v___x_2891_, 4, v_r_2741_);
lean_ctor_set(v___x_2891_, 3, v_l_2566_);
lean_ctor_set(v___x_2891_, 2, v_v_3037_);
lean_ctor_set(v___x_2891_, 1, v_k_3036_);
lean_ctor_set(v___x_2891_, 0, v___x_3038_);
v___x_3040_ = v___x_2891_;
goto v_reusejp_3039_;
}
else
{
lean_object* v_reuseFailAlloc_3041_; 
v_reuseFailAlloc_3041_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3041_, 0, v___x_3038_);
lean_ctor_set(v_reuseFailAlloc_3041_, 1, v_k_3036_);
lean_ctor_set(v_reuseFailAlloc_3041_, 2, v_v_3037_);
lean_ctor_set(v_reuseFailAlloc_3041_, 3, v_l_2566_);
lean_ctor_set(v_reuseFailAlloc_3041_, 4, v_r_2741_);
v___x_3040_ = v_reuseFailAlloc_3041_;
goto v_reusejp_3039_;
}
v_reusejp_3039_:
{
return v___x_3040_;
}
}
}
}
}
}
}
else
{
return v_l_2566_;
}
}
else
{
return v_r_2567_;
}
}
}
else
{
lean_object* v_impl_3048_; lean_object* v___x_3049_; 
v_impl_3048_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_2562_, v_l_2566_);
v___x_3049_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_3048_) == 0)
{
if (lean_obj_tag(v_r_2567_) == 0)
{
lean_object* v_size_3050_; lean_object* v_size_3051_; lean_object* v_k_3052_; lean_object* v_v_3053_; lean_object* v_l_3054_; lean_object* v_r_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; uint8_t v___x_3058_; 
v_size_3050_ = lean_ctor_get(v_impl_3048_, 0);
v_size_3051_ = lean_ctor_get(v_r_2567_, 0);
v_k_3052_ = lean_ctor_get(v_r_2567_, 1);
v_v_3053_ = lean_ctor_get(v_r_2567_, 2);
v_l_3054_ = lean_ctor_get(v_r_2567_, 3);
lean_inc(v_l_3054_);
v_r_3055_ = lean_ctor_get(v_r_2567_, 4);
v___x_3056_ = lean_unsigned_to_nat(3u);
v___x_3057_ = lean_nat_mul(v___x_3056_, v_size_3050_);
v___x_3058_ = lean_nat_dec_lt(v___x_3057_, v_size_3051_);
lean_dec(v___x_3057_);
if (v___x_3058_ == 0)
{
lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3062_; 
lean_dec(v_l_3054_);
v___x_3059_ = lean_nat_add(v___x_3049_, v_size_3050_);
v___x_3060_ = lean_nat_add(v___x_3059_, v_size_3051_);
lean_dec(v___x_3059_);
if (v_isShared_2570_ == 0)
{
lean_ctor_set(v___x_2569_, 3, v_impl_3048_);
lean_ctor_set(v___x_2569_, 0, v___x_3060_);
v___x_3062_ = v___x_2569_;
goto v_reusejp_3061_;
}
else
{
lean_object* v_reuseFailAlloc_3063_; 
v_reuseFailAlloc_3063_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3063_, 0, v___x_3060_);
lean_ctor_set(v_reuseFailAlloc_3063_, 1, v_k_2564_);
lean_ctor_set(v_reuseFailAlloc_3063_, 2, v_v_2565_);
lean_ctor_set(v_reuseFailAlloc_3063_, 3, v_impl_3048_);
lean_ctor_set(v_reuseFailAlloc_3063_, 4, v_r_2567_);
v___x_3062_ = v_reuseFailAlloc_3063_;
goto v_reusejp_3061_;
}
v_reusejp_3061_:
{
return v___x_3062_;
}
}
else
{
lean_object* v___x_3065_; uint8_t v_isShared_3066_; uint8_t v_isSharedCheck_3127_; 
lean_inc(v_r_3055_);
lean_inc(v_v_3053_);
lean_inc(v_k_3052_);
lean_inc(v_size_3051_);
v_isSharedCheck_3127_ = !lean_is_exclusive(v_r_2567_);
if (v_isSharedCheck_3127_ == 0)
{
lean_object* v_unused_3128_; lean_object* v_unused_3129_; lean_object* v_unused_3130_; lean_object* v_unused_3131_; lean_object* v_unused_3132_; 
v_unused_3128_ = lean_ctor_get(v_r_2567_, 4);
lean_dec(v_unused_3128_);
v_unused_3129_ = lean_ctor_get(v_r_2567_, 3);
lean_dec(v_unused_3129_);
v_unused_3130_ = lean_ctor_get(v_r_2567_, 2);
lean_dec(v_unused_3130_);
v_unused_3131_ = lean_ctor_get(v_r_2567_, 1);
lean_dec(v_unused_3131_);
v_unused_3132_ = lean_ctor_get(v_r_2567_, 0);
lean_dec(v_unused_3132_);
v___x_3065_ = v_r_2567_;
v_isShared_3066_ = v_isSharedCheck_3127_;
goto v_resetjp_3064_;
}
else
{
lean_dec(v_r_2567_);
v___x_3065_ = lean_box(0);
v_isShared_3066_ = v_isSharedCheck_3127_;
goto v_resetjp_3064_;
}
v_resetjp_3064_:
{
lean_object* v_size_3067_; lean_object* v_k_3068_; lean_object* v_v_3069_; lean_object* v_l_3070_; lean_object* v_r_3071_; lean_object* v_size_3072_; lean_object* v___x_3073_; lean_object* v___x_3074_; uint8_t v___x_3075_; 
v_size_3067_ = lean_ctor_get(v_l_3054_, 0);
v_k_3068_ = lean_ctor_get(v_l_3054_, 1);
v_v_3069_ = lean_ctor_get(v_l_3054_, 2);
v_l_3070_ = lean_ctor_get(v_l_3054_, 3);
v_r_3071_ = lean_ctor_get(v_l_3054_, 4);
v_size_3072_ = lean_ctor_get(v_r_3055_, 0);
v___x_3073_ = lean_unsigned_to_nat(2u);
v___x_3074_ = lean_nat_mul(v___x_3073_, v_size_3072_);
v___x_3075_ = lean_nat_dec_lt(v_size_3067_, v___x_3074_);
lean_dec(v___x_3074_);
if (v___x_3075_ == 0)
{
lean_object* v___x_3077_; uint8_t v_isShared_3078_; uint8_t v_isSharedCheck_3103_; 
lean_inc(v_r_3071_);
lean_inc(v_l_3070_);
lean_inc(v_v_3069_);
lean_inc(v_k_3068_);
v_isSharedCheck_3103_ = !lean_is_exclusive(v_l_3054_);
if (v_isSharedCheck_3103_ == 0)
{
lean_object* v_unused_3104_; lean_object* v_unused_3105_; lean_object* v_unused_3106_; lean_object* v_unused_3107_; lean_object* v_unused_3108_; 
v_unused_3104_ = lean_ctor_get(v_l_3054_, 4);
lean_dec(v_unused_3104_);
v_unused_3105_ = lean_ctor_get(v_l_3054_, 3);
lean_dec(v_unused_3105_);
v_unused_3106_ = lean_ctor_get(v_l_3054_, 2);
lean_dec(v_unused_3106_);
v_unused_3107_ = lean_ctor_get(v_l_3054_, 1);
lean_dec(v_unused_3107_);
v_unused_3108_ = lean_ctor_get(v_l_3054_, 0);
lean_dec(v_unused_3108_);
v___x_3077_ = v_l_3054_;
v_isShared_3078_ = v_isSharedCheck_3103_;
goto v_resetjp_3076_;
}
else
{
lean_dec(v_l_3054_);
v___x_3077_ = lean_box(0);
v_isShared_3078_ = v_isSharedCheck_3103_;
goto v_resetjp_3076_;
}
v_resetjp_3076_:
{
lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___y_3082_; lean_object* v___y_3083_; lean_object* v___y_3084_; lean_object* v___y_3093_; 
v___x_3079_ = lean_nat_add(v___x_3049_, v_size_3050_);
v___x_3080_ = lean_nat_add(v___x_3079_, v_size_3051_);
lean_dec(v_size_3051_);
if (lean_obj_tag(v_l_3070_) == 0)
{
lean_object* v_size_3101_; 
v_size_3101_ = lean_ctor_get(v_l_3070_, 0);
lean_inc(v_size_3101_);
v___y_3093_ = v_size_3101_;
goto v___jp_3092_;
}
else
{
lean_object* v___x_3102_; 
v___x_3102_ = lean_unsigned_to_nat(0u);
v___y_3093_ = v___x_3102_;
goto v___jp_3092_;
}
v___jp_3081_:
{
lean_object* v___x_3085_; lean_object* v___x_3087_; 
v___x_3085_ = lean_nat_add(v___y_3083_, v___y_3084_);
lean_dec(v___y_3084_);
lean_dec(v___y_3083_);
if (v_isShared_3078_ == 0)
{
lean_ctor_set(v___x_3077_, 4, v_r_3055_);
lean_ctor_set(v___x_3077_, 3, v_r_3071_);
lean_ctor_set(v___x_3077_, 2, v_v_3053_);
lean_ctor_set(v___x_3077_, 1, v_k_3052_);
lean_ctor_set(v___x_3077_, 0, v___x_3085_);
v___x_3087_ = v___x_3077_;
goto v_reusejp_3086_;
}
else
{
lean_object* v_reuseFailAlloc_3091_; 
v_reuseFailAlloc_3091_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3091_, 0, v___x_3085_);
lean_ctor_set(v_reuseFailAlloc_3091_, 1, v_k_3052_);
lean_ctor_set(v_reuseFailAlloc_3091_, 2, v_v_3053_);
lean_ctor_set(v_reuseFailAlloc_3091_, 3, v_r_3071_);
lean_ctor_set(v_reuseFailAlloc_3091_, 4, v_r_3055_);
v___x_3087_ = v_reuseFailAlloc_3091_;
goto v_reusejp_3086_;
}
v_reusejp_3086_:
{
lean_object* v___x_3089_; 
if (v_isShared_3066_ == 0)
{
lean_ctor_set(v___x_3065_, 4, v___x_3087_);
lean_ctor_set(v___x_3065_, 3, v___y_3082_);
lean_ctor_set(v___x_3065_, 2, v_v_3069_);
lean_ctor_set(v___x_3065_, 1, v_k_3068_);
lean_ctor_set(v___x_3065_, 0, v___x_3080_);
v___x_3089_ = v___x_3065_;
goto v_reusejp_3088_;
}
else
{
lean_object* v_reuseFailAlloc_3090_; 
v_reuseFailAlloc_3090_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3090_, 0, v___x_3080_);
lean_ctor_set(v_reuseFailAlloc_3090_, 1, v_k_3068_);
lean_ctor_set(v_reuseFailAlloc_3090_, 2, v_v_3069_);
lean_ctor_set(v_reuseFailAlloc_3090_, 3, v___y_3082_);
lean_ctor_set(v_reuseFailAlloc_3090_, 4, v___x_3087_);
v___x_3089_ = v_reuseFailAlloc_3090_;
goto v_reusejp_3088_;
}
v_reusejp_3088_:
{
return v___x_3089_;
}
}
}
v___jp_3092_:
{
lean_object* v___x_3094_; lean_object* v___x_3096_; 
v___x_3094_ = lean_nat_add(v___x_3079_, v___y_3093_);
lean_dec(v___y_3093_);
lean_dec(v___x_3079_);
if (v_isShared_2570_ == 0)
{
lean_ctor_set(v___x_2569_, 4, v_l_3070_);
lean_ctor_set(v___x_2569_, 3, v_impl_3048_);
lean_ctor_set(v___x_2569_, 0, v___x_3094_);
v___x_3096_ = v___x_2569_;
goto v_reusejp_3095_;
}
else
{
lean_object* v_reuseFailAlloc_3100_; 
v_reuseFailAlloc_3100_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3100_, 0, v___x_3094_);
lean_ctor_set(v_reuseFailAlloc_3100_, 1, v_k_2564_);
lean_ctor_set(v_reuseFailAlloc_3100_, 2, v_v_2565_);
lean_ctor_set(v_reuseFailAlloc_3100_, 3, v_impl_3048_);
lean_ctor_set(v_reuseFailAlloc_3100_, 4, v_l_3070_);
v___x_3096_ = v_reuseFailAlloc_3100_;
goto v_reusejp_3095_;
}
v_reusejp_3095_:
{
lean_object* v___x_3097_; 
v___x_3097_ = lean_nat_add(v___x_3049_, v_size_3072_);
if (lean_obj_tag(v_r_3071_) == 0)
{
lean_object* v_size_3098_; 
v_size_3098_ = lean_ctor_get(v_r_3071_, 0);
lean_inc(v_size_3098_);
v___y_3082_ = v___x_3096_;
v___y_3083_ = v___x_3097_;
v___y_3084_ = v_size_3098_;
goto v___jp_3081_;
}
else
{
lean_object* v___x_3099_; 
v___x_3099_ = lean_unsigned_to_nat(0u);
v___y_3082_ = v___x_3096_;
v___y_3083_ = v___x_3097_;
v___y_3084_ = v___x_3099_;
goto v___jp_3081_;
}
}
}
}
}
else
{
lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; lean_object* v___x_3113_; 
lean_del_object(v___x_2569_);
v___x_3109_ = lean_nat_add(v___x_3049_, v_size_3050_);
v___x_3110_ = lean_nat_add(v___x_3109_, v_size_3051_);
lean_dec(v_size_3051_);
v___x_3111_ = lean_nat_add(v___x_3109_, v_size_3067_);
lean_dec(v___x_3109_);
lean_inc_ref(v_impl_3048_);
if (v_isShared_3066_ == 0)
{
lean_ctor_set(v___x_3065_, 4, v_l_3054_);
lean_ctor_set(v___x_3065_, 3, v_impl_3048_);
lean_ctor_set(v___x_3065_, 2, v_v_2565_);
lean_ctor_set(v___x_3065_, 1, v_k_2564_);
lean_ctor_set(v___x_3065_, 0, v___x_3111_);
v___x_3113_ = v___x_3065_;
goto v_reusejp_3112_;
}
else
{
lean_object* v_reuseFailAlloc_3126_; 
v_reuseFailAlloc_3126_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3126_, 0, v___x_3111_);
lean_ctor_set(v_reuseFailAlloc_3126_, 1, v_k_2564_);
lean_ctor_set(v_reuseFailAlloc_3126_, 2, v_v_2565_);
lean_ctor_set(v_reuseFailAlloc_3126_, 3, v_impl_3048_);
lean_ctor_set(v_reuseFailAlloc_3126_, 4, v_l_3054_);
v___x_3113_ = v_reuseFailAlloc_3126_;
goto v_reusejp_3112_;
}
v_reusejp_3112_:
{
lean_object* v___x_3115_; uint8_t v_isShared_3116_; uint8_t v_isSharedCheck_3120_; 
v_isSharedCheck_3120_ = !lean_is_exclusive(v_impl_3048_);
if (v_isSharedCheck_3120_ == 0)
{
lean_object* v_unused_3121_; lean_object* v_unused_3122_; lean_object* v_unused_3123_; lean_object* v_unused_3124_; lean_object* v_unused_3125_; 
v_unused_3121_ = lean_ctor_get(v_impl_3048_, 4);
lean_dec(v_unused_3121_);
v_unused_3122_ = lean_ctor_get(v_impl_3048_, 3);
lean_dec(v_unused_3122_);
v_unused_3123_ = lean_ctor_get(v_impl_3048_, 2);
lean_dec(v_unused_3123_);
v_unused_3124_ = lean_ctor_get(v_impl_3048_, 1);
lean_dec(v_unused_3124_);
v_unused_3125_ = lean_ctor_get(v_impl_3048_, 0);
lean_dec(v_unused_3125_);
v___x_3115_ = v_impl_3048_;
v_isShared_3116_ = v_isSharedCheck_3120_;
goto v_resetjp_3114_;
}
else
{
lean_dec(v_impl_3048_);
v___x_3115_ = lean_box(0);
v_isShared_3116_ = v_isSharedCheck_3120_;
goto v_resetjp_3114_;
}
v_resetjp_3114_:
{
lean_object* v___x_3118_; 
if (v_isShared_3116_ == 0)
{
lean_ctor_set(v___x_3115_, 4, v_r_3055_);
lean_ctor_set(v___x_3115_, 3, v___x_3113_);
lean_ctor_set(v___x_3115_, 2, v_v_3053_);
lean_ctor_set(v___x_3115_, 1, v_k_3052_);
lean_ctor_set(v___x_3115_, 0, v___x_3110_);
v___x_3118_ = v___x_3115_;
goto v_reusejp_3117_;
}
else
{
lean_object* v_reuseFailAlloc_3119_; 
v_reuseFailAlloc_3119_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3119_, 0, v___x_3110_);
lean_ctor_set(v_reuseFailAlloc_3119_, 1, v_k_3052_);
lean_ctor_set(v_reuseFailAlloc_3119_, 2, v_v_3053_);
lean_ctor_set(v_reuseFailAlloc_3119_, 3, v___x_3113_);
lean_ctor_set(v_reuseFailAlloc_3119_, 4, v_r_3055_);
v___x_3118_ = v_reuseFailAlloc_3119_;
goto v_reusejp_3117_;
}
v_reusejp_3117_:
{
return v___x_3118_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_3133_; lean_object* v___x_3134_; lean_object* v___x_3136_; 
v_size_3133_ = lean_ctor_get(v_impl_3048_, 0);
v___x_3134_ = lean_nat_add(v___x_3049_, v_size_3133_);
if (v_isShared_2570_ == 0)
{
lean_ctor_set(v___x_2569_, 3, v_impl_3048_);
lean_ctor_set(v___x_2569_, 0, v___x_3134_);
v___x_3136_ = v___x_2569_;
goto v_reusejp_3135_;
}
else
{
lean_object* v_reuseFailAlloc_3137_; 
v_reuseFailAlloc_3137_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3137_, 0, v___x_3134_);
lean_ctor_set(v_reuseFailAlloc_3137_, 1, v_k_2564_);
lean_ctor_set(v_reuseFailAlloc_3137_, 2, v_v_2565_);
lean_ctor_set(v_reuseFailAlloc_3137_, 3, v_impl_3048_);
lean_ctor_set(v_reuseFailAlloc_3137_, 4, v_r_2567_);
v___x_3136_ = v_reuseFailAlloc_3137_;
goto v_reusejp_3135_;
}
v_reusejp_3135_:
{
return v___x_3136_;
}
}
}
else
{
if (lean_obj_tag(v_r_2567_) == 0)
{
lean_object* v_l_3138_; 
v_l_3138_ = lean_ctor_get(v_r_2567_, 3);
lean_inc(v_l_3138_);
if (lean_obj_tag(v_l_3138_) == 0)
{
lean_object* v_r_3139_; 
v_r_3139_ = lean_ctor_get(v_r_2567_, 4);
lean_inc(v_r_3139_);
if (lean_obj_tag(v_r_3139_) == 0)
{
lean_object* v_size_3140_; lean_object* v_k_3141_; lean_object* v_v_3142_; lean_object* v___x_3144_; uint8_t v_isShared_3145_; uint8_t v_isSharedCheck_3155_; 
v_size_3140_ = lean_ctor_get(v_r_2567_, 0);
v_k_3141_ = lean_ctor_get(v_r_2567_, 1);
v_v_3142_ = lean_ctor_get(v_r_2567_, 2);
v_isSharedCheck_3155_ = !lean_is_exclusive(v_r_2567_);
if (v_isSharedCheck_3155_ == 0)
{
lean_object* v_unused_3156_; lean_object* v_unused_3157_; 
v_unused_3156_ = lean_ctor_get(v_r_2567_, 4);
lean_dec(v_unused_3156_);
v_unused_3157_ = lean_ctor_get(v_r_2567_, 3);
lean_dec(v_unused_3157_);
v___x_3144_ = v_r_2567_;
v_isShared_3145_ = v_isSharedCheck_3155_;
goto v_resetjp_3143_;
}
else
{
lean_inc(v_v_3142_);
lean_inc(v_k_3141_);
lean_inc(v_size_3140_);
lean_dec(v_r_2567_);
v___x_3144_ = lean_box(0);
v_isShared_3145_ = v_isSharedCheck_3155_;
goto v_resetjp_3143_;
}
v_resetjp_3143_:
{
lean_object* v_size_3146_; lean_object* v___x_3147_; lean_object* v___x_3148_; lean_object* v___x_3150_; 
v_size_3146_ = lean_ctor_get(v_l_3138_, 0);
v___x_3147_ = lean_nat_add(v___x_3049_, v_size_3140_);
lean_dec(v_size_3140_);
v___x_3148_ = lean_nat_add(v___x_3049_, v_size_3146_);
if (v_isShared_3145_ == 0)
{
lean_ctor_set(v___x_3144_, 4, v_l_3138_);
lean_ctor_set(v___x_3144_, 3, v_impl_3048_);
lean_ctor_set(v___x_3144_, 2, v_v_2565_);
lean_ctor_set(v___x_3144_, 1, v_k_2564_);
lean_ctor_set(v___x_3144_, 0, v___x_3148_);
v___x_3150_ = v___x_3144_;
goto v_reusejp_3149_;
}
else
{
lean_object* v_reuseFailAlloc_3154_; 
v_reuseFailAlloc_3154_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3154_, 0, v___x_3148_);
lean_ctor_set(v_reuseFailAlloc_3154_, 1, v_k_2564_);
lean_ctor_set(v_reuseFailAlloc_3154_, 2, v_v_2565_);
lean_ctor_set(v_reuseFailAlloc_3154_, 3, v_impl_3048_);
lean_ctor_set(v_reuseFailAlloc_3154_, 4, v_l_3138_);
v___x_3150_ = v_reuseFailAlloc_3154_;
goto v_reusejp_3149_;
}
v_reusejp_3149_:
{
lean_object* v___x_3152_; 
if (v_isShared_2570_ == 0)
{
lean_ctor_set(v___x_2569_, 4, v_r_3139_);
lean_ctor_set(v___x_2569_, 3, v___x_3150_);
lean_ctor_set(v___x_2569_, 2, v_v_3142_);
lean_ctor_set(v___x_2569_, 1, v_k_3141_);
lean_ctor_set(v___x_2569_, 0, v___x_3147_);
v___x_3152_ = v___x_2569_;
goto v_reusejp_3151_;
}
else
{
lean_object* v_reuseFailAlloc_3153_; 
v_reuseFailAlloc_3153_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3153_, 0, v___x_3147_);
lean_ctor_set(v_reuseFailAlloc_3153_, 1, v_k_3141_);
lean_ctor_set(v_reuseFailAlloc_3153_, 2, v_v_3142_);
lean_ctor_set(v_reuseFailAlloc_3153_, 3, v___x_3150_);
lean_ctor_set(v_reuseFailAlloc_3153_, 4, v_r_3139_);
v___x_3152_ = v_reuseFailAlloc_3153_;
goto v_reusejp_3151_;
}
v_reusejp_3151_:
{
return v___x_3152_;
}
}
}
}
else
{
lean_object* v_k_3158_; lean_object* v_v_3159_; lean_object* v___x_3161_; uint8_t v_isShared_3162_; uint8_t v_isSharedCheck_3182_; 
v_k_3158_ = lean_ctor_get(v_r_2567_, 1);
v_v_3159_ = lean_ctor_get(v_r_2567_, 2);
v_isSharedCheck_3182_ = !lean_is_exclusive(v_r_2567_);
if (v_isSharedCheck_3182_ == 0)
{
lean_object* v_unused_3183_; lean_object* v_unused_3184_; lean_object* v_unused_3185_; 
v_unused_3183_ = lean_ctor_get(v_r_2567_, 4);
lean_dec(v_unused_3183_);
v_unused_3184_ = lean_ctor_get(v_r_2567_, 3);
lean_dec(v_unused_3184_);
v_unused_3185_ = lean_ctor_get(v_r_2567_, 0);
lean_dec(v_unused_3185_);
v___x_3161_ = v_r_2567_;
v_isShared_3162_ = v_isSharedCheck_3182_;
goto v_resetjp_3160_;
}
else
{
lean_inc(v_v_3159_);
lean_inc(v_k_3158_);
lean_dec(v_r_2567_);
v___x_3161_ = lean_box(0);
v_isShared_3162_ = v_isSharedCheck_3182_;
goto v_resetjp_3160_;
}
v_resetjp_3160_:
{
lean_object* v_k_3163_; lean_object* v_v_3164_; lean_object* v___x_3166_; uint8_t v_isShared_3167_; uint8_t v_isSharedCheck_3178_; 
v_k_3163_ = lean_ctor_get(v_l_3138_, 1);
v_v_3164_ = lean_ctor_get(v_l_3138_, 2);
v_isSharedCheck_3178_ = !lean_is_exclusive(v_l_3138_);
if (v_isSharedCheck_3178_ == 0)
{
lean_object* v_unused_3179_; lean_object* v_unused_3180_; lean_object* v_unused_3181_; 
v_unused_3179_ = lean_ctor_get(v_l_3138_, 4);
lean_dec(v_unused_3179_);
v_unused_3180_ = lean_ctor_get(v_l_3138_, 3);
lean_dec(v_unused_3180_);
v_unused_3181_ = lean_ctor_get(v_l_3138_, 0);
lean_dec(v_unused_3181_);
v___x_3166_ = v_l_3138_;
v_isShared_3167_ = v_isSharedCheck_3178_;
goto v_resetjp_3165_;
}
else
{
lean_inc(v_v_3164_);
lean_inc(v_k_3163_);
lean_dec(v_l_3138_);
v___x_3166_ = lean_box(0);
v_isShared_3167_ = v_isSharedCheck_3178_;
goto v_resetjp_3165_;
}
v_resetjp_3165_:
{
lean_object* v___x_3168_; lean_object* v___x_3170_; 
v___x_3168_ = lean_unsigned_to_nat(3u);
if (v_isShared_3167_ == 0)
{
lean_ctor_set(v___x_3166_, 4, v_r_3139_);
lean_ctor_set(v___x_3166_, 3, v_r_3139_);
lean_ctor_set(v___x_3166_, 2, v_v_2565_);
lean_ctor_set(v___x_3166_, 1, v_k_2564_);
lean_ctor_set(v___x_3166_, 0, v___x_3049_);
v___x_3170_ = v___x_3166_;
goto v_reusejp_3169_;
}
else
{
lean_object* v_reuseFailAlloc_3177_; 
v_reuseFailAlloc_3177_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3177_, 0, v___x_3049_);
lean_ctor_set(v_reuseFailAlloc_3177_, 1, v_k_2564_);
lean_ctor_set(v_reuseFailAlloc_3177_, 2, v_v_2565_);
lean_ctor_set(v_reuseFailAlloc_3177_, 3, v_r_3139_);
lean_ctor_set(v_reuseFailAlloc_3177_, 4, v_r_3139_);
v___x_3170_ = v_reuseFailAlloc_3177_;
goto v_reusejp_3169_;
}
v_reusejp_3169_:
{
lean_object* v___x_3172_; 
if (v_isShared_3162_ == 0)
{
lean_ctor_set(v___x_3161_, 3, v_r_3139_);
lean_ctor_set(v___x_3161_, 0, v___x_3049_);
v___x_3172_ = v___x_3161_;
goto v_reusejp_3171_;
}
else
{
lean_object* v_reuseFailAlloc_3176_; 
v_reuseFailAlloc_3176_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3176_, 0, v___x_3049_);
lean_ctor_set(v_reuseFailAlloc_3176_, 1, v_k_3158_);
lean_ctor_set(v_reuseFailAlloc_3176_, 2, v_v_3159_);
lean_ctor_set(v_reuseFailAlloc_3176_, 3, v_r_3139_);
lean_ctor_set(v_reuseFailAlloc_3176_, 4, v_r_3139_);
v___x_3172_ = v_reuseFailAlloc_3176_;
goto v_reusejp_3171_;
}
v_reusejp_3171_:
{
lean_object* v___x_3174_; 
if (v_isShared_2570_ == 0)
{
lean_ctor_set(v___x_2569_, 4, v___x_3172_);
lean_ctor_set(v___x_2569_, 3, v___x_3170_);
lean_ctor_set(v___x_2569_, 2, v_v_3164_);
lean_ctor_set(v___x_2569_, 1, v_k_3163_);
lean_ctor_set(v___x_2569_, 0, v___x_3168_);
v___x_3174_ = v___x_2569_;
goto v_reusejp_3173_;
}
else
{
lean_object* v_reuseFailAlloc_3175_; 
v_reuseFailAlloc_3175_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3175_, 0, v___x_3168_);
lean_ctor_set(v_reuseFailAlloc_3175_, 1, v_k_3163_);
lean_ctor_set(v_reuseFailAlloc_3175_, 2, v_v_3164_);
lean_ctor_set(v_reuseFailAlloc_3175_, 3, v___x_3170_);
lean_ctor_set(v_reuseFailAlloc_3175_, 4, v___x_3172_);
v___x_3174_ = v_reuseFailAlloc_3175_;
goto v_reusejp_3173_;
}
v_reusejp_3173_:
{
return v___x_3174_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_3186_; 
v_r_3186_ = lean_ctor_get(v_r_2567_, 4);
lean_inc(v_r_3186_);
if (lean_obj_tag(v_r_3186_) == 0)
{
lean_object* v_k_3187_; lean_object* v_v_3188_; lean_object* v___x_3190_; uint8_t v_isShared_3191_; uint8_t v_isSharedCheck_3199_; 
v_k_3187_ = lean_ctor_get(v_r_2567_, 1);
v_v_3188_ = lean_ctor_get(v_r_2567_, 2);
v_isSharedCheck_3199_ = !lean_is_exclusive(v_r_2567_);
if (v_isSharedCheck_3199_ == 0)
{
lean_object* v_unused_3200_; lean_object* v_unused_3201_; lean_object* v_unused_3202_; 
v_unused_3200_ = lean_ctor_get(v_r_2567_, 4);
lean_dec(v_unused_3200_);
v_unused_3201_ = lean_ctor_get(v_r_2567_, 3);
lean_dec(v_unused_3201_);
v_unused_3202_ = lean_ctor_get(v_r_2567_, 0);
lean_dec(v_unused_3202_);
v___x_3190_ = v_r_2567_;
v_isShared_3191_ = v_isSharedCheck_3199_;
goto v_resetjp_3189_;
}
else
{
lean_inc(v_v_3188_);
lean_inc(v_k_3187_);
lean_dec(v_r_2567_);
v___x_3190_ = lean_box(0);
v_isShared_3191_ = v_isSharedCheck_3199_;
goto v_resetjp_3189_;
}
v_resetjp_3189_:
{
lean_object* v___x_3192_; lean_object* v___x_3194_; 
v___x_3192_ = lean_unsigned_to_nat(3u);
if (v_isShared_3191_ == 0)
{
lean_ctor_set(v___x_3190_, 4, v_l_3138_);
lean_ctor_set(v___x_3190_, 2, v_v_2565_);
lean_ctor_set(v___x_3190_, 1, v_k_2564_);
lean_ctor_set(v___x_3190_, 0, v___x_3049_);
v___x_3194_ = v___x_3190_;
goto v_reusejp_3193_;
}
else
{
lean_object* v_reuseFailAlloc_3198_; 
v_reuseFailAlloc_3198_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3198_, 0, v___x_3049_);
lean_ctor_set(v_reuseFailAlloc_3198_, 1, v_k_2564_);
lean_ctor_set(v_reuseFailAlloc_3198_, 2, v_v_2565_);
lean_ctor_set(v_reuseFailAlloc_3198_, 3, v_l_3138_);
lean_ctor_set(v_reuseFailAlloc_3198_, 4, v_l_3138_);
v___x_3194_ = v_reuseFailAlloc_3198_;
goto v_reusejp_3193_;
}
v_reusejp_3193_:
{
lean_object* v___x_3196_; 
if (v_isShared_2570_ == 0)
{
lean_ctor_set(v___x_2569_, 4, v_r_3186_);
lean_ctor_set(v___x_2569_, 3, v___x_3194_);
lean_ctor_set(v___x_2569_, 2, v_v_3188_);
lean_ctor_set(v___x_2569_, 1, v_k_3187_);
lean_ctor_set(v___x_2569_, 0, v___x_3192_);
v___x_3196_ = v___x_2569_;
goto v_reusejp_3195_;
}
else
{
lean_object* v_reuseFailAlloc_3197_; 
v_reuseFailAlloc_3197_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3197_, 0, v___x_3192_);
lean_ctor_set(v_reuseFailAlloc_3197_, 1, v_k_3187_);
lean_ctor_set(v_reuseFailAlloc_3197_, 2, v_v_3188_);
lean_ctor_set(v_reuseFailAlloc_3197_, 3, v___x_3194_);
lean_ctor_set(v_reuseFailAlloc_3197_, 4, v_r_3186_);
v___x_3196_ = v_reuseFailAlloc_3197_;
goto v_reusejp_3195_;
}
v_reusejp_3195_:
{
return v___x_3196_;
}
}
}
}
else
{
lean_object* v_size_3203_; lean_object* v_k_3204_; lean_object* v_v_3205_; lean_object* v___x_3207_; uint8_t v_isShared_3208_; uint8_t v_isSharedCheck_3216_; 
v_size_3203_ = lean_ctor_get(v_r_2567_, 0);
v_k_3204_ = lean_ctor_get(v_r_2567_, 1);
v_v_3205_ = lean_ctor_get(v_r_2567_, 2);
v_isSharedCheck_3216_ = !lean_is_exclusive(v_r_2567_);
if (v_isSharedCheck_3216_ == 0)
{
lean_object* v_unused_3217_; lean_object* v_unused_3218_; 
v_unused_3217_ = lean_ctor_get(v_r_2567_, 4);
lean_dec(v_unused_3217_);
v_unused_3218_ = lean_ctor_get(v_r_2567_, 3);
lean_dec(v_unused_3218_);
v___x_3207_ = v_r_2567_;
v_isShared_3208_ = v_isSharedCheck_3216_;
goto v_resetjp_3206_;
}
else
{
lean_inc(v_v_3205_);
lean_inc(v_k_3204_);
lean_inc(v_size_3203_);
lean_dec(v_r_2567_);
v___x_3207_ = lean_box(0);
v_isShared_3208_ = v_isSharedCheck_3216_;
goto v_resetjp_3206_;
}
v_resetjp_3206_:
{
lean_object* v___x_3210_; 
if (v_isShared_3208_ == 0)
{
lean_ctor_set(v___x_3207_, 3, v_r_3186_);
v___x_3210_ = v___x_3207_;
goto v_reusejp_3209_;
}
else
{
lean_object* v_reuseFailAlloc_3215_; 
v_reuseFailAlloc_3215_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3215_, 0, v_size_3203_);
lean_ctor_set(v_reuseFailAlloc_3215_, 1, v_k_3204_);
lean_ctor_set(v_reuseFailAlloc_3215_, 2, v_v_3205_);
lean_ctor_set(v_reuseFailAlloc_3215_, 3, v_r_3186_);
lean_ctor_set(v_reuseFailAlloc_3215_, 4, v_r_3186_);
v___x_3210_ = v_reuseFailAlloc_3215_;
goto v_reusejp_3209_;
}
v_reusejp_3209_:
{
lean_object* v___x_3211_; lean_object* v___x_3213_; 
v___x_3211_ = lean_unsigned_to_nat(2u);
if (v_isShared_2570_ == 0)
{
lean_ctor_set(v___x_2569_, 4, v___x_3210_);
lean_ctor_set(v___x_2569_, 3, v_r_3186_);
lean_ctor_set(v___x_2569_, 0, v___x_3211_);
v___x_3213_ = v___x_2569_;
goto v_reusejp_3212_;
}
else
{
lean_object* v_reuseFailAlloc_3214_; 
v_reuseFailAlloc_3214_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3214_, 0, v___x_3211_);
lean_ctor_set(v_reuseFailAlloc_3214_, 1, v_k_2564_);
lean_ctor_set(v_reuseFailAlloc_3214_, 2, v_v_2565_);
lean_ctor_set(v_reuseFailAlloc_3214_, 3, v_r_3186_);
lean_ctor_set(v_reuseFailAlloc_3214_, 4, v___x_3210_);
v___x_3213_ = v_reuseFailAlloc_3214_;
goto v_reusejp_3212_;
}
v_reusejp_3212_:
{
return v___x_3213_;
}
}
}
}
}
}
else
{
lean_object* v___x_3220_; 
if (v_isShared_2570_ == 0)
{
lean_ctor_set(v___x_2569_, 3, v_r_2567_);
lean_ctor_set(v___x_2569_, 0, v___x_3049_);
v___x_3220_ = v___x_2569_;
goto v_reusejp_3219_;
}
else
{
lean_object* v_reuseFailAlloc_3221_; 
v_reuseFailAlloc_3221_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3221_, 0, v___x_3049_);
lean_ctor_set(v_reuseFailAlloc_3221_, 1, v_k_2564_);
lean_ctor_set(v_reuseFailAlloc_3221_, 2, v_v_2565_);
lean_ctor_set(v_reuseFailAlloc_3221_, 3, v_r_2567_);
lean_ctor_set(v_reuseFailAlloc_3221_, 4, v_r_2567_);
v___x_3220_ = v_reuseFailAlloc_3221_;
goto v_reusejp_3219_;
}
v_reusejp_3219_:
{
return v___x_3220_;
}
}
}
}
}
}
else
{
return v_t_2563_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg___boxed(lean_object* v_k_3224_, lean_object* v_t_3225_){
_start:
{
lean_object* v_res_3226_; 
v_res_3226_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_3224_, v_t_3225_);
lean_dec(v_k_3224_);
return v_res_3226_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_eraseJoinPointDecl(lean_object* v_ctx_3227_, lean_object* v_j_3228_){
_start:
{
lean_object* v_vars_3229_; lean_object* v_jps_3230_; lean_object* v___x_3232_; uint8_t v_isShared_3233_; uint8_t v_isSharedCheck_3238_; 
v_vars_3229_ = lean_ctor_get(v_ctx_3227_, 0);
v_jps_3230_ = lean_ctor_get(v_ctx_3227_, 1);
v_isSharedCheck_3238_ = !lean_is_exclusive(v_ctx_3227_);
if (v_isSharedCheck_3238_ == 0)
{
v___x_3232_ = v_ctx_3227_;
v_isShared_3233_ = v_isSharedCheck_3238_;
goto v_resetjp_3231_;
}
else
{
lean_inc(v_jps_3230_);
lean_inc(v_vars_3229_);
lean_dec(v_ctx_3227_);
v___x_3232_ = lean_box(0);
v_isShared_3233_ = v_isSharedCheck_3238_;
goto v_resetjp_3231_;
}
v_resetjp_3231_:
{
lean_object* v___x_3234_; lean_object* v___x_3236_; 
v___x_3234_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_j_3228_, v_jps_3230_);
if (v_isShared_3233_ == 0)
{
lean_ctor_set(v___x_3232_, 1, v___x_3234_);
v___x_3236_ = v___x_3232_;
goto v_reusejp_3235_;
}
else
{
lean_object* v_reuseFailAlloc_3237_; 
v_reuseFailAlloc_3237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3237_, 0, v_vars_3229_);
lean_ctor_set(v_reuseFailAlloc_3237_, 1, v___x_3234_);
v___x_3236_ = v_reuseFailAlloc_3237_;
goto v_reusejp_3235_;
}
v_reusejp_3235_:
{
return v___x_3236_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_eraseJoinPointDecl___boxed(lean_object* v_ctx_3239_, lean_object* v_j_3240_){
_start:
{
lean_object* v_res_3241_; 
v_res_3241_ = l_Lean_IR_LocalContext_eraseJoinPointDecl(v_ctx_3239_, v_j_3240_);
lean_dec(v_j_3240_);
return v_res_3241_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0(lean_object* v_00_u03b2_3242_, lean_object* v_k_3243_, lean_object* v_t_3244_, lean_object* v_h_3245_){
_start:
{
lean_object* v___x_3246_; 
v___x_3246_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_3243_, v_t_3244_);
return v___x_3246_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___boxed(lean_object* v_00_u03b2_3247_, lean_object* v_k_3248_, lean_object* v_t_3249_, lean_object* v_h_3250_){
_start:
{
lean_object* v_res_3251_; 
v_res_3251_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0(v_00_u03b2_3247_, v_k_3248_, v_t_3249_, v_h_3250_);
lean_dec(v_k_3248_);
return v_res_3251_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getType(lean_object* v_ctx_3252_, lean_object* v_x_3253_){
_start:
{
lean_object* v_vars_3254_; lean_object* v___x_3255_; 
v_vars_3254_ = lean_ctor_get(v_ctx_3252_, 0);
v___x_3255_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_3254_, v_x_3253_);
if (lean_obj_tag(v___x_3255_) == 1)
{
lean_object* v_val_3256_; lean_object* v___x_3258_; uint8_t v_isShared_3259_; uint8_t v_isSharedCheck_3264_; 
v_val_3256_ = lean_ctor_get(v___x_3255_, 0);
v_isSharedCheck_3264_ = !lean_is_exclusive(v___x_3255_);
if (v_isSharedCheck_3264_ == 0)
{
v___x_3258_ = v___x_3255_;
v_isShared_3259_ = v_isSharedCheck_3264_;
goto v_resetjp_3257_;
}
else
{
lean_inc(v_val_3256_);
lean_dec(v___x_3255_);
v___x_3258_ = lean_box(0);
v_isShared_3259_ = v_isSharedCheck_3264_;
goto v_resetjp_3257_;
}
v_resetjp_3257_:
{
lean_object* v_a_3260_; lean_object* v___x_3262_; 
v_a_3260_ = lean_ctor_get(v_val_3256_, 0);
lean_inc(v_a_3260_);
lean_dec(v_val_3256_);
if (v_isShared_3259_ == 0)
{
lean_ctor_set(v___x_3258_, 0, v_a_3260_);
v___x_3262_ = v___x_3258_;
goto v_reusejp_3261_;
}
else
{
lean_object* v_reuseFailAlloc_3263_; 
v_reuseFailAlloc_3263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3263_, 0, v_a_3260_);
v___x_3262_ = v_reuseFailAlloc_3263_;
goto v_reusejp_3261_;
}
v_reusejp_3261_:
{
return v___x_3262_;
}
}
}
else
{
lean_object* v___x_3265_; 
lean_dec(v___x_3255_);
v___x_3265_ = lean_box(0);
return v___x_3265_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getType___boxed(lean_object* v_ctx_3266_, lean_object* v_x_3267_){
_start:
{
lean_object* v_res_3268_; 
v_res_3268_ = l_Lean_IR_LocalContext_getType(v_ctx_3266_, v_x_3267_);
lean_dec(v_x_3267_);
lean_dec_ref(v_ctx_3266_);
return v_res_3268_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getValue(lean_object* v_ctx_3269_, lean_object* v_x_3270_){
_start:
{
lean_object* v_vars_3271_; lean_object* v___x_3272_; 
v_vars_3271_ = lean_ctor_get(v_ctx_3269_, 0);
v___x_3272_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_3271_, v_x_3270_);
if (lean_obj_tag(v___x_3272_) == 1)
{
lean_object* v_val_3273_; lean_object* v___x_3275_; uint8_t v_isShared_3276_; uint8_t v_isSharedCheck_3282_; 
v_val_3273_ = lean_ctor_get(v___x_3272_, 0);
v_isSharedCheck_3282_ = !lean_is_exclusive(v___x_3272_);
if (v_isSharedCheck_3282_ == 0)
{
v___x_3275_ = v___x_3272_;
v_isShared_3276_ = v_isSharedCheck_3282_;
goto v_resetjp_3274_;
}
else
{
lean_inc(v_val_3273_);
lean_dec(v___x_3272_);
v___x_3275_ = lean_box(0);
v_isShared_3276_ = v_isSharedCheck_3282_;
goto v_resetjp_3274_;
}
v_resetjp_3274_:
{
if (lean_obj_tag(v_val_3273_) == 1)
{
lean_object* v_a_3277_; lean_object* v___x_3279_; 
v_a_3277_ = lean_ctor_get(v_val_3273_, 1);
lean_inc_ref(v_a_3277_);
lean_dec_ref_known(v_val_3273_, 2);
if (v_isShared_3276_ == 0)
{
lean_ctor_set(v___x_3275_, 0, v_a_3277_);
v___x_3279_ = v___x_3275_;
goto v_reusejp_3278_;
}
else
{
lean_object* v_reuseFailAlloc_3280_; 
v_reuseFailAlloc_3280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3280_, 0, v_a_3277_);
v___x_3279_ = v_reuseFailAlloc_3280_;
goto v_reusejp_3278_;
}
v_reusejp_3278_:
{
return v___x_3279_;
}
}
else
{
lean_object* v___x_3281_; 
lean_del_object(v___x_3275_);
lean_dec(v_val_3273_);
v___x_3281_ = lean_box(0);
return v___x_3281_;
}
}
}
else
{
lean_object* v___x_3283_; 
lean_dec(v___x_3272_);
v___x_3283_ = lean_box(0);
return v___x_3283_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getValue___boxed(lean_object* v_ctx_3284_, lean_object* v_x_3285_){
_start:
{
lean_object* v_res_3286_; 
v_res_3286_ = l_Lean_IR_LocalContext_getValue(v_ctx_3284_, v_x_3285_);
lean_dec(v_x_3285_);
lean_dec_ref(v_ctx_3284_);
return v_res_3286_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_VarId_alphaEqv(lean_object* v_00_u03c1_3287_, lean_object* v_v_u2081_3288_, lean_object* v_v_u2082_3289_){
_start:
{
lean_object* v___x_3290_; 
v___x_3290_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_00_u03c1_3287_, v_v_u2081_3288_);
if (lean_obj_tag(v___x_3290_) == 0)
{
uint8_t v___x_3291_; 
v___x_3291_ = lean_nat_dec_eq(v_v_u2081_3288_, v_v_u2082_3289_);
return v___x_3291_;
}
else
{
lean_object* v_val_3292_; uint8_t v___x_3293_; 
v_val_3292_ = lean_ctor_get(v___x_3290_, 0);
lean_inc(v_val_3292_);
lean_dec_ref_known(v___x_3290_, 1);
v___x_3293_ = lean_nat_dec_eq(v_val_3292_, v_v_u2082_3289_);
lean_dec(v_val_3292_);
return v___x_3293_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_VarId_alphaEqv___boxed(lean_object* v_00_u03c1_3294_, lean_object* v_v_u2081_3295_, lean_object* v_v_u2082_3296_){
_start:
{
uint8_t v_res_3297_; lean_object* v_r_3298_; 
v_res_3297_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3294_, v_v_u2081_3295_, v_v_u2082_3296_);
lean_dec(v_v_u2082_3296_);
lean_dec(v_v_u2081_3295_);
lean_dec(v_00_u03c1_3294_);
v_r_3298_ = lean_box(v_res_3297_);
return v_r_3298_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Arg_alphaEqv(lean_object* v_00_u03c1_3301_, lean_object* v_x_3302_, lean_object* v_x_3303_){
_start:
{
if (lean_obj_tag(v_x_3302_) == 0)
{
if (lean_obj_tag(v_x_3303_) == 0)
{
lean_object* v_id_3304_; lean_object* v_id_3305_; uint8_t v___x_3306_; 
v_id_3304_ = lean_ctor_get(v_x_3302_, 0);
v_id_3305_ = lean_ctor_get(v_x_3303_, 0);
v___x_3306_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3301_, v_id_3304_, v_id_3305_);
return v___x_3306_;
}
else
{
uint8_t v___x_3307_; 
v___x_3307_ = 0;
return v___x_3307_;
}
}
else
{
if (lean_obj_tag(v_x_3303_) == 1)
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
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_alphaEqv___boxed(lean_object* v_00_u03c1_3310_, lean_object* v_x_3311_, lean_object* v_x_3312_){
_start:
{
uint8_t v_res_3313_; lean_object* v_r_3314_; 
v_res_3313_ = l_Lean_IR_Arg_alphaEqv(v_00_u03c1_3310_, v_x_3311_, v_x_3312_);
lean_dec(v_x_3312_);
lean_dec(v_x_3311_);
lean_dec(v_00_u03c1_3310_);
v_r_3314_ = lean_box(v_res_3313_);
return v_r_3314_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(lean_object* v_00_u03c1_3317_, lean_object* v_xs_3318_, lean_object* v_ys_3319_, lean_object* v_x_3320_){
_start:
{
lean_object* v_zero_3321_; uint8_t v_isZero_3322_; 
v_zero_3321_ = lean_unsigned_to_nat(0u);
v_isZero_3322_ = lean_nat_dec_eq(v_x_3320_, v_zero_3321_);
if (v_isZero_3322_ == 1)
{
lean_dec(v_x_3320_);
return v_isZero_3322_;
}
else
{
lean_object* v_one_3323_; lean_object* v_n_3324_; lean_object* v___x_3325_; lean_object* v___x_3326_; uint8_t v___x_3327_; 
v_one_3323_ = lean_unsigned_to_nat(1u);
v_n_3324_ = lean_nat_sub(v_x_3320_, v_one_3323_);
lean_dec(v_x_3320_);
v___x_3325_ = lean_array_fget_borrowed(v_xs_3318_, v_n_3324_);
v___x_3326_ = lean_array_fget_borrowed(v_ys_3319_, v_n_3324_);
v___x_3327_ = l_Lean_IR_Arg_alphaEqv(v_00_u03c1_3317_, v___x_3325_, v___x_3326_);
if (v___x_3327_ == 0)
{
lean_dec(v_n_3324_);
return v___x_3327_;
}
else
{
v_x_3320_ = v_n_3324_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg___boxed(lean_object* v_00_u03c1_3329_, lean_object* v_xs_3330_, lean_object* v_ys_3331_, lean_object* v_x_3332_){
_start:
{
uint8_t v_res_3333_; lean_object* v_r_3334_; 
v_res_3333_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(v_00_u03c1_3329_, v_xs_3330_, v_ys_3331_, v_x_3332_);
lean_dec_ref(v_ys_3331_);
lean_dec_ref(v_xs_3330_);
lean_dec(v_00_u03c1_3329_);
v_r_3334_ = lean_box(v_res_3333_);
return v_r_3334_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_args_alphaEqv(lean_object* v_00_u03c1_3335_, lean_object* v_args_u2081_3336_, lean_object* v_args_u2082_3337_){
_start:
{
lean_object* v___x_3338_; lean_object* v___x_3339_; uint8_t v___x_3340_; 
v___x_3338_ = lean_array_get_size(v_args_u2081_3336_);
v___x_3339_ = lean_array_get_size(v_args_u2082_3337_);
v___x_3340_ = lean_nat_dec_eq(v___x_3338_, v___x_3339_);
if (v___x_3340_ == 0)
{
return v___x_3340_;
}
else
{
uint8_t v___x_3341_; 
v___x_3341_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(v_00_u03c1_3335_, v_args_u2081_3336_, v_args_u2082_3337_, v___x_3338_);
return v___x_3341_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_args_alphaEqv___boxed(lean_object* v_00_u03c1_3342_, lean_object* v_args_u2081_3343_, lean_object* v_args_u2082_3344_){
_start:
{
uint8_t v_res_3345_; lean_object* v_r_3346_; 
v_res_3345_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3342_, v_args_u2081_3343_, v_args_u2082_3344_);
lean_dec_ref(v_args_u2082_3344_);
lean_dec_ref(v_args_u2081_3343_);
lean_dec(v_00_u03c1_3342_);
v_r_3346_ = lean_box(v_res_3345_);
return v_r_3346_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0(lean_object* v_00_u03c1_3347_, lean_object* v_xs_3348_, lean_object* v_ys_3349_, lean_object* v_hsz_3350_, lean_object* v_x_3351_, lean_object* v_x_3352_){
_start:
{
uint8_t v___x_3353_; 
v___x_3353_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(v_00_u03c1_3347_, v_xs_3348_, v_ys_3349_, v_x_3351_);
return v___x_3353_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___boxed(lean_object* v_00_u03c1_3354_, lean_object* v_xs_3355_, lean_object* v_ys_3356_, lean_object* v_hsz_3357_, lean_object* v_x_3358_, lean_object* v_x_3359_){
_start:
{
uint8_t v_res_3360_; lean_object* v_r_3361_; 
v_res_3360_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0(v_00_u03c1_3354_, v_xs_3355_, v_ys_3356_, v_hsz_3357_, v_x_3358_, v_x_3359_);
lean_dec_ref(v_ys_3356_);
lean_dec_ref(v_xs_3355_);
lean_dec(v_00_u03c1_3354_);
v_r_3361_ = lean_box(v_res_3360_);
return v_r_3361_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Expr_alphaEqv(lean_object* v_00_u03c1_3364_, lean_object* v_x_3365_, lean_object* v_x_3366_){
_start:
{
lean_object* v_n_u2081_3368_; lean_object* v_x_u2081_3369_; lean_object* v_n_u2082_3370_; lean_object* v_x_u2082_3371_; lean_object* v_c_u2081_3375_; lean_object* v_ys_u2081_3376_; lean_object* v_c_u2082_3377_; lean_object* v_ys_u2082_3378_; 
switch(lean_obj_tag(v_x_3365_))
{
case 0:
{
if (lean_obj_tag(v_x_3366_) == 0)
{
lean_object* v_i_3381_; lean_object* v_ys_3382_; lean_object* v_i_3383_; lean_object* v_ys_3384_; uint8_t v___x_3385_; 
v_i_3381_ = lean_ctor_get(v_x_3365_, 0);
v_ys_3382_ = lean_ctor_get(v_x_3365_, 1);
v_i_3383_ = lean_ctor_get(v_x_3366_, 0);
v_ys_3384_ = lean_ctor_get(v_x_3366_, 1);
v___x_3385_ = l_Lean_IR_instBEqCtorInfo_beq(v_i_3381_, v_i_3383_);
if (v___x_3385_ == 0)
{
return v___x_3385_;
}
else
{
uint8_t v___x_3386_; 
v___x_3386_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3364_, v_ys_3382_, v_ys_3384_);
return v___x_3386_;
}
}
else
{
uint8_t v___x_3387_; 
v___x_3387_ = 0;
return v___x_3387_;
}
}
case 1:
{
if (lean_obj_tag(v_x_3366_) == 1)
{
lean_object* v_n_3388_; lean_object* v_x_3389_; lean_object* v_n_3390_; lean_object* v_x_3391_; 
v_n_3388_ = lean_ctor_get(v_x_3365_, 0);
v_x_3389_ = lean_ctor_get(v_x_3365_, 1);
v_n_3390_ = lean_ctor_get(v_x_3366_, 0);
v_x_3391_ = lean_ctor_get(v_x_3366_, 1);
v_n_u2081_3368_ = v_n_3388_;
v_x_u2081_3369_ = v_x_3389_;
v_n_u2082_3370_ = v_n_3390_;
v_x_u2082_3371_ = v_x_3391_;
goto v___jp_3367_;
}
else
{
uint8_t v___x_3392_; 
v___x_3392_ = 0;
return v___x_3392_;
}
}
case 2:
{
if (lean_obj_tag(v_x_3366_) == 2)
{
lean_object* v_x_3393_; lean_object* v_i_3394_; uint8_t v_updtHeader_3395_; lean_object* v_ys_3396_; lean_object* v_x_3397_; lean_object* v_i_3398_; uint8_t v_updtHeader_3399_; lean_object* v_ys_3400_; uint8_t v___x_3401_; 
v_x_3393_ = lean_ctor_get(v_x_3365_, 0);
v_i_3394_ = lean_ctor_get(v_x_3365_, 1);
v_updtHeader_3395_ = lean_ctor_get_uint8(v_x_3365_, sizeof(void*)*3);
v_ys_3396_ = lean_ctor_get(v_x_3365_, 2);
v_x_3397_ = lean_ctor_get(v_x_3366_, 0);
v_i_3398_ = lean_ctor_get(v_x_3366_, 1);
v_updtHeader_3399_ = lean_ctor_get_uint8(v_x_3366_, sizeof(void*)*3);
v_ys_3400_ = lean_ctor_get(v_x_3366_, 2);
v___x_3401_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3364_, v_x_3393_, v_x_3397_);
if (v___x_3401_ == 0)
{
return v___x_3401_;
}
else
{
uint8_t v___x_3402_; 
v___x_3402_ = l_Lean_IR_instBEqCtorInfo_beq(v_i_3394_, v_i_3398_);
if (v___x_3402_ == 0)
{
return v___x_3402_;
}
else
{
if (v_updtHeader_3399_ == 0)
{
if (v_updtHeader_3395_ == 0)
{
uint8_t v___x_3403_; 
v___x_3403_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3364_, v_ys_3396_, v_ys_3400_);
return v___x_3403_;
}
else
{
return v_updtHeader_3399_;
}
}
else
{
if (v_updtHeader_3395_ == 0)
{
return v_updtHeader_3395_;
}
else
{
uint8_t v___x_3404_; 
v___x_3404_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3364_, v_ys_3396_, v_ys_3400_);
return v___x_3404_;
}
}
}
}
}
else
{
uint8_t v___x_3405_; 
v___x_3405_ = 0;
return v___x_3405_;
}
}
case 3:
{
if (lean_obj_tag(v_x_3366_) == 3)
{
lean_object* v_i_3406_; lean_object* v_x_3407_; lean_object* v_i_3408_; lean_object* v_x_3409_; 
v_i_3406_ = lean_ctor_get(v_x_3365_, 0);
v_x_3407_ = lean_ctor_get(v_x_3365_, 1);
v_i_3408_ = lean_ctor_get(v_x_3366_, 0);
v_x_3409_ = lean_ctor_get(v_x_3366_, 1);
v_n_u2081_3368_ = v_i_3406_;
v_x_u2081_3369_ = v_x_3407_;
v_n_u2082_3370_ = v_i_3408_;
v_x_u2082_3371_ = v_x_3409_;
goto v___jp_3367_;
}
else
{
uint8_t v___x_3410_; 
v___x_3410_ = 0;
return v___x_3410_;
}
}
case 4:
{
if (lean_obj_tag(v_x_3366_) == 4)
{
lean_object* v_i_3411_; lean_object* v_x_3412_; lean_object* v_i_3413_; lean_object* v_x_3414_; 
v_i_3411_ = lean_ctor_get(v_x_3365_, 0);
v_x_3412_ = lean_ctor_get(v_x_3365_, 1);
v_i_3413_ = lean_ctor_get(v_x_3366_, 0);
v_x_3414_ = lean_ctor_get(v_x_3366_, 1);
v_n_u2081_3368_ = v_i_3411_;
v_x_u2081_3369_ = v_x_3412_;
v_n_u2082_3370_ = v_i_3413_;
v_x_u2082_3371_ = v_x_3414_;
goto v___jp_3367_;
}
else
{
uint8_t v___x_3415_; 
v___x_3415_ = 0;
return v___x_3415_;
}
}
case 5:
{
if (lean_obj_tag(v_x_3366_) == 5)
{
lean_object* v_n_3416_; lean_object* v_offset_3417_; lean_object* v_x_3418_; lean_object* v_n_3419_; lean_object* v_offset_3420_; lean_object* v_x_3421_; uint8_t v___x_3422_; 
v_n_3416_ = lean_ctor_get(v_x_3365_, 0);
v_offset_3417_ = lean_ctor_get(v_x_3365_, 1);
v_x_3418_ = lean_ctor_get(v_x_3365_, 2);
v_n_3419_ = lean_ctor_get(v_x_3366_, 0);
v_offset_3420_ = lean_ctor_get(v_x_3366_, 1);
v_x_3421_ = lean_ctor_get(v_x_3366_, 2);
v___x_3422_ = lean_nat_dec_eq(v_n_3416_, v_n_3419_);
if (v___x_3422_ == 0)
{
return v___x_3422_;
}
else
{
uint8_t v___x_3423_; 
v___x_3423_ = lean_nat_dec_eq(v_offset_3417_, v_offset_3420_);
if (v___x_3423_ == 0)
{
return v___x_3423_;
}
else
{
uint8_t v___x_3424_; 
v___x_3424_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3364_, v_x_3418_, v_x_3421_);
return v___x_3424_;
}
}
}
else
{
uint8_t v___x_3425_; 
v___x_3425_ = 0;
return v___x_3425_;
}
}
case 6:
{
if (lean_obj_tag(v_x_3366_) == 6)
{
lean_object* v_c_3426_; lean_object* v_ys_3427_; lean_object* v_c_3428_; lean_object* v_ys_3429_; 
v_c_3426_ = lean_ctor_get(v_x_3365_, 0);
v_ys_3427_ = lean_ctor_get(v_x_3365_, 1);
v_c_3428_ = lean_ctor_get(v_x_3366_, 0);
v_ys_3429_ = lean_ctor_get(v_x_3366_, 1);
v_c_u2081_3375_ = v_c_3426_;
v_ys_u2081_3376_ = v_ys_3427_;
v_c_u2082_3377_ = v_c_3428_;
v_ys_u2082_3378_ = v_ys_3429_;
goto v___jp_3374_;
}
else
{
uint8_t v___x_3430_; 
v___x_3430_ = 0;
return v___x_3430_;
}
}
case 7:
{
if (lean_obj_tag(v_x_3366_) == 7)
{
lean_object* v_c_3431_; lean_object* v_ys_3432_; lean_object* v_c_3433_; lean_object* v_ys_3434_; 
v_c_3431_ = lean_ctor_get(v_x_3365_, 0);
v_ys_3432_ = lean_ctor_get(v_x_3365_, 1);
v_c_3433_ = lean_ctor_get(v_x_3366_, 0);
v_ys_3434_ = lean_ctor_get(v_x_3366_, 1);
v_c_u2081_3375_ = v_c_3431_;
v_ys_u2081_3376_ = v_ys_3432_;
v_c_u2082_3377_ = v_c_3433_;
v_ys_u2082_3378_ = v_ys_3434_;
goto v___jp_3374_;
}
else
{
uint8_t v___x_3435_; 
v___x_3435_ = 0;
return v___x_3435_;
}
}
case 8:
{
if (lean_obj_tag(v_x_3366_) == 8)
{
lean_object* v_x_3436_; lean_object* v_ys_3437_; lean_object* v_x_3438_; lean_object* v_ys_3439_; uint8_t v___x_3440_; 
v_x_3436_ = lean_ctor_get(v_x_3365_, 0);
v_ys_3437_ = lean_ctor_get(v_x_3365_, 1);
v_x_3438_ = lean_ctor_get(v_x_3366_, 0);
v_ys_3439_ = lean_ctor_get(v_x_3366_, 1);
v___x_3440_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3364_, v_x_3436_, v_x_3438_);
if (v___x_3440_ == 0)
{
return v___x_3440_;
}
else
{
uint8_t v___x_3441_; 
v___x_3441_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3364_, v_ys_3437_, v_ys_3439_);
return v___x_3441_;
}
}
else
{
uint8_t v___x_3442_; 
v___x_3442_ = 0;
return v___x_3442_;
}
}
case 9:
{
if (lean_obj_tag(v_x_3366_) == 9)
{
lean_object* v_ty_3443_; lean_object* v_x_3444_; lean_object* v_ty_3445_; lean_object* v_x_3446_; uint8_t v___x_3447_; 
v_ty_3443_ = lean_ctor_get(v_x_3365_, 0);
v_x_3444_ = lean_ctor_get(v_x_3365_, 1);
v_ty_3445_ = lean_ctor_get(v_x_3366_, 0);
v_x_3446_ = lean_ctor_get(v_x_3366_, 1);
v___x_3447_ = l_Lean_IR_instBEqIRType_beq(v_ty_3443_, v_ty_3445_);
if (v___x_3447_ == 0)
{
return v___x_3447_;
}
else
{
uint8_t v___x_3448_; 
v___x_3448_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3364_, v_x_3444_, v_x_3446_);
return v___x_3448_;
}
}
else
{
uint8_t v___x_3449_; 
v___x_3449_ = 0;
return v___x_3449_;
}
}
case 10:
{
if (lean_obj_tag(v_x_3366_) == 10)
{
lean_object* v_x_3450_; lean_object* v_x_3451_; uint8_t v___x_3452_; 
v_x_3450_ = lean_ctor_get(v_x_3365_, 0);
v_x_3451_ = lean_ctor_get(v_x_3366_, 0);
v___x_3452_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3364_, v_x_3450_, v_x_3451_);
return v___x_3452_;
}
else
{
uint8_t v___x_3453_; 
v___x_3453_ = 0;
return v___x_3453_;
}
}
case 11:
{
if (lean_obj_tag(v_x_3366_) == 11)
{
lean_object* v_v_3454_; lean_object* v_v_3455_; uint8_t v___x_3456_; 
v_v_3454_ = lean_ctor_get(v_x_3365_, 0);
v_v_3455_ = lean_ctor_get(v_x_3366_, 0);
v___x_3456_ = l_Lean_IR_instBEqLitVal_beq(v_v_3454_, v_v_3455_);
return v___x_3456_;
}
else
{
uint8_t v___x_3457_; 
v___x_3457_ = 0;
return v___x_3457_;
}
}
default: 
{
if (lean_obj_tag(v_x_3366_) == 12)
{
lean_object* v_x_3458_; lean_object* v_x_3459_; uint8_t v___x_3460_; 
v_x_3458_ = lean_ctor_get(v_x_3365_, 0);
v_x_3459_ = lean_ctor_get(v_x_3366_, 0);
v___x_3460_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3364_, v_x_3458_, v_x_3459_);
return v___x_3460_;
}
else
{
uint8_t v___x_3461_; 
v___x_3461_ = 0;
return v___x_3461_;
}
}
}
v___jp_3367_:
{
uint8_t v___x_3372_; 
v___x_3372_ = lean_nat_dec_eq(v_n_u2081_3368_, v_n_u2082_3370_);
if (v___x_3372_ == 0)
{
return v___x_3372_;
}
else
{
uint8_t v___x_3373_; 
v___x_3373_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3364_, v_x_u2081_3369_, v_x_u2082_3371_);
return v___x_3373_;
}
}
v___jp_3374_:
{
uint8_t v___x_3379_; 
v___x_3379_ = lean_name_eq(v_c_u2081_3375_, v_c_u2082_3377_);
if (v___x_3379_ == 0)
{
return v___x_3379_;
}
else
{
uint8_t v___x_3380_; 
v___x_3380_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3364_, v_ys_u2081_3376_, v_ys_u2082_3378_);
return v___x_3380_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_alphaEqv___boxed(lean_object* v_00_u03c1_3462_, lean_object* v_x_3463_, lean_object* v_x_3464_){
_start:
{
uint8_t v_res_3465_; lean_object* v_r_3466_; 
v_res_3465_ = l_Lean_IR_Expr_alphaEqv(v_00_u03c1_3462_, v_x_3463_, v_x_3464_);
lean_dec_ref(v_x_3464_);
lean_dec_ref(v_x_3463_);
lean_dec(v_00_u03c1_3462_);
v_r_3466_ = lean_box(v_res_3465_);
return v_r_3466_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addVarRename(lean_object* v_00_u03c1_3469_, lean_object* v_x_u2081_3470_, lean_object* v_x_u2082_3471_){
_start:
{
uint8_t v___x_3472_; 
v___x_3472_ = lean_nat_dec_eq(v_x_u2081_3470_, v_x_u2082_3471_);
if (v___x_3472_ == 0)
{
lean_object* v___x_3473_; 
v___x_3473_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_x_u2081_3470_, v_x_u2082_3471_, v_00_u03c1_3469_);
return v___x_3473_;
}
else
{
lean_dec(v_x_u2082_3471_);
lean_dec(v_x_u2081_3470_);
return v_00_u03c1_3469_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addParamRename(lean_object* v_00_u03c1_3474_, lean_object* v_p_u2081_3475_, lean_object* v_p_u2082_3476_){
_start:
{
lean_object* v_x_3477_; uint8_t v_borrow_3478_; lean_object* v_ty_3479_; lean_object* v_x_3480_; uint8_t v_borrow_3481_; lean_object* v_ty_3482_; uint8_t v___x_3486_; 
v_x_3477_ = lean_ctor_get(v_p_u2081_3475_, 0);
lean_inc(v_x_3477_);
v_borrow_3478_ = lean_ctor_get_uint8(v_p_u2081_3475_, sizeof(void*)*2);
v_ty_3479_ = lean_ctor_get(v_p_u2081_3475_, 1);
lean_inc(v_ty_3479_);
lean_dec_ref(v_p_u2081_3475_);
v_x_3480_ = lean_ctor_get(v_p_u2082_3476_, 0);
lean_inc(v_x_3480_);
v_borrow_3481_ = lean_ctor_get_uint8(v_p_u2082_3476_, sizeof(void*)*2);
v_ty_3482_ = lean_ctor_get(v_p_u2082_3476_, 1);
lean_inc(v_ty_3482_);
lean_dec_ref(v_p_u2082_3476_);
v___x_3486_ = l_Lean_IR_instBEqIRType_beq(v_ty_3479_, v_ty_3482_);
lean_dec(v_ty_3482_);
lean_dec(v_ty_3479_);
if (v___x_3486_ == 0)
{
lean_object* v___x_3487_; 
lean_dec(v_x_3480_);
lean_dec(v_x_3477_);
lean_dec(v_00_u03c1_3474_);
v___x_3487_ = lean_box(0);
return v___x_3487_;
}
else
{
if (v_borrow_3481_ == 0)
{
if (v_borrow_3478_ == 0)
{
goto v___jp_3483_;
}
else
{
lean_object* v___x_3488_; 
lean_dec(v_x_3480_);
lean_dec(v_x_3477_);
lean_dec(v_00_u03c1_3474_);
v___x_3488_ = lean_box(0);
return v___x_3488_;
}
}
else
{
if (v_borrow_3478_ == 0)
{
lean_object* v___x_3489_; 
lean_dec(v_x_3480_);
lean_dec(v_x_3477_);
lean_dec(v_00_u03c1_3474_);
v___x_3489_ = lean_box(0);
return v___x_3489_;
}
else
{
goto v___jp_3483_;
}
}
}
v___jp_3483_:
{
lean_object* v___x_3484_; lean_object* v___x_3485_; 
v___x_3484_ = l_Lean_IR_addVarRename(v_00_u03c1_3474_, v_x_3477_, v_x_3480_);
v___x_3485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3485_, 0, v___x_3484_);
return v___x_3485_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(lean_object* v_upperBound_3490_, lean_object* v_ps_u2081_3491_, lean_object* v_ps_u2082_3492_, lean_object* v_a_3493_, lean_object* v_b_3494_){
_start:
{
uint8_t v___x_3495_; 
v___x_3495_ = lean_nat_dec_lt(v_a_3493_, v_upperBound_3490_);
if (v___x_3495_ == 0)
{
lean_object* v___x_3496_; 
lean_dec(v_a_3493_);
v___x_3496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3496_, 0, v_b_3494_);
return v___x_3496_;
}
else
{
lean_object* v___x_3497_; lean_object* v___x_3498_; lean_object* v___x_3499_; lean_object* v___x_3500_; 
v___x_3497_ = ((lean_object*)(l_Lean_IR_instInhabitedParam_default));
v___x_3498_ = lean_array_get_borrowed(v___x_3497_, v_ps_u2081_3491_, v_a_3493_);
v___x_3499_ = lean_array_get_borrowed(v___x_3497_, v_ps_u2082_3492_, v_a_3493_);
lean_inc(v___x_3499_);
lean_inc(v___x_3498_);
v___x_3500_ = l_Lean_IR_addParamRename(v_b_3494_, v___x_3498_, v___x_3499_);
if (lean_obj_tag(v___x_3500_) == 0)
{
lean_dec(v_a_3493_);
return v___x_3500_;
}
else
{
lean_object* v_val_3501_; lean_object* v___x_3502_; lean_object* v___x_3503_; 
v_val_3501_ = lean_ctor_get(v___x_3500_, 0);
lean_inc(v_val_3501_);
lean_dec_ref_known(v___x_3500_, 1);
v___x_3502_ = lean_unsigned_to_nat(1u);
v___x_3503_ = lean_nat_add(v_a_3493_, v___x_3502_);
lean_dec(v_a_3493_);
v_a_3493_ = v___x_3503_;
v_b_3494_ = v_val_3501_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg___boxed(lean_object* v_upperBound_3505_, lean_object* v_ps_u2081_3506_, lean_object* v_ps_u2082_3507_, lean_object* v_a_3508_, lean_object* v_b_3509_){
_start:
{
lean_object* v_res_3510_; 
v_res_3510_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(v_upperBound_3505_, v_ps_u2081_3506_, v_ps_u2082_3507_, v_a_3508_, v_b_3509_);
lean_dec_ref(v_ps_u2082_3507_);
lean_dec_ref(v_ps_u2081_3506_);
lean_dec(v_upperBound_3505_);
return v_res_3510_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addParamsRename(lean_object* v_00_u03c1_3511_, lean_object* v_ps_u2081_3512_, lean_object* v_ps_u2082_3513_){
_start:
{
lean_object* v___x_3514_; lean_object* v___x_3515_; uint8_t v___x_3516_; 
v___x_3514_ = lean_array_get_size(v_ps_u2081_3512_);
v___x_3515_ = lean_array_get_size(v_ps_u2082_3513_);
v___x_3516_ = lean_nat_dec_eq(v___x_3514_, v___x_3515_);
if (v___x_3516_ == 0)
{
lean_object* v___x_3517_; 
lean_dec(v_00_u03c1_3511_);
v___x_3517_ = lean_box(0);
return v___x_3517_;
}
else
{
lean_object* v___x_3518_; lean_object* v___x_3519_; 
v___x_3518_ = lean_unsigned_to_nat(0u);
v___x_3519_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(v___x_3514_, v_ps_u2081_3512_, v_ps_u2082_3513_, v___x_3518_, v_00_u03c1_3511_);
return v___x_3519_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addParamsRename___boxed(lean_object* v_00_u03c1_3520_, lean_object* v_ps_u2081_3521_, lean_object* v_ps_u2082_3522_){
_start:
{
lean_object* v_res_3523_; 
v_res_3523_ = l_Lean_IR_addParamsRename(v_00_u03c1_3520_, v_ps_u2081_3521_, v_ps_u2082_3522_);
lean_dec_ref(v_ps_u2082_3522_);
lean_dec_ref(v_ps_u2081_3521_);
return v_res_3523_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0(lean_object* v_upperBound_3524_, lean_object* v_ps_u2081_3525_, lean_object* v_ps_u2082_3526_, lean_object* v_inst_3527_, lean_object* v_R_3528_, lean_object* v_a_3529_, lean_object* v_b_3530_, lean_object* v_c_3531_){
_start:
{
lean_object* v___x_3532_; 
v___x_3532_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(v_upperBound_3524_, v_ps_u2081_3525_, v_ps_u2082_3526_, v_a_3529_, v_b_3530_);
return v___x_3532_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___boxed(lean_object* v_upperBound_3533_, lean_object* v_ps_u2081_3534_, lean_object* v_ps_u2082_3535_, lean_object* v_inst_3536_, lean_object* v_R_3537_, lean_object* v_a_3538_, lean_object* v_b_3539_, lean_object* v_c_3540_){
_start:
{
lean_object* v_res_3541_; 
v_res_3541_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0(v_upperBound_3533_, v_ps_u2081_3534_, v_ps_u2082_3535_, v_inst_3536_, v_R_3537_, v_a_3538_, v_b_3539_, v_c_3540_);
lean_dec_ref(v_ps_u2082_3535_);
lean_dec_ref(v_ps_u2081_3534_);
lean_dec(v_upperBound_3533_);
return v_res_3541_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_alphaEqv(lean_object* v_x_3542_, lean_object* v_x_3543_, lean_object* v_x_3544_){
_start:
{
lean_object* v___y_3546_; lean_object* v___y_3547_; lean_object* v___y_3548_; uint8_t v___y_3549_; uint8_t v___y_3550_; lean_object* v_00_u03c1_3554_; lean_object* v_x_u2081_3555_; lean_object* v_n_u2081_3556_; uint8_t v_c_u2081_3557_; uint8_t v_p_u2081_3558_; lean_object* v_b_u2081_3559_; lean_object* v_x_u2082_3560_; lean_object* v_n_u2082_3561_; uint8_t v_c_u2082_3562_; uint8_t v_p_u2082_3563_; lean_object* v_b_u2082_3564_; 
switch(lean_obj_tag(v_x_3543_))
{
case 0:
{
if (lean_obj_tag(v_x_3544_) == 0)
{
lean_object* v_x_3567_; lean_object* v_ty_3568_; lean_object* v_e_3569_; lean_object* v_b_3570_; lean_object* v_x_3571_; lean_object* v_ty_3572_; lean_object* v_e_3573_; lean_object* v_b_3574_; uint8_t v___x_3575_; 
v_x_3567_ = lean_ctor_get(v_x_3543_, 0);
lean_inc(v_x_3567_);
v_ty_3568_ = lean_ctor_get(v_x_3543_, 1);
lean_inc(v_ty_3568_);
v_e_3569_ = lean_ctor_get(v_x_3543_, 2);
lean_inc_ref(v_e_3569_);
v_b_3570_ = lean_ctor_get(v_x_3543_, 3);
lean_inc(v_b_3570_);
lean_dec_ref_known(v_x_3543_, 4);
v_x_3571_ = lean_ctor_get(v_x_3544_, 0);
lean_inc(v_x_3571_);
v_ty_3572_ = lean_ctor_get(v_x_3544_, 1);
lean_inc(v_ty_3572_);
v_e_3573_ = lean_ctor_get(v_x_3544_, 2);
lean_inc_ref(v_e_3573_);
v_b_3574_ = lean_ctor_get(v_x_3544_, 3);
lean_inc(v_b_3574_);
lean_dec_ref_known(v_x_3544_, 4);
v___x_3575_ = l_Lean_IR_instBEqIRType_beq(v_ty_3568_, v_ty_3572_);
lean_dec(v_ty_3572_);
lean_dec(v_ty_3568_);
if (v___x_3575_ == 0)
{
lean_dec(v_b_3574_);
lean_dec_ref(v_e_3573_);
lean_dec(v_x_3571_);
lean_dec(v_b_3570_);
lean_dec_ref(v_e_3569_);
lean_dec(v_x_3567_);
lean_dec(v_x_3542_);
return v___x_3575_;
}
else
{
uint8_t v___x_3576_; 
v___x_3576_ = l_Lean_IR_Expr_alphaEqv(v_x_3542_, v_e_3569_, v_e_3573_);
lean_dec_ref(v_e_3573_);
lean_dec_ref(v_e_3569_);
if (v___x_3576_ == 0)
{
lean_dec(v_b_3574_);
lean_dec(v_x_3571_);
lean_dec(v_b_3570_);
lean_dec(v_x_3567_);
lean_dec(v_x_3542_);
return v___x_3576_;
}
else
{
lean_object* v___x_3577_; 
v___x_3577_ = l_Lean_IR_addVarRename(v_x_3542_, v_x_3567_, v_x_3571_);
v_x_3542_ = v___x_3577_;
v_x_3543_ = v_b_3570_;
v_x_3544_ = v_b_3574_;
goto _start;
}
}
}
else
{
uint8_t v___x_3579_; 
lean_dec_ref_known(v_x_3543_, 4);
lean_dec(v_x_3544_);
lean_dec(v_x_3542_);
v___x_3579_ = 0;
return v___x_3579_;
}
}
case 1:
{
if (lean_obj_tag(v_x_3544_) == 1)
{
lean_object* v_j_3580_; lean_object* v_xs_3581_; lean_object* v_v_3582_; lean_object* v_b_3583_; lean_object* v_j_3584_; lean_object* v_xs_3585_; lean_object* v_v_3586_; lean_object* v_b_3587_; lean_object* v___x_3588_; 
v_j_3580_ = lean_ctor_get(v_x_3543_, 0);
lean_inc(v_j_3580_);
v_xs_3581_ = lean_ctor_get(v_x_3543_, 1);
lean_inc_ref(v_xs_3581_);
v_v_3582_ = lean_ctor_get(v_x_3543_, 2);
lean_inc(v_v_3582_);
v_b_3583_ = lean_ctor_get(v_x_3543_, 3);
lean_inc(v_b_3583_);
lean_dec_ref_known(v_x_3543_, 4);
v_j_3584_ = lean_ctor_get(v_x_3544_, 0);
lean_inc(v_j_3584_);
v_xs_3585_ = lean_ctor_get(v_x_3544_, 1);
lean_inc_ref(v_xs_3585_);
v_v_3586_ = lean_ctor_get(v_x_3544_, 2);
lean_inc(v_v_3586_);
v_b_3587_ = lean_ctor_get(v_x_3544_, 3);
lean_inc(v_b_3587_);
lean_dec_ref_known(v_x_3544_, 4);
lean_inc(v_x_3542_);
v___x_3588_ = l_Lean_IR_addParamsRename(v_x_3542_, v_xs_3581_, v_xs_3585_);
lean_dec_ref(v_xs_3585_);
lean_dec_ref(v_xs_3581_);
if (lean_obj_tag(v___x_3588_) == 0)
{
uint8_t v___x_3589_; 
lean_dec(v_b_3587_);
lean_dec(v_v_3586_);
lean_dec(v_j_3584_);
lean_dec(v_b_3583_);
lean_dec(v_v_3582_);
lean_dec(v_j_3580_);
lean_dec(v_x_3542_);
v___x_3589_ = 0;
return v___x_3589_;
}
else
{
lean_object* v_val_3590_; uint8_t v___x_3591_; 
v_val_3590_ = lean_ctor_get(v___x_3588_, 0);
lean_inc(v_val_3590_);
lean_dec_ref_known(v___x_3588_, 1);
v___x_3591_ = l_Lean_IR_FnBody_alphaEqv(v_val_3590_, v_v_3582_, v_v_3586_);
if (v___x_3591_ == 0)
{
lean_dec(v_b_3587_);
lean_dec(v_j_3584_);
lean_dec(v_b_3583_);
lean_dec(v_j_3580_);
lean_dec(v_x_3542_);
return v___x_3591_;
}
else
{
lean_object* v___x_3592_; 
v___x_3592_ = l_Lean_IR_addVarRename(v_x_3542_, v_j_3580_, v_j_3584_);
v_x_3542_ = v___x_3592_;
v_x_3543_ = v_b_3583_;
v_x_3544_ = v_b_3587_;
goto _start;
}
}
}
else
{
uint8_t v___x_3594_; 
lean_dec_ref_known(v_x_3543_, 4);
lean_dec(v_x_3544_);
lean_dec(v_x_3542_);
v___x_3594_ = 0;
return v___x_3594_;
}
}
case 2:
{
if (lean_obj_tag(v_x_3544_) == 2)
{
lean_object* v_x_3595_; lean_object* v_i_3596_; lean_object* v_y_3597_; lean_object* v_b_3598_; lean_object* v_x_3599_; lean_object* v_i_3600_; lean_object* v_y_3601_; lean_object* v_b_3602_; uint8_t v___x_3603_; 
v_x_3595_ = lean_ctor_get(v_x_3543_, 0);
lean_inc(v_x_3595_);
v_i_3596_ = lean_ctor_get(v_x_3543_, 1);
lean_inc(v_i_3596_);
v_y_3597_ = lean_ctor_get(v_x_3543_, 2);
lean_inc(v_y_3597_);
v_b_3598_ = lean_ctor_get(v_x_3543_, 3);
lean_inc(v_b_3598_);
lean_dec_ref_known(v_x_3543_, 4);
v_x_3599_ = lean_ctor_get(v_x_3544_, 0);
lean_inc(v_x_3599_);
v_i_3600_ = lean_ctor_get(v_x_3544_, 1);
lean_inc(v_i_3600_);
v_y_3601_ = lean_ctor_get(v_x_3544_, 2);
lean_inc(v_y_3601_);
v_b_3602_ = lean_ctor_get(v_x_3544_, 3);
lean_inc(v_b_3602_);
lean_dec_ref_known(v_x_3544_, 4);
v___x_3603_ = l_Lean_IR_VarId_alphaEqv(v_x_3542_, v_x_3595_, v_x_3599_);
lean_dec(v_x_3599_);
lean_dec(v_x_3595_);
if (v___x_3603_ == 0)
{
lean_dec(v_b_3602_);
lean_dec(v_y_3601_);
lean_dec(v_i_3600_);
lean_dec(v_b_3598_);
lean_dec(v_y_3597_);
lean_dec(v_i_3596_);
lean_dec(v_x_3542_);
return v___x_3603_;
}
else
{
uint8_t v___x_3604_; 
v___x_3604_ = lean_nat_dec_eq(v_i_3596_, v_i_3600_);
lean_dec(v_i_3600_);
lean_dec(v_i_3596_);
if (v___x_3604_ == 0)
{
lean_dec(v_b_3602_);
lean_dec(v_y_3601_);
lean_dec(v_b_3598_);
lean_dec(v_y_3597_);
lean_dec(v_x_3542_);
return v___x_3604_;
}
else
{
uint8_t v___x_3605_; 
v___x_3605_ = l_Lean_IR_Arg_alphaEqv(v_x_3542_, v_y_3597_, v_y_3601_);
lean_dec(v_y_3601_);
lean_dec(v_y_3597_);
if (v___x_3605_ == 0)
{
lean_dec(v_b_3602_);
lean_dec(v_b_3598_);
lean_dec(v_x_3542_);
return v___x_3605_;
}
else
{
v_x_3543_ = v_b_3598_;
v_x_3544_ = v_b_3602_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_3607_; 
lean_dec_ref_known(v_x_3543_, 4);
lean_dec(v_x_3544_);
lean_dec(v_x_3542_);
v___x_3607_ = 0;
return v___x_3607_;
}
}
case 3:
{
if (lean_obj_tag(v_x_3544_) == 3)
{
lean_object* v_x_3608_; lean_object* v_cidx_3609_; lean_object* v_b_3610_; lean_object* v_x_3611_; lean_object* v_cidx_3612_; lean_object* v_b_3613_; uint8_t v___x_3614_; 
v_x_3608_ = lean_ctor_get(v_x_3543_, 0);
lean_inc(v_x_3608_);
v_cidx_3609_ = lean_ctor_get(v_x_3543_, 1);
lean_inc(v_cidx_3609_);
v_b_3610_ = lean_ctor_get(v_x_3543_, 2);
lean_inc(v_b_3610_);
lean_dec_ref_known(v_x_3543_, 3);
v_x_3611_ = lean_ctor_get(v_x_3544_, 0);
lean_inc(v_x_3611_);
v_cidx_3612_ = lean_ctor_get(v_x_3544_, 1);
lean_inc(v_cidx_3612_);
v_b_3613_ = lean_ctor_get(v_x_3544_, 2);
lean_inc(v_b_3613_);
lean_dec_ref_known(v_x_3544_, 3);
v___x_3614_ = l_Lean_IR_VarId_alphaEqv(v_x_3542_, v_x_3608_, v_x_3611_);
lean_dec(v_x_3611_);
lean_dec(v_x_3608_);
if (v___x_3614_ == 0)
{
lean_dec(v_b_3613_);
lean_dec(v_cidx_3612_);
lean_dec(v_b_3610_);
lean_dec(v_cidx_3609_);
lean_dec(v_x_3542_);
return v___x_3614_;
}
else
{
uint8_t v___x_3615_; 
v___x_3615_ = lean_nat_dec_eq(v_cidx_3609_, v_cidx_3612_);
lean_dec(v_cidx_3612_);
lean_dec(v_cidx_3609_);
if (v___x_3615_ == 0)
{
lean_dec(v_b_3613_);
lean_dec(v_b_3610_);
lean_dec(v_x_3542_);
return v___x_3615_;
}
else
{
v_x_3543_ = v_b_3610_;
v_x_3544_ = v_b_3613_;
goto _start;
}
}
}
else
{
uint8_t v___x_3617_; 
lean_dec_ref_known(v_x_3543_, 3);
lean_dec(v_x_3544_);
lean_dec(v_x_3542_);
v___x_3617_ = 0;
return v___x_3617_;
}
}
case 4:
{
if (lean_obj_tag(v_x_3544_) == 4)
{
lean_object* v_x_3618_; lean_object* v_i_3619_; lean_object* v_y_3620_; lean_object* v_b_3621_; lean_object* v_x_3622_; lean_object* v_i_3623_; lean_object* v_y_3624_; lean_object* v_b_3625_; uint8_t v___x_3626_; 
v_x_3618_ = lean_ctor_get(v_x_3543_, 0);
lean_inc(v_x_3618_);
v_i_3619_ = lean_ctor_get(v_x_3543_, 1);
lean_inc(v_i_3619_);
v_y_3620_ = lean_ctor_get(v_x_3543_, 2);
lean_inc(v_y_3620_);
v_b_3621_ = lean_ctor_get(v_x_3543_, 3);
lean_inc(v_b_3621_);
lean_dec_ref_known(v_x_3543_, 4);
v_x_3622_ = lean_ctor_get(v_x_3544_, 0);
lean_inc(v_x_3622_);
v_i_3623_ = lean_ctor_get(v_x_3544_, 1);
lean_inc(v_i_3623_);
v_y_3624_ = lean_ctor_get(v_x_3544_, 2);
lean_inc(v_y_3624_);
v_b_3625_ = lean_ctor_get(v_x_3544_, 3);
lean_inc(v_b_3625_);
lean_dec_ref_known(v_x_3544_, 4);
v___x_3626_ = l_Lean_IR_VarId_alphaEqv(v_x_3542_, v_x_3618_, v_x_3622_);
lean_dec(v_x_3622_);
lean_dec(v_x_3618_);
if (v___x_3626_ == 0)
{
lean_dec(v_b_3625_);
lean_dec(v_y_3624_);
lean_dec(v_i_3623_);
lean_dec(v_b_3621_);
lean_dec(v_y_3620_);
lean_dec(v_i_3619_);
lean_dec(v_x_3542_);
return v___x_3626_;
}
else
{
uint8_t v___x_3627_; 
v___x_3627_ = lean_nat_dec_eq(v_i_3619_, v_i_3623_);
lean_dec(v_i_3623_);
lean_dec(v_i_3619_);
if (v___x_3627_ == 0)
{
lean_dec(v_b_3625_);
lean_dec(v_y_3624_);
lean_dec(v_b_3621_);
lean_dec(v_y_3620_);
lean_dec(v_x_3542_);
return v___x_3627_;
}
else
{
uint8_t v___x_3628_; 
v___x_3628_ = l_Lean_IR_VarId_alphaEqv(v_x_3542_, v_y_3620_, v_y_3624_);
lean_dec(v_y_3624_);
lean_dec(v_y_3620_);
if (v___x_3628_ == 0)
{
lean_dec(v_b_3625_);
lean_dec(v_b_3621_);
lean_dec(v_x_3542_);
return v___x_3628_;
}
else
{
v_x_3543_ = v_b_3621_;
v_x_3544_ = v_b_3625_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_3630_; 
lean_dec_ref_known(v_x_3543_, 4);
lean_dec(v_x_3544_);
lean_dec(v_x_3542_);
v___x_3630_ = 0;
return v___x_3630_;
}
}
case 5:
{
if (lean_obj_tag(v_x_3544_) == 5)
{
lean_object* v_x_3631_; lean_object* v_i_3632_; lean_object* v_offset_3633_; lean_object* v_y_3634_; lean_object* v_ty_3635_; lean_object* v_b_3636_; lean_object* v_x_3637_; lean_object* v_i_3638_; lean_object* v_offset_3639_; lean_object* v_y_3640_; lean_object* v_ty_3641_; lean_object* v_b_3642_; uint8_t v___x_3643_; 
v_x_3631_ = lean_ctor_get(v_x_3543_, 0);
lean_inc(v_x_3631_);
v_i_3632_ = lean_ctor_get(v_x_3543_, 1);
lean_inc(v_i_3632_);
v_offset_3633_ = lean_ctor_get(v_x_3543_, 2);
lean_inc(v_offset_3633_);
v_y_3634_ = lean_ctor_get(v_x_3543_, 3);
lean_inc(v_y_3634_);
v_ty_3635_ = lean_ctor_get(v_x_3543_, 4);
lean_inc(v_ty_3635_);
v_b_3636_ = lean_ctor_get(v_x_3543_, 5);
lean_inc(v_b_3636_);
lean_dec_ref_known(v_x_3543_, 6);
v_x_3637_ = lean_ctor_get(v_x_3544_, 0);
lean_inc(v_x_3637_);
v_i_3638_ = lean_ctor_get(v_x_3544_, 1);
lean_inc(v_i_3638_);
v_offset_3639_ = lean_ctor_get(v_x_3544_, 2);
lean_inc(v_offset_3639_);
v_y_3640_ = lean_ctor_get(v_x_3544_, 3);
lean_inc(v_y_3640_);
v_ty_3641_ = lean_ctor_get(v_x_3544_, 4);
lean_inc(v_ty_3641_);
v_b_3642_ = lean_ctor_get(v_x_3544_, 5);
lean_inc(v_b_3642_);
lean_dec_ref_known(v_x_3544_, 6);
v___x_3643_ = l_Lean_IR_VarId_alphaEqv(v_x_3542_, v_x_3631_, v_x_3637_);
lean_dec(v_x_3637_);
lean_dec(v_x_3631_);
if (v___x_3643_ == 0)
{
lean_dec(v_b_3642_);
lean_dec(v_ty_3641_);
lean_dec(v_y_3640_);
lean_dec(v_offset_3639_);
lean_dec(v_i_3638_);
lean_dec(v_b_3636_);
lean_dec(v_ty_3635_);
lean_dec(v_y_3634_);
lean_dec(v_offset_3633_);
lean_dec(v_i_3632_);
lean_dec(v_x_3542_);
return v___x_3643_;
}
else
{
uint8_t v___x_3644_; 
v___x_3644_ = lean_nat_dec_eq(v_i_3632_, v_i_3638_);
lean_dec(v_i_3638_);
lean_dec(v_i_3632_);
if (v___x_3644_ == 0)
{
lean_dec(v_b_3642_);
lean_dec(v_ty_3641_);
lean_dec(v_y_3640_);
lean_dec(v_offset_3639_);
lean_dec(v_b_3636_);
lean_dec(v_ty_3635_);
lean_dec(v_y_3634_);
lean_dec(v_offset_3633_);
lean_dec(v_x_3542_);
return v___x_3644_;
}
else
{
uint8_t v___x_3645_; 
v___x_3645_ = lean_nat_dec_eq(v_offset_3633_, v_offset_3639_);
lean_dec(v_offset_3639_);
lean_dec(v_offset_3633_);
if (v___x_3645_ == 0)
{
lean_dec(v_b_3642_);
lean_dec(v_ty_3641_);
lean_dec(v_y_3640_);
lean_dec(v_b_3636_);
lean_dec(v_ty_3635_);
lean_dec(v_y_3634_);
lean_dec(v_x_3542_);
return v___x_3645_;
}
else
{
uint8_t v___x_3646_; 
v___x_3646_ = l_Lean_IR_VarId_alphaEqv(v_x_3542_, v_y_3634_, v_y_3640_);
lean_dec(v_y_3640_);
lean_dec(v_y_3634_);
if (v___x_3646_ == 0)
{
lean_dec(v_b_3642_);
lean_dec(v_ty_3641_);
lean_dec(v_b_3636_);
lean_dec(v_ty_3635_);
lean_dec(v_x_3542_);
return v___x_3646_;
}
else
{
uint8_t v___x_3647_; 
v___x_3647_ = l_Lean_IR_instBEqIRType_beq(v_ty_3635_, v_ty_3641_);
lean_dec(v_ty_3641_);
lean_dec(v_ty_3635_);
if (v___x_3647_ == 0)
{
lean_dec(v_b_3642_);
lean_dec(v_b_3636_);
lean_dec(v_x_3542_);
return v___x_3647_;
}
else
{
v_x_3543_ = v_b_3636_;
v_x_3544_ = v_b_3642_;
goto _start;
}
}
}
}
}
}
else
{
uint8_t v___x_3649_; 
lean_dec_ref_known(v_x_3543_, 6);
lean_dec(v_x_3544_);
lean_dec(v_x_3542_);
v___x_3649_ = 0;
return v___x_3649_;
}
}
case 6:
{
if (lean_obj_tag(v_x_3544_) == 6)
{
lean_object* v_x_3650_; lean_object* v_n_3651_; uint8_t v_c_3652_; uint8_t v_persistent_3653_; lean_object* v_b_3654_; lean_object* v_x_3655_; lean_object* v_n_3656_; uint8_t v_c_3657_; uint8_t v_persistent_3658_; lean_object* v_b_3659_; 
v_x_3650_ = lean_ctor_get(v_x_3543_, 0);
lean_inc(v_x_3650_);
v_n_3651_ = lean_ctor_get(v_x_3543_, 1);
lean_inc(v_n_3651_);
v_c_3652_ = lean_ctor_get_uint8(v_x_3543_, sizeof(void*)*3);
v_persistent_3653_ = lean_ctor_get_uint8(v_x_3543_, sizeof(void*)*3 + 1);
v_b_3654_ = lean_ctor_get(v_x_3543_, 2);
lean_inc(v_b_3654_);
lean_dec_ref_known(v_x_3543_, 3);
v_x_3655_ = lean_ctor_get(v_x_3544_, 0);
lean_inc(v_x_3655_);
v_n_3656_ = lean_ctor_get(v_x_3544_, 1);
lean_inc(v_n_3656_);
v_c_3657_ = lean_ctor_get_uint8(v_x_3544_, sizeof(void*)*3);
v_persistent_3658_ = lean_ctor_get_uint8(v_x_3544_, sizeof(void*)*3 + 1);
v_b_3659_ = lean_ctor_get(v_x_3544_, 2);
lean_inc(v_b_3659_);
lean_dec_ref_known(v_x_3544_, 3);
v_00_u03c1_3554_ = v_x_3542_;
v_x_u2081_3555_ = v_x_3650_;
v_n_u2081_3556_ = v_n_3651_;
v_c_u2081_3557_ = v_c_3652_;
v_p_u2081_3558_ = v_persistent_3653_;
v_b_u2081_3559_ = v_b_3654_;
v_x_u2082_3560_ = v_x_3655_;
v_n_u2082_3561_ = v_n_3656_;
v_c_u2082_3562_ = v_c_3657_;
v_p_u2082_3563_ = v_persistent_3658_;
v_b_u2082_3564_ = v_b_3659_;
goto v___jp_3553_;
}
else
{
uint8_t v___x_3660_; 
lean_dec_ref_known(v_x_3543_, 3);
lean_dec(v_x_3544_);
lean_dec(v_x_3542_);
v___x_3660_ = 0;
return v___x_3660_;
}
}
case 7:
{
if (lean_obj_tag(v_x_3544_) == 7)
{
lean_object* v_x_3661_; lean_object* v_n_3662_; uint8_t v_c_3663_; uint8_t v_persistent_3664_; lean_object* v_b_3665_; lean_object* v_x_3666_; lean_object* v_n_3667_; uint8_t v_c_3668_; uint8_t v_persistent_3669_; lean_object* v_b_3670_; 
v_x_3661_ = lean_ctor_get(v_x_3543_, 0);
lean_inc(v_x_3661_);
v_n_3662_ = lean_ctor_get(v_x_3543_, 1);
lean_inc(v_n_3662_);
v_c_3663_ = lean_ctor_get_uint8(v_x_3543_, sizeof(void*)*3);
v_persistent_3664_ = lean_ctor_get_uint8(v_x_3543_, sizeof(void*)*3 + 1);
v_b_3665_ = lean_ctor_get(v_x_3543_, 2);
lean_inc(v_b_3665_);
lean_dec_ref_known(v_x_3543_, 3);
v_x_3666_ = lean_ctor_get(v_x_3544_, 0);
lean_inc(v_x_3666_);
v_n_3667_ = lean_ctor_get(v_x_3544_, 1);
lean_inc(v_n_3667_);
v_c_3668_ = lean_ctor_get_uint8(v_x_3544_, sizeof(void*)*3);
v_persistent_3669_ = lean_ctor_get_uint8(v_x_3544_, sizeof(void*)*3 + 1);
v_b_3670_ = lean_ctor_get(v_x_3544_, 2);
lean_inc(v_b_3670_);
lean_dec_ref_known(v_x_3544_, 3);
v_00_u03c1_3554_ = v_x_3542_;
v_x_u2081_3555_ = v_x_3661_;
v_n_u2081_3556_ = v_n_3662_;
v_c_u2081_3557_ = v_c_3663_;
v_p_u2081_3558_ = v_persistent_3664_;
v_b_u2081_3559_ = v_b_3665_;
v_x_u2082_3560_ = v_x_3666_;
v_n_u2082_3561_ = v_n_3667_;
v_c_u2082_3562_ = v_c_3668_;
v_p_u2082_3563_ = v_persistent_3669_;
v_b_u2082_3564_ = v_b_3670_;
goto v___jp_3553_;
}
else
{
uint8_t v___x_3671_; 
lean_dec_ref_known(v_x_3543_, 3);
lean_dec(v_x_3544_);
lean_dec(v_x_3542_);
v___x_3671_ = 0;
return v___x_3671_;
}
}
case 8:
{
if (lean_obj_tag(v_x_3544_) == 8)
{
lean_object* v_x_3672_; lean_object* v_b_3673_; lean_object* v_x_3674_; lean_object* v_b_3675_; uint8_t v___x_3676_; 
v_x_3672_ = lean_ctor_get(v_x_3543_, 0);
lean_inc(v_x_3672_);
v_b_3673_ = lean_ctor_get(v_x_3543_, 1);
lean_inc(v_b_3673_);
lean_dec_ref_known(v_x_3543_, 2);
v_x_3674_ = lean_ctor_get(v_x_3544_, 0);
lean_inc(v_x_3674_);
v_b_3675_ = lean_ctor_get(v_x_3544_, 1);
lean_inc(v_b_3675_);
lean_dec_ref_known(v_x_3544_, 2);
v___x_3676_ = l_Lean_IR_VarId_alphaEqv(v_x_3542_, v_x_3672_, v_x_3674_);
lean_dec(v_x_3674_);
lean_dec(v_x_3672_);
if (v___x_3676_ == 0)
{
lean_dec(v_b_3675_);
lean_dec(v_b_3673_);
lean_dec(v_x_3542_);
return v___x_3676_;
}
else
{
v_x_3543_ = v_b_3673_;
v_x_3544_ = v_b_3675_;
goto _start;
}
}
else
{
uint8_t v___x_3678_; 
lean_dec_ref_known(v_x_3543_, 2);
lean_dec(v_x_3544_);
lean_dec(v_x_3542_);
v___x_3678_ = 0;
return v___x_3678_;
}
}
case 9:
{
if (lean_obj_tag(v_x_3544_) == 9)
{
lean_object* v_tid_3679_; lean_object* v_x_3680_; lean_object* v_cs_3681_; lean_object* v_tid_3682_; lean_object* v_x_3683_; lean_object* v_cs_3684_; uint8_t v___x_3685_; 
v_tid_3679_ = lean_ctor_get(v_x_3543_, 0);
lean_inc(v_tid_3679_);
v_x_3680_ = lean_ctor_get(v_x_3543_, 1);
lean_inc(v_x_3680_);
v_cs_3681_ = lean_ctor_get(v_x_3543_, 3);
lean_inc_ref(v_cs_3681_);
lean_dec_ref_known(v_x_3543_, 4);
v_tid_3682_ = lean_ctor_get(v_x_3544_, 0);
lean_inc(v_tid_3682_);
v_x_3683_ = lean_ctor_get(v_x_3544_, 1);
lean_inc(v_x_3683_);
v_cs_3684_ = lean_ctor_get(v_x_3544_, 3);
lean_inc_ref(v_cs_3684_);
lean_dec_ref_known(v_x_3544_, 4);
v___x_3685_ = lean_name_eq(v_tid_3679_, v_tid_3682_);
lean_dec(v_tid_3682_);
lean_dec(v_tid_3679_);
if (v___x_3685_ == 0)
{
lean_dec_ref(v_cs_3684_);
lean_dec(v_x_3683_);
lean_dec_ref(v_cs_3681_);
lean_dec(v_x_3680_);
lean_dec(v_x_3542_);
return v___x_3685_;
}
else
{
uint8_t v___x_3686_; 
v___x_3686_ = l_Lean_IR_VarId_alphaEqv(v_x_3542_, v_x_3680_, v_x_3683_);
lean_dec(v_x_3683_);
lean_dec(v_x_3680_);
if (v___x_3686_ == 0)
{
lean_dec_ref(v_cs_3684_);
lean_dec_ref(v_cs_3681_);
lean_dec(v_x_3542_);
return v___x_3686_;
}
else
{
lean_object* v___x_3687_; lean_object* v___x_3688_; uint8_t v___x_3689_; 
v___x_3687_ = lean_array_get_size(v_cs_3681_);
v___x_3688_ = lean_array_get_size(v_cs_3684_);
v___x_3689_ = lean_nat_dec_eq(v___x_3687_, v___x_3688_);
if (v___x_3689_ == 0)
{
lean_dec_ref(v_cs_3684_);
lean_dec_ref(v_cs_3681_);
lean_dec(v_x_3542_);
return v___x_3689_;
}
else
{
uint8_t v___x_3690_; 
v___x_3690_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(v_x_3542_, v_cs_3681_, v_cs_3684_, v___x_3687_);
lean_dec_ref(v_cs_3684_);
lean_dec_ref(v_cs_3681_);
return v___x_3690_;
}
}
}
}
else
{
uint8_t v___x_3691_; 
lean_dec_ref_known(v_x_3543_, 4);
lean_dec(v_x_3544_);
lean_dec(v_x_3542_);
v___x_3691_ = 0;
return v___x_3691_;
}
}
case 10:
{
if (lean_obj_tag(v_x_3544_) == 10)
{
lean_object* v_x_3692_; lean_object* v_x_3693_; uint8_t v___x_3694_; 
v_x_3692_ = lean_ctor_get(v_x_3543_, 0);
lean_inc(v_x_3692_);
lean_dec_ref_known(v_x_3543_, 1);
v_x_3693_ = lean_ctor_get(v_x_3544_, 0);
lean_inc(v_x_3693_);
lean_dec_ref_known(v_x_3544_, 1);
v___x_3694_ = l_Lean_IR_Arg_alphaEqv(v_x_3542_, v_x_3692_, v_x_3693_);
lean_dec(v_x_3693_);
lean_dec(v_x_3692_);
lean_dec(v_x_3542_);
return v___x_3694_;
}
else
{
uint8_t v___x_3695_; 
lean_dec_ref_known(v_x_3543_, 1);
lean_dec(v_x_3544_);
lean_dec(v_x_3542_);
v___x_3695_ = 0;
return v___x_3695_;
}
}
case 11:
{
if (lean_obj_tag(v_x_3544_) == 11)
{
lean_object* v_j_3696_; lean_object* v_ys_3697_; lean_object* v_j_3698_; lean_object* v_ys_3699_; uint8_t v___x_3700_; 
v_j_3696_ = lean_ctor_get(v_x_3543_, 0);
lean_inc(v_j_3696_);
v_ys_3697_ = lean_ctor_get(v_x_3543_, 1);
lean_inc_ref(v_ys_3697_);
lean_dec_ref_known(v_x_3543_, 2);
v_j_3698_ = lean_ctor_get(v_x_3544_, 0);
lean_inc(v_j_3698_);
v_ys_3699_ = lean_ctor_get(v_x_3544_, 1);
lean_inc_ref(v_ys_3699_);
lean_dec_ref_known(v_x_3544_, 2);
v___x_3700_ = lean_nat_dec_eq(v_j_3696_, v_j_3698_);
lean_dec(v_j_3698_);
lean_dec(v_j_3696_);
if (v___x_3700_ == 0)
{
lean_dec_ref(v_ys_3699_);
lean_dec_ref(v_ys_3697_);
lean_dec(v_x_3542_);
return v___x_3700_;
}
else
{
uint8_t v___x_3701_; 
v___x_3701_ = l_Lean_IR_args_alphaEqv(v_x_3542_, v_ys_3697_, v_ys_3699_);
lean_dec_ref(v_ys_3699_);
lean_dec_ref(v_ys_3697_);
lean_dec(v_x_3542_);
return v___x_3701_;
}
}
else
{
uint8_t v___x_3702_; 
lean_dec_ref_known(v_x_3543_, 2);
lean_dec(v_x_3544_);
lean_dec(v_x_3542_);
v___x_3702_ = 0;
return v___x_3702_;
}
}
default: 
{
lean_dec(v_x_3542_);
if (lean_obj_tag(v_x_3544_) == 12)
{
uint8_t v___x_3703_; 
v___x_3703_ = 1;
return v___x_3703_;
}
else
{
uint8_t v___x_3704_; 
lean_dec(v_x_3544_);
v___x_3704_ = 0;
return v___x_3704_;
}
}
}
v___jp_3545_:
{
if (v___y_3550_ == 0)
{
if (v___y_3549_ == 0)
{
v_x_3542_ = v___y_3546_;
v_x_3543_ = v___y_3547_;
v_x_3544_ = v___y_3548_;
goto _start;
}
else
{
lean_dec(v___y_3548_);
lean_dec(v___y_3547_);
lean_dec(v___y_3546_);
return v___y_3550_;
}
}
else
{
if (v___y_3549_ == 0)
{
lean_dec(v___y_3548_);
lean_dec(v___y_3547_);
lean_dec(v___y_3546_);
return v___y_3549_;
}
else
{
v_x_3542_ = v___y_3546_;
v_x_3543_ = v___y_3547_;
v_x_3544_ = v___y_3548_;
goto _start;
}
}
}
v___jp_3553_:
{
uint8_t v___x_3565_; 
v___x_3565_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3554_, v_x_u2081_3555_, v_x_u2082_3560_);
lean_dec(v_x_u2082_3560_);
lean_dec(v_x_u2081_3555_);
if (v___x_3565_ == 0)
{
lean_dec(v_b_u2082_3564_);
lean_dec(v_n_u2082_3561_);
lean_dec(v_b_u2081_3559_);
lean_dec(v_n_u2081_3556_);
lean_dec(v_00_u03c1_3554_);
return v___x_3565_;
}
else
{
uint8_t v___x_3566_; 
v___x_3566_ = lean_nat_dec_eq(v_n_u2081_3556_, v_n_u2082_3561_);
lean_dec(v_n_u2082_3561_);
lean_dec(v_n_u2081_3556_);
if (v___x_3566_ == 0)
{
lean_dec(v_b_u2082_3564_);
lean_dec(v_b_u2081_3559_);
lean_dec(v_00_u03c1_3554_);
return v___x_3566_;
}
else
{
if (v_c_u2082_3562_ == 0)
{
if (v_c_u2081_3557_ == 0)
{
v___y_3546_ = v_00_u03c1_3554_;
v___y_3547_ = v_b_u2081_3559_;
v___y_3548_ = v_b_u2082_3564_;
v___y_3549_ = v_p_u2081_3558_;
v___y_3550_ = v_p_u2082_3563_;
goto v___jp_3545_;
}
else
{
lean_dec(v_b_u2082_3564_);
lean_dec(v_b_u2081_3559_);
lean_dec(v_00_u03c1_3554_);
return v_c_u2082_3562_;
}
}
else
{
if (v_c_u2081_3557_ == 0)
{
lean_dec(v_b_u2082_3564_);
lean_dec(v_b_u2081_3559_);
lean_dec(v_00_u03c1_3554_);
return v_c_u2081_3557_;
}
else
{
v___y_3546_ = v_00_u03c1_3554_;
v___y_3547_ = v_b_u2081_3559_;
v___y_3548_ = v_b_u2082_3564_;
v___y_3549_ = v_p_u2081_3558_;
v___y_3550_ = v_p_u2082_3563_;
goto v___jp_3545_;
}
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(lean_object* v_x_3705_, lean_object* v_xs_3706_, lean_object* v_ys_3707_, lean_object* v_x_3708_){
_start:
{
lean_object* v_zero_3709_; uint8_t v_isZero_3710_; 
v_zero_3709_ = lean_unsigned_to_nat(0u);
v_isZero_3710_ = lean_nat_dec_eq(v_x_3708_, v_zero_3709_);
if (v_isZero_3710_ == 1)
{
lean_dec(v_x_3708_);
lean_dec(v_x_3705_);
return v_isZero_3710_;
}
else
{
lean_object* v_one_3711_; lean_object* v_n_3712_; uint8_t v___y_3714_; lean_object* v___x_3716_; lean_object* v___x_3717_; 
v_one_3711_ = lean_unsigned_to_nat(1u);
v_n_3712_ = lean_nat_sub(v_x_3708_, v_one_3711_);
lean_dec(v_x_3708_);
v___x_3716_ = lean_array_fget_borrowed(v_xs_3706_, v_n_3712_);
v___x_3717_ = lean_array_fget_borrowed(v_ys_3707_, v_n_3712_);
if (lean_obj_tag(v___x_3716_) == 0)
{
if (lean_obj_tag(v___x_3717_) == 0)
{
lean_object* v_info_3718_; lean_object* v_b_3719_; lean_object* v_info_3720_; lean_object* v_b_3721_; uint8_t v___x_3722_; 
v_info_3718_ = lean_ctor_get(v___x_3716_, 0);
v_b_3719_ = lean_ctor_get(v___x_3716_, 1);
v_info_3720_ = lean_ctor_get(v___x_3717_, 0);
v_b_3721_ = lean_ctor_get(v___x_3717_, 1);
v___x_3722_ = l_Lean_IR_instBEqCtorInfo_beq(v_info_3718_, v_info_3720_);
if (v___x_3722_ == 0)
{
lean_dec(v_n_3712_);
lean_dec(v_x_3705_);
return v___x_3722_;
}
else
{
uint8_t v___x_3723_; 
lean_inc(v_b_3721_);
lean_inc(v_b_3719_);
lean_inc(v_x_3705_);
v___x_3723_ = l_Lean_IR_FnBody_alphaEqv(v_x_3705_, v_b_3719_, v_b_3721_);
v___y_3714_ = v___x_3723_;
goto v___jp_3713_;
}
}
else
{
lean_dec(v_n_3712_);
lean_dec(v_x_3705_);
return v_isZero_3710_;
}
}
else
{
if (lean_obj_tag(v___x_3717_) == 1)
{
lean_object* v_b_3724_; lean_object* v_b_3725_; uint8_t v___x_3726_; 
v_b_3724_ = lean_ctor_get(v___x_3716_, 0);
v_b_3725_ = lean_ctor_get(v___x_3717_, 0);
lean_inc(v_b_3725_);
lean_inc(v_b_3724_);
lean_inc(v_x_3705_);
v___x_3726_ = l_Lean_IR_FnBody_alphaEqv(v_x_3705_, v_b_3724_, v_b_3725_);
v___y_3714_ = v___x_3726_;
goto v___jp_3713_;
}
else
{
lean_dec(v_n_3712_);
lean_dec(v_x_3705_);
return v_isZero_3710_;
}
}
v___jp_3713_:
{
if (v___y_3714_ == 0)
{
lean_dec(v_n_3712_);
lean_dec(v_x_3705_);
return v___y_3714_;
}
else
{
v_x_3708_ = v_n_3712_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg___boxed(lean_object* v_x_3727_, lean_object* v_xs_3728_, lean_object* v_ys_3729_, lean_object* v_x_3730_){
_start:
{
uint8_t v_res_3731_; lean_object* v_r_3732_; 
v_res_3731_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(v_x_3727_, v_xs_3728_, v_ys_3729_, v_x_3730_);
lean_dec_ref(v_ys_3729_);
lean_dec_ref(v_xs_3728_);
v_r_3732_ = lean_box(v_res_3731_);
return v_r_3732_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_alphaEqv___boxed(lean_object* v_x_3733_, lean_object* v_x_3734_, lean_object* v_x_3735_){
_start:
{
uint8_t v_res_3736_; lean_object* v_r_3737_; 
v_res_3736_ = l_Lean_IR_FnBody_alphaEqv(v_x_3733_, v_x_3734_, v_x_3735_);
v_r_3737_ = lean_box(v_res_3736_);
return v_r_3737_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0(lean_object* v_x_3738_, lean_object* v_xs_3739_, lean_object* v_ys_3740_, lean_object* v_hsz_3741_, lean_object* v_x_3742_, lean_object* v_x_3743_){
_start:
{
uint8_t v___x_3744_; 
v___x_3744_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(v_x_3738_, v_xs_3739_, v_ys_3740_, v_x_3742_);
return v___x_3744_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___boxed(lean_object* v_x_3745_, lean_object* v_xs_3746_, lean_object* v_ys_3747_, lean_object* v_hsz_3748_, lean_object* v_x_3749_, lean_object* v_x_3750_){
_start:
{
uint8_t v_res_3751_; lean_object* v_r_3752_; 
v_res_3751_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0(v_x_3745_, v_xs_3746_, v_ys_3747_, v_hsz_3748_, v_x_3749_, v_x_3750_);
lean_dec_ref(v_ys_3747_);
lean_dec_ref(v_xs_3746_);
v_r_3752_ = lean_box(v_res_3751_);
return v_r_3752_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_beq(lean_object* v_b_u2081_3753_, lean_object* v_b_u2082_3754_){
_start:
{
lean_object* v___x_3755_; uint8_t v___x_3756_; 
v___x_3755_ = lean_box(1);
v___x_3756_ = l_Lean_IR_FnBody_alphaEqv(v___x_3755_, v_b_u2081_3753_, v_b_u2082_3754_);
return v___x_3756_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_beq___boxed(lean_object* v_b_u2081_3757_, lean_object* v_b_u2082_3758_){
_start:
{
uint8_t v_res_3759_; lean_object* v_r_3760_; 
v_res_3759_ = l_Lean_IR_FnBody_beq(v_b_u2081_3757_, v_b_u2082_3758_);
v_r_3760_ = lean_box(v_res_3759_);
return v_r_3760_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkIf(lean_object* v_x_3781_, lean_object* v_t_3782_, lean_object* v_e_3783_){
_start:
{
lean_object* v___x_3784_; lean_object* v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; 
v___x_3784_ = ((lean_object*)(l_Lean_IR_mkIf___closed__1));
v___x_3785_ = lean_box(1);
v___x_3786_ = ((lean_object*)(l_Lean_IR_mkIf___closed__4));
v___x_3787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3787_, 0, v___x_3786_);
lean_ctor_set(v___x_3787_, 1, v_e_3783_);
v___x_3788_ = ((lean_object*)(l_Lean_IR_mkIf___closed__7));
v___x_3789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3789_, 0, v___x_3788_);
lean_ctor_set(v___x_3789_, 1, v_t_3782_);
v___x_3790_ = lean_unsigned_to_nat(2u);
v___x_3791_ = lean_mk_empty_array_with_capacity(v___x_3790_);
v___x_3792_ = lean_array_push(v___x_3791_, v___x_3787_);
v___x_3793_ = lean_array_push(v___x_3792_, v___x_3789_);
v___x_3794_ = lean_alloc_ctor(9, 4, 0);
lean_ctor_set(v___x_3794_, 0, v___x_3784_);
lean_ctor_set(v___x_3794_, 1, v_x_3781_);
lean_ctor_set(v___x_3794_, 2, v___x_3785_);
lean_ctor_set(v___x_3794_, 3, v___x_3793_);
return v___x_3794_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getUnboxOpName(lean_object* v_t_3801_){
_start:
{
switch(lean_obj_tag(v_t_3801_))
{
case 5:
{
lean_object* v___x_3802_; 
v___x_3802_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__0));
return v___x_3802_;
}
case 3:
{
lean_object* v___x_3803_; 
v___x_3803_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__1));
return v___x_3803_;
}
case 4:
{
lean_object* v___x_3804_; 
v___x_3804_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__2));
return v___x_3804_;
}
case 0:
{
lean_object* v___x_3805_; 
v___x_3805_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__3));
return v___x_3805_;
}
case 9:
{
lean_object* v___x_3806_; 
v___x_3806_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__4));
return v___x_3806_;
}
default: 
{
lean_object* v___x_3807_; 
v___x_3807_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__5));
return v___x_3807_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getUnboxOpName___boxed(lean_object* v_t_3808_){
_start:
{
lean_object* v_res_3809_; 
v_res_3809_ = l_Lean_IR_getUnboxOpName(v_t_3808_);
lean_dec(v_t_3808_);
return v_res_3809_;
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
