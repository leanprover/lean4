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
lean_inc(v_tail_453_);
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
lean_dec_ref_known(v_t_853_, 1);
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
LEAN_EXPORT uint8_t l_Lean_IR_instBEqLitVal_beq(lean_object* v_x_891_, lean_object* v_x_892_){
_start:
{
if (lean_obj_tag(v_x_891_) == 0)
{
if (lean_obj_tag(v_x_892_) == 0)
{
lean_object* v_v_893_; lean_object* v_v_894_; uint8_t v___x_895_; 
v_v_893_ = lean_ctor_get(v_x_891_, 0);
v_v_894_ = lean_ctor_get(v_x_892_, 0);
v___x_895_ = lean_nat_dec_eq(v_v_893_, v_v_894_);
return v___x_895_;
}
else
{
uint8_t v___x_896_; 
v___x_896_ = 0;
return v___x_896_;
}
}
else
{
if (lean_obj_tag(v_x_892_) == 1)
{
lean_object* v_v_897_; lean_object* v_v_898_; uint8_t v___x_899_; 
v_v_897_ = lean_ctor_get(v_x_891_, 0);
v_v_898_ = lean_ctor_get(v_x_892_, 0);
v___x_899_ = lean_string_dec_eq(v_v_897_, v_v_898_);
return v___x_899_;
}
else
{
uint8_t v___x_900_; 
v___x_900_ = 0;
return v___x_900_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instBEqLitVal_beq___boxed(lean_object* v_x_901_, lean_object* v_x_902_){
_start:
{
uint8_t v_res_903_; lean_object* v_r_904_; 
v_res_903_ = l_Lean_IR_instBEqLitVal_beq(v_x_901_, v_x_902_);
lean_dec_ref(v_x_902_);
lean_dec_ref(v_x_901_);
v_r_904_ = lean_box(v_res_903_);
return v_r_904_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_instBEqCtorInfo_beq(lean_object* v_x_912_, lean_object* v_x_913_){
_start:
{
lean_object* v_name_914_; lean_object* v_cidx_915_; lean_object* v_size_916_; lean_object* v_usize_917_; lean_object* v_ssize_918_; lean_object* v_name_919_; lean_object* v_cidx_920_; lean_object* v_size_921_; lean_object* v_usize_922_; lean_object* v_ssize_923_; uint8_t v___x_924_; 
v_name_914_ = lean_ctor_get(v_x_912_, 0);
v_cidx_915_ = lean_ctor_get(v_x_912_, 1);
v_size_916_ = lean_ctor_get(v_x_912_, 2);
v_usize_917_ = lean_ctor_get(v_x_912_, 3);
v_ssize_918_ = lean_ctor_get(v_x_912_, 4);
v_name_919_ = lean_ctor_get(v_x_913_, 0);
v_cidx_920_ = lean_ctor_get(v_x_913_, 1);
v_size_921_ = lean_ctor_get(v_x_913_, 2);
v_usize_922_ = lean_ctor_get(v_x_913_, 3);
v_ssize_923_ = lean_ctor_get(v_x_913_, 4);
v___x_924_ = lean_name_eq(v_name_914_, v_name_919_);
if (v___x_924_ == 0)
{
return v___x_924_;
}
else
{
uint8_t v___x_925_; 
v___x_925_ = lean_nat_dec_eq(v_cidx_915_, v_cidx_920_);
if (v___x_925_ == 0)
{
return v___x_925_;
}
else
{
uint8_t v___x_926_; 
v___x_926_ = lean_nat_dec_eq(v_size_916_, v_size_921_);
if (v___x_926_ == 0)
{
return v___x_926_;
}
else
{
uint8_t v___x_927_; 
v___x_927_ = lean_nat_dec_eq(v_usize_917_, v_usize_922_);
if (v___x_927_ == 0)
{
return v___x_927_;
}
else
{
uint8_t v___x_928_; 
v___x_928_ = lean_nat_dec_eq(v_ssize_918_, v_ssize_923_);
return v___x_928_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instBEqCtorInfo_beq___boxed(lean_object* v_x_929_, lean_object* v_x_930_){
_start:
{
uint8_t v_res_931_; lean_object* v_r_932_; 
v_res_931_ = l_Lean_IR_instBEqCtorInfo_beq(v_x_929_, v_x_930_);
lean_dec_ref(v_x_930_);
lean_dec_ref(v_x_929_);
v_r_932_ = lean_box(v_res_931_);
return v_r_932_;
}
}
static lean_object* _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_944_; lean_object* v___x_945_; 
v___x_944_ = lean_unsigned_to_nat(8u);
v___x_945_ = lean_nat_to_int(v___x_944_);
return v___x_945_;
}
}
static lean_object* _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11(void){
_start:
{
lean_object* v___x_955_; lean_object* v___x_956_; 
v___x_955_ = lean_unsigned_to_nat(9u);
v___x_956_ = lean_nat_to_int(v___x_955_);
return v___x_956_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg(lean_object* v_x_960_){
_start:
{
lean_object* v_name_961_; lean_object* v_cidx_962_; lean_object* v_size_963_; lean_object* v_usize_964_; lean_object* v_ssize_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; uint8_t v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; 
v_name_961_ = lean_ctor_get(v_x_960_, 0);
lean_inc(v_name_961_);
v_cidx_962_ = lean_ctor_get(v_x_960_, 1);
lean_inc(v_cidx_962_);
v_size_963_ = lean_ctor_get(v_x_960_, 2);
lean_inc(v_size_963_);
v_usize_964_ = lean_ctor_get(v_x_960_, 3);
lean_inc(v_usize_964_);
v_ssize_965_ = lean_ctor_get(v_x_960_, 4);
lean_inc(v_ssize_965_);
lean_dec_ref(v_x_960_);
v___x_966_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__5));
v___x_967_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__3));
v___x_968_ = lean_obj_once(&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4, &l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4_once, _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4);
v___x_969_ = lean_unsigned_to_nat(0u);
v___x_970_ = l_Lean_Name_reprPrec(v_name_961_, v___x_969_);
v___x_971_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_971_, 0, v___x_968_);
lean_ctor_set(v___x_971_, 1, v___x_970_);
v___x_972_ = 0;
v___x_973_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_973_, 0, v___x_971_);
lean_ctor_set_uint8(v___x_973_, sizeof(void*)*1, v___x_972_);
v___x_974_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_974_, 0, v___x_967_);
lean_ctor_set(v___x_974_, 1, v___x_973_);
v___x_975_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__2));
v___x_976_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_976_, 0, v___x_974_);
lean_ctor_set(v___x_976_, 1, v___x_975_);
v___x_977_ = lean_box(1);
v___x_978_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_978_, 0, v___x_976_);
lean_ctor_set(v___x_978_, 1, v___x_977_);
v___x_979_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__6));
v___x_980_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_980_, 0, v___x_978_);
lean_ctor_set(v___x_980_, 1, v___x_979_);
v___x_981_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_981_, 0, v___x_980_);
lean_ctor_set(v___x_981_, 1, v___x_966_);
v___x_982_ = l_Nat_reprFast(v_cidx_962_);
lean_dec(v_cidx_962_);
v___x_983_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_983_, 0, v___x_982_);
v___x_984_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_984_, 0, v___x_968_);
lean_ctor_set(v___x_984_, 1, v___x_983_);
v___x_985_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_985_, 0, v___x_984_);
lean_ctor_set_uint8(v___x_985_, sizeof(void*)*1, v___x_972_);
v___x_986_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_986_, 0, v___x_981_);
lean_ctor_set(v___x_986_, 1, v___x_985_);
v___x_987_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_987_, 0, v___x_986_);
lean_ctor_set(v___x_987_, 1, v___x_975_);
v___x_988_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_988_, 0, v___x_987_);
lean_ctor_set(v___x_988_, 1, v___x_977_);
v___x_989_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__8));
v___x_990_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_990_, 0, v___x_988_);
lean_ctor_set(v___x_990_, 1, v___x_989_);
v___x_991_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_991_, 0, v___x_990_);
lean_ctor_set(v___x_991_, 1, v___x_966_);
v___x_992_ = l_Nat_reprFast(v_size_963_);
lean_dec(v_size_963_);
v___x_993_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_993_, 0, v___x_992_);
v___x_994_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_994_, 0, v___x_968_);
lean_ctor_set(v___x_994_, 1, v___x_993_);
v___x_995_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_995_, 0, v___x_994_);
lean_ctor_set_uint8(v___x_995_, sizeof(void*)*1, v___x_972_);
v___x_996_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_996_, 0, v___x_991_);
lean_ctor_set(v___x_996_, 1, v___x_995_);
v___x_997_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_997_, 0, v___x_996_);
lean_ctor_set(v___x_997_, 1, v___x_975_);
v___x_998_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_998_, 0, v___x_997_);
lean_ctor_set(v___x_998_, 1, v___x_977_);
v___x_999_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__10));
v___x_1000_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1000_, 0, v___x_998_);
lean_ctor_set(v___x_1000_, 1, v___x_999_);
v___x_1001_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1001_, 0, v___x_1000_);
lean_ctor_set(v___x_1001_, 1, v___x_966_);
v___x_1002_ = lean_obj_once(&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11, &l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11_once, _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11);
v___x_1003_ = l_Nat_reprFast(v_usize_964_);
lean_dec(v_usize_964_);
v___x_1004_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1004_, 0, v___x_1003_);
v___x_1005_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1005_, 0, v___x_1002_);
lean_ctor_set(v___x_1005_, 1, v___x_1004_);
v___x_1006_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1006_, 0, v___x_1005_);
lean_ctor_set_uint8(v___x_1006_, sizeof(void*)*1, v___x_972_);
v___x_1007_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1007_, 0, v___x_1001_);
lean_ctor_set(v___x_1007_, 1, v___x_1006_);
v___x_1008_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1008_, 0, v___x_1007_);
lean_ctor_set(v___x_1008_, 1, v___x_975_);
v___x_1009_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1009_, 0, v___x_1008_);
lean_ctor_set(v___x_1009_, 1, v___x_977_);
v___x_1010_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__13));
v___x_1011_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1011_, 0, v___x_1009_);
lean_ctor_set(v___x_1011_, 1, v___x_1010_);
v___x_1012_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1012_, 0, v___x_1011_);
lean_ctor_set(v___x_1012_, 1, v___x_966_);
v___x_1013_ = l_Nat_reprFast(v_ssize_965_);
lean_dec(v_ssize_965_);
v___x_1014_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1014_, 0, v___x_1013_);
v___x_1015_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1015_, 0, v___x_1002_);
lean_ctor_set(v___x_1015_, 1, v___x_1014_);
v___x_1016_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1016_, 0, v___x_1015_);
lean_ctor_set_uint8(v___x_1016_, sizeof(void*)*1, v___x_972_);
v___x_1017_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1017_, 0, v___x_1012_);
lean_ctor_set(v___x_1017_, 1, v___x_1016_);
v___x_1018_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__10, &l_Lean_IR_instReprVarId_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__10);
v___x_1019_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__11));
v___x_1020_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1020_, 0, v___x_1019_);
lean_ctor_set(v___x_1020_, 1, v___x_1017_);
v___x_1021_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__12));
v___x_1022_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1022_, 0, v___x_1020_);
lean_ctor_set(v___x_1022_, 1, v___x_1021_);
v___x_1023_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1023_, 0, v___x_1018_);
lean_ctor_set(v___x_1023_, 1, v___x_1022_);
v___x_1024_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1024_, 0, v___x_1023_);
lean_ctor_set_uint8(v___x_1024_, sizeof(void*)*1, v___x_972_);
return v___x_1024_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprCtorInfo_repr(lean_object* v_x_1025_, lean_object* v_prec_1026_){
_start:
{
lean_object* v___x_1027_; 
v___x_1027_ = l_Lean_IR_instReprCtorInfo_repr___redArg(v_x_1025_);
return v___x_1027_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprCtorInfo_repr___boxed(lean_object* v_x_1028_, lean_object* v_prec_1029_){
_start:
{
lean_object* v_res_1030_; 
v_res_1030_ = l_Lean_IR_instReprCtorInfo_repr(v_x_1028_, v_prec_1029_);
lean_dec(v_prec_1029_);
return v_res_1030_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_CtorInfo_isRef(lean_object* v_info_1033_){
_start:
{
lean_object* v_size_1034_; lean_object* v_usize_1035_; lean_object* v_ssize_1036_; lean_object* v___x_1037_; uint8_t v___x_1038_; 
v_size_1034_ = lean_ctor_get(v_info_1033_, 2);
v_usize_1035_ = lean_ctor_get(v_info_1033_, 3);
v_ssize_1036_ = lean_ctor_get(v_info_1033_, 4);
v___x_1037_ = lean_unsigned_to_nat(0u);
v___x_1038_ = lean_nat_dec_lt(v___x_1037_, v_size_1034_);
if (v___x_1038_ == 0)
{
uint8_t v___x_1039_; 
v___x_1039_ = lean_nat_dec_lt(v___x_1037_, v_usize_1035_);
if (v___x_1039_ == 0)
{
uint8_t v___x_1040_; 
v___x_1040_ = lean_nat_dec_lt(v___x_1037_, v_ssize_1036_);
return v___x_1040_;
}
else
{
return v___x_1039_;
}
}
else
{
return v___x_1038_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_isRef___boxed(lean_object* v_info_1041_){
_start:
{
uint8_t v_res_1042_; lean_object* v_r_1043_; 
v_res_1042_ = l_Lean_IR_CtorInfo_isRef(v_info_1041_);
lean_dec_ref(v_info_1041_);
v_r_1043_ = lean_box(v_res_1042_);
return v_r_1043_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_CtorInfo_isScalar(lean_object* v_info_1044_){
_start:
{
uint8_t v___x_1045_; 
v___x_1045_ = l_Lean_IR_CtorInfo_isRef(v_info_1044_);
if (v___x_1045_ == 0)
{
uint8_t v___x_1046_; 
v___x_1046_ = 1;
return v___x_1046_;
}
else
{
uint8_t v___x_1047_; 
v___x_1047_ = 0;
return v___x_1047_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_isScalar___boxed(lean_object* v_info_1048_){
_start:
{
uint8_t v_res_1049_; lean_object* v_r_1050_; 
v_res_1049_ = l_Lean_IR_CtorInfo_isScalar(v_info_1048_);
lean_dec_ref(v_info_1048_);
v_r_1050_ = lean_box(v_res_1049_);
return v_r_1050_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_type(lean_object* v_info_1051_){
_start:
{
uint8_t v___x_1052_; 
v___x_1052_ = l_Lean_IR_CtorInfo_isRef(v_info_1051_);
if (v___x_1052_ == 0)
{
lean_object* v___x_1053_; 
v___x_1053_ = lean_box(12);
return v___x_1053_;
}
else
{
lean_object* v___x_1054_; 
v___x_1054_ = lean_box(7);
return v___x_1054_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_type___boxed(lean_object* v_info_1055_){
_start:
{
lean_object* v_res_1056_; 
v_res_1056_ = l_Lean_IR_CtorInfo_type(v_info_1055_);
lean_dec_ref(v_info_1055_);
return v_res_1056_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorIdx___impl(lean_object* v_x_1057_){
_start:
{
lean_object* v___x_1058_; 
v___x_1058_ = lean_obj_tag_nat(v_x_1057_);
return v___x_1058_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorIdx___impl___boxed(lean_object* v_x_1059_){
_start:
{
lean_object* v_res_1060_; 
v_res_1060_ = l_Lean_IR_Expr_ctorIdx___impl(v_x_1059_);
lean_dec_ref(v_x_1059_);
return v_res_1060_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim___redArg(lean_object* v_t_1061_, lean_object* v_k_1062_){
_start:
{
switch(lean_obj_tag(v_t_1061_))
{
case 0:
{
lean_object* v_i_1063_; lean_object* v_ys_1064_; lean_object* v___x_1065_; 
v_i_1063_ = lean_ctor_get(v_t_1061_, 0);
lean_inc_ref(v_i_1063_);
v_ys_1064_ = lean_ctor_get(v_t_1061_, 1);
lean_inc_ref(v_ys_1064_);
lean_dec_ref_known(v_t_1061_, 2);
v___x_1065_ = lean_apply_2(v_k_1062_, v_i_1063_, v_ys_1064_);
return v___x_1065_;
}
case 2:
{
lean_object* v_x_1066_; lean_object* v_i_1067_; uint8_t v_updtHeader_1068_; lean_object* v_ys_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; 
v_x_1066_ = lean_ctor_get(v_t_1061_, 0);
lean_inc(v_x_1066_);
v_i_1067_ = lean_ctor_get(v_t_1061_, 1);
lean_inc_ref(v_i_1067_);
v_updtHeader_1068_ = lean_ctor_get_uint8(v_t_1061_, sizeof(void*)*3);
v_ys_1069_ = lean_ctor_get(v_t_1061_, 2);
lean_inc_ref(v_ys_1069_);
lean_dec_ref_known(v_t_1061_, 3);
v___x_1070_ = lean_box(v_updtHeader_1068_);
v___x_1071_ = lean_apply_4(v_k_1062_, v_x_1066_, v_i_1067_, v___x_1070_, v_ys_1069_);
return v___x_1071_;
}
case 5:
{
lean_object* v_n_1072_; lean_object* v_offset_1073_; lean_object* v_x_1074_; lean_object* v___x_1075_; 
v_n_1072_ = lean_ctor_get(v_t_1061_, 0);
lean_inc(v_n_1072_);
v_offset_1073_ = lean_ctor_get(v_t_1061_, 1);
lean_inc(v_offset_1073_);
v_x_1074_ = lean_ctor_get(v_t_1061_, 2);
lean_inc(v_x_1074_);
lean_dec_ref_known(v_t_1061_, 3);
v___x_1075_ = lean_apply_3(v_k_1062_, v_n_1072_, v_offset_1073_, v_x_1074_);
return v___x_1075_;
}
case 6:
{
lean_object* v_c_1076_; lean_object* v_ys_1077_; lean_object* v___x_1078_; 
v_c_1076_ = lean_ctor_get(v_t_1061_, 0);
lean_inc(v_c_1076_);
v_ys_1077_ = lean_ctor_get(v_t_1061_, 1);
lean_inc_ref(v_ys_1077_);
lean_dec_ref_known(v_t_1061_, 2);
v___x_1078_ = lean_apply_2(v_k_1062_, v_c_1076_, v_ys_1077_);
return v___x_1078_;
}
case 7:
{
lean_object* v_c_1079_; lean_object* v_ys_1080_; lean_object* v___x_1081_; 
v_c_1079_ = lean_ctor_get(v_t_1061_, 0);
lean_inc(v_c_1079_);
v_ys_1080_ = lean_ctor_get(v_t_1061_, 1);
lean_inc_ref(v_ys_1080_);
lean_dec_ref_known(v_t_1061_, 2);
v___x_1081_ = lean_apply_2(v_k_1062_, v_c_1079_, v_ys_1080_);
return v___x_1081_;
}
case 8:
{
lean_object* v_x_1082_; lean_object* v_ys_1083_; lean_object* v___x_1084_; 
v_x_1082_ = lean_ctor_get(v_t_1061_, 0);
lean_inc(v_x_1082_);
v_ys_1083_ = lean_ctor_get(v_t_1061_, 1);
lean_inc_ref(v_ys_1083_);
lean_dec_ref_known(v_t_1061_, 2);
v___x_1084_ = lean_apply_2(v_k_1062_, v_x_1082_, v_ys_1083_);
return v___x_1084_;
}
case 10:
{
lean_object* v_x_1085_; lean_object* v___x_1086_; 
v_x_1085_ = lean_ctor_get(v_t_1061_, 0);
lean_inc(v_x_1085_);
lean_dec_ref_known(v_t_1061_, 1);
v___x_1086_ = lean_apply_1(v_k_1062_, v_x_1085_);
return v___x_1086_;
}
case 11:
{
lean_object* v_v_1087_; lean_object* v___x_1088_; 
v_v_1087_ = lean_ctor_get(v_t_1061_, 0);
lean_inc_ref(v_v_1087_);
lean_dec_ref_known(v_t_1061_, 1);
v___x_1088_ = lean_apply_1(v_k_1062_, v_v_1087_);
return v___x_1088_;
}
case 12:
{
lean_object* v_x_1089_; lean_object* v___x_1090_; 
v_x_1089_ = lean_ctor_get(v_t_1061_, 0);
lean_inc(v_x_1089_);
lean_dec_ref_known(v_t_1061_, 1);
v___x_1090_ = lean_apply_1(v_k_1062_, v_x_1089_);
return v___x_1090_;
}
default: 
{
lean_object* v_n_1091_; lean_object* v_x_1092_; lean_object* v___x_1093_; 
v_n_1091_ = lean_ctor_get(v_t_1061_, 0);
lean_inc(v_n_1091_);
v_x_1092_ = lean_ctor_get(v_t_1061_, 1);
lean_inc(v_x_1092_);
lean_dec_ref(v_t_1061_);
v___x_1093_ = lean_apply_2(v_k_1062_, v_n_1091_, v_x_1092_);
return v___x_1093_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim(lean_object* v_motive_1094_, lean_object* v_ctorIdx_1095_, lean_object* v_t_1096_, lean_object* v_h_1097_, lean_object* v_k_1098_){
_start:
{
lean_object* v___x_1099_; 
v___x_1099_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1096_, v_k_1098_);
return v___x_1099_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim___boxed(lean_object* v_motive_1100_, lean_object* v_ctorIdx_1101_, lean_object* v_t_1102_, lean_object* v_h_1103_, lean_object* v_k_1104_){
_start:
{
lean_object* v_res_1105_; 
v_res_1105_ = l_Lean_IR_Expr_ctorElim(v_motive_1100_, v_ctorIdx_1101_, v_t_1102_, v_h_1103_, v_k_1104_);
lean_dec(v_ctorIdx_1101_);
return v_res_1105_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctor_elim___redArg(lean_object* v_t_1106_, lean_object* v_ctor_1107_){
_start:
{
lean_object* v___x_1108_; 
v___x_1108_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1106_, v_ctor_1107_);
return v___x_1108_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctor_elim(lean_object* v_motive_1109_, lean_object* v_t_1110_, lean_object* v_h_1111_, lean_object* v_ctor_1112_){
_start:
{
lean_object* v___x_1113_; 
v___x_1113_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1110_, v_ctor_1112_);
return v___x_1113_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reset_elim___redArg(lean_object* v_t_1114_, lean_object* v_reset_1115_){
_start:
{
lean_object* v___x_1116_; 
v___x_1116_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1114_, v_reset_1115_);
return v___x_1116_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reset_elim(lean_object* v_motive_1117_, lean_object* v_t_1118_, lean_object* v_h_1119_, lean_object* v_reset_1120_){
_start:
{
lean_object* v___x_1121_; 
v___x_1121_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1118_, v_reset_1120_);
return v___x_1121_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reuse_elim___redArg(lean_object* v_t_1122_, lean_object* v_reuse_1123_){
_start:
{
lean_object* v___x_1124_; 
v___x_1124_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1122_, v_reuse_1123_);
return v___x_1124_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reuse_elim(lean_object* v_motive_1125_, lean_object* v_t_1126_, lean_object* v_h_1127_, lean_object* v_reuse_1128_){
_start:
{
lean_object* v___x_1129_; 
v___x_1129_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1126_, v_reuse_1128_);
return v___x_1129_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_proj_elim___redArg(lean_object* v_t_1130_, lean_object* v_proj_1131_){
_start:
{
lean_object* v___x_1132_; 
v___x_1132_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1130_, v_proj_1131_);
return v___x_1132_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_proj_elim(lean_object* v_motive_1133_, lean_object* v_t_1134_, lean_object* v_h_1135_, lean_object* v_proj_1136_){
_start:
{
lean_object* v___x_1137_; 
v___x_1137_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1134_, v_proj_1136_);
return v___x_1137_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_uproj_elim___redArg(lean_object* v_t_1138_, lean_object* v_uproj_1139_){
_start:
{
lean_object* v___x_1140_; 
v___x_1140_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1138_, v_uproj_1139_);
return v___x_1140_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_uproj_elim(lean_object* v_motive_1141_, lean_object* v_t_1142_, lean_object* v_h_1143_, lean_object* v_uproj_1144_){
_start:
{
lean_object* v___x_1145_; 
v___x_1145_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1142_, v_uproj_1144_);
return v___x_1145_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_sproj_elim___redArg(lean_object* v_t_1146_, lean_object* v_sproj_1147_){
_start:
{
lean_object* v___x_1148_; 
v___x_1148_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1146_, v_sproj_1147_);
return v___x_1148_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_sproj_elim(lean_object* v_motive_1149_, lean_object* v_t_1150_, lean_object* v_h_1151_, lean_object* v_sproj_1152_){
_start:
{
lean_object* v___x_1153_; 
v___x_1153_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1150_, v_sproj_1152_);
return v___x_1153_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_fap_elim___redArg(lean_object* v_t_1154_, lean_object* v_fap_1155_){
_start:
{
lean_object* v___x_1156_; 
v___x_1156_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1154_, v_fap_1155_);
return v___x_1156_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_fap_elim(lean_object* v_motive_1157_, lean_object* v_t_1158_, lean_object* v_h_1159_, lean_object* v_fap_1160_){
_start:
{
lean_object* v___x_1161_; 
v___x_1161_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1158_, v_fap_1160_);
return v___x_1161_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_pap_elim___redArg(lean_object* v_t_1162_, lean_object* v_pap_1163_){
_start:
{
lean_object* v___x_1164_; 
v___x_1164_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1162_, v_pap_1163_);
return v___x_1164_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_pap_elim(lean_object* v_motive_1165_, lean_object* v_t_1166_, lean_object* v_h_1167_, lean_object* v_pap_1168_){
_start:
{
lean_object* v___x_1169_; 
v___x_1169_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1166_, v_pap_1168_);
return v___x_1169_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ap_elim___redArg(lean_object* v_t_1170_, lean_object* v_ap_1171_){
_start:
{
lean_object* v___x_1172_; 
v___x_1172_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1170_, v_ap_1171_);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ap_elim(lean_object* v_motive_1173_, lean_object* v_t_1174_, lean_object* v_h_1175_, lean_object* v_ap_1176_){
_start:
{
lean_object* v___x_1177_; 
v___x_1177_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1174_, v_ap_1176_);
return v___x_1177_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_box_elim___redArg(lean_object* v_t_1178_, lean_object* v_box_1179_){
_start:
{
lean_object* v___x_1180_; 
v___x_1180_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1178_, v_box_1179_);
return v___x_1180_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_box_elim(lean_object* v_motive_1181_, lean_object* v_t_1182_, lean_object* v_h_1183_, lean_object* v_box_1184_){
_start:
{
lean_object* v___x_1185_; 
v___x_1185_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1182_, v_box_1184_);
return v___x_1185_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_unbox_elim___redArg(lean_object* v_t_1186_, lean_object* v_unbox_1187_){
_start:
{
lean_object* v___x_1188_; 
v___x_1188_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1186_, v_unbox_1187_);
return v___x_1188_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_unbox_elim(lean_object* v_motive_1189_, lean_object* v_t_1190_, lean_object* v_h_1191_, lean_object* v_unbox_1192_){
_start:
{
lean_object* v___x_1193_; 
v___x_1193_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1190_, v_unbox_1192_);
return v___x_1193_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_lit_elim___redArg(lean_object* v_t_1194_, lean_object* v_lit_1195_){
_start:
{
lean_object* v___x_1196_; 
v___x_1196_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1194_, v_lit_1195_);
return v___x_1196_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_lit_elim(lean_object* v_motive_1197_, lean_object* v_t_1198_, lean_object* v_h_1199_, lean_object* v_lit_1200_){
_start:
{
lean_object* v___x_1201_; 
v___x_1201_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1198_, v_lit_1200_);
return v___x_1201_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_isShared_elim___redArg(lean_object* v_t_1202_, lean_object* v_isShared_1203_){
_start:
{
lean_object* v___x_1204_; 
v___x_1204_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1202_, v_isShared_1203_);
return v___x_1204_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_isShared_elim(lean_object* v_motive_1205_, lean_object* v_t_1206_, lean_object* v_h_1207_, lean_object* v_isShared_1208_){
_start:
{
lean_object* v___x_1209_; 
v___x_1209_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1206_, v_isShared_1208_);
return v___x_1209_;
}
}
static lean_object* _init_l_Lean_IR_instReprParam_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1232_; lean_object* v___x_1233_; 
v___x_1232_ = lean_unsigned_to_nat(5u);
v___x_1233_ = lean_nat_to_int(v___x_1232_);
return v___x_1233_;
}
}
static lean_object* _init_l_Lean_IR_instReprParam_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_1237_; lean_object* v___x_1238_; 
v___x_1237_ = lean_unsigned_to_nat(10u);
v___x_1238_ = lean_nat_to_int(v___x_1237_);
return v___x_1238_;
}
}
static lean_object* _init_l_Lean_IR_instReprParam_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_1242_; lean_object* v___x_1243_; 
v___x_1242_ = lean_unsigned_to_nat(6u);
v___x_1243_ = lean_nat_to_int(v___x_1242_);
return v___x_1243_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr___redArg(lean_object* v_x_1244_){
_start:
{
lean_object* v_x_1245_; uint8_t v_borrow_1246_; lean_object* v_ty_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; uint8_t v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; 
v_x_1245_ = lean_ctor_get(v_x_1244_, 0);
lean_inc(v_x_1245_);
v_borrow_1246_ = lean_ctor_get_uint8(v_x_1244_, sizeof(void*)*2);
v_ty_1247_ = lean_ctor_get(v_x_1244_, 1);
lean_inc(v_ty_1247_);
lean_dec_ref(v_x_1244_);
v___x_1248_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__5));
v___x_1249_ = ((lean_object*)(l_Lean_IR_instReprParam_repr___redArg___closed__3));
v___x_1250_ = lean_obj_once(&l_Lean_IR_instReprParam_repr___redArg___closed__4, &l_Lean_IR_instReprParam_repr___redArg___closed__4_once, _init_l_Lean_IR_instReprParam_repr___redArg___closed__4);
v___x_1251_ = lean_unsigned_to_nat(0u);
v___x_1252_ = l_Lean_IR_instReprVarId_repr___redArg(v_x_1245_);
lean_dec(v_x_1245_);
v___x_1253_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1253_, 0, v___x_1250_);
lean_ctor_set(v___x_1253_, 1, v___x_1252_);
v___x_1254_ = 0;
v___x_1255_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1255_, 0, v___x_1253_);
lean_ctor_set_uint8(v___x_1255_, sizeof(void*)*1, v___x_1254_);
v___x_1256_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1256_, 0, v___x_1249_);
lean_ctor_set(v___x_1256_, 1, v___x_1255_);
v___x_1257_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__2));
v___x_1258_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1258_, 0, v___x_1256_);
lean_ctor_set(v___x_1258_, 1, v___x_1257_);
v___x_1259_ = lean_box(1);
v___x_1260_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1260_, 0, v___x_1258_);
lean_ctor_set(v___x_1260_, 1, v___x_1259_);
v___x_1261_ = ((lean_object*)(l_Lean_IR_instReprParam_repr___redArg___closed__6));
v___x_1262_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1262_, 0, v___x_1260_);
lean_ctor_set(v___x_1262_, 1, v___x_1261_);
v___x_1263_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1263_, 0, v___x_1262_);
lean_ctor_set(v___x_1263_, 1, v___x_1248_);
v___x_1264_ = lean_obj_once(&l_Lean_IR_instReprParam_repr___redArg___closed__7, &l_Lean_IR_instReprParam_repr___redArg___closed__7_once, _init_l_Lean_IR_instReprParam_repr___redArg___closed__7);
v___x_1265_ = l_Bool_repr___redArg(v_borrow_1246_);
v___x_1266_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1266_, 0, v___x_1264_);
lean_ctor_set(v___x_1266_, 1, v___x_1265_);
v___x_1267_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1267_, 0, v___x_1266_);
lean_ctor_set_uint8(v___x_1267_, sizeof(void*)*1, v___x_1254_);
v___x_1268_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1268_, 0, v___x_1263_);
lean_ctor_set(v___x_1268_, 1, v___x_1267_);
v___x_1269_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1269_, 0, v___x_1268_);
lean_ctor_set(v___x_1269_, 1, v___x_1257_);
v___x_1270_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1270_, 0, v___x_1269_);
lean_ctor_set(v___x_1270_, 1, v___x_1259_);
v___x_1271_ = ((lean_object*)(l_Lean_IR_instReprParam_repr___redArg___closed__9));
v___x_1272_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1272_, 0, v___x_1270_);
lean_ctor_set(v___x_1272_, 1, v___x_1271_);
v___x_1273_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1273_, 0, v___x_1272_);
lean_ctor_set(v___x_1273_, 1, v___x_1248_);
v___x_1274_ = lean_obj_once(&l_Lean_IR_instReprParam_repr___redArg___closed__10, &l_Lean_IR_instReprParam_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprParam_repr___redArg___closed__10);
v___x_1275_ = l_Lean_IR_instReprIRType_repr(v_ty_1247_, v___x_1251_);
v___x_1276_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1276_, 0, v___x_1274_);
lean_ctor_set(v___x_1276_, 1, v___x_1275_);
v___x_1277_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1277_, 0, v___x_1276_);
lean_ctor_set_uint8(v___x_1277_, sizeof(void*)*1, v___x_1254_);
v___x_1278_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1278_, 0, v___x_1273_);
lean_ctor_set(v___x_1278_, 1, v___x_1277_);
v___x_1279_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__10, &l_Lean_IR_instReprVarId_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__10);
v___x_1280_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__11));
v___x_1281_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1281_, 0, v___x_1280_);
lean_ctor_set(v___x_1281_, 1, v___x_1278_);
v___x_1282_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__12));
v___x_1283_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1283_, 0, v___x_1281_);
lean_ctor_set(v___x_1283_, 1, v___x_1282_);
v___x_1284_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1284_, 0, v___x_1279_);
lean_ctor_set(v___x_1284_, 1, v___x_1283_);
v___x_1285_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1285_, 0, v___x_1284_);
lean_ctor_set_uint8(v___x_1285_, sizeof(void*)*1, v___x_1254_);
return v___x_1285_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr(lean_object* v_x_1286_, lean_object* v_prec_1287_){
_start:
{
lean_object* v___x_1288_; 
v___x_1288_ = l_Lean_IR_instReprParam_repr___redArg(v_x_1286_);
return v___x_1288_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr___boxed(lean_object* v_x_1289_, lean_object* v_prec_1290_){
_start:
{
lean_object* v_res_1291_; 
v_res_1291_ = l_Lean_IR_instReprParam_repr(v_x_1289_, v_prec_1290_);
lean_dec(v_prec_1290_);
return v_res_1291_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorIdx___impl(lean_object* v_x_1294_){
_start:
{
lean_object* v___x_1295_; 
v___x_1295_ = lean_obj_tag_nat(v_x_1294_);
return v___x_1295_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorIdx___impl___boxed(lean_object* v_x_1296_){
_start:
{
lean_object* v_res_1297_; 
v_res_1297_ = l_Lean_IR_Alt_ctorIdx___impl(v_x_1296_);
lean_dec_ref(v_x_1296_);
return v_res_1297_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim___redArg(lean_object* v_t_1298_, lean_object* v_k_1299_){
_start:
{
if (lean_obj_tag(v_t_1298_) == 0)
{
lean_object* v_info_1300_; lean_object* v_b_1301_; lean_object* v___x_1302_; 
v_info_1300_ = lean_ctor_get(v_t_1298_, 0);
lean_inc_ref(v_info_1300_);
v_b_1301_ = lean_ctor_get(v_t_1298_, 1);
lean_inc(v_b_1301_);
lean_dec_ref_known(v_t_1298_, 2);
v___x_1302_ = lean_apply_2(v_k_1299_, v_info_1300_, v_b_1301_);
return v___x_1302_;
}
else
{
lean_object* v_b_1303_; lean_object* v___x_1304_; 
v_b_1303_ = lean_ctor_get(v_t_1298_, 0);
lean_inc(v_b_1303_);
lean_dec_ref_known(v_t_1298_, 1);
v___x_1304_ = lean_apply_1(v_k_1299_, v_b_1303_);
return v___x_1304_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim(lean_object* v_motive__1_1305_, lean_object* v_ctorIdx_1306_, lean_object* v_t_1307_, lean_object* v_h_1308_, lean_object* v_k_1309_){
_start:
{
lean_object* v___x_1310_; 
v___x_1310_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1307_, v_k_1309_);
return v___x_1310_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim___boxed(lean_object* v_motive__1_1311_, lean_object* v_ctorIdx_1312_, lean_object* v_t_1313_, lean_object* v_h_1314_, lean_object* v_k_1315_){
_start:
{
lean_object* v_res_1316_; 
v_res_1316_ = l_Lean_IR_Alt_ctorElim(v_motive__1_1311_, v_ctorIdx_1312_, v_t_1313_, v_h_1314_, v_k_1315_);
lean_dec(v_ctorIdx_1312_);
return v_res_1316_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctor_elim___redArg(lean_object* v_t_1317_, lean_object* v_ctor_1318_){
_start:
{
lean_object* v___x_1319_; 
v___x_1319_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1317_, v_ctor_1318_);
return v___x_1319_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctor_elim(lean_object* v_motive__1_1320_, lean_object* v_t_1321_, lean_object* v_h_1322_, lean_object* v_ctor_1323_){
_start:
{
lean_object* v___x_1324_; 
v___x_1324_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1321_, v_ctor_1323_);
return v___x_1324_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_default_elim___redArg(lean_object* v_t_1325_, lean_object* v_default_1326_){
_start:
{
lean_object* v___x_1327_; 
v___x_1327_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1325_, v_default_1326_);
return v___x_1327_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_default_elim(lean_object* v_motive__1_1328_, lean_object* v_t_1329_, lean_object* v_h_1330_, lean_object* v_default_1331_){
_start:
{
lean_object* v___x_1332_; 
v___x_1332_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1329_, v_default_1331_);
return v___x_1332_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorIdx___impl(lean_object* v_x_1333_){
_start:
{
lean_object* v___x_1334_; 
v___x_1334_ = lean_obj_tag_nat(v_x_1333_);
return v___x_1334_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorIdx___impl___boxed(lean_object* v_x_1335_){
_start:
{
lean_object* v_res_1336_; 
v_res_1336_ = l_Lean_IR_FnBody_ctorIdx___impl(v_x_1335_);
lean_dec(v_x_1335_);
return v_res_1336_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim___redArg(lean_object* v_t_1337_, lean_object* v_k_1338_){
_start:
{
switch(lean_obj_tag(v_t_1337_))
{
case 0:
{
lean_object* v_x_1339_; lean_object* v_ty_1340_; lean_object* v_e_1341_; lean_object* v_b_1342_; lean_object* v___x_1343_; 
v_x_1339_ = lean_ctor_get(v_t_1337_, 0);
lean_inc(v_x_1339_);
v_ty_1340_ = lean_ctor_get(v_t_1337_, 1);
lean_inc(v_ty_1340_);
v_e_1341_ = lean_ctor_get(v_t_1337_, 2);
lean_inc_ref(v_e_1341_);
v_b_1342_ = lean_ctor_get(v_t_1337_, 3);
lean_inc(v_b_1342_);
lean_dec_ref_known(v_t_1337_, 4);
v___x_1343_ = lean_apply_4(v_k_1338_, v_x_1339_, v_ty_1340_, v_e_1341_, v_b_1342_);
return v___x_1343_;
}
case 1:
{
lean_object* v_j_1344_; lean_object* v_xs_1345_; lean_object* v_v_1346_; lean_object* v_b_1347_; lean_object* v___x_1348_; 
v_j_1344_ = lean_ctor_get(v_t_1337_, 0);
lean_inc(v_j_1344_);
v_xs_1345_ = lean_ctor_get(v_t_1337_, 1);
lean_inc_ref(v_xs_1345_);
v_v_1346_ = lean_ctor_get(v_t_1337_, 2);
lean_inc(v_v_1346_);
v_b_1347_ = lean_ctor_get(v_t_1337_, 3);
lean_inc(v_b_1347_);
lean_dec_ref_known(v_t_1337_, 4);
v___x_1348_ = lean_apply_4(v_k_1338_, v_j_1344_, v_xs_1345_, v_v_1346_, v_b_1347_);
return v___x_1348_;
}
case 3:
{
lean_object* v_x_1349_; lean_object* v_cidx_1350_; lean_object* v_b_1351_; lean_object* v___x_1352_; 
v_x_1349_ = lean_ctor_get(v_t_1337_, 0);
lean_inc(v_x_1349_);
v_cidx_1350_ = lean_ctor_get(v_t_1337_, 1);
lean_inc(v_cidx_1350_);
v_b_1351_ = lean_ctor_get(v_t_1337_, 2);
lean_inc(v_b_1351_);
lean_dec_ref_known(v_t_1337_, 3);
v___x_1352_ = lean_apply_3(v_k_1338_, v_x_1349_, v_cidx_1350_, v_b_1351_);
return v___x_1352_;
}
case 5:
{
lean_object* v_x_1353_; lean_object* v_i_1354_; lean_object* v_offset_1355_; lean_object* v_y_1356_; lean_object* v_ty_1357_; lean_object* v_b_1358_; lean_object* v___x_1359_; 
v_x_1353_ = lean_ctor_get(v_t_1337_, 0);
lean_inc(v_x_1353_);
v_i_1354_ = lean_ctor_get(v_t_1337_, 1);
lean_inc(v_i_1354_);
v_offset_1355_ = lean_ctor_get(v_t_1337_, 2);
lean_inc(v_offset_1355_);
v_y_1356_ = lean_ctor_get(v_t_1337_, 3);
lean_inc(v_y_1356_);
v_ty_1357_ = lean_ctor_get(v_t_1337_, 4);
lean_inc(v_ty_1357_);
v_b_1358_ = lean_ctor_get(v_t_1337_, 5);
lean_inc(v_b_1358_);
lean_dec_ref_known(v_t_1337_, 6);
v___x_1359_ = lean_apply_6(v_k_1338_, v_x_1353_, v_i_1354_, v_offset_1355_, v_y_1356_, v_ty_1357_, v_b_1358_);
return v___x_1359_;
}
case 6:
{
lean_object* v_x_1360_; lean_object* v_n_1361_; uint8_t v_c_1362_; uint8_t v_persistent_1363_; lean_object* v_b_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; 
v_x_1360_ = lean_ctor_get(v_t_1337_, 0);
lean_inc(v_x_1360_);
v_n_1361_ = lean_ctor_get(v_t_1337_, 1);
lean_inc(v_n_1361_);
v_c_1362_ = lean_ctor_get_uint8(v_t_1337_, sizeof(void*)*3);
v_persistent_1363_ = lean_ctor_get_uint8(v_t_1337_, sizeof(void*)*3 + 1);
v_b_1364_ = lean_ctor_get(v_t_1337_, 2);
lean_inc(v_b_1364_);
lean_dec_ref_known(v_t_1337_, 3);
v___x_1365_ = lean_box(v_c_1362_);
v___x_1366_ = lean_box(v_persistent_1363_);
v___x_1367_ = lean_apply_5(v_k_1338_, v_x_1360_, v_n_1361_, v___x_1365_, v___x_1366_, v_b_1364_);
return v___x_1367_;
}
case 7:
{
lean_object* v_x_1368_; lean_object* v_n_1369_; uint8_t v_c_1370_; uint8_t v_persistent_1371_; lean_object* v_b_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; 
v_x_1368_ = lean_ctor_get(v_t_1337_, 0);
lean_inc(v_x_1368_);
v_n_1369_ = lean_ctor_get(v_t_1337_, 1);
lean_inc(v_n_1369_);
v_c_1370_ = lean_ctor_get_uint8(v_t_1337_, sizeof(void*)*3);
v_persistent_1371_ = lean_ctor_get_uint8(v_t_1337_, sizeof(void*)*3 + 1);
v_b_1372_ = lean_ctor_get(v_t_1337_, 2);
lean_inc(v_b_1372_);
lean_dec_ref_known(v_t_1337_, 3);
v___x_1373_ = lean_box(v_c_1370_);
v___x_1374_ = lean_box(v_persistent_1371_);
v___x_1375_ = lean_apply_5(v_k_1338_, v_x_1368_, v_n_1369_, v___x_1373_, v___x_1374_, v_b_1372_);
return v___x_1375_;
}
case 8:
{
lean_object* v_x_1376_; lean_object* v_b_1377_; lean_object* v___x_1378_; 
v_x_1376_ = lean_ctor_get(v_t_1337_, 0);
lean_inc(v_x_1376_);
v_b_1377_ = lean_ctor_get(v_t_1337_, 1);
lean_inc(v_b_1377_);
lean_dec_ref_known(v_t_1337_, 2);
v___x_1378_ = lean_apply_2(v_k_1338_, v_x_1376_, v_b_1377_);
return v___x_1378_;
}
case 9:
{
lean_object* v_tid_1379_; lean_object* v_x_1380_; lean_object* v_xType_1381_; lean_object* v_cs_1382_; lean_object* v___x_1383_; 
v_tid_1379_ = lean_ctor_get(v_t_1337_, 0);
lean_inc(v_tid_1379_);
v_x_1380_ = lean_ctor_get(v_t_1337_, 1);
lean_inc(v_x_1380_);
v_xType_1381_ = lean_ctor_get(v_t_1337_, 2);
lean_inc(v_xType_1381_);
v_cs_1382_ = lean_ctor_get(v_t_1337_, 3);
lean_inc_ref(v_cs_1382_);
lean_dec_ref_known(v_t_1337_, 4);
v___x_1383_ = lean_apply_4(v_k_1338_, v_tid_1379_, v_x_1380_, v_xType_1381_, v_cs_1382_);
return v___x_1383_;
}
case 10:
{
lean_object* v_x_1384_; lean_object* v___x_1385_; 
v_x_1384_ = lean_ctor_get(v_t_1337_, 0);
lean_inc(v_x_1384_);
lean_dec_ref_known(v_t_1337_, 1);
v___x_1385_ = lean_apply_1(v_k_1338_, v_x_1384_);
return v___x_1385_;
}
case 11:
{
lean_object* v_j_1386_; lean_object* v_ys_1387_; lean_object* v___x_1388_; 
v_j_1386_ = lean_ctor_get(v_t_1337_, 0);
lean_inc(v_j_1386_);
v_ys_1387_ = lean_ctor_get(v_t_1337_, 1);
lean_inc_ref(v_ys_1387_);
lean_dec_ref_known(v_t_1337_, 2);
v___x_1388_ = lean_apply_2(v_k_1338_, v_j_1386_, v_ys_1387_);
return v___x_1388_;
}
case 12:
{
return v_k_1338_;
}
default: 
{
lean_object* v_x_1389_; lean_object* v_i_1390_; lean_object* v_y_1391_; lean_object* v_b_1392_; lean_object* v___x_1393_; 
v_x_1389_ = lean_ctor_get(v_t_1337_, 0);
lean_inc(v_x_1389_);
v_i_1390_ = lean_ctor_get(v_t_1337_, 1);
lean_inc(v_i_1390_);
v_y_1391_ = lean_ctor_get(v_t_1337_, 2);
lean_inc(v_y_1391_);
v_b_1392_ = lean_ctor_get(v_t_1337_, 3);
lean_inc(v_b_1392_);
lean_dec(v_t_1337_);
v___x_1393_ = lean_apply_4(v_k_1338_, v_x_1389_, v_i_1390_, v_y_1391_, v_b_1392_);
return v___x_1393_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim(lean_object* v_motive__2_1394_, lean_object* v_ctorIdx_1395_, lean_object* v_t_1396_, lean_object* v_h_1397_, lean_object* v_k_1398_){
_start:
{
lean_object* v___x_1399_; 
v___x_1399_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1396_, v_k_1398_);
return v___x_1399_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim___boxed(lean_object* v_motive__2_1400_, lean_object* v_ctorIdx_1401_, lean_object* v_t_1402_, lean_object* v_h_1403_, lean_object* v_k_1404_){
_start:
{
lean_object* v_res_1405_; 
v_res_1405_ = l_Lean_IR_FnBody_ctorElim(v_motive__2_1400_, v_ctorIdx_1401_, v_t_1402_, v_h_1403_, v_k_1404_);
lean_dec(v_ctorIdx_1401_);
return v_res_1405_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_vdecl_elim___redArg(lean_object* v_t_1406_, lean_object* v_vdecl_1407_){
_start:
{
lean_object* v___x_1408_; 
v___x_1408_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1406_, v_vdecl_1407_);
return v___x_1408_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_vdecl_elim(lean_object* v_motive__2_1409_, lean_object* v_t_1410_, lean_object* v_h_1411_, lean_object* v_vdecl_1412_){
_start:
{
lean_object* v___x_1413_; 
v___x_1413_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1410_, v_vdecl_1412_);
return v___x_1413_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jdecl_elim___redArg(lean_object* v_t_1414_, lean_object* v_jdecl_1415_){
_start:
{
lean_object* v___x_1416_; 
v___x_1416_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1414_, v_jdecl_1415_);
return v___x_1416_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jdecl_elim(lean_object* v_motive__2_1417_, lean_object* v_t_1418_, lean_object* v_h_1419_, lean_object* v_jdecl_1420_){
_start:
{
lean_object* v___x_1421_; 
v___x_1421_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1418_, v_jdecl_1420_);
return v___x_1421_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_set_elim___redArg(lean_object* v_t_1422_, lean_object* v_set_1423_){
_start:
{
lean_object* v___x_1424_; 
v___x_1424_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1422_, v_set_1423_);
return v___x_1424_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_set_elim(lean_object* v_motive__2_1425_, lean_object* v_t_1426_, lean_object* v_h_1427_, lean_object* v_set_1428_){
_start:
{
lean_object* v___x_1429_; 
v___x_1429_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1426_, v_set_1428_);
return v___x_1429_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setTag_elim___redArg(lean_object* v_t_1430_, lean_object* v_setTag_1431_){
_start:
{
lean_object* v___x_1432_; 
v___x_1432_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1430_, v_setTag_1431_);
return v___x_1432_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setTag_elim(lean_object* v_motive__2_1433_, lean_object* v_t_1434_, lean_object* v_h_1435_, lean_object* v_setTag_1436_){
_start:
{
lean_object* v___x_1437_; 
v___x_1437_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1434_, v_setTag_1436_);
return v___x_1437_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_uset_elim___redArg(lean_object* v_t_1438_, lean_object* v_uset_1439_){
_start:
{
lean_object* v___x_1440_; 
v___x_1440_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1438_, v_uset_1439_);
return v___x_1440_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_uset_elim(lean_object* v_motive__2_1441_, lean_object* v_t_1442_, lean_object* v_h_1443_, lean_object* v_uset_1444_){
_start:
{
lean_object* v___x_1445_; 
v___x_1445_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1442_, v_uset_1444_);
return v___x_1445_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_sset_elim___redArg(lean_object* v_t_1446_, lean_object* v_sset_1447_){
_start:
{
lean_object* v___x_1448_; 
v___x_1448_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1446_, v_sset_1447_);
return v___x_1448_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_sset_elim(lean_object* v_motive__2_1449_, lean_object* v_t_1450_, lean_object* v_h_1451_, lean_object* v_sset_1452_){
_start:
{
lean_object* v___x_1453_; 
v___x_1453_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1450_, v_sset_1452_);
return v___x_1453_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_inc_elim___redArg(lean_object* v_t_1454_, lean_object* v_inc_1455_){
_start:
{
lean_object* v___x_1456_; 
v___x_1456_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1454_, v_inc_1455_);
return v___x_1456_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_inc_elim(lean_object* v_motive__2_1457_, lean_object* v_t_1458_, lean_object* v_h_1459_, lean_object* v_inc_1460_){
_start:
{
lean_object* v___x_1461_; 
v___x_1461_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1458_, v_inc_1460_);
return v___x_1461_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_dec_elim___redArg(lean_object* v_t_1462_, lean_object* v_dec_1463_){
_start:
{
lean_object* v___x_1464_; 
v___x_1464_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1462_, v_dec_1463_);
return v___x_1464_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_dec_elim(lean_object* v_motive__2_1465_, lean_object* v_t_1466_, lean_object* v_h_1467_, lean_object* v_dec_1468_){
_start:
{
lean_object* v___x_1469_; 
v___x_1469_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1466_, v_dec_1468_);
return v___x_1469_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_del_elim___redArg(lean_object* v_t_1470_, lean_object* v_del_1471_){
_start:
{
lean_object* v___x_1472_; 
v___x_1472_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1470_, v_del_1471_);
return v___x_1472_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_del_elim(lean_object* v_motive__2_1473_, lean_object* v_t_1474_, lean_object* v_h_1475_, lean_object* v_del_1476_){
_start:
{
lean_object* v___x_1477_; 
v___x_1477_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1474_, v_del_1476_);
return v___x_1477_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_case_elim___redArg(lean_object* v_t_1478_, lean_object* v_case_1479_){
_start:
{
lean_object* v___x_1480_; 
v___x_1480_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1478_, v_case_1479_);
return v___x_1480_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_case_elim(lean_object* v_motive__2_1481_, lean_object* v_t_1482_, lean_object* v_h_1483_, lean_object* v_case_1484_){
_start:
{
lean_object* v___x_1485_; 
v___x_1485_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1482_, v_case_1484_);
return v___x_1485_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ret_elim___redArg(lean_object* v_t_1486_, lean_object* v_ret_1487_){
_start:
{
lean_object* v___x_1488_; 
v___x_1488_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1486_, v_ret_1487_);
return v___x_1488_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ret_elim(lean_object* v_motive__2_1489_, lean_object* v_t_1490_, lean_object* v_h_1491_, lean_object* v_ret_1492_){
_start:
{
lean_object* v___x_1493_; 
v___x_1493_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1490_, v_ret_1492_);
return v___x_1493_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jmp_elim___redArg(lean_object* v_t_1494_, lean_object* v_jmp_1495_){
_start:
{
lean_object* v___x_1496_; 
v___x_1496_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1494_, v_jmp_1495_);
return v___x_1496_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jmp_elim(lean_object* v_motive__2_1497_, lean_object* v_t_1498_, lean_object* v_h_1499_, lean_object* v_jmp_1500_){
_start:
{
lean_object* v___x_1501_; 
v___x_1501_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1498_, v_jmp_1500_);
return v___x_1501_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_unreachable_elim___redArg(lean_object* v_t_1502_, lean_object* v_unreachable_1503_){
_start:
{
lean_object* v___x_1504_; 
v___x_1504_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1502_, v_unreachable_1503_);
return v___x_1504_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_unreachable_elim(lean_object* v_motive__2_1505_, lean_object* v_t_1506_, lean_object* v_h_1507_, lean_object* v_unreachable_1508_){
_start:
{
lean_object* v___x_1509_; 
v___x_1509_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1506_, v_unreachable_1508_);
return v___x_1509_;
}
}
static lean_object* _init_l_Lean_IR_FnBody_nil(void){
_start:
{
lean_object* v___x_1524_; 
v___x_1524_ = lean_box(12);
return v___x_1524_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_isTerminal(lean_object* v_x_1525_){
_start:
{
switch(lean_obj_tag(v_x_1525_))
{
case 9:
{
uint8_t v___x_1526_; 
v___x_1526_ = 1;
return v___x_1526_;
}
case 10:
{
uint8_t v___x_1527_; 
v___x_1527_ = 1;
return v___x_1527_;
}
case 11:
{
uint8_t v___x_1528_; 
v___x_1528_ = 1;
return v___x_1528_;
}
case 12:
{
uint8_t v___x_1529_; 
v___x_1529_ = 1;
return v___x_1529_;
}
default: 
{
uint8_t v___x_1530_; 
v___x_1530_ = 0;
return v___x_1530_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_isTerminal___boxed(lean_object* v_x_1531_){
_start:
{
uint8_t v_res_1532_; lean_object* v_r_1533_; 
v_res_1532_ = l_Lean_IR_FnBody_isTerminal(v_x_1531_);
lean_dec(v_x_1531_);
v_r_1533_ = lean_box(v_res_1532_);
return v_r_1533_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_body(lean_object* v_x_1534_){
_start:
{
switch(lean_obj_tag(v_x_1534_))
{
case 0:
{
lean_object* v_b_1535_; 
v_b_1535_ = lean_ctor_get(v_x_1534_, 3);
lean_inc(v_b_1535_);
return v_b_1535_;
}
case 1:
{
lean_object* v_b_1536_; 
v_b_1536_ = lean_ctor_get(v_x_1534_, 3);
lean_inc(v_b_1536_);
return v_b_1536_;
}
case 2:
{
lean_object* v_b_1537_; 
v_b_1537_ = lean_ctor_get(v_x_1534_, 3);
lean_inc(v_b_1537_);
return v_b_1537_;
}
case 4:
{
lean_object* v_b_1538_; 
v_b_1538_ = lean_ctor_get(v_x_1534_, 3);
lean_inc(v_b_1538_);
return v_b_1538_;
}
case 5:
{
lean_object* v_b_1539_; 
v_b_1539_ = lean_ctor_get(v_x_1534_, 5);
lean_inc(v_b_1539_);
return v_b_1539_;
}
case 3:
{
lean_object* v_b_1540_; 
v_b_1540_ = lean_ctor_get(v_x_1534_, 2);
lean_inc(v_b_1540_);
return v_b_1540_;
}
case 6:
{
lean_object* v_b_1541_; 
v_b_1541_ = lean_ctor_get(v_x_1534_, 2);
lean_inc(v_b_1541_);
return v_b_1541_;
}
case 7:
{
lean_object* v_b_1542_; 
v_b_1542_ = lean_ctor_get(v_x_1534_, 2);
lean_inc(v_b_1542_);
return v_b_1542_;
}
case 8:
{
lean_object* v_b_1543_; 
v_b_1543_ = lean_ctor_get(v_x_1534_, 1);
lean_inc(v_b_1543_);
return v_b_1543_;
}
default: 
{
lean_inc(v_x_1534_);
return v_x_1534_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_body___boxed(lean_object* v_x_1544_){
_start:
{
lean_object* v_res_1545_; 
v_res_1545_ = l_Lean_IR_FnBody_body(v_x_1544_);
lean_dec(v_x_1544_);
return v_res_1545_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setBody(lean_object* v_x_1546_, lean_object* v_x_1547_){
_start:
{
switch(lean_obj_tag(v_x_1546_))
{
case 0:
{
lean_object* v_x_1548_; lean_object* v_ty_1549_; lean_object* v_e_1550_; lean_object* v___x_1552_; uint8_t v_isShared_1553_; uint8_t v_isSharedCheck_1557_; 
v_x_1548_ = lean_ctor_get(v_x_1546_, 0);
v_ty_1549_ = lean_ctor_get(v_x_1546_, 1);
v_e_1550_ = lean_ctor_get(v_x_1546_, 2);
v_isSharedCheck_1557_ = !lean_is_exclusive(v_x_1546_);
if (v_isSharedCheck_1557_ == 0)
{
lean_object* v_unused_1558_; 
v_unused_1558_ = lean_ctor_get(v_x_1546_, 3);
lean_dec(v_unused_1558_);
v___x_1552_ = v_x_1546_;
v_isShared_1553_ = v_isSharedCheck_1557_;
goto v_resetjp_1551_;
}
else
{
lean_inc(v_e_1550_);
lean_inc(v_ty_1549_);
lean_inc(v_x_1548_);
lean_dec(v_x_1546_);
v___x_1552_ = lean_box(0);
v_isShared_1553_ = v_isSharedCheck_1557_;
goto v_resetjp_1551_;
}
v_resetjp_1551_:
{
lean_object* v___x_1555_; 
if (v_isShared_1553_ == 0)
{
lean_ctor_set(v___x_1552_, 3, v_x_1547_);
v___x_1555_ = v___x_1552_;
goto v_reusejp_1554_;
}
else
{
lean_object* v_reuseFailAlloc_1556_; 
v_reuseFailAlloc_1556_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1556_, 0, v_x_1548_);
lean_ctor_set(v_reuseFailAlloc_1556_, 1, v_ty_1549_);
lean_ctor_set(v_reuseFailAlloc_1556_, 2, v_e_1550_);
lean_ctor_set(v_reuseFailAlloc_1556_, 3, v_x_1547_);
v___x_1555_ = v_reuseFailAlloc_1556_;
goto v_reusejp_1554_;
}
v_reusejp_1554_:
{
return v___x_1555_;
}
}
}
case 1:
{
lean_object* v_j_1559_; lean_object* v_xs_1560_; lean_object* v_v_1561_; lean_object* v___x_1563_; uint8_t v_isShared_1564_; uint8_t v_isSharedCheck_1568_; 
v_j_1559_ = lean_ctor_get(v_x_1546_, 0);
v_xs_1560_ = lean_ctor_get(v_x_1546_, 1);
v_v_1561_ = lean_ctor_get(v_x_1546_, 2);
v_isSharedCheck_1568_ = !lean_is_exclusive(v_x_1546_);
if (v_isSharedCheck_1568_ == 0)
{
lean_object* v_unused_1569_; 
v_unused_1569_ = lean_ctor_get(v_x_1546_, 3);
lean_dec(v_unused_1569_);
v___x_1563_ = v_x_1546_;
v_isShared_1564_ = v_isSharedCheck_1568_;
goto v_resetjp_1562_;
}
else
{
lean_inc(v_v_1561_);
lean_inc(v_xs_1560_);
lean_inc(v_j_1559_);
lean_dec(v_x_1546_);
v___x_1563_ = lean_box(0);
v_isShared_1564_ = v_isSharedCheck_1568_;
goto v_resetjp_1562_;
}
v_resetjp_1562_:
{
lean_object* v___x_1566_; 
if (v_isShared_1564_ == 0)
{
lean_ctor_set(v___x_1563_, 3, v_x_1547_);
v___x_1566_ = v___x_1563_;
goto v_reusejp_1565_;
}
else
{
lean_object* v_reuseFailAlloc_1567_; 
v_reuseFailAlloc_1567_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1567_, 0, v_j_1559_);
lean_ctor_set(v_reuseFailAlloc_1567_, 1, v_xs_1560_);
lean_ctor_set(v_reuseFailAlloc_1567_, 2, v_v_1561_);
lean_ctor_set(v_reuseFailAlloc_1567_, 3, v_x_1547_);
v___x_1566_ = v_reuseFailAlloc_1567_;
goto v_reusejp_1565_;
}
v_reusejp_1565_:
{
return v___x_1566_;
}
}
}
case 2:
{
lean_object* v_x_1570_; lean_object* v_i_1571_; lean_object* v_y_1572_; lean_object* v___x_1574_; uint8_t v_isShared_1575_; uint8_t v_isSharedCheck_1579_; 
v_x_1570_ = lean_ctor_get(v_x_1546_, 0);
v_i_1571_ = lean_ctor_get(v_x_1546_, 1);
v_y_1572_ = lean_ctor_get(v_x_1546_, 2);
v_isSharedCheck_1579_ = !lean_is_exclusive(v_x_1546_);
if (v_isSharedCheck_1579_ == 0)
{
lean_object* v_unused_1580_; 
v_unused_1580_ = lean_ctor_get(v_x_1546_, 3);
lean_dec(v_unused_1580_);
v___x_1574_ = v_x_1546_;
v_isShared_1575_ = v_isSharedCheck_1579_;
goto v_resetjp_1573_;
}
else
{
lean_inc(v_y_1572_);
lean_inc(v_i_1571_);
lean_inc(v_x_1570_);
lean_dec(v_x_1546_);
v___x_1574_ = lean_box(0);
v_isShared_1575_ = v_isSharedCheck_1579_;
goto v_resetjp_1573_;
}
v_resetjp_1573_:
{
lean_object* v___x_1577_; 
if (v_isShared_1575_ == 0)
{
lean_ctor_set(v___x_1574_, 3, v_x_1547_);
v___x_1577_ = v___x_1574_;
goto v_reusejp_1576_;
}
else
{
lean_object* v_reuseFailAlloc_1578_; 
v_reuseFailAlloc_1578_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1578_, 0, v_x_1570_);
lean_ctor_set(v_reuseFailAlloc_1578_, 1, v_i_1571_);
lean_ctor_set(v_reuseFailAlloc_1578_, 2, v_y_1572_);
lean_ctor_set(v_reuseFailAlloc_1578_, 3, v_x_1547_);
v___x_1577_ = v_reuseFailAlloc_1578_;
goto v_reusejp_1576_;
}
v_reusejp_1576_:
{
return v___x_1577_;
}
}
}
case 4:
{
lean_object* v_x_1581_; lean_object* v_i_1582_; lean_object* v_y_1583_; lean_object* v___x_1585_; uint8_t v_isShared_1586_; uint8_t v_isSharedCheck_1590_; 
v_x_1581_ = lean_ctor_get(v_x_1546_, 0);
v_i_1582_ = lean_ctor_get(v_x_1546_, 1);
v_y_1583_ = lean_ctor_get(v_x_1546_, 2);
v_isSharedCheck_1590_ = !lean_is_exclusive(v_x_1546_);
if (v_isSharedCheck_1590_ == 0)
{
lean_object* v_unused_1591_; 
v_unused_1591_ = lean_ctor_get(v_x_1546_, 3);
lean_dec(v_unused_1591_);
v___x_1585_ = v_x_1546_;
v_isShared_1586_ = v_isSharedCheck_1590_;
goto v_resetjp_1584_;
}
else
{
lean_inc(v_y_1583_);
lean_inc(v_i_1582_);
lean_inc(v_x_1581_);
lean_dec(v_x_1546_);
v___x_1585_ = lean_box(0);
v_isShared_1586_ = v_isSharedCheck_1590_;
goto v_resetjp_1584_;
}
v_resetjp_1584_:
{
lean_object* v___x_1588_; 
if (v_isShared_1586_ == 0)
{
lean_ctor_set(v___x_1585_, 3, v_x_1547_);
v___x_1588_ = v___x_1585_;
goto v_reusejp_1587_;
}
else
{
lean_object* v_reuseFailAlloc_1589_; 
v_reuseFailAlloc_1589_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1589_, 0, v_x_1581_);
lean_ctor_set(v_reuseFailAlloc_1589_, 1, v_i_1582_);
lean_ctor_set(v_reuseFailAlloc_1589_, 2, v_y_1583_);
lean_ctor_set(v_reuseFailAlloc_1589_, 3, v_x_1547_);
v___x_1588_ = v_reuseFailAlloc_1589_;
goto v_reusejp_1587_;
}
v_reusejp_1587_:
{
return v___x_1588_;
}
}
}
case 5:
{
lean_object* v_x_1592_; lean_object* v_i_1593_; lean_object* v_offset_1594_; lean_object* v_y_1595_; lean_object* v_ty_1596_; lean_object* v___x_1598_; uint8_t v_isShared_1599_; uint8_t v_isSharedCheck_1603_; 
v_x_1592_ = lean_ctor_get(v_x_1546_, 0);
v_i_1593_ = lean_ctor_get(v_x_1546_, 1);
v_offset_1594_ = lean_ctor_get(v_x_1546_, 2);
v_y_1595_ = lean_ctor_get(v_x_1546_, 3);
v_ty_1596_ = lean_ctor_get(v_x_1546_, 4);
v_isSharedCheck_1603_ = !lean_is_exclusive(v_x_1546_);
if (v_isSharedCheck_1603_ == 0)
{
lean_object* v_unused_1604_; 
v_unused_1604_ = lean_ctor_get(v_x_1546_, 5);
lean_dec(v_unused_1604_);
v___x_1598_ = v_x_1546_;
v_isShared_1599_ = v_isSharedCheck_1603_;
goto v_resetjp_1597_;
}
else
{
lean_inc(v_ty_1596_);
lean_inc(v_y_1595_);
lean_inc(v_offset_1594_);
lean_inc(v_i_1593_);
lean_inc(v_x_1592_);
lean_dec(v_x_1546_);
v___x_1598_ = lean_box(0);
v_isShared_1599_ = v_isSharedCheck_1603_;
goto v_resetjp_1597_;
}
v_resetjp_1597_:
{
lean_object* v___x_1601_; 
if (v_isShared_1599_ == 0)
{
lean_ctor_set(v___x_1598_, 5, v_x_1547_);
v___x_1601_ = v___x_1598_;
goto v_reusejp_1600_;
}
else
{
lean_object* v_reuseFailAlloc_1602_; 
v_reuseFailAlloc_1602_ = lean_alloc_ctor(5, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1602_, 0, v_x_1592_);
lean_ctor_set(v_reuseFailAlloc_1602_, 1, v_i_1593_);
lean_ctor_set(v_reuseFailAlloc_1602_, 2, v_offset_1594_);
lean_ctor_set(v_reuseFailAlloc_1602_, 3, v_y_1595_);
lean_ctor_set(v_reuseFailAlloc_1602_, 4, v_ty_1596_);
lean_ctor_set(v_reuseFailAlloc_1602_, 5, v_x_1547_);
v___x_1601_ = v_reuseFailAlloc_1602_;
goto v_reusejp_1600_;
}
v_reusejp_1600_:
{
return v___x_1601_;
}
}
}
case 3:
{
lean_object* v_x_1605_; lean_object* v_cidx_1606_; lean_object* v___x_1608_; uint8_t v_isShared_1609_; uint8_t v_isSharedCheck_1613_; 
v_x_1605_ = lean_ctor_get(v_x_1546_, 0);
v_cidx_1606_ = lean_ctor_get(v_x_1546_, 1);
v_isSharedCheck_1613_ = !lean_is_exclusive(v_x_1546_);
if (v_isSharedCheck_1613_ == 0)
{
lean_object* v_unused_1614_; 
v_unused_1614_ = lean_ctor_get(v_x_1546_, 2);
lean_dec(v_unused_1614_);
v___x_1608_ = v_x_1546_;
v_isShared_1609_ = v_isSharedCheck_1613_;
goto v_resetjp_1607_;
}
else
{
lean_inc(v_cidx_1606_);
lean_inc(v_x_1605_);
lean_dec(v_x_1546_);
v___x_1608_ = lean_box(0);
v_isShared_1609_ = v_isSharedCheck_1613_;
goto v_resetjp_1607_;
}
v_resetjp_1607_:
{
lean_object* v___x_1611_; 
if (v_isShared_1609_ == 0)
{
lean_ctor_set(v___x_1608_, 2, v_x_1547_);
v___x_1611_ = v___x_1608_;
goto v_reusejp_1610_;
}
else
{
lean_object* v_reuseFailAlloc_1612_; 
v_reuseFailAlloc_1612_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1612_, 0, v_x_1605_);
lean_ctor_set(v_reuseFailAlloc_1612_, 1, v_cidx_1606_);
lean_ctor_set(v_reuseFailAlloc_1612_, 2, v_x_1547_);
v___x_1611_ = v_reuseFailAlloc_1612_;
goto v_reusejp_1610_;
}
v_reusejp_1610_:
{
return v___x_1611_;
}
}
}
case 6:
{
lean_object* v_x_1615_; lean_object* v_n_1616_; uint8_t v_c_1617_; uint8_t v_persistent_1618_; lean_object* v___x_1620_; uint8_t v_isShared_1621_; uint8_t v_isSharedCheck_1625_; 
v_x_1615_ = lean_ctor_get(v_x_1546_, 0);
v_n_1616_ = lean_ctor_get(v_x_1546_, 1);
v_c_1617_ = lean_ctor_get_uint8(v_x_1546_, sizeof(void*)*3);
v_persistent_1618_ = lean_ctor_get_uint8(v_x_1546_, sizeof(void*)*3 + 1);
v_isSharedCheck_1625_ = !lean_is_exclusive(v_x_1546_);
if (v_isSharedCheck_1625_ == 0)
{
lean_object* v_unused_1626_; 
v_unused_1626_ = lean_ctor_get(v_x_1546_, 2);
lean_dec(v_unused_1626_);
v___x_1620_ = v_x_1546_;
v_isShared_1621_ = v_isSharedCheck_1625_;
goto v_resetjp_1619_;
}
else
{
lean_inc(v_n_1616_);
lean_inc(v_x_1615_);
lean_dec(v_x_1546_);
v___x_1620_ = lean_box(0);
v_isShared_1621_ = v_isSharedCheck_1625_;
goto v_resetjp_1619_;
}
v_resetjp_1619_:
{
lean_object* v___x_1623_; 
if (v_isShared_1621_ == 0)
{
lean_ctor_set(v___x_1620_, 2, v_x_1547_);
v___x_1623_ = v___x_1620_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1624_; 
v_reuseFailAlloc_1624_ = lean_alloc_ctor(6, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1624_, 0, v_x_1615_);
lean_ctor_set(v_reuseFailAlloc_1624_, 1, v_n_1616_);
lean_ctor_set(v_reuseFailAlloc_1624_, 2, v_x_1547_);
lean_ctor_set_uint8(v_reuseFailAlloc_1624_, sizeof(void*)*3, v_c_1617_);
lean_ctor_set_uint8(v_reuseFailAlloc_1624_, sizeof(void*)*3 + 1, v_persistent_1618_);
v___x_1623_ = v_reuseFailAlloc_1624_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
return v___x_1623_;
}
}
}
case 7:
{
lean_object* v_x_1627_; lean_object* v_n_1628_; uint8_t v_c_1629_; uint8_t v_persistent_1630_; lean_object* v___x_1632_; uint8_t v_isShared_1633_; uint8_t v_isSharedCheck_1637_; 
v_x_1627_ = lean_ctor_get(v_x_1546_, 0);
v_n_1628_ = lean_ctor_get(v_x_1546_, 1);
v_c_1629_ = lean_ctor_get_uint8(v_x_1546_, sizeof(void*)*3);
v_persistent_1630_ = lean_ctor_get_uint8(v_x_1546_, sizeof(void*)*3 + 1);
v_isSharedCheck_1637_ = !lean_is_exclusive(v_x_1546_);
if (v_isSharedCheck_1637_ == 0)
{
lean_object* v_unused_1638_; 
v_unused_1638_ = lean_ctor_get(v_x_1546_, 2);
lean_dec(v_unused_1638_);
v___x_1632_ = v_x_1546_;
v_isShared_1633_ = v_isSharedCheck_1637_;
goto v_resetjp_1631_;
}
else
{
lean_inc(v_n_1628_);
lean_inc(v_x_1627_);
lean_dec(v_x_1546_);
v___x_1632_ = lean_box(0);
v_isShared_1633_ = v_isSharedCheck_1637_;
goto v_resetjp_1631_;
}
v_resetjp_1631_:
{
lean_object* v___x_1635_; 
if (v_isShared_1633_ == 0)
{
lean_ctor_set(v___x_1632_, 2, v_x_1547_);
v___x_1635_ = v___x_1632_;
goto v_reusejp_1634_;
}
else
{
lean_object* v_reuseFailAlloc_1636_; 
v_reuseFailAlloc_1636_ = lean_alloc_ctor(7, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1636_, 0, v_x_1627_);
lean_ctor_set(v_reuseFailAlloc_1636_, 1, v_n_1628_);
lean_ctor_set(v_reuseFailAlloc_1636_, 2, v_x_1547_);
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
case 8:
{
lean_object* v_x_1639_; lean_object* v___x_1641_; uint8_t v_isShared_1642_; uint8_t v_isSharedCheck_1646_; 
v_x_1639_ = lean_ctor_get(v_x_1546_, 0);
v_isSharedCheck_1646_ = !lean_is_exclusive(v_x_1546_);
if (v_isSharedCheck_1646_ == 0)
{
lean_object* v_unused_1647_; 
v_unused_1647_ = lean_ctor_get(v_x_1546_, 1);
lean_dec(v_unused_1647_);
v___x_1641_ = v_x_1546_;
v_isShared_1642_ = v_isSharedCheck_1646_;
goto v_resetjp_1640_;
}
else
{
lean_inc(v_x_1639_);
lean_dec(v_x_1546_);
v___x_1641_ = lean_box(0);
v_isShared_1642_ = v_isSharedCheck_1646_;
goto v_resetjp_1640_;
}
v_resetjp_1640_:
{
lean_object* v___x_1644_; 
if (v_isShared_1642_ == 0)
{
lean_ctor_set(v___x_1641_, 1, v_x_1547_);
v___x_1644_ = v___x_1641_;
goto v_reusejp_1643_;
}
else
{
lean_object* v_reuseFailAlloc_1645_; 
v_reuseFailAlloc_1645_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1645_, 0, v_x_1639_);
lean_ctor_set(v_reuseFailAlloc_1645_, 1, v_x_1547_);
v___x_1644_ = v_reuseFailAlloc_1645_;
goto v_reusejp_1643_;
}
v_reusejp_1643_:
{
return v___x_1644_;
}
}
}
default: 
{
lean_dec(v_x_1547_);
return v_x_1546_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_resetBody(lean_object* v_b_1648_){
_start:
{
lean_object* v___x_1649_; lean_object* v___x_1650_; 
v___x_1649_ = lean_box(12);
v___x_1650_ = l_Lean_IR_FnBody_setBody(v_b_1648_, v___x_1649_);
return v___x_1650_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_split(lean_object* v_b_1651_){
_start:
{
lean_object* v___y_1653_; 
switch(lean_obj_tag(v_b_1651_))
{
case 0:
{
lean_object* v_b_1657_; 
v_b_1657_ = lean_ctor_get(v_b_1651_, 3);
lean_inc(v_b_1657_);
v___y_1653_ = v_b_1657_;
goto v___jp_1652_;
}
case 1:
{
lean_object* v_b_1658_; 
v_b_1658_ = lean_ctor_get(v_b_1651_, 3);
lean_inc(v_b_1658_);
v___y_1653_ = v_b_1658_;
goto v___jp_1652_;
}
case 2:
{
lean_object* v_b_1659_; 
v_b_1659_ = lean_ctor_get(v_b_1651_, 3);
lean_inc(v_b_1659_);
v___y_1653_ = v_b_1659_;
goto v___jp_1652_;
}
case 4:
{
lean_object* v_b_1660_; 
v_b_1660_ = lean_ctor_get(v_b_1651_, 3);
lean_inc(v_b_1660_);
v___y_1653_ = v_b_1660_;
goto v___jp_1652_;
}
case 5:
{
lean_object* v_b_1661_; 
v_b_1661_ = lean_ctor_get(v_b_1651_, 5);
lean_inc(v_b_1661_);
v___y_1653_ = v_b_1661_;
goto v___jp_1652_;
}
case 3:
{
lean_object* v_b_1662_; 
v_b_1662_ = lean_ctor_get(v_b_1651_, 2);
lean_inc(v_b_1662_);
v___y_1653_ = v_b_1662_;
goto v___jp_1652_;
}
case 6:
{
lean_object* v_b_1663_; 
v_b_1663_ = lean_ctor_get(v_b_1651_, 2);
lean_inc(v_b_1663_);
v___y_1653_ = v_b_1663_;
goto v___jp_1652_;
}
case 7:
{
lean_object* v_b_1664_; 
v_b_1664_ = lean_ctor_get(v_b_1651_, 2);
lean_inc(v_b_1664_);
v___y_1653_ = v_b_1664_;
goto v___jp_1652_;
}
case 8:
{
lean_object* v_b_1665_; 
v_b_1665_ = lean_ctor_get(v_b_1651_, 1);
lean_inc(v_b_1665_);
v___y_1653_ = v_b_1665_;
goto v___jp_1652_;
}
default: 
{
lean_inc(v_b_1651_);
v___y_1653_ = v_b_1651_;
goto v___jp_1652_;
}
}
v___jp_1652_:
{
lean_object* v___x_1654_; lean_object* v_c_1655_; lean_object* v___x_1656_; 
v___x_1654_ = lean_box(12);
v_c_1655_ = l_Lean_IR_FnBody_setBody(v_b_1651_, v___x_1654_);
v___x_1656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1656_, 0, v_c_1655_);
lean_ctor_set(v___x_1656_, 1, v___y_1653_);
return v___x_1656_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_body(lean_object* v_x_1666_){
_start:
{
if (lean_obj_tag(v_x_1666_) == 0)
{
lean_object* v_b_1667_; 
v_b_1667_ = lean_ctor_get(v_x_1666_, 1);
lean_inc(v_b_1667_);
return v_b_1667_;
}
else
{
lean_object* v_b_1668_; 
v_b_1668_ = lean_ctor_get(v_x_1666_, 0);
lean_inc(v_b_1668_);
return v_b_1668_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_body___boxed(lean_object* v_x_1669_){
_start:
{
lean_object* v_res_1670_; 
v_res_1670_ = l_Lean_IR_Alt_body(v_x_1669_);
lean_dec_ref(v_x_1669_);
return v_res_1670_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_setBody(lean_object* v_x_1671_, lean_object* v_x_1672_){
_start:
{
if (lean_obj_tag(v_x_1671_) == 0)
{
lean_object* v_info_1673_; lean_object* v___x_1675_; uint8_t v_isShared_1676_; uint8_t v_isSharedCheck_1680_; 
v_info_1673_ = lean_ctor_get(v_x_1671_, 0);
v_isSharedCheck_1680_ = !lean_is_exclusive(v_x_1671_);
if (v_isSharedCheck_1680_ == 0)
{
lean_object* v_unused_1681_; 
v_unused_1681_ = lean_ctor_get(v_x_1671_, 1);
lean_dec(v_unused_1681_);
v___x_1675_ = v_x_1671_;
v_isShared_1676_ = v_isSharedCheck_1680_;
goto v_resetjp_1674_;
}
else
{
lean_inc(v_info_1673_);
lean_dec(v_x_1671_);
v___x_1675_ = lean_box(0);
v_isShared_1676_ = v_isSharedCheck_1680_;
goto v_resetjp_1674_;
}
v_resetjp_1674_:
{
lean_object* v___x_1678_; 
if (v_isShared_1676_ == 0)
{
lean_ctor_set(v___x_1675_, 1, v_x_1672_);
v___x_1678_ = v___x_1675_;
goto v_reusejp_1677_;
}
else
{
lean_object* v_reuseFailAlloc_1679_; 
v_reuseFailAlloc_1679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1679_, 0, v_info_1673_);
lean_ctor_set(v_reuseFailAlloc_1679_, 1, v_x_1672_);
v___x_1678_ = v_reuseFailAlloc_1679_;
goto v_reusejp_1677_;
}
v_reusejp_1677_:
{
return v___x_1678_;
}
}
}
else
{
lean_object* v___x_1683_; uint8_t v_isShared_1684_; uint8_t v_isSharedCheck_1688_; 
v_isSharedCheck_1688_ = !lean_is_exclusive(v_x_1671_);
if (v_isSharedCheck_1688_ == 0)
{
lean_object* v_unused_1689_; 
v_unused_1689_ = lean_ctor_get(v_x_1671_, 0);
lean_dec(v_unused_1689_);
v___x_1683_ = v_x_1671_;
v_isShared_1684_ = v_isSharedCheck_1688_;
goto v_resetjp_1682_;
}
else
{
lean_dec(v_x_1671_);
v___x_1683_ = lean_box(0);
v_isShared_1684_ = v_isSharedCheck_1688_;
goto v_resetjp_1682_;
}
v_resetjp_1682_:
{
lean_object* v___x_1686_; 
if (v_isShared_1684_ == 0)
{
lean_ctor_set(v___x_1683_, 0, v_x_1672_);
v___x_1686_ = v___x_1683_;
goto v_reusejp_1685_;
}
else
{
lean_object* v_reuseFailAlloc_1687_; 
v_reuseFailAlloc_1687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1687_, 0, v_x_1672_);
v___x_1686_ = v_reuseFailAlloc_1687_;
goto v_reusejp_1685_;
}
v_reusejp_1685_:
{
return v___x_1686_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBody(lean_object* v_f_1690_, lean_object* v_x_1691_){
_start:
{
if (lean_obj_tag(v_x_1691_) == 0)
{
lean_object* v_info_1692_; lean_object* v_b_1693_; lean_object* v___x_1695_; uint8_t v_isShared_1696_; uint8_t v_isSharedCheck_1701_; 
v_info_1692_ = lean_ctor_get(v_x_1691_, 0);
v_b_1693_ = lean_ctor_get(v_x_1691_, 1);
v_isSharedCheck_1701_ = !lean_is_exclusive(v_x_1691_);
if (v_isSharedCheck_1701_ == 0)
{
v___x_1695_ = v_x_1691_;
v_isShared_1696_ = v_isSharedCheck_1701_;
goto v_resetjp_1694_;
}
else
{
lean_inc(v_b_1693_);
lean_inc(v_info_1692_);
lean_dec(v_x_1691_);
v___x_1695_ = lean_box(0);
v_isShared_1696_ = v_isSharedCheck_1701_;
goto v_resetjp_1694_;
}
v_resetjp_1694_:
{
lean_object* v___x_1697_; lean_object* v___x_1699_; 
v___x_1697_ = lean_apply_1(v_f_1690_, v_b_1693_);
if (v_isShared_1696_ == 0)
{
lean_ctor_set(v___x_1695_, 1, v___x_1697_);
v___x_1699_ = v___x_1695_;
goto v_reusejp_1698_;
}
else
{
lean_object* v_reuseFailAlloc_1700_; 
v_reuseFailAlloc_1700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1700_, 0, v_info_1692_);
lean_ctor_set(v_reuseFailAlloc_1700_, 1, v___x_1697_);
v___x_1699_ = v_reuseFailAlloc_1700_;
goto v_reusejp_1698_;
}
v_reusejp_1698_:
{
return v___x_1699_;
}
}
}
else
{
lean_object* v_b_1702_; lean_object* v___x_1704_; uint8_t v_isShared_1705_; uint8_t v_isSharedCheck_1710_; 
v_b_1702_ = lean_ctor_get(v_x_1691_, 0);
v_isSharedCheck_1710_ = !lean_is_exclusive(v_x_1691_);
if (v_isSharedCheck_1710_ == 0)
{
v___x_1704_ = v_x_1691_;
v_isShared_1705_ = v_isSharedCheck_1710_;
goto v_resetjp_1703_;
}
else
{
lean_inc(v_b_1702_);
lean_dec(v_x_1691_);
v___x_1704_ = lean_box(0);
v_isShared_1705_ = v_isSharedCheck_1710_;
goto v_resetjp_1703_;
}
v_resetjp_1703_:
{
lean_object* v___x_1706_; lean_object* v___x_1708_; 
v___x_1706_ = lean_apply_1(v_f_1690_, v_b_1702_);
if (v_isShared_1705_ == 0)
{
lean_ctor_set(v___x_1704_, 0, v___x_1706_);
v___x_1708_ = v___x_1704_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1709_; 
v_reuseFailAlloc_1709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1709_, 0, v___x_1706_);
v___x_1708_ = v_reuseFailAlloc_1709_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
return v___x_1708_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg___lam__0(lean_object* v_info_1711_, lean_object* v_b_1712_){
_start:
{
lean_object* v___x_1713_; 
v___x_1713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1713_, 0, v_info_1711_);
lean_ctor_set(v___x_1713_, 1, v_b_1712_);
return v___x_1713_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg___lam__1(lean_object* v_b_1714_){
_start:
{
lean_object* v___x_1715_; 
v___x_1715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1715_, 0, v_b_1714_);
return v___x_1715_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg(lean_object* v_inst_1717_, lean_object* v_f_1718_, lean_object* v_x_1719_){
_start:
{
lean_object* v_toApplicative_1720_; 
v_toApplicative_1720_ = lean_ctor_get(v_inst_1717_, 0);
lean_inc_ref(v_toApplicative_1720_);
lean_dec_ref(v_inst_1717_);
if (lean_obj_tag(v_x_1719_) == 0)
{
lean_object* v_toFunctor_1721_; lean_object* v_info_1722_; lean_object* v_b_1723_; lean_object* v_map_1724_; lean_object* v___f_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; 
v_toFunctor_1721_ = lean_ctor_get(v_toApplicative_1720_, 0);
lean_inc_ref(v_toFunctor_1721_);
lean_dec_ref(v_toApplicative_1720_);
v_info_1722_ = lean_ctor_get(v_x_1719_, 0);
lean_inc_ref(v_info_1722_);
v_b_1723_ = lean_ctor_get(v_x_1719_, 1);
lean_inc(v_b_1723_);
lean_dec_ref_known(v_x_1719_, 2);
v_map_1724_ = lean_ctor_get(v_toFunctor_1721_, 0);
lean_inc(v_map_1724_);
lean_dec_ref(v_toFunctor_1721_);
v___f_1725_ = lean_alloc_closure((void*)(l_Lean_IR_Alt_modifyBodyM___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1725_, 0, v_info_1722_);
v___x_1726_ = lean_apply_1(v_f_1718_, v_b_1723_);
v___x_1727_ = lean_apply_4(v_map_1724_, lean_box(0), lean_box(0), v___f_1725_, v___x_1726_);
return v___x_1727_;
}
else
{
lean_object* v_toFunctor_1728_; lean_object* v_b_1729_; lean_object* v_map_1730_; lean_object* v___f_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; 
v_toFunctor_1728_ = lean_ctor_get(v_toApplicative_1720_, 0);
lean_inc_ref(v_toFunctor_1728_);
lean_dec_ref(v_toApplicative_1720_);
v_b_1729_ = lean_ctor_get(v_x_1719_, 0);
lean_inc(v_b_1729_);
lean_dec_ref_known(v_x_1719_, 1);
v_map_1730_ = lean_ctor_get(v_toFunctor_1728_, 0);
lean_inc(v_map_1730_);
lean_dec_ref(v_toFunctor_1728_);
v___f_1731_ = ((lean_object*)(l_Lean_IR_Alt_modifyBodyM___redArg___closed__0));
v___x_1732_ = lean_apply_1(v_f_1718_, v_b_1729_);
v___x_1733_ = lean_apply_4(v_map_1730_, lean_box(0), lean_box(0), v___f_1731_, v___x_1732_);
return v___x_1733_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM(lean_object* v_m_1734_, lean_object* v_inst_1735_, lean_object* v_f_1736_, lean_object* v_x_1737_){
_start:
{
lean_object* v_toApplicative_1738_; 
v_toApplicative_1738_ = lean_ctor_get(v_inst_1735_, 0);
lean_inc_ref(v_toApplicative_1738_);
lean_dec_ref(v_inst_1735_);
if (lean_obj_tag(v_x_1737_) == 0)
{
lean_object* v_toFunctor_1739_; lean_object* v_info_1740_; lean_object* v_b_1741_; lean_object* v_map_1742_; lean_object* v___f_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; 
v_toFunctor_1739_ = lean_ctor_get(v_toApplicative_1738_, 0);
lean_inc_ref(v_toFunctor_1739_);
lean_dec_ref(v_toApplicative_1738_);
v_info_1740_ = lean_ctor_get(v_x_1737_, 0);
lean_inc_ref(v_info_1740_);
v_b_1741_ = lean_ctor_get(v_x_1737_, 1);
lean_inc(v_b_1741_);
lean_dec_ref_known(v_x_1737_, 2);
v_map_1742_ = lean_ctor_get(v_toFunctor_1739_, 0);
lean_inc(v_map_1742_);
lean_dec_ref(v_toFunctor_1739_);
v___f_1743_ = lean_alloc_closure((void*)(l_Lean_IR_Alt_modifyBodyM___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1743_, 0, v_info_1740_);
v___x_1744_ = lean_apply_1(v_f_1736_, v_b_1741_);
v___x_1745_ = lean_apply_4(v_map_1742_, lean_box(0), lean_box(0), v___f_1743_, v___x_1744_);
return v___x_1745_;
}
else
{
lean_object* v_toFunctor_1746_; lean_object* v_b_1747_; lean_object* v_map_1748_; lean_object* v___f_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; 
v_toFunctor_1746_ = lean_ctor_get(v_toApplicative_1738_, 0);
lean_inc_ref(v_toFunctor_1746_);
lean_dec_ref(v_toApplicative_1738_);
v_b_1747_ = lean_ctor_get(v_x_1737_, 0);
lean_inc(v_b_1747_);
lean_dec_ref_known(v_x_1737_, 1);
v_map_1748_ = lean_ctor_get(v_toFunctor_1746_, 0);
lean_inc(v_map_1748_);
lean_dec_ref(v_toFunctor_1746_);
v___f_1749_ = ((lean_object*)(l_Lean_IR_Alt_modifyBodyM___redArg___closed__0));
v___x_1750_ = lean_apply_1(v_f_1736_, v_b_1747_);
v___x_1751_ = lean_apply_4(v_map_1748_, lean_box(0), lean_box(0), v___f_1749_, v___x_1750_);
return v___x_1751_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Alt_isDefault(lean_object* v_x_1752_){
_start:
{
if (lean_obj_tag(v_x_1752_) == 0)
{
uint8_t v___x_1753_; 
v___x_1753_ = 0;
return v___x_1753_;
}
else
{
uint8_t v___x_1754_; 
v___x_1754_ = 1;
return v___x_1754_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_isDefault___boxed(lean_object* v_x_1755_){
_start:
{
uint8_t v_res_1756_; lean_object* v_r_1757_; 
v_res_1756_ = l_Lean_IR_Alt_isDefault(v_x_1755_);
lean_dec_ref(v_x_1755_);
v_r_1757_ = lean_box(v_res_1756_);
return v_r_1757_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_push(lean_object* v_bs_1758_, lean_object* v_b_1759_){
_start:
{
lean_object* v___x_1760_; lean_object* v_b_1761_; lean_object* v___x_1762_; 
v___x_1760_ = lean_box(12);
v_b_1761_ = l_Lean_IR_FnBody_setBody(v_b_1759_, v___x_1760_);
v___x_1762_ = lean_array_push(v_bs_1758_, v_b_1761_);
return v___x_1762_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_flattenAux(lean_object* v_b_1763_, lean_object* v_r_1764_){
_start:
{
lean_object* v___y_1766_; uint8_t v___x_1769_; 
v___x_1769_ = l_Lean_IR_FnBody_isTerminal(v_b_1763_);
if (v___x_1769_ == 0)
{
switch(lean_obj_tag(v_b_1763_))
{
case 0:
{
lean_object* v_b_1770_; 
v_b_1770_ = lean_ctor_get(v_b_1763_, 3);
lean_inc(v_b_1770_);
v___y_1766_ = v_b_1770_;
goto v___jp_1765_;
}
case 1:
{
lean_object* v_b_1771_; 
v_b_1771_ = lean_ctor_get(v_b_1763_, 3);
lean_inc(v_b_1771_);
v___y_1766_ = v_b_1771_;
goto v___jp_1765_;
}
case 2:
{
lean_object* v_b_1772_; 
v_b_1772_ = lean_ctor_get(v_b_1763_, 3);
lean_inc(v_b_1772_);
v___y_1766_ = v_b_1772_;
goto v___jp_1765_;
}
case 4:
{
lean_object* v_b_1773_; 
v_b_1773_ = lean_ctor_get(v_b_1763_, 3);
lean_inc(v_b_1773_);
v___y_1766_ = v_b_1773_;
goto v___jp_1765_;
}
case 5:
{
lean_object* v_b_1774_; 
v_b_1774_ = lean_ctor_get(v_b_1763_, 5);
lean_inc(v_b_1774_);
v___y_1766_ = v_b_1774_;
goto v___jp_1765_;
}
case 3:
{
lean_object* v_b_1775_; 
v_b_1775_ = lean_ctor_get(v_b_1763_, 2);
lean_inc(v_b_1775_);
v___y_1766_ = v_b_1775_;
goto v___jp_1765_;
}
case 6:
{
lean_object* v_b_1776_; 
v_b_1776_ = lean_ctor_get(v_b_1763_, 2);
lean_inc(v_b_1776_);
v___y_1766_ = v_b_1776_;
goto v___jp_1765_;
}
case 7:
{
lean_object* v_b_1777_; 
v_b_1777_ = lean_ctor_get(v_b_1763_, 2);
lean_inc(v_b_1777_);
v___y_1766_ = v_b_1777_;
goto v___jp_1765_;
}
case 8:
{
lean_object* v_b_1778_; 
v_b_1778_ = lean_ctor_get(v_b_1763_, 1);
lean_inc(v_b_1778_);
v___y_1766_ = v_b_1778_;
goto v___jp_1765_;
}
default: 
{
lean_inc(v_b_1763_);
v___y_1766_ = v_b_1763_;
goto v___jp_1765_;
}
}
}
else
{
lean_object* v___x_1779_; 
v___x_1779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1779_, 0, v_r_1764_);
lean_ctor_set(v___x_1779_, 1, v_b_1763_);
return v___x_1779_;
}
v___jp_1765_:
{
lean_object* v___x_1767_; 
v___x_1767_ = l_Lean_IR_push(v_r_1764_, v_b_1763_);
v_b_1763_ = v___y_1766_;
v_r_1764_ = v___x_1767_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_flatten(lean_object* v_b_1782_){
_start:
{
lean_object* v___x_1783_; lean_object* v___x_1784_; 
v___x_1783_ = ((lean_object*)(l_Lean_IR_FnBody_flatten___closed__0));
v___x_1784_ = l_Lean_IR_flattenAux(v_b_1782_, v___x_1783_);
return v___x_1784_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_reshapeAux_spec__0(lean_object* v___x_1785_, lean_object* v_msg_1786_){
_start:
{
lean_object* v___x_1787_; 
v___x_1787_ = lean_panic_fn_borrowed(v___x_1785_, v_msg_1786_);
return v___x_1787_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_reshapeAux_spec__0___boxed(lean_object* v___x_1788_, lean_object* v_msg_1789_){
_start:
{
lean_object* v_res_1790_; 
v_res_1790_ = l_panic___at___00Lean_IR_reshapeAux_spec__0(v___x_1788_, v_msg_1789_);
lean_dec_ref(v___x_1788_);
return v_res_1790_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_reshapeAux(lean_object* v_a_1795_, lean_object* v_i_1796_, lean_object* v_b_1797_){
_start:
{
lean_object* v___x_1798_; uint8_t v___x_1799_; 
v___x_1798_ = lean_unsigned_to_nat(0u);
v___x_1799_ = lean_nat_dec_eq(v_i_1796_, v___x_1798_);
if (v___x_1799_ == 0)
{
lean_object* v___x_1800_; lean_object* v_i_1801_; lean_object* v_fst_1803_; lean_object* v_snd_1804_; lean_object* v___x_1807_; lean_object* v___x_1808_; uint8_t v___x_1809_; 
v___x_1800_ = lean_unsigned_to_nat(1u);
v_i_1801_ = lean_nat_sub(v_i_1796_, v___x_1800_);
lean_dec(v_i_1796_);
v___x_1807_ = ((lean_object*)(l_Lean_IR_instInhabitedFnBody_default__1));
v___x_1808_ = lean_array_get_size(v_a_1795_);
v___x_1809_ = lean_nat_dec_lt(v_i_1801_, v___x_1808_);
if (v___x_1809_ == 0)
{
lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v_fst_1822_; lean_object* v_snd_1823_; 
v___x_1810_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1810_, 0, v___x_1807_);
lean_ctor_set(v___x_1810_, 1, v_a_1795_);
v___x_1811_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__0));
v___x_1812_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__1));
v___x_1813_ = lean_unsigned_to_nat(463u);
v___x_1814_ = lean_unsigned_to_nat(4u);
v___x_1815_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__2));
v___x_1816_ = l_Nat_reprFast(v_i_1801_);
v___x_1817_ = lean_string_append(v___x_1815_, v___x_1816_);
lean_dec_ref(v___x_1816_);
v___x_1818_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__3));
v___x_1819_ = lean_string_append(v___x_1817_, v___x_1818_);
v___x_1820_ = l_mkPanicMessageWithDecl(v___x_1811_, v___x_1812_, v___x_1813_, v___x_1814_, v___x_1819_);
lean_dec_ref(v___x_1819_);
v___x_1821_ = lean_panic_fn_borrowed(v___x_1810_, v___x_1820_);
lean_dec_ref_known(v___x_1810_, 2);
v_fst_1822_ = lean_ctor_get(v___x_1821_, 0);
lean_inc(v_fst_1822_);
v_snd_1823_ = lean_ctor_get(v___x_1821_, 1);
lean_inc(v_snd_1823_);
lean_dec(v___x_1821_);
v_fst_1803_ = v_fst_1822_;
v_snd_1804_ = v_snd_1823_;
goto v___jp_1802_;
}
else
{
lean_object* v_e_1824_; lean_object* v_xs_x27_1825_; 
v_e_1824_ = lean_array_fget(v_a_1795_, v_i_1801_);
v_xs_x27_1825_ = lean_array_fset(v_a_1795_, v_i_1801_, v___x_1807_);
v_fst_1803_ = v_e_1824_;
v_snd_1804_ = v_xs_x27_1825_;
goto v___jp_1802_;
}
v___jp_1802_:
{
lean_object* v_b_1805_; 
v_b_1805_ = l_Lean_IR_FnBody_setBody(v_fst_1803_, v_b_1797_);
v_a_1795_ = v_snd_1804_;
v_i_1796_ = v_i_1801_;
v_b_1797_ = v_b_1805_;
goto _start;
}
}
else
{
lean_dec(v_i_1796_);
lean_dec_ref(v_a_1795_);
return v_b_1797_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_reshape(lean_object* v_bs_1826_, lean_object* v_term_1827_){
_start:
{
lean_object* v___x_1828_; lean_object* v___x_1829_; 
v___x_1828_ = lean_array_get_size(v_bs_1826_);
v___x_1829_ = l_Lean_IR_reshapeAux(v_bs_1826_, v___x_1828_, v_term_1827_);
return v___x_1829_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPs___lam__0(lean_object* v_f_1830_, lean_object* v_x_1831_){
_start:
{
if (lean_obj_tag(v_x_1831_) == 1)
{
lean_object* v_j_1832_; lean_object* v_xs_1833_; lean_object* v_v_1834_; lean_object* v_b_1835_; lean_object* v___x_1837_; uint8_t v_isShared_1838_; uint8_t v_isSharedCheck_1843_; 
v_j_1832_ = lean_ctor_get(v_x_1831_, 0);
v_xs_1833_ = lean_ctor_get(v_x_1831_, 1);
v_v_1834_ = lean_ctor_get(v_x_1831_, 2);
v_b_1835_ = lean_ctor_get(v_x_1831_, 3);
v_isSharedCheck_1843_ = !lean_is_exclusive(v_x_1831_);
if (v_isSharedCheck_1843_ == 0)
{
v___x_1837_ = v_x_1831_;
v_isShared_1838_ = v_isSharedCheck_1843_;
goto v_resetjp_1836_;
}
else
{
lean_inc(v_b_1835_);
lean_inc(v_v_1834_);
lean_inc(v_xs_1833_);
lean_inc(v_j_1832_);
lean_dec(v_x_1831_);
v___x_1837_ = lean_box(0);
v_isShared_1838_ = v_isSharedCheck_1843_;
goto v_resetjp_1836_;
}
v_resetjp_1836_:
{
lean_object* v___x_1839_; lean_object* v___x_1841_; 
v___x_1839_ = lean_apply_1(v_f_1830_, v_v_1834_);
if (v_isShared_1838_ == 0)
{
lean_ctor_set(v___x_1837_, 2, v___x_1839_);
v___x_1841_ = v___x_1837_;
goto v_reusejp_1840_;
}
else
{
lean_object* v_reuseFailAlloc_1842_; 
v_reuseFailAlloc_1842_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1842_, 0, v_j_1832_);
lean_ctor_set(v_reuseFailAlloc_1842_, 1, v_xs_1833_);
lean_ctor_set(v_reuseFailAlloc_1842_, 2, v___x_1839_);
lean_ctor_set(v_reuseFailAlloc_1842_, 3, v_b_1835_);
v___x_1841_ = v_reuseFailAlloc_1842_;
goto v_reusejp_1840_;
}
v_reusejp_1840_:
{
return v___x_1841_;
}
}
}
else
{
lean_dec_ref(v_f_1830_);
return v_x_1831_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPs(lean_object* v_bs_1863_, lean_object* v_f_1864_){
_start:
{
lean_object* v___f_1865_; lean_object* v___x_1866_; size_t v_sz_1867_; size_t v___x_1868_; lean_object* v___x_1869_; 
v___f_1865_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPs___lam__0), 2, 1);
lean_closure_set(v___f_1865_, 0, v_f_1864_);
v___x_1866_ = ((lean_object*)(l_Lean_IR_modifyJPs___closed__9));
v_sz_1867_ = lean_array_size(v_bs_1863_);
v___x_1868_ = ((size_t)0ULL);
v___x_1869_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1866_, v___f_1865_, v_sz_1867_, v___x_1868_, v_bs_1863_);
return v___x_1869_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg___lam__0(lean_object* v_j_1870_, lean_object* v_xs_1871_, lean_object* v_b_1872_, lean_object* v_toPure_1873_, lean_object* v_____do__lift_1874_){
_start:
{
lean_object* v___x_1875_; lean_object* v___x_1876_; 
v___x_1875_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1875_, 0, v_j_1870_);
lean_ctor_set(v___x_1875_, 1, v_xs_1871_);
lean_ctor_set(v___x_1875_, 2, v_____do__lift_1874_);
lean_ctor_set(v___x_1875_, 3, v_b_1872_);
v___x_1876_ = lean_apply_2(v_toPure_1873_, lean_box(0), v___x_1875_);
return v___x_1876_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg___lam__1(lean_object* v_toPure_1877_, lean_object* v_f_1878_, lean_object* v_toBind_1879_, lean_object* v_b_1880_){
_start:
{
if (lean_obj_tag(v_b_1880_) == 1)
{
lean_object* v_j_1881_; lean_object* v_xs_1882_; lean_object* v_v_1883_; lean_object* v_b_1884_; lean_object* v___f_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; 
v_j_1881_ = lean_ctor_get(v_b_1880_, 0);
lean_inc(v_j_1881_);
v_xs_1882_ = lean_ctor_get(v_b_1880_, 1);
lean_inc_ref(v_xs_1882_);
v_v_1883_ = lean_ctor_get(v_b_1880_, 2);
lean_inc(v_v_1883_);
v_b_1884_ = lean_ctor_get(v_b_1880_, 3);
lean_inc(v_b_1884_);
lean_dec_ref_known(v_b_1880_, 4);
v___f_1885_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPsM___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1885_, 0, v_j_1881_);
lean_closure_set(v___f_1885_, 1, v_xs_1882_);
lean_closure_set(v___f_1885_, 2, v_b_1884_);
lean_closure_set(v___f_1885_, 3, v_toPure_1877_);
v___x_1886_ = lean_apply_1(v_f_1878_, v_v_1883_);
v___x_1887_ = lean_apply_4(v_toBind_1879_, lean_box(0), lean_box(0), v___x_1886_, v___f_1885_);
return v___x_1887_;
}
else
{
lean_object* v___x_1888_; 
lean_dec(v_toBind_1879_);
lean_dec(v_f_1878_);
v___x_1888_ = lean_apply_2(v_toPure_1877_, lean_box(0), v_b_1880_);
return v___x_1888_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg(lean_object* v_inst_1889_, lean_object* v_bs_1890_, lean_object* v_f_1891_){
_start:
{
lean_object* v_toApplicative_1892_; lean_object* v_toBind_1893_; lean_object* v_toPure_1894_; lean_object* v___f_1895_; size_t v_sz_1896_; size_t v___x_1897_; lean_object* v___x_1898_; 
v_toApplicative_1892_ = lean_ctor_get(v_inst_1889_, 0);
v_toBind_1893_ = lean_ctor_get(v_inst_1889_, 1);
v_toPure_1894_ = lean_ctor_get(v_toApplicative_1892_, 1);
lean_inc(v_toBind_1893_);
lean_inc(v_toPure_1894_);
v___f_1895_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPsM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1895_, 0, v_toPure_1894_);
lean_closure_set(v___f_1895_, 1, v_f_1891_);
lean_closure_set(v___f_1895_, 2, v_toBind_1893_);
v_sz_1896_ = lean_array_size(v_bs_1890_);
v___x_1897_ = ((size_t)0ULL);
v___x_1898_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1889_, v___f_1895_, v_sz_1896_, v___x_1897_, v_bs_1890_);
return v___x_1898_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM(lean_object* v_m_1899_, lean_object* v_inst_1900_, lean_object* v_bs_1901_, lean_object* v_f_1902_){
_start:
{
lean_object* v_toApplicative_1903_; lean_object* v_toBind_1904_; lean_object* v_toPure_1905_; lean_object* v___f_1906_; size_t v_sz_1907_; size_t v___x_1908_; lean_object* v___x_1909_; 
v_toApplicative_1903_ = lean_ctor_get(v_inst_1900_, 0);
v_toBind_1904_ = lean_ctor_get(v_inst_1900_, 1);
v_toPure_1905_ = lean_ctor_get(v_toApplicative_1903_, 1);
lean_inc(v_toBind_1904_);
lean_inc(v_toPure_1905_);
v___f_1906_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPsM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1906_, 0, v_toPure_1905_);
lean_closure_set(v___f_1906_, 1, v_f_1902_);
lean_closure_set(v___f_1906_, 2, v_toBind_1904_);
v_sz_1907_ = lean_array_size(v_bs_1901_);
v___x_1908_ = ((size_t)0ULL);
v___x_1909_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1900_, v___f_1906_, v_sz_1907_, v___x_1908_, v_bs_1901_);
return v___x_1909_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorIdx___impl(lean_object* v_x_1910_){
_start:
{
lean_object* v___x_1911_; 
v___x_1911_ = lean_obj_tag_nat(v_x_1910_);
return v___x_1911_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorIdx___impl___boxed(lean_object* v_x_1912_){
_start:
{
lean_object* v_res_1913_; 
v_res_1913_ = l_Lean_IR_Decl_ctorIdx___impl(v_x_1912_);
lean_dec_ref(v_x_1912_);
return v_res_1913_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim___redArg(lean_object* v_t_1914_, lean_object* v_k_1915_){
_start:
{
if (lean_obj_tag(v_t_1914_) == 0)
{
lean_object* v_f_1916_; lean_object* v_xs_1917_; lean_object* v_type_1918_; lean_object* v_body_1919_; lean_object* v_info_1920_; lean_object* v___x_1921_; 
v_f_1916_ = lean_ctor_get(v_t_1914_, 0);
lean_inc(v_f_1916_);
v_xs_1917_ = lean_ctor_get(v_t_1914_, 1);
lean_inc_ref(v_xs_1917_);
v_type_1918_ = lean_ctor_get(v_t_1914_, 2);
lean_inc(v_type_1918_);
v_body_1919_ = lean_ctor_get(v_t_1914_, 3);
lean_inc(v_body_1919_);
v_info_1920_ = lean_ctor_get(v_t_1914_, 4);
lean_inc_ref(v_info_1920_);
lean_dec_ref_known(v_t_1914_, 5);
v___x_1921_ = lean_apply_5(v_k_1915_, v_f_1916_, v_xs_1917_, v_type_1918_, v_body_1919_, v_info_1920_);
return v___x_1921_;
}
else
{
lean_object* v_f_1922_; lean_object* v_xs_1923_; lean_object* v_type_1924_; lean_object* v_ext_1925_; lean_object* v___x_1926_; 
v_f_1922_ = lean_ctor_get(v_t_1914_, 0);
lean_inc(v_f_1922_);
v_xs_1923_ = lean_ctor_get(v_t_1914_, 1);
lean_inc_ref(v_xs_1923_);
v_type_1924_ = lean_ctor_get(v_t_1914_, 2);
lean_inc(v_type_1924_);
v_ext_1925_ = lean_ctor_get(v_t_1914_, 3);
lean_inc(v_ext_1925_);
lean_dec_ref_known(v_t_1914_, 4);
v___x_1926_ = lean_apply_4(v_k_1915_, v_f_1922_, v_xs_1923_, v_type_1924_, v_ext_1925_);
return v___x_1926_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim(lean_object* v_motive_1927_, lean_object* v_ctorIdx_1928_, lean_object* v_t_1929_, lean_object* v_h_1930_, lean_object* v_k_1931_){
_start:
{
lean_object* v___x_1932_; 
v___x_1932_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1929_, v_k_1931_);
return v___x_1932_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim___boxed(lean_object* v_motive_1933_, lean_object* v_ctorIdx_1934_, lean_object* v_t_1935_, lean_object* v_h_1936_, lean_object* v_k_1937_){
_start:
{
lean_object* v_res_1938_; 
v_res_1938_ = l_Lean_IR_Decl_ctorElim(v_motive_1933_, v_ctorIdx_1934_, v_t_1935_, v_h_1936_, v_k_1937_);
lean_dec(v_ctorIdx_1934_);
return v_res_1938_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_fdecl_elim___redArg(lean_object* v_t_1939_, lean_object* v_fdecl_1940_){
_start:
{
lean_object* v___x_1941_; 
v___x_1941_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1939_, v_fdecl_1940_);
return v___x_1941_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_fdecl_elim(lean_object* v_motive_1942_, lean_object* v_t_1943_, lean_object* v_h_1944_, lean_object* v_fdecl_1945_){
_start:
{
lean_object* v___x_1946_; 
v___x_1946_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1943_, v_fdecl_1945_);
return v___x_1946_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_extern_elim___redArg(lean_object* v_t_1947_, lean_object* v_extern_1948_){
_start:
{
lean_object* v___x_1949_; 
v___x_1949_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1947_, v_extern_1948_);
return v___x_1949_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_extern_elim(lean_object* v_motive_1950_, lean_object* v_t_1951_, lean_object* v_h_1952_, lean_object* v_extern_1953_){
_start:
{
lean_object* v___x_1954_; 
v___x_1954_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1951_, v_extern_1953_);
return v___x_1954_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_name(lean_object* v_x_1964_){
_start:
{
lean_object* v_f_1965_; 
v_f_1965_ = lean_ctor_get(v_x_1964_, 0);
lean_inc(v_f_1965_);
return v_f_1965_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_name___boxed(lean_object* v_x_1966_){
_start:
{
lean_object* v_res_1967_; 
v_res_1967_ = l_Lean_IR_Decl_name(v_x_1966_);
lean_dec_ref(v_x_1966_);
return v_res_1967_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_params(lean_object* v_x_1968_){
_start:
{
lean_object* v_xs_1969_; 
v_xs_1969_ = lean_ctor_get(v_x_1968_, 1);
lean_inc_ref(v_xs_1969_);
return v_xs_1969_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_params___boxed(lean_object* v_x_1970_){
_start:
{
lean_object* v_res_1971_; 
v_res_1971_ = l_Lean_IR_Decl_params(v_x_1970_);
lean_dec_ref(v_x_1970_);
return v_res_1971_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_resultType(lean_object* v_x_1972_){
_start:
{
lean_object* v_type_1973_; 
v_type_1973_ = lean_ctor_get(v_x_1972_, 2);
lean_inc(v_type_1973_);
return v_type_1973_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_resultType___boxed(lean_object* v_x_1974_){
_start:
{
lean_object* v_res_1975_; 
v_res_1975_ = l_Lean_IR_Decl_resultType(v_x_1974_);
lean_dec_ref(v_x_1974_);
return v_res_1975_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Decl_isExtern(lean_object* v_x_1976_){
_start:
{
if (lean_obj_tag(v_x_1976_) == 1)
{
uint8_t v___x_1977_; 
v___x_1977_ = 1;
return v___x_1977_;
}
else
{
uint8_t v___x_1978_; 
v___x_1978_ = 0;
return v___x_1978_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_isExtern___boxed(lean_object* v_x_1979_){
_start:
{
uint8_t v_res_1980_; lean_object* v_r_1981_; 
v_res_1980_ = l_Lean_IR_Decl_isExtern(v_x_1979_);
lean_dec_ref(v_x_1979_);
v_r_1981_ = lean_box(v_res_1980_);
return v_r_1981_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_getInfo(lean_object* v_x_1985_){
_start:
{
if (lean_obj_tag(v_x_1985_) == 0)
{
lean_object* v_info_1986_; 
v_info_1986_ = lean_ctor_get(v_x_1985_, 4);
lean_inc_ref(v_info_1986_);
return v_info_1986_;
}
else
{
lean_object* v___x_1987_; 
v___x_1987_ = ((lean_object*)(l_Lean_IR_Decl_getInfo___closed__0));
return v___x_1987_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_getInfo___boxed(lean_object* v_x_1988_){
_start:
{
lean_object* v_res_1989_; 
v_res_1989_ = l_Lean_IR_Decl_getInfo(v_x_1988_);
lean_dec_ref(v_x_1988_);
return v_res_1989_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_Decl_updateBody_x21_spec__0(lean_object* v_msg_1990_){
_start:
{
lean_object* v___x_1991_; lean_object* v___x_1992_; 
v___x_1991_ = ((lean_object*)(l_Lean_IR_instInhabitedDecl_default));
v___x_1992_ = lean_panic_fn_borrowed(v___x_1991_, v_msg_1990_);
return v___x_1992_;
}
}
static lean_object* _init_l_Lean_IR_Decl_updateBody_x21___closed__3(void){
_start:
{
lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; 
v___x_1996_ = ((lean_object*)(l_Lean_IR_Decl_updateBody_x21___closed__2));
v___x_1997_ = lean_unsigned_to_nat(9u);
v___x_1998_ = lean_unsigned_to_nat(384u);
v___x_1999_ = ((lean_object*)(l_Lean_IR_Decl_updateBody_x21___closed__1));
v___x_2000_ = ((lean_object*)(l_Lean_IR_Decl_updateBody_x21___closed__0));
v___x_2001_ = l_mkPanicMessageWithDecl(v___x_2000_, v___x_1999_, v___x_1998_, v___x_1997_, v___x_1996_);
return v___x_2001_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_updateBody_x21(lean_object* v_d_2002_, lean_object* v_bNew_2003_){
_start:
{
if (lean_obj_tag(v_d_2002_) == 0)
{
lean_object* v_f_2004_; lean_object* v_xs_2005_; lean_object* v_type_2006_; lean_object* v_info_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2014_; 
v_f_2004_ = lean_ctor_get(v_d_2002_, 0);
v_xs_2005_ = lean_ctor_get(v_d_2002_, 1);
v_type_2006_ = lean_ctor_get(v_d_2002_, 2);
v_info_2007_ = lean_ctor_get(v_d_2002_, 4);
v_isSharedCheck_2014_ = !lean_is_exclusive(v_d_2002_);
if (v_isSharedCheck_2014_ == 0)
{
lean_object* v_unused_2015_; 
v_unused_2015_ = lean_ctor_get(v_d_2002_, 3);
lean_dec(v_unused_2015_);
v___x_2009_ = v_d_2002_;
v_isShared_2010_ = v_isSharedCheck_2014_;
goto v_resetjp_2008_;
}
else
{
lean_inc(v_info_2007_);
lean_inc(v_type_2006_);
lean_inc(v_xs_2005_);
lean_inc(v_f_2004_);
lean_dec(v_d_2002_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2014_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
lean_object* v___x_2012_; 
if (v_isShared_2010_ == 0)
{
lean_ctor_set(v___x_2009_, 3, v_bNew_2003_);
v___x_2012_ = v___x_2009_;
goto v_reusejp_2011_;
}
else
{
lean_object* v_reuseFailAlloc_2013_; 
v_reuseFailAlloc_2013_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2013_, 0, v_f_2004_);
lean_ctor_set(v_reuseFailAlloc_2013_, 1, v_xs_2005_);
lean_ctor_set(v_reuseFailAlloc_2013_, 2, v_type_2006_);
lean_ctor_set(v_reuseFailAlloc_2013_, 3, v_bNew_2003_);
lean_ctor_set(v_reuseFailAlloc_2013_, 4, v_info_2007_);
v___x_2012_ = v_reuseFailAlloc_2013_;
goto v_reusejp_2011_;
}
v_reusejp_2011_:
{
return v___x_2012_;
}
}
}
else
{
lean_object* v___x_2016_; lean_object* v___x_2017_; 
lean_dec(v_bNew_2003_);
lean_dec_ref(v_d_2002_);
v___x_2016_ = lean_obj_once(&l_Lean_IR_Decl_updateBody_x21___closed__3, &l_Lean_IR_Decl_updateBody_x21___closed__3_once, _init_l_Lean_IR_Decl_updateBody_x21___closed__3);
v___x_2017_ = l_panic___at___00Lean_IR_Decl_updateBody_x21_spec__0(v___x_2016_);
return v___x_2017_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkDummyExternDecl(lean_object* v_f_2018_, lean_object* v_xs_2019_, lean_object* v_ty_2020_){
_start:
{
lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; 
v___x_2021_ = lean_box(12);
v___x_2022_ = ((lean_object*)(l_Lean_IR_Decl_getInfo___closed__0));
v___x_2023_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2023_, 0, v_f_2018_);
lean_ctor_set(v___x_2023_, 1, v_xs_2019_);
lean_ctor_set(v___x_2023_, 2, v_ty_2020_);
lean_ctor_set(v___x_2023_, 3, v___x_2021_);
lean_ctor_set(v___x_2023_, 4, v___x_2022_);
return v___x_2023_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(lean_object* v_k_2024_, lean_object* v_v_2025_, lean_object* v_t_2026_){
_start:
{
if (lean_obj_tag(v_t_2026_) == 0)
{
lean_object* v_size_2027_; lean_object* v_k_2028_; lean_object* v_v_2029_; lean_object* v_l_2030_; lean_object* v_r_2031_; lean_object* v___x_2033_; uint8_t v_isShared_2034_; uint8_t v_isSharedCheck_2312_; 
v_size_2027_ = lean_ctor_get(v_t_2026_, 0);
v_k_2028_ = lean_ctor_get(v_t_2026_, 1);
v_v_2029_ = lean_ctor_get(v_t_2026_, 2);
v_l_2030_ = lean_ctor_get(v_t_2026_, 3);
v_r_2031_ = lean_ctor_get(v_t_2026_, 4);
v_isSharedCheck_2312_ = !lean_is_exclusive(v_t_2026_);
if (v_isSharedCheck_2312_ == 0)
{
v___x_2033_ = v_t_2026_;
v_isShared_2034_ = v_isSharedCheck_2312_;
goto v_resetjp_2032_;
}
else
{
lean_inc(v_r_2031_);
lean_inc(v_l_2030_);
lean_inc(v_v_2029_);
lean_inc(v_k_2028_);
lean_inc(v_size_2027_);
lean_dec(v_t_2026_);
v___x_2033_ = lean_box(0);
v_isShared_2034_ = v_isSharedCheck_2312_;
goto v_resetjp_2032_;
}
v_resetjp_2032_:
{
uint8_t v___x_2035_; 
v___x_2035_ = lean_nat_dec_lt(v_k_2024_, v_k_2028_);
if (v___x_2035_ == 0)
{
uint8_t v___x_2036_; 
v___x_2036_ = lean_nat_dec_eq(v_k_2024_, v_k_2028_);
if (v___x_2036_ == 0)
{
lean_object* v_impl_2037_; lean_object* v___x_2038_; 
lean_dec(v_size_2027_);
v_impl_2037_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_k_2024_, v_v_2025_, v_r_2031_);
v___x_2038_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_2030_) == 0)
{
lean_object* v_size_2039_; lean_object* v_size_2040_; lean_object* v_k_2041_; lean_object* v_v_2042_; lean_object* v_l_2043_; lean_object* v_r_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; uint8_t v___x_2047_; 
v_size_2039_ = lean_ctor_get(v_l_2030_, 0);
v_size_2040_ = lean_ctor_get(v_impl_2037_, 0);
v_k_2041_ = lean_ctor_get(v_impl_2037_, 1);
v_v_2042_ = lean_ctor_get(v_impl_2037_, 2);
v_l_2043_ = lean_ctor_get(v_impl_2037_, 3);
lean_inc(v_l_2043_);
v_r_2044_ = lean_ctor_get(v_impl_2037_, 4);
v___x_2045_ = lean_unsigned_to_nat(3u);
v___x_2046_ = lean_nat_mul(v___x_2045_, v_size_2039_);
v___x_2047_ = lean_nat_dec_lt(v___x_2046_, v_size_2040_);
lean_dec(v___x_2046_);
if (v___x_2047_ == 0)
{
lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2051_; 
lean_dec(v_l_2043_);
v___x_2048_ = lean_nat_add(v___x_2038_, v_size_2039_);
v___x_2049_ = lean_nat_add(v___x_2048_, v_size_2040_);
lean_dec(v___x_2048_);
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 4, v_impl_2037_);
lean_ctor_set(v___x_2033_, 0, v___x_2049_);
v___x_2051_ = v___x_2033_;
goto v_reusejp_2050_;
}
else
{
lean_object* v_reuseFailAlloc_2052_; 
v_reuseFailAlloc_2052_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2052_, 0, v___x_2049_);
lean_ctor_set(v_reuseFailAlloc_2052_, 1, v_k_2028_);
lean_ctor_set(v_reuseFailAlloc_2052_, 2, v_v_2029_);
lean_ctor_set(v_reuseFailAlloc_2052_, 3, v_l_2030_);
lean_ctor_set(v_reuseFailAlloc_2052_, 4, v_impl_2037_);
v___x_2051_ = v_reuseFailAlloc_2052_;
goto v_reusejp_2050_;
}
v_reusejp_2050_:
{
return v___x_2051_;
}
}
else
{
lean_object* v___x_2054_; uint8_t v_isShared_2055_; uint8_t v_isSharedCheck_2116_; 
lean_inc(v_r_2044_);
lean_inc(v_v_2042_);
lean_inc(v_k_2041_);
lean_inc(v_size_2040_);
v_isSharedCheck_2116_ = !lean_is_exclusive(v_impl_2037_);
if (v_isSharedCheck_2116_ == 0)
{
lean_object* v_unused_2117_; lean_object* v_unused_2118_; lean_object* v_unused_2119_; lean_object* v_unused_2120_; lean_object* v_unused_2121_; 
v_unused_2117_ = lean_ctor_get(v_impl_2037_, 4);
lean_dec(v_unused_2117_);
v_unused_2118_ = lean_ctor_get(v_impl_2037_, 3);
lean_dec(v_unused_2118_);
v_unused_2119_ = lean_ctor_get(v_impl_2037_, 2);
lean_dec(v_unused_2119_);
v_unused_2120_ = lean_ctor_get(v_impl_2037_, 1);
lean_dec(v_unused_2120_);
v_unused_2121_ = lean_ctor_get(v_impl_2037_, 0);
lean_dec(v_unused_2121_);
v___x_2054_ = v_impl_2037_;
v_isShared_2055_ = v_isSharedCheck_2116_;
goto v_resetjp_2053_;
}
else
{
lean_dec(v_impl_2037_);
v___x_2054_ = lean_box(0);
v_isShared_2055_ = v_isSharedCheck_2116_;
goto v_resetjp_2053_;
}
v_resetjp_2053_:
{
lean_object* v_size_2056_; lean_object* v_k_2057_; lean_object* v_v_2058_; lean_object* v_l_2059_; lean_object* v_r_2060_; lean_object* v_size_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; uint8_t v___x_2064_; 
v_size_2056_ = lean_ctor_get(v_l_2043_, 0);
v_k_2057_ = lean_ctor_get(v_l_2043_, 1);
v_v_2058_ = lean_ctor_get(v_l_2043_, 2);
v_l_2059_ = lean_ctor_get(v_l_2043_, 3);
v_r_2060_ = lean_ctor_get(v_l_2043_, 4);
v_size_2061_ = lean_ctor_get(v_r_2044_, 0);
v___x_2062_ = lean_unsigned_to_nat(2u);
v___x_2063_ = lean_nat_mul(v___x_2062_, v_size_2061_);
v___x_2064_ = lean_nat_dec_lt(v_size_2056_, v___x_2063_);
lean_dec(v___x_2063_);
if (v___x_2064_ == 0)
{
lean_object* v___x_2066_; uint8_t v_isShared_2067_; uint8_t v_isSharedCheck_2092_; 
lean_inc(v_r_2060_);
lean_inc(v_l_2059_);
lean_inc(v_v_2058_);
lean_inc(v_k_2057_);
v_isSharedCheck_2092_ = !lean_is_exclusive(v_l_2043_);
if (v_isSharedCheck_2092_ == 0)
{
lean_object* v_unused_2093_; lean_object* v_unused_2094_; lean_object* v_unused_2095_; lean_object* v_unused_2096_; lean_object* v_unused_2097_; 
v_unused_2093_ = lean_ctor_get(v_l_2043_, 4);
lean_dec(v_unused_2093_);
v_unused_2094_ = lean_ctor_get(v_l_2043_, 3);
lean_dec(v_unused_2094_);
v_unused_2095_ = lean_ctor_get(v_l_2043_, 2);
lean_dec(v_unused_2095_);
v_unused_2096_ = lean_ctor_get(v_l_2043_, 1);
lean_dec(v_unused_2096_);
v_unused_2097_ = lean_ctor_get(v_l_2043_, 0);
lean_dec(v_unused_2097_);
v___x_2066_ = v_l_2043_;
v_isShared_2067_ = v_isSharedCheck_2092_;
goto v_resetjp_2065_;
}
else
{
lean_dec(v_l_2043_);
v___x_2066_ = lean_box(0);
v_isShared_2067_ = v_isSharedCheck_2092_;
goto v_resetjp_2065_;
}
v_resetjp_2065_:
{
lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___y_2071_; lean_object* v___y_2072_; lean_object* v___y_2073_; lean_object* v___y_2082_; 
v___x_2068_ = lean_nat_add(v___x_2038_, v_size_2039_);
v___x_2069_ = lean_nat_add(v___x_2068_, v_size_2040_);
lean_dec(v_size_2040_);
if (lean_obj_tag(v_l_2059_) == 0)
{
lean_object* v_size_2090_; 
v_size_2090_ = lean_ctor_get(v_l_2059_, 0);
lean_inc(v_size_2090_);
v___y_2082_ = v_size_2090_;
goto v___jp_2081_;
}
else
{
lean_object* v___x_2091_; 
v___x_2091_ = lean_unsigned_to_nat(0u);
v___y_2082_ = v___x_2091_;
goto v___jp_2081_;
}
v___jp_2070_:
{
lean_object* v___x_2074_; lean_object* v___x_2076_; 
v___x_2074_ = lean_nat_add(v___y_2072_, v___y_2073_);
lean_dec(v___y_2073_);
lean_dec(v___y_2072_);
if (v_isShared_2067_ == 0)
{
lean_ctor_set(v___x_2066_, 4, v_r_2044_);
lean_ctor_set(v___x_2066_, 3, v_r_2060_);
lean_ctor_set(v___x_2066_, 2, v_v_2042_);
lean_ctor_set(v___x_2066_, 1, v_k_2041_);
lean_ctor_set(v___x_2066_, 0, v___x_2074_);
v___x_2076_ = v___x_2066_;
goto v_reusejp_2075_;
}
else
{
lean_object* v_reuseFailAlloc_2080_; 
v_reuseFailAlloc_2080_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2080_, 0, v___x_2074_);
lean_ctor_set(v_reuseFailAlloc_2080_, 1, v_k_2041_);
lean_ctor_set(v_reuseFailAlloc_2080_, 2, v_v_2042_);
lean_ctor_set(v_reuseFailAlloc_2080_, 3, v_r_2060_);
lean_ctor_set(v_reuseFailAlloc_2080_, 4, v_r_2044_);
v___x_2076_ = v_reuseFailAlloc_2080_;
goto v_reusejp_2075_;
}
v_reusejp_2075_:
{
lean_object* v___x_2078_; 
if (v_isShared_2055_ == 0)
{
lean_ctor_set(v___x_2054_, 4, v___x_2076_);
lean_ctor_set(v___x_2054_, 3, v___y_2071_);
lean_ctor_set(v___x_2054_, 2, v_v_2058_);
lean_ctor_set(v___x_2054_, 1, v_k_2057_);
lean_ctor_set(v___x_2054_, 0, v___x_2069_);
v___x_2078_ = v___x_2054_;
goto v_reusejp_2077_;
}
else
{
lean_object* v_reuseFailAlloc_2079_; 
v_reuseFailAlloc_2079_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2079_, 0, v___x_2069_);
lean_ctor_set(v_reuseFailAlloc_2079_, 1, v_k_2057_);
lean_ctor_set(v_reuseFailAlloc_2079_, 2, v_v_2058_);
lean_ctor_set(v_reuseFailAlloc_2079_, 3, v___y_2071_);
lean_ctor_set(v_reuseFailAlloc_2079_, 4, v___x_2076_);
v___x_2078_ = v_reuseFailAlloc_2079_;
goto v_reusejp_2077_;
}
v_reusejp_2077_:
{
return v___x_2078_;
}
}
}
v___jp_2081_:
{
lean_object* v___x_2083_; lean_object* v___x_2085_; 
v___x_2083_ = lean_nat_add(v___x_2068_, v___y_2082_);
lean_dec(v___y_2082_);
lean_dec(v___x_2068_);
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 4, v_l_2059_);
lean_ctor_set(v___x_2033_, 0, v___x_2083_);
v___x_2085_ = v___x_2033_;
goto v_reusejp_2084_;
}
else
{
lean_object* v_reuseFailAlloc_2089_; 
v_reuseFailAlloc_2089_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2089_, 0, v___x_2083_);
lean_ctor_set(v_reuseFailAlloc_2089_, 1, v_k_2028_);
lean_ctor_set(v_reuseFailAlloc_2089_, 2, v_v_2029_);
lean_ctor_set(v_reuseFailAlloc_2089_, 3, v_l_2030_);
lean_ctor_set(v_reuseFailAlloc_2089_, 4, v_l_2059_);
v___x_2085_ = v_reuseFailAlloc_2089_;
goto v_reusejp_2084_;
}
v_reusejp_2084_:
{
lean_object* v___x_2086_; 
v___x_2086_ = lean_nat_add(v___x_2038_, v_size_2061_);
if (lean_obj_tag(v_r_2060_) == 0)
{
lean_object* v_size_2087_; 
v_size_2087_ = lean_ctor_get(v_r_2060_, 0);
lean_inc(v_size_2087_);
v___y_2071_ = v___x_2085_;
v___y_2072_ = v___x_2086_;
v___y_2073_ = v_size_2087_;
goto v___jp_2070_;
}
else
{
lean_object* v___x_2088_; 
v___x_2088_ = lean_unsigned_to_nat(0u);
v___y_2071_ = v___x_2085_;
v___y_2072_ = v___x_2086_;
v___y_2073_ = v___x_2088_;
goto v___jp_2070_;
}
}
}
}
}
else
{
lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2102_; 
lean_del_object(v___x_2033_);
v___x_2098_ = lean_nat_add(v___x_2038_, v_size_2039_);
v___x_2099_ = lean_nat_add(v___x_2098_, v_size_2040_);
lean_dec(v_size_2040_);
v___x_2100_ = lean_nat_add(v___x_2098_, v_size_2056_);
lean_dec(v___x_2098_);
lean_inc_ref(v_l_2030_);
if (v_isShared_2055_ == 0)
{
lean_ctor_set(v___x_2054_, 4, v_l_2043_);
lean_ctor_set(v___x_2054_, 3, v_l_2030_);
lean_ctor_set(v___x_2054_, 2, v_v_2029_);
lean_ctor_set(v___x_2054_, 1, v_k_2028_);
lean_ctor_set(v___x_2054_, 0, v___x_2100_);
v___x_2102_ = v___x_2054_;
goto v_reusejp_2101_;
}
else
{
lean_object* v_reuseFailAlloc_2115_; 
v_reuseFailAlloc_2115_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2115_, 0, v___x_2100_);
lean_ctor_set(v_reuseFailAlloc_2115_, 1, v_k_2028_);
lean_ctor_set(v_reuseFailAlloc_2115_, 2, v_v_2029_);
lean_ctor_set(v_reuseFailAlloc_2115_, 3, v_l_2030_);
lean_ctor_set(v_reuseFailAlloc_2115_, 4, v_l_2043_);
v___x_2102_ = v_reuseFailAlloc_2115_;
goto v_reusejp_2101_;
}
v_reusejp_2101_:
{
lean_object* v___x_2104_; uint8_t v_isShared_2105_; uint8_t v_isSharedCheck_2109_; 
v_isSharedCheck_2109_ = !lean_is_exclusive(v_l_2030_);
if (v_isSharedCheck_2109_ == 0)
{
lean_object* v_unused_2110_; lean_object* v_unused_2111_; lean_object* v_unused_2112_; lean_object* v_unused_2113_; lean_object* v_unused_2114_; 
v_unused_2110_ = lean_ctor_get(v_l_2030_, 4);
lean_dec(v_unused_2110_);
v_unused_2111_ = lean_ctor_get(v_l_2030_, 3);
lean_dec(v_unused_2111_);
v_unused_2112_ = lean_ctor_get(v_l_2030_, 2);
lean_dec(v_unused_2112_);
v_unused_2113_ = lean_ctor_get(v_l_2030_, 1);
lean_dec(v_unused_2113_);
v_unused_2114_ = lean_ctor_get(v_l_2030_, 0);
lean_dec(v_unused_2114_);
v___x_2104_ = v_l_2030_;
v_isShared_2105_ = v_isSharedCheck_2109_;
goto v_resetjp_2103_;
}
else
{
lean_dec(v_l_2030_);
v___x_2104_ = lean_box(0);
v_isShared_2105_ = v_isSharedCheck_2109_;
goto v_resetjp_2103_;
}
v_resetjp_2103_:
{
lean_object* v___x_2107_; 
if (v_isShared_2105_ == 0)
{
lean_ctor_set(v___x_2104_, 4, v_r_2044_);
lean_ctor_set(v___x_2104_, 3, v___x_2102_);
lean_ctor_set(v___x_2104_, 2, v_v_2042_);
lean_ctor_set(v___x_2104_, 1, v_k_2041_);
lean_ctor_set(v___x_2104_, 0, v___x_2099_);
v___x_2107_ = v___x_2104_;
goto v_reusejp_2106_;
}
else
{
lean_object* v_reuseFailAlloc_2108_; 
v_reuseFailAlloc_2108_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2108_, 0, v___x_2099_);
lean_ctor_set(v_reuseFailAlloc_2108_, 1, v_k_2041_);
lean_ctor_set(v_reuseFailAlloc_2108_, 2, v_v_2042_);
lean_ctor_set(v_reuseFailAlloc_2108_, 3, v___x_2102_);
lean_ctor_set(v_reuseFailAlloc_2108_, 4, v_r_2044_);
v___x_2107_ = v_reuseFailAlloc_2108_;
goto v_reusejp_2106_;
}
v_reusejp_2106_:
{
return v___x_2107_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2122_; 
v_l_2122_ = lean_ctor_get(v_impl_2037_, 3);
lean_inc(v_l_2122_);
if (lean_obj_tag(v_l_2122_) == 0)
{
lean_object* v_r_2123_; lean_object* v_k_2124_; lean_object* v_v_2125_; lean_object* v___x_2127_; uint8_t v_isShared_2128_; uint8_t v_isSharedCheck_2148_; 
v_r_2123_ = lean_ctor_get(v_impl_2037_, 4);
v_k_2124_ = lean_ctor_get(v_impl_2037_, 1);
v_v_2125_ = lean_ctor_get(v_impl_2037_, 2);
v_isSharedCheck_2148_ = !lean_is_exclusive(v_impl_2037_);
if (v_isSharedCheck_2148_ == 0)
{
lean_object* v_unused_2149_; lean_object* v_unused_2150_; 
v_unused_2149_ = lean_ctor_get(v_impl_2037_, 3);
lean_dec(v_unused_2149_);
v_unused_2150_ = lean_ctor_get(v_impl_2037_, 0);
lean_dec(v_unused_2150_);
v___x_2127_ = v_impl_2037_;
v_isShared_2128_ = v_isSharedCheck_2148_;
goto v_resetjp_2126_;
}
else
{
lean_inc(v_r_2123_);
lean_inc(v_v_2125_);
lean_inc(v_k_2124_);
lean_dec(v_impl_2037_);
v___x_2127_ = lean_box(0);
v_isShared_2128_ = v_isSharedCheck_2148_;
goto v_resetjp_2126_;
}
v_resetjp_2126_:
{
lean_object* v_k_2129_; lean_object* v_v_2130_; lean_object* v___x_2132_; uint8_t v_isShared_2133_; uint8_t v_isSharedCheck_2144_; 
v_k_2129_ = lean_ctor_get(v_l_2122_, 1);
v_v_2130_ = lean_ctor_get(v_l_2122_, 2);
v_isSharedCheck_2144_ = !lean_is_exclusive(v_l_2122_);
if (v_isSharedCheck_2144_ == 0)
{
lean_object* v_unused_2145_; lean_object* v_unused_2146_; lean_object* v_unused_2147_; 
v_unused_2145_ = lean_ctor_get(v_l_2122_, 4);
lean_dec(v_unused_2145_);
v_unused_2146_ = lean_ctor_get(v_l_2122_, 3);
lean_dec(v_unused_2146_);
v_unused_2147_ = lean_ctor_get(v_l_2122_, 0);
lean_dec(v_unused_2147_);
v___x_2132_ = v_l_2122_;
v_isShared_2133_ = v_isSharedCheck_2144_;
goto v_resetjp_2131_;
}
else
{
lean_inc(v_v_2130_);
lean_inc(v_k_2129_);
lean_dec(v_l_2122_);
v___x_2132_ = lean_box(0);
v_isShared_2133_ = v_isSharedCheck_2144_;
goto v_resetjp_2131_;
}
v_resetjp_2131_:
{
lean_object* v___x_2134_; lean_object* v___x_2136_; 
v___x_2134_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2123_, 2);
if (v_isShared_2133_ == 0)
{
lean_ctor_set(v___x_2132_, 4, v_r_2123_);
lean_ctor_set(v___x_2132_, 3, v_r_2123_);
lean_ctor_set(v___x_2132_, 2, v_v_2029_);
lean_ctor_set(v___x_2132_, 1, v_k_2028_);
lean_ctor_set(v___x_2132_, 0, v___x_2038_);
v___x_2136_ = v___x_2132_;
goto v_reusejp_2135_;
}
else
{
lean_object* v_reuseFailAlloc_2143_; 
v_reuseFailAlloc_2143_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2143_, 0, v___x_2038_);
lean_ctor_set(v_reuseFailAlloc_2143_, 1, v_k_2028_);
lean_ctor_set(v_reuseFailAlloc_2143_, 2, v_v_2029_);
lean_ctor_set(v_reuseFailAlloc_2143_, 3, v_r_2123_);
lean_ctor_set(v_reuseFailAlloc_2143_, 4, v_r_2123_);
v___x_2136_ = v_reuseFailAlloc_2143_;
goto v_reusejp_2135_;
}
v_reusejp_2135_:
{
lean_object* v___x_2138_; 
lean_inc(v_r_2123_);
if (v_isShared_2128_ == 0)
{
lean_ctor_set(v___x_2127_, 3, v_r_2123_);
lean_ctor_set(v___x_2127_, 0, v___x_2038_);
v___x_2138_ = v___x_2127_;
goto v_reusejp_2137_;
}
else
{
lean_object* v_reuseFailAlloc_2142_; 
v_reuseFailAlloc_2142_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2142_, 0, v___x_2038_);
lean_ctor_set(v_reuseFailAlloc_2142_, 1, v_k_2124_);
lean_ctor_set(v_reuseFailAlloc_2142_, 2, v_v_2125_);
lean_ctor_set(v_reuseFailAlloc_2142_, 3, v_r_2123_);
lean_ctor_set(v_reuseFailAlloc_2142_, 4, v_r_2123_);
v___x_2138_ = v_reuseFailAlloc_2142_;
goto v_reusejp_2137_;
}
v_reusejp_2137_:
{
lean_object* v___x_2140_; 
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 4, v___x_2138_);
lean_ctor_set(v___x_2033_, 3, v___x_2136_);
lean_ctor_set(v___x_2033_, 2, v_v_2130_);
lean_ctor_set(v___x_2033_, 1, v_k_2129_);
lean_ctor_set(v___x_2033_, 0, v___x_2134_);
v___x_2140_ = v___x_2033_;
goto v_reusejp_2139_;
}
else
{
lean_object* v_reuseFailAlloc_2141_; 
v_reuseFailAlloc_2141_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2141_, 0, v___x_2134_);
lean_ctor_set(v_reuseFailAlloc_2141_, 1, v_k_2129_);
lean_ctor_set(v_reuseFailAlloc_2141_, 2, v_v_2130_);
lean_ctor_set(v_reuseFailAlloc_2141_, 3, v___x_2136_);
lean_ctor_set(v_reuseFailAlloc_2141_, 4, v___x_2138_);
v___x_2140_ = v_reuseFailAlloc_2141_;
goto v_reusejp_2139_;
}
v_reusejp_2139_:
{
return v___x_2140_;
}
}
}
}
}
}
else
{
lean_object* v_r_2151_; 
v_r_2151_ = lean_ctor_get(v_impl_2037_, 4);
lean_inc(v_r_2151_);
if (lean_obj_tag(v_r_2151_) == 0)
{
lean_object* v_k_2152_; lean_object* v_v_2153_; lean_object* v___x_2155_; uint8_t v_isShared_2156_; uint8_t v_isSharedCheck_2164_; 
v_k_2152_ = lean_ctor_get(v_impl_2037_, 1);
v_v_2153_ = lean_ctor_get(v_impl_2037_, 2);
v_isSharedCheck_2164_ = !lean_is_exclusive(v_impl_2037_);
if (v_isSharedCheck_2164_ == 0)
{
lean_object* v_unused_2165_; lean_object* v_unused_2166_; lean_object* v_unused_2167_; 
v_unused_2165_ = lean_ctor_get(v_impl_2037_, 4);
lean_dec(v_unused_2165_);
v_unused_2166_ = lean_ctor_get(v_impl_2037_, 3);
lean_dec(v_unused_2166_);
v_unused_2167_ = lean_ctor_get(v_impl_2037_, 0);
lean_dec(v_unused_2167_);
v___x_2155_ = v_impl_2037_;
v_isShared_2156_ = v_isSharedCheck_2164_;
goto v_resetjp_2154_;
}
else
{
lean_inc(v_v_2153_);
lean_inc(v_k_2152_);
lean_dec(v_impl_2037_);
v___x_2155_ = lean_box(0);
v_isShared_2156_ = v_isSharedCheck_2164_;
goto v_resetjp_2154_;
}
v_resetjp_2154_:
{
lean_object* v___x_2157_; lean_object* v___x_2159_; 
v___x_2157_ = lean_unsigned_to_nat(3u);
if (v_isShared_2156_ == 0)
{
lean_ctor_set(v___x_2155_, 4, v_l_2122_);
lean_ctor_set(v___x_2155_, 2, v_v_2029_);
lean_ctor_set(v___x_2155_, 1, v_k_2028_);
lean_ctor_set(v___x_2155_, 0, v___x_2038_);
v___x_2159_ = v___x_2155_;
goto v_reusejp_2158_;
}
else
{
lean_object* v_reuseFailAlloc_2163_; 
v_reuseFailAlloc_2163_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2163_, 0, v___x_2038_);
lean_ctor_set(v_reuseFailAlloc_2163_, 1, v_k_2028_);
lean_ctor_set(v_reuseFailAlloc_2163_, 2, v_v_2029_);
lean_ctor_set(v_reuseFailAlloc_2163_, 3, v_l_2122_);
lean_ctor_set(v_reuseFailAlloc_2163_, 4, v_l_2122_);
v___x_2159_ = v_reuseFailAlloc_2163_;
goto v_reusejp_2158_;
}
v_reusejp_2158_:
{
lean_object* v___x_2161_; 
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 4, v_r_2151_);
lean_ctor_set(v___x_2033_, 3, v___x_2159_);
lean_ctor_set(v___x_2033_, 2, v_v_2153_);
lean_ctor_set(v___x_2033_, 1, v_k_2152_);
lean_ctor_set(v___x_2033_, 0, v___x_2157_);
v___x_2161_ = v___x_2033_;
goto v_reusejp_2160_;
}
else
{
lean_object* v_reuseFailAlloc_2162_; 
v_reuseFailAlloc_2162_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2162_, 0, v___x_2157_);
lean_ctor_set(v_reuseFailAlloc_2162_, 1, v_k_2152_);
lean_ctor_set(v_reuseFailAlloc_2162_, 2, v_v_2153_);
lean_ctor_set(v_reuseFailAlloc_2162_, 3, v___x_2159_);
lean_ctor_set(v_reuseFailAlloc_2162_, 4, v_r_2151_);
v___x_2161_ = v_reuseFailAlloc_2162_;
goto v_reusejp_2160_;
}
v_reusejp_2160_:
{
return v___x_2161_;
}
}
}
}
else
{
lean_object* v___x_2168_; lean_object* v___x_2170_; 
v___x_2168_ = lean_unsigned_to_nat(2u);
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 4, v_impl_2037_);
lean_ctor_set(v___x_2033_, 3, v_r_2151_);
lean_ctor_set(v___x_2033_, 0, v___x_2168_);
v___x_2170_ = v___x_2033_;
goto v_reusejp_2169_;
}
else
{
lean_object* v_reuseFailAlloc_2171_; 
v_reuseFailAlloc_2171_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2171_, 0, v___x_2168_);
lean_ctor_set(v_reuseFailAlloc_2171_, 1, v_k_2028_);
lean_ctor_set(v_reuseFailAlloc_2171_, 2, v_v_2029_);
lean_ctor_set(v_reuseFailAlloc_2171_, 3, v_r_2151_);
lean_ctor_set(v_reuseFailAlloc_2171_, 4, v_impl_2037_);
v___x_2170_ = v_reuseFailAlloc_2171_;
goto v_reusejp_2169_;
}
v_reusejp_2169_:
{
return v___x_2170_;
}
}
}
}
}
else
{
lean_object* v___x_2173_; 
lean_dec(v_v_2029_);
lean_dec(v_k_2028_);
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 2, v_v_2025_);
lean_ctor_set(v___x_2033_, 1, v_k_2024_);
v___x_2173_ = v___x_2033_;
goto v_reusejp_2172_;
}
else
{
lean_object* v_reuseFailAlloc_2174_; 
v_reuseFailAlloc_2174_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2174_, 0, v_size_2027_);
lean_ctor_set(v_reuseFailAlloc_2174_, 1, v_k_2024_);
lean_ctor_set(v_reuseFailAlloc_2174_, 2, v_v_2025_);
lean_ctor_set(v_reuseFailAlloc_2174_, 3, v_l_2030_);
lean_ctor_set(v_reuseFailAlloc_2174_, 4, v_r_2031_);
v___x_2173_ = v_reuseFailAlloc_2174_;
goto v_reusejp_2172_;
}
v_reusejp_2172_:
{
return v___x_2173_;
}
}
}
else
{
lean_object* v_impl_2175_; lean_object* v___x_2176_; 
lean_dec(v_size_2027_);
v_impl_2175_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_k_2024_, v_v_2025_, v_l_2030_);
v___x_2176_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_2031_) == 0)
{
lean_object* v_size_2177_; lean_object* v_size_2178_; lean_object* v_k_2179_; lean_object* v_v_2180_; lean_object* v_l_2181_; lean_object* v_r_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; uint8_t v___x_2185_; 
v_size_2177_ = lean_ctor_get(v_r_2031_, 0);
v_size_2178_ = lean_ctor_get(v_impl_2175_, 0);
v_k_2179_ = lean_ctor_get(v_impl_2175_, 1);
v_v_2180_ = lean_ctor_get(v_impl_2175_, 2);
v_l_2181_ = lean_ctor_get(v_impl_2175_, 3);
v_r_2182_ = lean_ctor_get(v_impl_2175_, 4);
lean_inc(v_r_2182_);
v___x_2183_ = lean_unsigned_to_nat(3u);
v___x_2184_ = lean_nat_mul(v___x_2183_, v_size_2177_);
v___x_2185_ = lean_nat_dec_lt(v___x_2184_, v_size_2178_);
lean_dec(v___x_2184_);
if (v___x_2185_ == 0)
{
lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2189_; 
lean_dec(v_r_2182_);
v___x_2186_ = lean_nat_add(v___x_2176_, v_size_2178_);
v___x_2187_ = lean_nat_add(v___x_2186_, v_size_2177_);
lean_dec(v___x_2186_);
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 3, v_impl_2175_);
lean_ctor_set(v___x_2033_, 0, v___x_2187_);
v___x_2189_ = v___x_2033_;
goto v_reusejp_2188_;
}
else
{
lean_object* v_reuseFailAlloc_2190_; 
v_reuseFailAlloc_2190_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2190_, 0, v___x_2187_);
lean_ctor_set(v_reuseFailAlloc_2190_, 1, v_k_2028_);
lean_ctor_set(v_reuseFailAlloc_2190_, 2, v_v_2029_);
lean_ctor_set(v_reuseFailAlloc_2190_, 3, v_impl_2175_);
lean_ctor_set(v_reuseFailAlloc_2190_, 4, v_r_2031_);
v___x_2189_ = v_reuseFailAlloc_2190_;
goto v_reusejp_2188_;
}
v_reusejp_2188_:
{
return v___x_2189_;
}
}
else
{
lean_object* v___x_2192_; uint8_t v_isShared_2193_; uint8_t v_isSharedCheck_2256_; 
lean_inc(v_l_2181_);
lean_inc(v_v_2180_);
lean_inc(v_k_2179_);
lean_inc(v_size_2178_);
v_isSharedCheck_2256_ = !lean_is_exclusive(v_impl_2175_);
if (v_isSharedCheck_2256_ == 0)
{
lean_object* v_unused_2257_; lean_object* v_unused_2258_; lean_object* v_unused_2259_; lean_object* v_unused_2260_; lean_object* v_unused_2261_; 
v_unused_2257_ = lean_ctor_get(v_impl_2175_, 4);
lean_dec(v_unused_2257_);
v_unused_2258_ = lean_ctor_get(v_impl_2175_, 3);
lean_dec(v_unused_2258_);
v_unused_2259_ = lean_ctor_get(v_impl_2175_, 2);
lean_dec(v_unused_2259_);
v_unused_2260_ = lean_ctor_get(v_impl_2175_, 1);
lean_dec(v_unused_2260_);
v_unused_2261_ = lean_ctor_get(v_impl_2175_, 0);
lean_dec(v_unused_2261_);
v___x_2192_ = v_impl_2175_;
v_isShared_2193_ = v_isSharedCheck_2256_;
goto v_resetjp_2191_;
}
else
{
lean_dec(v_impl_2175_);
v___x_2192_ = lean_box(0);
v_isShared_2193_ = v_isSharedCheck_2256_;
goto v_resetjp_2191_;
}
v_resetjp_2191_:
{
lean_object* v_size_2194_; lean_object* v_size_2195_; lean_object* v_k_2196_; lean_object* v_v_2197_; lean_object* v_l_2198_; lean_object* v_r_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; uint8_t v___x_2202_; 
v_size_2194_ = lean_ctor_get(v_l_2181_, 0);
v_size_2195_ = lean_ctor_get(v_r_2182_, 0);
v_k_2196_ = lean_ctor_get(v_r_2182_, 1);
v_v_2197_ = lean_ctor_get(v_r_2182_, 2);
v_l_2198_ = lean_ctor_get(v_r_2182_, 3);
v_r_2199_ = lean_ctor_get(v_r_2182_, 4);
v___x_2200_ = lean_unsigned_to_nat(2u);
v___x_2201_ = lean_nat_mul(v___x_2200_, v_size_2194_);
v___x_2202_ = lean_nat_dec_lt(v_size_2195_, v___x_2201_);
lean_dec(v___x_2201_);
if (v___x_2202_ == 0)
{
lean_object* v___x_2204_; uint8_t v_isShared_2205_; uint8_t v_isSharedCheck_2231_; 
lean_inc(v_r_2199_);
lean_inc(v_l_2198_);
lean_inc(v_v_2197_);
lean_inc(v_k_2196_);
v_isSharedCheck_2231_ = !lean_is_exclusive(v_r_2182_);
if (v_isSharedCheck_2231_ == 0)
{
lean_object* v_unused_2232_; lean_object* v_unused_2233_; lean_object* v_unused_2234_; lean_object* v_unused_2235_; lean_object* v_unused_2236_; 
v_unused_2232_ = lean_ctor_get(v_r_2182_, 4);
lean_dec(v_unused_2232_);
v_unused_2233_ = lean_ctor_get(v_r_2182_, 3);
lean_dec(v_unused_2233_);
v_unused_2234_ = lean_ctor_get(v_r_2182_, 2);
lean_dec(v_unused_2234_);
v_unused_2235_ = lean_ctor_get(v_r_2182_, 1);
lean_dec(v_unused_2235_);
v_unused_2236_ = lean_ctor_get(v_r_2182_, 0);
lean_dec(v_unused_2236_);
v___x_2204_ = v_r_2182_;
v_isShared_2205_ = v_isSharedCheck_2231_;
goto v_resetjp_2203_;
}
else
{
lean_dec(v_r_2182_);
v___x_2204_ = lean_box(0);
v_isShared_2205_ = v_isSharedCheck_2231_;
goto v_resetjp_2203_;
}
v_resetjp_2203_:
{
lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___y_2209_; lean_object* v___y_2210_; lean_object* v___y_2211_; lean_object* v___x_2219_; lean_object* v___y_2221_; 
v___x_2206_ = lean_nat_add(v___x_2176_, v_size_2178_);
lean_dec(v_size_2178_);
v___x_2207_ = lean_nat_add(v___x_2206_, v_size_2177_);
lean_dec(v___x_2206_);
v___x_2219_ = lean_nat_add(v___x_2176_, v_size_2194_);
if (lean_obj_tag(v_l_2198_) == 0)
{
lean_object* v_size_2229_; 
v_size_2229_ = lean_ctor_get(v_l_2198_, 0);
lean_inc(v_size_2229_);
v___y_2221_ = v_size_2229_;
goto v___jp_2220_;
}
else
{
lean_object* v___x_2230_; 
v___x_2230_ = lean_unsigned_to_nat(0u);
v___y_2221_ = v___x_2230_;
goto v___jp_2220_;
}
v___jp_2208_:
{
lean_object* v___x_2212_; lean_object* v___x_2214_; 
v___x_2212_ = lean_nat_add(v___y_2209_, v___y_2211_);
lean_dec(v___y_2211_);
lean_dec(v___y_2209_);
if (v_isShared_2205_ == 0)
{
lean_ctor_set(v___x_2204_, 4, v_r_2031_);
lean_ctor_set(v___x_2204_, 3, v_r_2199_);
lean_ctor_set(v___x_2204_, 2, v_v_2029_);
lean_ctor_set(v___x_2204_, 1, v_k_2028_);
lean_ctor_set(v___x_2204_, 0, v___x_2212_);
v___x_2214_ = v___x_2204_;
goto v_reusejp_2213_;
}
else
{
lean_object* v_reuseFailAlloc_2218_; 
v_reuseFailAlloc_2218_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2218_, 0, v___x_2212_);
lean_ctor_set(v_reuseFailAlloc_2218_, 1, v_k_2028_);
lean_ctor_set(v_reuseFailAlloc_2218_, 2, v_v_2029_);
lean_ctor_set(v_reuseFailAlloc_2218_, 3, v_r_2199_);
lean_ctor_set(v_reuseFailAlloc_2218_, 4, v_r_2031_);
v___x_2214_ = v_reuseFailAlloc_2218_;
goto v_reusejp_2213_;
}
v_reusejp_2213_:
{
lean_object* v___x_2216_; 
if (v_isShared_2193_ == 0)
{
lean_ctor_set(v___x_2192_, 4, v___x_2214_);
lean_ctor_set(v___x_2192_, 3, v___y_2210_);
lean_ctor_set(v___x_2192_, 2, v_v_2197_);
lean_ctor_set(v___x_2192_, 1, v_k_2196_);
lean_ctor_set(v___x_2192_, 0, v___x_2207_);
v___x_2216_ = v___x_2192_;
goto v_reusejp_2215_;
}
else
{
lean_object* v_reuseFailAlloc_2217_; 
v_reuseFailAlloc_2217_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2217_, 0, v___x_2207_);
lean_ctor_set(v_reuseFailAlloc_2217_, 1, v_k_2196_);
lean_ctor_set(v_reuseFailAlloc_2217_, 2, v_v_2197_);
lean_ctor_set(v_reuseFailAlloc_2217_, 3, v___y_2210_);
lean_ctor_set(v_reuseFailAlloc_2217_, 4, v___x_2214_);
v___x_2216_ = v_reuseFailAlloc_2217_;
goto v_reusejp_2215_;
}
v_reusejp_2215_:
{
return v___x_2216_;
}
}
}
v___jp_2220_:
{
lean_object* v___x_2222_; lean_object* v___x_2224_; 
v___x_2222_ = lean_nat_add(v___x_2219_, v___y_2221_);
lean_dec(v___y_2221_);
lean_dec(v___x_2219_);
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 4, v_l_2198_);
lean_ctor_set(v___x_2033_, 3, v_l_2181_);
lean_ctor_set(v___x_2033_, 2, v_v_2180_);
lean_ctor_set(v___x_2033_, 1, v_k_2179_);
lean_ctor_set(v___x_2033_, 0, v___x_2222_);
v___x_2224_ = v___x_2033_;
goto v_reusejp_2223_;
}
else
{
lean_object* v_reuseFailAlloc_2228_; 
v_reuseFailAlloc_2228_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2228_, 0, v___x_2222_);
lean_ctor_set(v_reuseFailAlloc_2228_, 1, v_k_2179_);
lean_ctor_set(v_reuseFailAlloc_2228_, 2, v_v_2180_);
lean_ctor_set(v_reuseFailAlloc_2228_, 3, v_l_2181_);
lean_ctor_set(v_reuseFailAlloc_2228_, 4, v_l_2198_);
v___x_2224_ = v_reuseFailAlloc_2228_;
goto v_reusejp_2223_;
}
v_reusejp_2223_:
{
lean_object* v___x_2225_; 
v___x_2225_ = lean_nat_add(v___x_2176_, v_size_2177_);
if (lean_obj_tag(v_r_2199_) == 0)
{
lean_object* v_size_2226_; 
v_size_2226_ = lean_ctor_get(v_r_2199_, 0);
lean_inc(v_size_2226_);
v___y_2209_ = v___x_2225_;
v___y_2210_ = v___x_2224_;
v___y_2211_ = v_size_2226_;
goto v___jp_2208_;
}
else
{
lean_object* v___x_2227_; 
v___x_2227_ = lean_unsigned_to_nat(0u);
v___y_2209_ = v___x_2225_;
v___y_2210_ = v___x_2224_;
v___y_2211_ = v___x_2227_;
goto v___jp_2208_;
}
}
}
}
}
else
{
lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2242_; 
lean_del_object(v___x_2033_);
v___x_2237_ = lean_nat_add(v___x_2176_, v_size_2178_);
lean_dec(v_size_2178_);
v___x_2238_ = lean_nat_add(v___x_2237_, v_size_2177_);
lean_dec(v___x_2237_);
v___x_2239_ = lean_nat_add(v___x_2176_, v_size_2177_);
v___x_2240_ = lean_nat_add(v___x_2239_, v_size_2195_);
lean_dec(v___x_2239_);
lean_inc_ref(v_r_2031_);
if (v_isShared_2193_ == 0)
{
lean_ctor_set(v___x_2192_, 4, v_r_2031_);
lean_ctor_set(v___x_2192_, 3, v_r_2182_);
lean_ctor_set(v___x_2192_, 2, v_v_2029_);
lean_ctor_set(v___x_2192_, 1, v_k_2028_);
lean_ctor_set(v___x_2192_, 0, v___x_2240_);
v___x_2242_ = v___x_2192_;
goto v_reusejp_2241_;
}
else
{
lean_object* v_reuseFailAlloc_2255_; 
v_reuseFailAlloc_2255_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2255_, 0, v___x_2240_);
lean_ctor_set(v_reuseFailAlloc_2255_, 1, v_k_2028_);
lean_ctor_set(v_reuseFailAlloc_2255_, 2, v_v_2029_);
lean_ctor_set(v_reuseFailAlloc_2255_, 3, v_r_2182_);
lean_ctor_set(v_reuseFailAlloc_2255_, 4, v_r_2031_);
v___x_2242_ = v_reuseFailAlloc_2255_;
goto v_reusejp_2241_;
}
v_reusejp_2241_:
{
lean_object* v___x_2244_; uint8_t v_isShared_2245_; uint8_t v_isSharedCheck_2249_; 
v_isSharedCheck_2249_ = !lean_is_exclusive(v_r_2031_);
if (v_isSharedCheck_2249_ == 0)
{
lean_object* v_unused_2250_; lean_object* v_unused_2251_; lean_object* v_unused_2252_; lean_object* v_unused_2253_; lean_object* v_unused_2254_; 
v_unused_2250_ = lean_ctor_get(v_r_2031_, 4);
lean_dec(v_unused_2250_);
v_unused_2251_ = lean_ctor_get(v_r_2031_, 3);
lean_dec(v_unused_2251_);
v_unused_2252_ = lean_ctor_get(v_r_2031_, 2);
lean_dec(v_unused_2252_);
v_unused_2253_ = lean_ctor_get(v_r_2031_, 1);
lean_dec(v_unused_2253_);
v_unused_2254_ = lean_ctor_get(v_r_2031_, 0);
lean_dec(v_unused_2254_);
v___x_2244_ = v_r_2031_;
v_isShared_2245_ = v_isSharedCheck_2249_;
goto v_resetjp_2243_;
}
else
{
lean_dec(v_r_2031_);
v___x_2244_ = lean_box(0);
v_isShared_2245_ = v_isSharedCheck_2249_;
goto v_resetjp_2243_;
}
v_resetjp_2243_:
{
lean_object* v___x_2247_; 
if (v_isShared_2245_ == 0)
{
lean_ctor_set(v___x_2244_, 4, v___x_2242_);
lean_ctor_set(v___x_2244_, 3, v_l_2181_);
lean_ctor_set(v___x_2244_, 2, v_v_2180_);
lean_ctor_set(v___x_2244_, 1, v_k_2179_);
lean_ctor_set(v___x_2244_, 0, v___x_2238_);
v___x_2247_ = v___x_2244_;
goto v_reusejp_2246_;
}
else
{
lean_object* v_reuseFailAlloc_2248_; 
v_reuseFailAlloc_2248_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2248_, 0, v___x_2238_);
lean_ctor_set(v_reuseFailAlloc_2248_, 1, v_k_2179_);
lean_ctor_set(v_reuseFailAlloc_2248_, 2, v_v_2180_);
lean_ctor_set(v_reuseFailAlloc_2248_, 3, v_l_2181_);
lean_ctor_set(v_reuseFailAlloc_2248_, 4, v___x_2242_);
v___x_2247_ = v_reuseFailAlloc_2248_;
goto v_reusejp_2246_;
}
v_reusejp_2246_:
{
return v___x_2247_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2262_; 
v_l_2262_ = lean_ctor_get(v_impl_2175_, 3);
if (lean_obj_tag(v_l_2262_) == 0)
{
lean_object* v_r_2263_; lean_object* v_k_2264_; lean_object* v_v_2265_; lean_object* v___x_2267_; uint8_t v_isShared_2268_; uint8_t v_isSharedCheck_2276_; 
lean_inc_ref(v_l_2262_);
v_r_2263_ = lean_ctor_get(v_impl_2175_, 4);
v_k_2264_ = lean_ctor_get(v_impl_2175_, 1);
v_v_2265_ = lean_ctor_get(v_impl_2175_, 2);
v_isSharedCheck_2276_ = !lean_is_exclusive(v_impl_2175_);
if (v_isSharedCheck_2276_ == 0)
{
lean_object* v_unused_2277_; lean_object* v_unused_2278_; 
v_unused_2277_ = lean_ctor_get(v_impl_2175_, 3);
lean_dec(v_unused_2277_);
v_unused_2278_ = lean_ctor_get(v_impl_2175_, 0);
lean_dec(v_unused_2278_);
v___x_2267_ = v_impl_2175_;
v_isShared_2268_ = v_isSharedCheck_2276_;
goto v_resetjp_2266_;
}
else
{
lean_inc(v_r_2263_);
lean_inc(v_v_2265_);
lean_inc(v_k_2264_);
lean_dec(v_impl_2175_);
v___x_2267_ = lean_box(0);
v_isShared_2268_ = v_isSharedCheck_2276_;
goto v_resetjp_2266_;
}
v_resetjp_2266_:
{
lean_object* v___x_2269_; lean_object* v___x_2271_; 
v___x_2269_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2263_);
if (v_isShared_2268_ == 0)
{
lean_ctor_set(v___x_2267_, 3, v_r_2263_);
lean_ctor_set(v___x_2267_, 2, v_v_2029_);
lean_ctor_set(v___x_2267_, 1, v_k_2028_);
lean_ctor_set(v___x_2267_, 0, v___x_2176_);
v___x_2271_ = v___x_2267_;
goto v_reusejp_2270_;
}
else
{
lean_object* v_reuseFailAlloc_2275_; 
v_reuseFailAlloc_2275_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2275_, 0, v___x_2176_);
lean_ctor_set(v_reuseFailAlloc_2275_, 1, v_k_2028_);
lean_ctor_set(v_reuseFailAlloc_2275_, 2, v_v_2029_);
lean_ctor_set(v_reuseFailAlloc_2275_, 3, v_r_2263_);
lean_ctor_set(v_reuseFailAlloc_2275_, 4, v_r_2263_);
v___x_2271_ = v_reuseFailAlloc_2275_;
goto v_reusejp_2270_;
}
v_reusejp_2270_:
{
lean_object* v___x_2273_; 
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 4, v___x_2271_);
lean_ctor_set(v___x_2033_, 3, v_l_2262_);
lean_ctor_set(v___x_2033_, 2, v_v_2265_);
lean_ctor_set(v___x_2033_, 1, v_k_2264_);
lean_ctor_set(v___x_2033_, 0, v___x_2269_);
v___x_2273_ = v___x_2033_;
goto v_reusejp_2272_;
}
else
{
lean_object* v_reuseFailAlloc_2274_; 
v_reuseFailAlloc_2274_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2274_, 0, v___x_2269_);
lean_ctor_set(v_reuseFailAlloc_2274_, 1, v_k_2264_);
lean_ctor_set(v_reuseFailAlloc_2274_, 2, v_v_2265_);
lean_ctor_set(v_reuseFailAlloc_2274_, 3, v_l_2262_);
lean_ctor_set(v_reuseFailAlloc_2274_, 4, v___x_2271_);
v___x_2273_ = v_reuseFailAlloc_2274_;
goto v_reusejp_2272_;
}
v_reusejp_2272_:
{
return v___x_2273_;
}
}
}
}
else
{
lean_object* v_r_2279_; 
v_r_2279_ = lean_ctor_get(v_impl_2175_, 4);
lean_inc(v_r_2279_);
if (lean_obj_tag(v_r_2279_) == 0)
{
lean_object* v_k_2280_; lean_object* v_v_2281_; lean_object* v___x_2283_; uint8_t v_isShared_2284_; uint8_t v_isSharedCheck_2304_; 
lean_inc(v_l_2262_);
v_k_2280_ = lean_ctor_get(v_impl_2175_, 1);
v_v_2281_ = lean_ctor_get(v_impl_2175_, 2);
v_isSharedCheck_2304_ = !lean_is_exclusive(v_impl_2175_);
if (v_isSharedCheck_2304_ == 0)
{
lean_object* v_unused_2305_; lean_object* v_unused_2306_; lean_object* v_unused_2307_; 
v_unused_2305_ = lean_ctor_get(v_impl_2175_, 4);
lean_dec(v_unused_2305_);
v_unused_2306_ = lean_ctor_get(v_impl_2175_, 3);
lean_dec(v_unused_2306_);
v_unused_2307_ = lean_ctor_get(v_impl_2175_, 0);
lean_dec(v_unused_2307_);
v___x_2283_ = v_impl_2175_;
v_isShared_2284_ = v_isSharedCheck_2304_;
goto v_resetjp_2282_;
}
else
{
lean_inc(v_v_2281_);
lean_inc(v_k_2280_);
lean_dec(v_impl_2175_);
v___x_2283_ = lean_box(0);
v_isShared_2284_ = v_isSharedCheck_2304_;
goto v_resetjp_2282_;
}
v_resetjp_2282_:
{
lean_object* v_k_2285_; lean_object* v_v_2286_; lean_object* v___x_2288_; uint8_t v_isShared_2289_; uint8_t v_isSharedCheck_2300_; 
v_k_2285_ = lean_ctor_get(v_r_2279_, 1);
v_v_2286_ = lean_ctor_get(v_r_2279_, 2);
v_isSharedCheck_2300_ = !lean_is_exclusive(v_r_2279_);
if (v_isSharedCheck_2300_ == 0)
{
lean_object* v_unused_2301_; lean_object* v_unused_2302_; lean_object* v_unused_2303_; 
v_unused_2301_ = lean_ctor_get(v_r_2279_, 4);
lean_dec(v_unused_2301_);
v_unused_2302_ = lean_ctor_get(v_r_2279_, 3);
lean_dec(v_unused_2302_);
v_unused_2303_ = lean_ctor_get(v_r_2279_, 0);
lean_dec(v_unused_2303_);
v___x_2288_ = v_r_2279_;
v_isShared_2289_ = v_isSharedCheck_2300_;
goto v_resetjp_2287_;
}
else
{
lean_inc(v_v_2286_);
lean_inc(v_k_2285_);
lean_dec(v_r_2279_);
v___x_2288_ = lean_box(0);
v_isShared_2289_ = v_isSharedCheck_2300_;
goto v_resetjp_2287_;
}
v_resetjp_2287_:
{
lean_object* v___x_2290_; lean_object* v___x_2292_; 
v___x_2290_ = lean_unsigned_to_nat(3u);
if (v_isShared_2289_ == 0)
{
lean_ctor_set(v___x_2288_, 4, v_l_2262_);
lean_ctor_set(v___x_2288_, 3, v_l_2262_);
lean_ctor_set(v___x_2288_, 2, v_v_2281_);
lean_ctor_set(v___x_2288_, 1, v_k_2280_);
lean_ctor_set(v___x_2288_, 0, v___x_2176_);
v___x_2292_ = v___x_2288_;
goto v_reusejp_2291_;
}
else
{
lean_object* v_reuseFailAlloc_2299_; 
v_reuseFailAlloc_2299_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2299_, 0, v___x_2176_);
lean_ctor_set(v_reuseFailAlloc_2299_, 1, v_k_2280_);
lean_ctor_set(v_reuseFailAlloc_2299_, 2, v_v_2281_);
lean_ctor_set(v_reuseFailAlloc_2299_, 3, v_l_2262_);
lean_ctor_set(v_reuseFailAlloc_2299_, 4, v_l_2262_);
v___x_2292_ = v_reuseFailAlloc_2299_;
goto v_reusejp_2291_;
}
v_reusejp_2291_:
{
lean_object* v___x_2294_; 
if (v_isShared_2284_ == 0)
{
lean_ctor_set(v___x_2283_, 4, v_l_2262_);
lean_ctor_set(v___x_2283_, 2, v_v_2029_);
lean_ctor_set(v___x_2283_, 1, v_k_2028_);
lean_ctor_set(v___x_2283_, 0, v___x_2176_);
v___x_2294_ = v___x_2283_;
goto v_reusejp_2293_;
}
else
{
lean_object* v_reuseFailAlloc_2298_; 
v_reuseFailAlloc_2298_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2298_, 0, v___x_2176_);
lean_ctor_set(v_reuseFailAlloc_2298_, 1, v_k_2028_);
lean_ctor_set(v_reuseFailAlloc_2298_, 2, v_v_2029_);
lean_ctor_set(v_reuseFailAlloc_2298_, 3, v_l_2262_);
lean_ctor_set(v_reuseFailAlloc_2298_, 4, v_l_2262_);
v___x_2294_ = v_reuseFailAlloc_2298_;
goto v_reusejp_2293_;
}
v_reusejp_2293_:
{
lean_object* v___x_2296_; 
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 4, v___x_2294_);
lean_ctor_set(v___x_2033_, 3, v___x_2292_);
lean_ctor_set(v___x_2033_, 2, v_v_2286_);
lean_ctor_set(v___x_2033_, 1, v_k_2285_);
lean_ctor_set(v___x_2033_, 0, v___x_2290_);
v___x_2296_ = v___x_2033_;
goto v_reusejp_2295_;
}
else
{
lean_object* v_reuseFailAlloc_2297_; 
v_reuseFailAlloc_2297_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2297_, 0, v___x_2290_);
lean_ctor_set(v_reuseFailAlloc_2297_, 1, v_k_2285_);
lean_ctor_set(v_reuseFailAlloc_2297_, 2, v_v_2286_);
lean_ctor_set(v_reuseFailAlloc_2297_, 3, v___x_2292_);
lean_ctor_set(v_reuseFailAlloc_2297_, 4, v___x_2294_);
v___x_2296_ = v_reuseFailAlloc_2297_;
goto v_reusejp_2295_;
}
v_reusejp_2295_:
{
return v___x_2296_;
}
}
}
}
}
}
else
{
lean_object* v___x_2308_; lean_object* v___x_2310_; 
v___x_2308_ = lean_unsigned_to_nat(2u);
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 4, v_r_2279_);
lean_ctor_set(v___x_2033_, 3, v_impl_2175_);
lean_ctor_set(v___x_2033_, 0, v___x_2308_);
v___x_2310_ = v___x_2033_;
goto v_reusejp_2309_;
}
else
{
lean_object* v_reuseFailAlloc_2311_; 
v_reuseFailAlloc_2311_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2311_, 0, v___x_2308_);
lean_ctor_set(v_reuseFailAlloc_2311_, 1, v_k_2028_);
lean_ctor_set(v_reuseFailAlloc_2311_, 2, v_v_2029_);
lean_ctor_set(v_reuseFailAlloc_2311_, 3, v_impl_2175_);
lean_ctor_set(v_reuseFailAlloc_2311_, 4, v_r_2279_);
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
}
else
{
lean_object* v___x_2313_; lean_object* v___x_2314_; 
v___x_2313_ = lean_unsigned_to_nat(1u);
v___x_2314_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2314_, 0, v___x_2313_);
lean_ctor_set(v___x_2314_, 1, v_k_2024_);
lean_ctor_set(v___x_2314_, 2, v_v_2025_);
lean_ctor_set(v___x_2314_, 3, v_t_2026_);
lean_ctor_set(v___x_2314_, 4, v_t_2026_);
return v___x_2314_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(lean_object* v_k_2315_, lean_object* v_t_2316_){
_start:
{
if (lean_obj_tag(v_t_2316_) == 0)
{
lean_object* v_k_2317_; lean_object* v_l_2318_; lean_object* v_r_2319_; uint8_t v___x_2320_; 
v_k_2317_ = lean_ctor_get(v_t_2316_, 1);
v_l_2318_ = lean_ctor_get(v_t_2316_, 3);
v_r_2319_ = lean_ctor_get(v_t_2316_, 4);
v___x_2320_ = lean_nat_dec_lt(v_k_2315_, v_k_2317_);
if (v___x_2320_ == 0)
{
uint8_t v___x_2321_; 
v___x_2321_ = lean_nat_dec_eq(v_k_2315_, v_k_2317_);
if (v___x_2321_ == 0)
{
v_t_2316_ = v_r_2319_;
goto _start;
}
else
{
return v___x_2321_;
}
}
else
{
v_t_2316_ = v_l_2318_;
goto _start;
}
}
else
{
uint8_t v___x_2324_; 
v___x_2324_ = 0;
return v___x_2324_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg___boxed(lean_object* v_k_2325_, lean_object* v_t_2326_){
_start:
{
uint8_t v_res_2327_; lean_object* v_r_2328_; 
v_res_2327_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_k_2325_, v_t_2326_);
lean_dec(v_t_2326_);
lean_dec(v_k_2325_);
v_r_2328_ = lean_box(v_res_2327_);
return v_r_2328_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkIndexSet(lean_object* v_idx_2329_){
_start:
{
lean_object* v___x_2330_; uint8_t v___x_2331_; 
v___x_2330_ = lean_box(1);
v___x_2331_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_idx_2329_, v___x_2330_);
if (v___x_2331_ == 0)
{
lean_object* v___x_2332_; lean_object* v___x_2333_; 
v___x_2332_ = lean_box(0);
v___x_2333_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_idx_2329_, v___x_2332_, v___x_2330_);
return v___x_2333_;
}
else
{
lean_dec(v_idx_2329_);
return v___x_2330_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0(lean_object* v_00_u03b2_2334_, lean_object* v_k_2335_, lean_object* v_t_2336_){
_start:
{
uint8_t v___x_2337_; 
v___x_2337_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_k_2335_, v_t_2336_);
return v___x_2337_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___boxed(lean_object* v_00_u03b2_2338_, lean_object* v_k_2339_, lean_object* v_t_2340_){
_start:
{
uint8_t v_res_2341_; lean_object* v_r_2342_; 
v_res_2341_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0(v_00_u03b2_2338_, v_k_2339_, v_t_2340_);
lean_dec(v_t_2340_);
lean_dec(v_k_2339_);
v_r_2342_ = lean_box(v_res_2341_);
return v_r_2342_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1(lean_object* v_00_u03b2_2343_, lean_object* v_k_2344_, lean_object* v_v_2345_, lean_object* v_t_2346_, lean_object* v_hl_2347_){
_start:
{
lean_object* v___x_2348_; 
v___x_2348_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_k_2344_, v_v_2345_, v_t_2346_);
return v___x_2348_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorIdx___impl(lean_object* v_x_2349_){
_start:
{
lean_object* v___x_2350_; 
v___x_2350_ = lean_obj_tag_nat(v_x_2349_);
return v___x_2350_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorIdx___impl___boxed(lean_object* v_x_2351_){
_start:
{
lean_object* v_res_2352_; 
v_res_2352_ = l_Lean_IR_LocalContextEntry_ctorIdx___impl(v_x_2351_);
lean_dec_ref(v_x_2351_);
return v_res_2352_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim___redArg(lean_object* v_t_2353_, lean_object* v_k_2354_){
_start:
{
if (lean_obj_tag(v_t_2353_) == 0)
{
lean_object* v_a_2355_; lean_object* v___x_2356_; 
v_a_2355_ = lean_ctor_get(v_t_2353_, 0);
lean_inc(v_a_2355_);
lean_dec_ref_known(v_t_2353_, 1);
v___x_2356_ = lean_apply_1(v_k_2354_, v_a_2355_);
return v___x_2356_;
}
else
{
lean_object* v_a_2357_; lean_object* v_a_2358_; lean_object* v___x_2359_; 
v_a_2357_ = lean_ctor_get(v_t_2353_, 0);
lean_inc(v_a_2357_);
v_a_2358_ = lean_ctor_get(v_t_2353_, 1);
lean_inc_ref(v_a_2358_);
lean_dec_ref_known(v_t_2353_, 2);
v___x_2359_ = lean_apply_2(v_k_2354_, v_a_2357_, v_a_2358_);
return v___x_2359_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim(lean_object* v_motive_2360_, lean_object* v_ctorIdx_2361_, lean_object* v_t_2362_, lean_object* v_h_2363_, lean_object* v_k_2364_){
_start:
{
lean_object* v___x_2365_; 
v___x_2365_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2362_, v_k_2364_);
return v___x_2365_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim___boxed(lean_object* v_motive_2366_, lean_object* v_ctorIdx_2367_, lean_object* v_t_2368_, lean_object* v_h_2369_, lean_object* v_k_2370_){
_start:
{
lean_object* v_res_2371_; 
v_res_2371_ = l_Lean_IR_LocalContextEntry_ctorElim(v_motive_2366_, v_ctorIdx_2367_, v_t_2368_, v_h_2369_, v_k_2370_);
lean_dec(v_ctorIdx_2367_);
return v_res_2371_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_param_elim___redArg(lean_object* v_t_2372_, lean_object* v_param_2373_){
_start:
{
lean_object* v___x_2374_; 
v___x_2374_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2372_, v_param_2373_);
return v___x_2374_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_param_elim(lean_object* v_motive_2375_, lean_object* v_t_2376_, lean_object* v_h_2377_, lean_object* v_param_2378_){
_start:
{
lean_object* v___x_2379_; 
v___x_2379_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2376_, v_param_2378_);
return v___x_2379_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_localVar_elim___redArg(lean_object* v_t_2380_, lean_object* v_localVar_2381_){
_start:
{
lean_object* v___x_2382_; 
v___x_2382_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2380_, v_localVar_2381_);
return v___x_2382_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_localVar_elim(lean_object* v_motive_2383_, lean_object* v_t_2384_, lean_object* v_h_2385_, lean_object* v_localVar_2386_){
_start:
{
lean_object* v___x_2387_; 
v___x_2387_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2384_, v_localVar_2386_);
return v___x_2387_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addLocal(lean_object* v_ctx_2388_, lean_object* v_x_2389_, lean_object* v_t_2390_, lean_object* v_v_2391_){
_start:
{
lean_object* v_vars_2392_; lean_object* v_jps_2393_; lean_object* v___x_2395_; uint8_t v_isShared_2396_; uint8_t v_isSharedCheck_2402_; 
v_vars_2392_ = lean_ctor_get(v_ctx_2388_, 0);
v_jps_2393_ = lean_ctor_get(v_ctx_2388_, 1);
v_isSharedCheck_2402_ = !lean_is_exclusive(v_ctx_2388_);
if (v_isSharedCheck_2402_ == 0)
{
v___x_2395_ = v_ctx_2388_;
v_isShared_2396_ = v_isSharedCheck_2402_;
goto v_resetjp_2394_;
}
else
{
lean_inc(v_jps_2393_);
lean_inc(v_vars_2392_);
lean_dec(v_ctx_2388_);
v___x_2395_ = lean_box(0);
v_isShared_2396_ = v_isSharedCheck_2402_;
goto v_resetjp_2394_;
}
v_resetjp_2394_:
{
lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2400_; 
v___x_2397_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2397_, 0, v_t_2390_);
lean_ctor_set(v___x_2397_, 1, v_v_2391_);
v___x_2398_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_x_2389_, v___x_2397_, v_vars_2392_);
if (v_isShared_2396_ == 0)
{
lean_ctor_set(v___x_2395_, 0, v___x_2398_);
v___x_2400_ = v___x_2395_;
goto v_reusejp_2399_;
}
else
{
lean_object* v_reuseFailAlloc_2401_; 
v_reuseFailAlloc_2401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2401_, 0, v___x_2398_);
lean_ctor_set(v_reuseFailAlloc_2401_, 1, v_jps_2393_);
v___x_2400_ = v_reuseFailAlloc_2401_;
goto v_reusejp_2399_;
}
v_reusejp_2399_:
{
return v___x_2400_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addJP(lean_object* v_ctx_2403_, lean_object* v_j_2404_, lean_object* v_xs_2405_, lean_object* v_b_2406_){
_start:
{
lean_object* v_vars_2407_; lean_object* v_jps_2408_; lean_object* v___x_2410_; uint8_t v_isShared_2411_; uint8_t v_isSharedCheck_2417_; 
v_vars_2407_ = lean_ctor_get(v_ctx_2403_, 0);
v_jps_2408_ = lean_ctor_get(v_ctx_2403_, 1);
v_isSharedCheck_2417_ = !lean_is_exclusive(v_ctx_2403_);
if (v_isSharedCheck_2417_ == 0)
{
v___x_2410_ = v_ctx_2403_;
v_isShared_2411_ = v_isSharedCheck_2417_;
goto v_resetjp_2409_;
}
else
{
lean_inc(v_jps_2408_);
lean_inc(v_vars_2407_);
lean_dec(v_ctx_2403_);
v___x_2410_ = lean_box(0);
v_isShared_2411_ = v_isSharedCheck_2417_;
goto v_resetjp_2409_;
}
v_resetjp_2409_:
{
lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2415_; 
v___x_2412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2412_, 0, v_xs_2405_);
lean_ctor_set(v___x_2412_, 1, v_b_2406_);
v___x_2413_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_j_2404_, v___x_2412_, v_jps_2408_);
if (v_isShared_2411_ == 0)
{
lean_ctor_set(v___x_2410_, 1, v___x_2413_);
v___x_2415_ = v___x_2410_;
goto v_reusejp_2414_;
}
else
{
lean_object* v_reuseFailAlloc_2416_; 
v_reuseFailAlloc_2416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2416_, 0, v_vars_2407_);
lean_ctor_set(v_reuseFailAlloc_2416_, 1, v___x_2413_);
v___x_2415_ = v_reuseFailAlloc_2416_;
goto v_reusejp_2414_;
}
v_reusejp_2414_:
{
return v___x_2415_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParam(lean_object* v_ctx_2418_, lean_object* v_p_2419_){
_start:
{
lean_object* v_vars_2420_; lean_object* v_jps_2421_; lean_object* v___x_2423_; uint8_t v_isShared_2424_; uint8_t v_isSharedCheck_2432_; 
v_vars_2420_ = lean_ctor_get(v_ctx_2418_, 0);
v_jps_2421_ = lean_ctor_get(v_ctx_2418_, 1);
v_isSharedCheck_2432_ = !lean_is_exclusive(v_ctx_2418_);
if (v_isSharedCheck_2432_ == 0)
{
v___x_2423_ = v_ctx_2418_;
v_isShared_2424_ = v_isSharedCheck_2432_;
goto v_resetjp_2422_;
}
else
{
lean_inc(v_jps_2421_);
lean_inc(v_vars_2420_);
lean_dec(v_ctx_2418_);
v___x_2423_ = lean_box(0);
v_isShared_2424_ = v_isSharedCheck_2432_;
goto v_resetjp_2422_;
}
v_resetjp_2422_:
{
lean_object* v_x_2425_; lean_object* v_ty_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2430_; 
v_x_2425_ = lean_ctor_get(v_p_2419_, 0);
lean_inc(v_x_2425_);
v_ty_2426_ = lean_ctor_get(v_p_2419_, 1);
lean_inc(v_ty_2426_);
lean_dec_ref(v_p_2419_);
v___x_2427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2427_, 0, v_ty_2426_);
v___x_2428_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_x_2425_, v___x_2427_, v_vars_2420_);
if (v_isShared_2424_ == 0)
{
lean_ctor_set(v___x_2423_, 0, v___x_2428_);
v___x_2430_ = v___x_2423_;
goto v_reusejp_2429_;
}
else
{
lean_object* v_reuseFailAlloc_2431_; 
v_reuseFailAlloc_2431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2431_, 0, v___x_2428_);
lean_ctor_set(v_reuseFailAlloc_2431_, 1, v_jps_2421_);
v___x_2430_ = v_reuseFailAlloc_2431_;
goto v_reusejp_2429_;
}
v_reusejp_2429_:
{
return v___x_2430_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(lean_object* v_as_2433_, size_t v_i_2434_, size_t v_stop_2435_, lean_object* v_b_2436_){
_start:
{
uint8_t v___x_2437_; 
v___x_2437_ = lean_usize_dec_eq(v_i_2434_, v_stop_2435_);
if (v___x_2437_ == 0)
{
lean_object* v___x_2438_; lean_object* v___x_2439_; size_t v___x_2440_; size_t v___x_2441_; 
v___x_2438_ = lean_array_uget_borrowed(v_as_2433_, v_i_2434_);
lean_inc(v___x_2438_);
v___x_2439_ = l_Lean_IR_LocalContext_addParam(v_b_2436_, v___x_2438_);
v___x_2440_ = ((size_t)1ULL);
v___x_2441_ = lean_usize_add(v_i_2434_, v___x_2440_);
v_i_2434_ = v___x_2441_;
v_b_2436_ = v___x_2439_;
goto _start;
}
else
{
return v_b_2436_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0___boxed(lean_object* v_as_2443_, lean_object* v_i_2444_, lean_object* v_stop_2445_, lean_object* v_b_2446_){
_start:
{
size_t v_i_boxed_2447_; size_t v_stop_boxed_2448_; lean_object* v_res_2449_; 
v_i_boxed_2447_ = lean_unbox_usize(v_i_2444_);
lean_dec(v_i_2444_);
v_stop_boxed_2448_ = lean_unbox_usize(v_stop_2445_);
lean_dec(v_stop_2445_);
v_res_2449_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(v_as_2443_, v_i_boxed_2447_, v_stop_boxed_2448_, v_b_2446_);
lean_dec_ref(v_as_2443_);
return v_res_2449_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParams(lean_object* v_ctx_2450_, lean_object* v_ps_2451_){
_start:
{
lean_object* v___x_2452_; lean_object* v___x_2453_; uint8_t v___x_2454_; 
v___x_2452_ = lean_unsigned_to_nat(0u);
v___x_2453_ = lean_array_get_size(v_ps_2451_);
v___x_2454_ = lean_nat_dec_lt(v___x_2452_, v___x_2453_);
if (v___x_2454_ == 0)
{
return v_ctx_2450_;
}
else
{
size_t v___x_2455_; size_t v___x_2456_; lean_object* v___x_2457_; 
v___x_2455_ = ((size_t)0ULL);
v___x_2456_ = lean_usize_of_nat(v___x_2453_);
v___x_2457_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(v_ps_2451_, v___x_2455_, v___x_2456_, v_ctx_2450_);
return v___x_2457_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParams___boxed(lean_object* v_ctx_2458_, lean_object* v_ps_2459_){
_start:
{
lean_object* v_res_2460_; 
v_res_2460_ = l_Lean_IR_LocalContext_addParams(v_ctx_2458_, v_ps_2459_);
lean_dec_ref(v_ps_2459_);
return v_res_2460_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isJP(lean_object* v_ctx_2461_, lean_object* v_j_2462_){
_start:
{
lean_object* v_jps_2463_; uint8_t v___x_2464_; 
v_jps_2463_ = lean_ctor_get(v_ctx_2461_, 1);
v___x_2464_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_j_2462_, v_jps_2463_);
return v___x_2464_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isJP___boxed(lean_object* v_ctx_2465_, lean_object* v_j_2466_){
_start:
{
uint8_t v_res_2467_; lean_object* v_r_2468_; 
v_res_2467_ = l_Lean_IR_LocalContext_isJP(v_ctx_2465_, v_j_2466_);
lean_dec(v_j_2466_);
lean_dec_ref(v_ctx_2465_);
v_r_2468_ = lean_box(v_res_2467_);
return v_r_2468_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(lean_object* v_t_2469_, lean_object* v_k_2470_){
_start:
{
if (lean_obj_tag(v_t_2469_) == 0)
{
lean_object* v_k_2471_; lean_object* v_v_2472_; lean_object* v_l_2473_; lean_object* v_r_2474_; uint8_t v___x_2475_; 
v_k_2471_ = lean_ctor_get(v_t_2469_, 1);
v_v_2472_ = lean_ctor_get(v_t_2469_, 2);
v_l_2473_ = lean_ctor_get(v_t_2469_, 3);
v_r_2474_ = lean_ctor_get(v_t_2469_, 4);
v___x_2475_ = lean_nat_dec_lt(v_k_2470_, v_k_2471_);
if (v___x_2475_ == 0)
{
uint8_t v___x_2476_; 
v___x_2476_ = lean_nat_dec_eq(v_k_2470_, v_k_2471_);
if (v___x_2476_ == 0)
{
v_t_2469_ = v_r_2474_;
goto _start;
}
else
{
lean_object* v___x_2478_; 
lean_inc(v_v_2472_);
v___x_2478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2478_, 0, v_v_2472_);
return v___x_2478_;
}
}
else
{
v_t_2469_ = v_l_2473_;
goto _start;
}
}
else
{
lean_object* v___x_2480_; 
v___x_2480_ = lean_box(0);
return v___x_2480_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg___boxed(lean_object* v_t_2481_, lean_object* v_k_2482_){
_start:
{
lean_object* v_res_2483_; 
v_res_2483_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_t_2481_, v_k_2482_);
lean_dec(v_k_2482_);
lean_dec(v_t_2481_);
return v_res_2483_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPBody(lean_object* v_ctx_2484_, lean_object* v_j_2485_){
_start:
{
lean_object* v_jps_2486_; lean_object* v___x_2487_; 
v_jps_2486_ = lean_ctor_get(v_ctx_2484_, 1);
v___x_2487_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_jps_2486_, v_j_2485_);
if (lean_obj_tag(v___x_2487_) == 0)
{
lean_object* v___x_2488_; 
v___x_2488_ = lean_box(0);
return v___x_2488_;
}
else
{
lean_object* v_val_2489_; lean_object* v___x_2491_; uint8_t v_isShared_2492_; uint8_t v_isSharedCheck_2497_; 
v_val_2489_ = lean_ctor_get(v___x_2487_, 0);
v_isSharedCheck_2497_ = !lean_is_exclusive(v___x_2487_);
if (v_isSharedCheck_2497_ == 0)
{
v___x_2491_ = v___x_2487_;
v_isShared_2492_ = v_isSharedCheck_2497_;
goto v_resetjp_2490_;
}
else
{
lean_inc(v_val_2489_);
lean_dec(v___x_2487_);
v___x_2491_ = lean_box(0);
v_isShared_2492_ = v_isSharedCheck_2497_;
goto v_resetjp_2490_;
}
v_resetjp_2490_:
{
lean_object* v_snd_2493_; lean_object* v___x_2495_; 
v_snd_2493_ = lean_ctor_get(v_val_2489_, 1);
lean_inc(v_snd_2493_);
lean_dec(v_val_2489_);
if (v_isShared_2492_ == 0)
{
lean_ctor_set(v___x_2491_, 0, v_snd_2493_);
v___x_2495_ = v___x_2491_;
goto v_reusejp_2494_;
}
else
{
lean_object* v_reuseFailAlloc_2496_; 
v_reuseFailAlloc_2496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2496_, 0, v_snd_2493_);
v___x_2495_ = v_reuseFailAlloc_2496_;
goto v_reusejp_2494_;
}
v_reusejp_2494_:
{
return v___x_2495_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPBody___boxed(lean_object* v_ctx_2498_, lean_object* v_j_2499_){
_start:
{
lean_object* v_res_2500_; 
v_res_2500_ = l_Lean_IR_LocalContext_getJPBody(v_ctx_2498_, v_j_2499_);
lean_dec(v_j_2499_);
lean_dec_ref(v_ctx_2498_);
return v_res_2500_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0(lean_object* v_00_u03b4_2501_, lean_object* v_t_2502_, lean_object* v_k_2503_){
_start:
{
lean_object* v___x_2504_; 
v___x_2504_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_t_2502_, v_k_2503_);
return v___x_2504_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___boxed(lean_object* v_00_u03b4_2505_, lean_object* v_t_2506_, lean_object* v_k_2507_){
_start:
{
lean_object* v_res_2508_; 
v_res_2508_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0(v_00_u03b4_2505_, v_t_2506_, v_k_2507_);
lean_dec(v_k_2507_);
lean_dec(v_t_2506_);
return v_res_2508_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPParams(lean_object* v_ctx_2509_, lean_object* v_j_2510_){
_start:
{
lean_object* v_jps_2511_; lean_object* v___x_2512_; 
v_jps_2511_ = lean_ctor_get(v_ctx_2509_, 1);
v___x_2512_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_jps_2511_, v_j_2510_);
if (lean_obj_tag(v___x_2512_) == 0)
{
lean_object* v___x_2513_; 
v___x_2513_ = lean_box(0);
return v___x_2513_;
}
else
{
lean_object* v_val_2514_; lean_object* v___x_2516_; uint8_t v_isShared_2517_; uint8_t v_isSharedCheck_2522_; 
v_val_2514_ = lean_ctor_get(v___x_2512_, 0);
v_isSharedCheck_2522_ = !lean_is_exclusive(v___x_2512_);
if (v_isSharedCheck_2522_ == 0)
{
v___x_2516_ = v___x_2512_;
v_isShared_2517_ = v_isSharedCheck_2522_;
goto v_resetjp_2515_;
}
else
{
lean_inc(v_val_2514_);
lean_dec(v___x_2512_);
v___x_2516_ = lean_box(0);
v_isShared_2517_ = v_isSharedCheck_2522_;
goto v_resetjp_2515_;
}
v_resetjp_2515_:
{
lean_object* v_fst_2518_; lean_object* v___x_2520_; 
v_fst_2518_ = lean_ctor_get(v_val_2514_, 0);
lean_inc(v_fst_2518_);
lean_dec(v_val_2514_);
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 0, v_fst_2518_);
v___x_2520_ = v___x_2516_;
goto v_reusejp_2519_;
}
else
{
lean_object* v_reuseFailAlloc_2521_; 
v_reuseFailAlloc_2521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2521_, 0, v_fst_2518_);
v___x_2520_ = v_reuseFailAlloc_2521_;
goto v_reusejp_2519_;
}
v_reusejp_2519_:
{
return v___x_2520_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPParams___boxed(lean_object* v_ctx_2523_, lean_object* v_j_2524_){
_start:
{
lean_object* v_res_2525_; 
v_res_2525_ = l_Lean_IR_LocalContext_getJPParams(v_ctx_2523_, v_j_2524_);
lean_dec(v_j_2524_);
lean_dec_ref(v_ctx_2523_);
return v_res_2525_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isParam(lean_object* v_ctx_2526_, lean_object* v_x_2527_){
_start:
{
lean_object* v_vars_2528_; lean_object* v___x_2529_; 
v_vars_2528_ = lean_ctor_get(v_ctx_2526_, 0);
v___x_2529_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_2528_, v_x_2527_);
if (lean_obj_tag(v___x_2529_) == 1)
{
lean_object* v_val_2530_; 
v_val_2530_ = lean_ctor_get(v___x_2529_, 0);
lean_inc(v_val_2530_);
lean_dec_ref_known(v___x_2529_, 1);
if (lean_obj_tag(v_val_2530_) == 0)
{
uint8_t v___x_2531_; 
lean_dec_ref_known(v_val_2530_, 1);
v___x_2531_ = 1;
return v___x_2531_;
}
else
{
uint8_t v___x_2532_; 
lean_dec(v_val_2530_);
v___x_2532_ = 0;
return v___x_2532_;
}
}
else
{
uint8_t v___x_2533_; 
lean_dec(v___x_2529_);
v___x_2533_ = 0;
return v___x_2533_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isParam___boxed(lean_object* v_ctx_2534_, lean_object* v_x_2535_){
_start:
{
uint8_t v_res_2536_; lean_object* v_r_2537_; 
v_res_2536_ = l_Lean_IR_LocalContext_isParam(v_ctx_2534_, v_x_2535_);
lean_dec(v_x_2535_);
lean_dec_ref(v_ctx_2534_);
v_r_2537_ = lean_box(v_res_2536_);
return v_r_2537_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isLocalVar(lean_object* v_ctx_2538_, lean_object* v_x_2539_){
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
if (lean_obj_tag(v_val_2542_) == 1)
{
uint8_t v___x_2543_; 
lean_dec_ref_known(v_val_2542_, 2);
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
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isLocalVar___boxed(lean_object* v_ctx_2546_, lean_object* v_x_2547_){
_start:
{
uint8_t v_res_2548_; lean_object* v_r_2549_; 
v_res_2548_ = l_Lean_IR_LocalContext_isLocalVar(v_ctx_2546_, v_x_2547_);
lean_dec(v_x_2547_);
lean_dec_ref(v_ctx_2546_);
v_r_2549_ = lean_box(v_res_2548_);
return v_r_2549_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(lean_object* v_k_2550_, lean_object* v_t_2551_){
_start:
{
if (lean_obj_tag(v_t_2551_) == 0)
{
lean_object* v_k_2552_; lean_object* v_v_2553_; lean_object* v_l_2554_; lean_object* v_r_2555_; lean_object* v___x_2557_; uint8_t v_isShared_2558_; uint8_t v_isSharedCheck_3210_; 
v_k_2552_ = lean_ctor_get(v_t_2551_, 1);
v_v_2553_ = lean_ctor_get(v_t_2551_, 2);
v_l_2554_ = lean_ctor_get(v_t_2551_, 3);
v_r_2555_ = lean_ctor_get(v_t_2551_, 4);
v_isSharedCheck_3210_ = !lean_is_exclusive(v_t_2551_);
if (v_isSharedCheck_3210_ == 0)
{
lean_object* v_unused_3211_; 
v_unused_3211_ = lean_ctor_get(v_t_2551_, 0);
lean_dec(v_unused_3211_);
v___x_2557_ = v_t_2551_;
v_isShared_2558_ = v_isSharedCheck_3210_;
goto v_resetjp_2556_;
}
else
{
lean_inc(v_r_2555_);
lean_inc(v_l_2554_);
lean_inc(v_v_2553_);
lean_inc(v_k_2552_);
lean_dec(v_t_2551_);
v___x_2557_ = lean_box(0);
v_isShared_2558_ = v_isSharedCheck_3210_;
goto v_resetjp_2556_;
}
v_resetjp_2556_:
{
uint8_t v___x_2559_; 
v___x_2559_ = lean_nat_dec_lt(v_k_2550_, v_k_2552_);
if (v___x_2559_ == 0)
{
uint8_t v___x_2560_; 
v___x_2560_ = lean_nat_dec_eq(v_k_2550_, v_k_2552_);
if (v___x_2560_ == 0)
{
lean_object* v_impl_2561_; lean_object* v___x_2562_; 
v_impl_2561_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_2550_, v_r_2555_);
v___x_2562_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_2561_) == 0)
{
if (lean_obj_tag(v_l_2554_) == 0)
{
lean_object* v_size_2563_; lean_object* v_size_2564_; lean_object* v_k_2565_; lean_object* v_v_2566_; lean_object* v_l_2567_; lean_object* v_r_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; uint8_t v___x_2571_; 
v_size_2563_ = lean_ctor_get(v_impl_2561_, 0);
v_size_2564_ = lean_ctor_get(v_l_2554_, 0);
v_k_2565_ = lean_ctor_get(v_l_2554_, 1);
v_v_2566_ = lean_ctor_get(v_l_2554_, 2);
v_l_2567_ = lean_ctor_get(v_l_2554_, 3);
v_r_2568_ = lean_ctor_get(v_l_2554_, 4);
lean_inc(v_r_2568_);
v___x_2569_ = lean_unsigned_to_nat(3u);
v___x_2570_ = lean_nat_mul(v___x_2569_, v_size_2563_);
v___x_2571_ = lean_nat_dec_lt(v___x_2570_, v_size_2564_);
lean_dec(v___x_2570_);
if (v___x_2571_ == 0)
{
lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2575_; 
lean_dec(v_r_2568_);
v___x_2572_ = lean_nat_add(v___x_2562_, v_size_2564_);
v___x_2573_ = lean_nat_add(v___x_2572_, v_size_2563_);
lean_dec(v___x_2572_);
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 4, v_impl_2561_);
lean_ctor_set(v___x_2557_, 0, v___x_2573_);
v___x_2575_ = v___x_2557_;
goto v_reusejp_2574_;
}
else
{
lean_object* v_reuseFailAlloc_2576_; 
v_reuseFailAlloc_2576_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2576_, 0, v___x_2573_);
lean_ctor_set(v_reuseFailAlloc_2576_, 1, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_2576_, 2, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_2576_, 3, v_l_2554_);
lean_ctor_set(v_reuseFailAlloc_2576_, 4, v_impl_2561_);
v___x_2575_ = v_reuseFailAlloc_2576_;
goto v_reusejp_2574_;
}
v_reusejp_2574_:
{
return v___x_2575_;
}
}
else
{
lean_object* v___x_2578_; uint8_t v_isShared_2579_; uint8_t v_isSharedCheck_2642_; 
lean_inc(v_l_2567_);
lean_inc(v_v_2566_);
lean_inc(v_k_2565_);
lean_inc(v_size_2564_);
v_isSharedCheck_2642_ = !lean_is_exclusive(v_l_2554_);
if (v_isSharedCheck_2642_ == 0)
{
lean_object* v_unused_2643_; lean_object* v_unused_2644_; lean_object* v_unused_2645_; lean_object* v_unused_2646_; lean_object* v_unused_2647_; 
v_unused_2643_ = lean_ctor_get(v_l_2554_, 4);
lean_dec(v_unused_2643_);
v_unused_2644_ = lean_ctor_get(v_l_2554_, 3);
lean_dec(v_unused_2644_);
v_unused_2645_ = lean_ctor_get(v_l_2554_, 2);
lean_dec(v_unused_2645_);
v_unused_2646_ = lean_ctor_get(v_l_2554_, 1);
lean_dec(v_unused_2646_);
v_unused_2647_ = lean_ctor_get(v_l_2554_, 0);
lean_dec(v_unused_2647_);
v___x_2578_ = v_l_2554_;
v_isShared_2579_ = v_isSharedCheck_2642_;
goto v_resetjp_2577_;
}
else
{
lean_dec(v_l_2554_);
v___x_2578_ = lean_box(0);
v_isShared_2579_ = v_isSharedCheck_2642_;
goto v_resetjp_2577_;
}
v_resetjp_2577_:
{
lean_object* v_size_2580_; lean_object* v_size_2581_; lean_object* v_k_2582_; lean_object* v_v_2583_; lean_object* v_l_2584_; lean_object* v_r_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; uint8_t v___x_2588_; 
v_size_2580_ = lean_ctor_get(v_l_2567_, 0);
v_size_2581_ = lean_ctor_get(v_r_2568_, 0);
v_k_2582_ = lean_ctor_get(v_r_2568_, 1);
v_v_2583_ = lean_ctor_get(v_r_2568_, 2);
v_l_2584_ = lean_ctor_get(v_r_2568_, 3);
v_r_2585_ = lean_ctor_get(v_r_2568_, 4);
v___x_2586_ = lean_unsigned_to_nat(2u);
v___x_2587_ = lean_nat_mul(v___x_2586_, v_size_2580_);
v___x_2588_ = lean_nat_dec_lt(v_size_2581_, v___x_2587_);
lean_dec(v___x_2587_);
if (v___x_2588_ == 0)
{
lean_object* v___x_2590_; uint8_t v_isShared_2591_; uint8_t v_isSharedCheck_2617_; 
lean_inc(v_r_2585_);
lean_inc(v_l_2584_);
lean_inc(v_v_2583_);
lean_inc(v_k_2582_);
v_isSharedCheck_2617_ = !lean_is_exclusive(v_r_2568_);
if (v_isSharedCheck_2617_ == 0)
{
lean_object* v_unused_2618_; lean_object* v_unused_2619_; lean_object* v_unused_2620_; lean_object* v_unused_2621_; lean_object* v_unused_2622_; 
v_unused_2618_ = lean_ctor_get(v_r_2568_, 4);
lean_dec(v_unused_2618_);
v_unused_2619_ = lean_ctor_get(v_r_2568_, 3);
lean_dec(v_unused_2619_);
v_unused_2620_ = lean_ctor_get(v_r_2568_, 2);
lean_dec(v_unused_2620_);
v_unused_2621_ = lean_ctor_get(v_r_2568_, 1);
lean_dec(v_unused_2621_);
v_unused_2622_ = lean_ctor_get(v_r_2568_, 0);
lean_dec(v_unused_2622_);
v___x_2590_ = v_r_2568_;
v_isShared_2591_ = v_isSharedCheck_2617_;
goto v_resetjp_2589_;
}
else
{
lean_dec(v_r_2568_);
v___x_2590_ = lean_box(0);
v_isShared_2591_ = v_isSharedCheck_2617_;
goto v_resetjp_2589_;
}
v_resetjp_2589_:
{
lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___y_2595_; lean_object* v___y_2596_; lean_object* v___y_2597_; lean_object* v___x_2605_; lean_object* v___y_2607_; 
v___x_2592_ = lean_nat_add(v___x_2562_, v_size_2564_);
lean_dec(v_size_2564_);
v___x_2593_ = lean_nat_add(v___x_2592_, v_size_2563_);
lean_dec(v___x_2592_);
v___x_2605_ = lean_nat_add(v___x_2562_, v_size_2580_);
if (lean_obj_tag(v_l_2584_) == 0)
{
lean_object* v_size_2615_; 
v_size_2615_ = lean_ctor_get(v_l_2584_, 0);
lean_inc(v_size_2615_);
v___y_2607_ = v_size_2615_;
goto v___jp_2606_;
}
else
{
lean_object* v___x_2616_; 
v___x_2616_ = lean_unsigned_to_nat(0u);
v___y_2607_ = v___x_2616_;
goto v___jp_2606_;
}
v___jp_2594_:
{
lean_object* v___x_2598_; lean_object* v___x_2600_; 
v___x_2598_ = lean_nat_add(v___y_2595_, v___y_2597_);
lean_dec(v___y_2597_);
lean_dec(v___y_2595_);
if (v_isShared_2591_ == 0)
{
lean_ctor_set(v___x_2590_, 4, v_impl_2561_);
lean_ctor_set(v___x_2590_, 3, v_r_2585_);
lean_ctor_set(v___x_2590_, 2, v_v_2553_);
lean_ctor_set(v___x_2590_, 1, v_k_2552_);
lean_ctor_set(v___x_2590_, 0, v___x_2598_);
v___x_2600_ = v___x_2590_;
goto v_reusejp_2599_;
}
else
{
lean_object* v_reuseFailAlloc_2604_; 
v_reuseFailAlloc_2604_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2604_, 0, v___x_2598_);
lean_ctor_set(v_reuseFailAlloc_2604_, 1, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_2604_, 2, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_2604_, 3, v_r_2585_);
lean_ctor_set(v_reuseFailAlloc_2604_, 4, v_impl_2561_);
v___x_2600_ = v_reuseFailAlloc_2604_;
goto v_reusejp_2599_;
}
v_reusejp_2599_:
{
lean_object* v___x_2602_; 
if (v_isShared_2579_ == 0)
{
lean_ctor_set(v___x_2578_, 4, v___x_2600_);
lean_ctor_set(v___x_2578_, 3, v___y_2596_);
lean_ctor_set(v___x_2578_, 2, v_v_2583_);
lean_ctor_set(v___x_2578_, 1, v_k_2582_);
lean_ctor_set(v___x_2578_, 0, v___x_2593_);
v___x_2602_ = v___x_2578_;
goto v_reusejp_2601_;
}
else
{
lean_object* v_reuseFailAlloc_2603_; 
v_reuseFailAlloc_2603_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2603_, 0, v___x_2593_);
lean_ctor_set(v_reuseFailAlloc_2603_, 1, v_k_2582_);
lean_ctor_set(v_reuseFailAlloc_2603_, 2, v_v_2583_);
lean_ctor_set(v_reuseFailAlloc_2603_, 3, v___y_2596_);
lean_ctor_set(v_reuseFailAlloc_2603_, 4, v___x_2600_);
v___x_2602_ = v_reuseFailAlloc_2603_;
goto v_reusejp_2601_;
}
v_reusejp_2601_:
{
return v___x_2602_;
}
}
}
v___jp_2606_:
{
lean_object* v___x_2608_; lean_object* v___x_2610_; 
v___x_2608_ = lean_nat_add(v___x_2605_, v___y_2607_);
lean_dec(v___y_2607_);
lean_dec(v___x_2605_);
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 4, v_l_2584_);
lean_ctor_set(v___x_2557_, 3, v_l_2567_);
lean_ctor_set(v___x_2557_, 2, v_v_2566_);
lean_ctor_set(v___x_2557_, 1, v_k_2565_);
lean_ctor_set(v___x_2557_, 0, v___x_2608_);
v___x_2610_ = v___x_2557_;
goto v_reusejp_2609_;
}
else
{
lean_object* v_reuseFailAlloc_2614_; 
v_reuseFailAlloc_2614_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2614_, 0, v___x_2608_);
lean_ctor_set(v_reuseFailAlloc_2614_, 1, v_k_2565_);
lean_ctor_set(v_reuseFailAlloc_2614_, 2, v_v_2566_);
lean_ctor_set(v_reuseFailAlloc_2614_, 3, v_l_2567_);
lean_ctor_set(v_reuseFailAlloc_2614_, 4, v_l_2584_);
v___x_2610_ = v_reuseFailAlloc_2614_;
goto v_reusejp_2609_;
}
v_reusejp_2609_:
{
lean_object* v___x_2611_; 
v___x_2611_ = lean_nat_add(v___x_2562_, v_size_2563_);
if (lean_obj_tag(v_r_2585_) == 0)
{
lean_object* v_size_2612_; 
v_size_2612_ = lean_ctor_get(v_r_2585_, 0);
lean_inc(v_size_2612_);
v___y_2595_ = v___x_2611_;
v___y_2596_ = v___x_2610_;
v___y_2597_ = v_size_2612_;
goto v___jp_2594_;
}
else
{
lean_object* v___x_2613_; 
v___x_2613_ = lean_unsigned_to_nat(0u);
v___y_2595_ = v___x_2611_;
v___y_2596_ = v___x_2610_;
v___y_2597_ = v___x_2613_;
goto v___jp_2594_;
}
}
}
}
}
else
{
lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2628_; 
lean_del_object(v___x_2557_);
v___x_2623_ = lean_nat_add(v___x_2562_, v_size_2564_);
lean_dec(v_size_2564_);
v___x_2624_ = lean_nat_add(v___x_2623_, v_size_2563_);
lean_dec(v___x_2623_);
v___x_2625_ = lean_nat_add(v___x_2562_, v_size_2563_);
v___x_2626_ = lean_nat_add(v___x_2625_, v_size_2581_);
lean_dec(v___x_2625_);
lean_inc_ref(v_impl_2561_);
if (v_isShared_2579_ == 0)
{
lean_ctor_set(v___x_2578_, 4, v_impl_2561_);
lean_ctor_set(v___x_2578_, 3, v_r_2568_);
lean_ctor_set(v___x_2578_, 2, v_v_2553_);
lean_ctor_set(v___x_2578_, 1, v_k_2552_);
lean_ctor_set(v___x_2578_, 0, v___x_2626_);
v___x_2628_ = v___x_2578_;
goto v_reusejp_2627_;
}
else
{
lean_object* v_reuseFailAlloc_2641_; 
v_reuseFailAlloc_2641_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2641_, 0, v___x_2626_);
lean_ctor_set(v_reuseFailAlloc_2641_, 1, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_2641_, 2, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_2641_, 3, v_r_2568_);
lean_ctor_set(v_reuseFailAlloc_2641_, 4, v_impl_2561_);
v___x_2628_ = v_reuseFailAlloc_2641_;
goto v_reusejp_2627_;
}
v_reusejp_2627_:
{
lean_object* v___x_2630_; uint8_t v_isShared_2631_; uint8_t v_isSharedCheck_2635_; 
v_isSharedCheck_2635_ = !lean_is_exclusive(v_impl_2561_);
if (v_isSharedCheck_2635_ == 0)
{
lean_object* v_unused_2636_; lean_object* v_unused_2637_; lean_object* v_unused_2638_; lean_object* v_unused_2639_; lean_object* v_unused_2640_; 
v_unused_2636_ = lean_ctor_get(v_impl_2561_, 4);
lean_dec(v_unused_2636_);
v_unused_2637_ = lean_ctor_get(v_impl_2561_, 3);
lean_dec(v_unused_2637_);
v_unused_2638_ = lean_ctor_get(v_impl_2561_, 2);
lean_dec(v_unused_2638_);
v_unused_2639_ = lean_ctor_get(v_impl_2561_, 1);
lean_dec(v_unused_2639_);
v_unused_2640_ = lean_ctor_get(v_impl_2561_, 0);
lean_dec(v_unused_2640_);
v___x_2630_ = v_impl_2561_;
v_isShared_2631_ = v_isSharedCheck_2635_;
goto v_resetjp_2629_;
}
else
{
lean_dec(v_impl_2561_);
v___x_2630_ = lean_box(0);
v_isShared_2631_ = v_isSharedCheck_2635_;
goto v_resetjp_2629_;
}
v_resetjp_2629_:
{
lean_object* v___x_2633_; 
if (v_isShared_2631_ == 0)
{
lean_ctor_set(v___x_2630_, 4, v___x_2628_);
lean_ctor_set(v___x_2630_, 3, v_l_2567_);
lean_ctor_set(v___x_2630_, 2, v_v_2566_);
lean_ctor_set(v___x_2630_, 1, v_k_2565_);
lean_ctor_set(v___x_2630_, 0, v___x_2624_);
v___x_2633_ = v___x_2630_;
goto v_reusejp_2632_;
}
else
{
lean_object* v_reuseFailAlloc_2634_; 
v_reuseFailAlloc_2634_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2634_, 0, v___x_2624_);
lean_ctor_set(v_reuseFailAlloc_2634_, 1, v_k_2565_);
lean_ctor_set(v_reuseFailAlloc_2634_, 2, v_v_2566_);
lean_ctor_set(v_reuseFailAlloc_2634_, 3, v_l_2567_);
lean_ctor_set(v_reuseFailAlloc_2634_, 4, v___x_2628_);
v___x_2633_ = v_reuseFailAlloc_2634_;
goto v_reusejp_2632_;
}
v_reusejp_2632_:
{
return v___x_2633_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_2648_; lean_object* v___x_2649_; lean_object* v___x_2651_; 
v_size_2648_ = lean_ctor_get(v_impl_2561_, 0);
v___x_2649_ = lean_nat_add(v___x_2562_, v_size_2648_);
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 4, v_impl_2561_);
lean_ctor_set(v___x_2557_, 0, v___x_2649_);
v___x_2651_ = v___x_2557_;
goto v_reusejp_2650_;
}
else
{
lean_object* v_reuseFailAlloc_2652_; 
v_reuseFailAlloc_2652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2652_, 0, v___x_2649_);
lean_ctor_set(v_reuseFailAlloc_2652_, 1, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_2652_, 2, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_2652_, 3, v_l_2554_);
lean_ctor_set(v_reuseFailAlloc_2652_, 4, v_impl_2561_);
v___x_2651_ = v_reuseFailAlloc_2652_;
goto v_reusejp_2650_;
}
v_reusejp_2650_:
{
return v___x_2651_;
}
}
}
else
{
if (lean_obj_tag(v_l_2554_) == 0)
{
lean_object* v_l_2653_; 
v_l_2653_ = lean_ctor_get(v_l_2554_, 3);
if (lean_obj_tag(v_l_2653_) == 0)
{
lean_object* v_r_2654_; 
lean_inc_ref(v_l_2653_);
v_r_2654_ = lean_ctor_get(v_l_2554_, 4);
lean_inc(v_r_2654_);
if (lean_obj_tag(v_r_2654_) == 0)
{
lean_object* v_size_2655_; lean_object* v_k_2656_; lean_object* v_v_2657_; lean_object* v___x_2659_; uint8_t v_isShared_2660_; uint8_t v_isSharedCheck_2670_; 
v_size_2655_ = lean_ctor_get(v_l_2554_, 0);
v_k_2656_ = lean_ctor_get(v_l_2554_, 1);
v_v_2657_ = lean_ctor_get(v_l_2554_, 2);
v_isSharedCheck_2670_ = !lean_is_exclusive(v_l_2554_);
if (v_isSharedCheck_2670_ == 0)
{
lean_object* v_unused_2671_; lean_object* v_unused_2672_; 
v_unused_2671_ = lean_ctor_get(v_l_2554_, 4);
lean_dec(v_unused_2671_);
v_unused_2672_ = lean_ctor_get(v_l_2554_, 3);
lean_dec(v_unused_2672_);
v___x_2659_ = v_l_2554_;
v_isShared_2660_ = v_isSharedCheck_2670_;
goto v_resetjp_2658_;
}
else
{
lean_inc(v_v_2657_);
lean_inc(v_k_2656_);
lean_inc(v_size_2655_);
lean_dec(v_l_2554_);
v___x_2659_ = lean_box(0);
v_isShared_2660_ = v_isSharedCheck_2670_;
goto v_resetjp_2658_;
}
v_resetjp_2658_:
{
lean_object* v_size_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2665_; 
v_size_2661_ = lean_ctor_get(v_r_2654_, 0);
v___x_2662_ = lean_nat_add(v___x_2562_, v_size_2655_);
lean_dec(v_size_2655_);
v___x_2663_ = lean_nat_add(v___x_2562_, v_size_2661_);
if (v_isShared_2660_ == 0)
{
lean_ctor_set(v___x_2659_, 4, v_impl_2561_);
lean_ctor_set(v___x_2659_, 3, v_r_2654_);
lean_ctor_set(v___x_2659_, 2, v_v_2553_);
lean_ctor_set(v___x_2659_, 1, v_k_2552_);
lean_ctor_set(v___x_2659_, 0, v___x_2663_);
v___x_2665_ = v___x_2659_;
goto v_reusejp_2664_;
}
else
{
lean_object* v_reuseFailAlloc_2669_; 
v_reuseFailAlloc_2669_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2669_, 0, v___x_2663_);
lean_ctor_set(v_reuseFailAlloc_2669_, 1, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_2669_, 2, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_2669_, 3, v_r_2654_);
lean_ctor_set(v_reuseFailAlloc_2669_, 4, v_impl_2561_);
v___x_2665_ = v_reuseFailAlloc_2669_;
goto v_reusejp_2664_;
}
v_reusejp_2664_:
{
lean_object* v___x_2667_; 
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 4, v___x_2665_);
lean_ctor_set(v___x_2557_, 3, v_l_2653_);
lean_ctor_set(v___x_2557_, 2, v_v_2657_);
lean_ctor_set(v___x_2557_, 1, v_k_2656_);
lean_ctor_set(v___x_2557_, 0, v___x_2662_);
v___x_2667_ = v___x_2557_;
goto v_reusejp_2666_;
}
else
{
lean_object* v_reuseFailAlloc_2668_; 
v_reuseFailAlloc_2668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2668_, 0, v___x_2662_);
lean_ctor_set(v_reuseFailAlloc_2668_, 1, v_k_2656_);
lean_ctor_set(v_reuseFailAlloc_2668_, 2, v_v_2657_);
lean_ctor_set(v_reuseFailAlloc_2668_, 3, v_l_2653_);
lean_ctor_set(v_reuseFailAlloc_2668_, 4, v___x_2665_);
v___x_2667_ = v_reuseFailAlloc_2668_;
goto v_reusejp_2666_;
}
v_reusejp_2666_:
{
return v___x_2667_;
}
}
}
}
else
{
lean_object* v_k_2673_; lean_object* v_v_2674_; lean_object* v___x_2676_; uint8_t v_isShared_2677_; uint8_t v_isSharedCheck_2685_; 
v_k_2673_ = lean_ctor_get(v_l_2554_, 1);
v_v_2674_ = lean_ctor_get(v_l_2554_, 2);
v_isSharedCheck_2685_ = !lean_is_exclusive(v_l_2554_);
if (v_isSharedCheck_2685_ == 0)
{
lean_object* v_unused_2686_; lean_object* v_unused_2687_; lean_object* v_unused_2688_; 
v_unused_2686_ = lean_ctor_get(v_l_2554_, 4);
lean_dec(v_unused_2686_);
v_unused_2687_ = lean_ctor_get(v_l_2554_, 3);
lean_dec(v_unused_2687_);
v_unused_2688_ = lean_ctor_get(v_l_2554_, 0);
lean_dec(v_unused_2688_);
v___x_2676_ = v_l_2554_;
v_isShared_2677_ = v_isSharedCheck_2685_;
goto v_resetjp_2675_;
}
else
{
lean_inc(v_v_2674_);
lean_inc(v_k_2673_);
lean_dec(v_l_2554_);
v___x_2676_ = lean_box(0);
v_isShared_2677_ = v_isSharedCheck_2685_;
goto v_resetjp_2675_;
}
v_resetjp_2675_:
{
lean_object* v___x_2678_; lean_object* v___x_2680_; 
v___x_2678_ = lean_unsigned_to_nat(3u);
if (v_isShared_2677_ == 0)
{
lean_ctor_set(v___x_2676_, 3, v_r_2654_);
lean_ctor_set(v___x_2676_, 2, v_v_2553_);
lean_ctor_set(v___x_2676_, 1, v_k_2552_);
lean_ctor_set(v___x_2676_, 0, v___x_2562_);
v___x_2680_ = v___x_2676_;
goto v_reusejp_2679_;
}
else
{
lean_object* v_reuseFailAlloc_2684_; 
v_reuseFailAlloc_2684_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2684_, 0, v___x_2562_);
lean_ctor_set(v_reuseFailAlloc_2684_, 1, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_2684_, 2, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_2684_, 3, v_r_2654_);
lean_ctor_set(v_reuseFailAlloc_2684_, 4, v_r_2654_);
v___x_2680_ = v_reuseFailAlloc_2684_;
goto v_reusejp_2679_;
}
v_reusejp_2679_:
{
lean_object* v___x_2682_; 
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 4, v___x_2680_);
lean_ctor_set(v___x_2557_, 3, v_l_2653_);
lean_ctor_set(v___x_2557_, 2, v_v_2674_);
lean_ctor_set(v___x_2557_, 1, v_k_2673_);
lean_ctor_set(v___x_2557_, 0, v___x_2678_);
v___x_2682_ = v___x_2557_;
goto v_reusejp_2681_;
}
else
{
lean_object* v_reuseFailAlloc_2683_; 
v_reuseFailAlloc_2683_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2683_, 0, v___x_2678_);
lean_ctor_set(v_reuseFailAlloc_2683_, 1, v_k_2673_);
lean_ctor_set(v_reuseFailAlloc_2683_, 2, v_v_2674_);
lean_ctor_set(v_reuseFailAlloc_2683_, 3, v_l_2653_);
lean_ctor_set(v_reuseFailAlloc_2683_, 4, v___x_2680_);
v___x_2682_ = v_reuseFailAlloc_2683_;
goto v_reusejp_2681_;
}
v_reusejp_2681_:
{
return v___x_2682_;
}
}
}
}
}
else
{
lean_object* v_r_2689_; 
v_r_2689_ = lean_ctor_get(v_l_2554_, 4);
lean_inc(v_r_2689_);
if (lean_obj_tag(v_r_2689_) == 0)
{
lean_object* v_k_2690_; lean_object* v_v_2691_; lean_object* v___x_2693_; uint8_t v_isShared_2694_; uint8_t v_isSharedCheck_2714_; 
lean_inc(v_l_2653_);
v_k_2690_ = lean_ctor_get(v_l_2554_, 1);
v_v_2691_ = lean_ctor_get(v_l_2554_, 2);
v_isSharedCheck_2714_ = !lean_is_exclusive(v_l_2554_);
if (v_isSharedCheck_2714_ == 0)
{
lean_object* v_unused_2715_; lean_object* v_unused_2716_; lean_object* v_unused_2717_; 
v_unused_2715_ = lean_ctor_get(v_l_2554_, 4);
lean_dec(v_unused_2715_);
v_unused_2716_ = lean_ctor_get(v_l_2554_, 3);
lean_dec(v_unused_2716_);
v_unused_2717_ = lean_ctor_get(v_l_2554_, 0);
lean_dec(v_unused_2717_);
v___x_2693_ = v_l_2554_;
v_isShared_2694_ = v_isSharedCheck_2714_;
goto v_resetjp_2692_;
}
else
{
lean_inc(v_v_2691_);
lean_inc(v_k_2690_);
lean_dec(v_l_2554_);
v___x_2693_ = lean_box(0);
v_isShared_2694_ = v_isSharedCheck_2714_;
goto v_resetjp_2692_;
}
v_resetjp_2692_:
{
lean_object* v_k_2695_; lean_object* v_v_2696_; lean_object* v___x_2698_; uint8_t v_isShared_2699_; uint8_t v_isSharedCheck_2710_; 
v_k_2695_ = lean_ctor_get(v_r_2689_, 1);
v_v_2696_ = lean_ctor_get(v_r_2689_, 2);
v_isSharedCheck_2710_ = !lean_is_exclusive(v_r_2689_);
if (v_isSharedCheck_2710_ == 0)
{
lean_object* v_unused_2711_; lean_object* v_unused_2712_; lean_object* v_unused_2713_; 
v_unused_2711_ = lean_ctor_get(v_r_2689_, 4);
lean_dec(v_unused_2711_);
v_unused_2712_ = lean_ctor_get(v_r_2689_, 3);
lean_dec(v_unused_2712_);
v_unused_2713_ = lean_ctor_get(v_r_2689_, 0);
lean_dec(v_unused_2713_);
v___x_2698_ = v_r_2689_;
v_isShared_2699_ = v_isSharedCheck_2710_;
goto v_resetjp_2697_;
}
else
{
lean_inc(v_v_2696_);
lean_inc(v_k_2695_);
lean_dec(v_r_2689_);
v___x_2698_ = lean_box(0);
v_isShared_2699_ = v_isSharedCheck_2710_;
goto v_resetjp_2697_;
}
v_resetjp_2697_:
{
lean_object* v___x_2700_; lean_object* v___x_2702_; 
v___x_2700_ = lean_unsigned_to_nat(3u);
if (v_isShared_2699_ == 0)
{
lean_ctor_set(v___x_2698_, 4, v_l_2653_);
lean_ctor_set(v___x_2698_, 3, v_l_2653_);
lean_ctor_set(v___x_2698_, 2, v_v_2691_);
lean_ctor_set(v___x_2698_, 1, v_k_2690_);
lean_ctor_set(v___x_2698_, 0, v___x_2562_);
v___x_2702_ = v___x_2698_;
goto v_reusejp_2701_;
}
else
{
lean_object* v_reuseFailAlloc_2709_; 
v_reuseFailAlloc_2709_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2709_, 0, v___x_2562_);
lean_ctor_set(v_reuseFailAlloc_2709_, 1, v_k_2690_);
lean_ctor_set(v_reuseFailAlloc_2709_, 2, v_v_2691_);
lean_ctor_set(v_reuseFailAlloc_2709_, 3, v_l_2653_);
lean_ctor_set(v_reuseFailAlloc_2709_, 4, v_l_2653_);
v___x_2702_ = v_reuseFailAlloc_2709_;
goto v_reusejp_2701_;
}
v_reusejp_2701_:
{
lean_object* v___x_2704_; 
if (v_isShared_2694_ == 0)
{
lean_ctor_set(v___x_2693_, 4, v_l_2653_);
lean_ctor_set(v___x_2693_, 2, v_v_2553_);
lean_ctor_set(v___x_2693_, 1, v_k_2552_);
lean_ctor_set(v___x_2693_, 0, v___x_2562_);
v___x_2704_ = v___x_2693_;
goto v_reusejp_2703_;
}
else
{
lean_object* v_reuseFailAlloc_2708_; 
v_reuseFailAlloc_2708_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2708_, 0, v___x_2562_);
lean_ctor_set(v_reuseFailAlloc_2708_, 1, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_2708_, 2, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_2708_, 3, v_l_2653_);
lean_ctor_set(v_reuseFailAlloc_2708_, 4, v_l_2653_);
v___x_2704_ = v_reuseFailAlloc_2708_;
goto v_reusejp_2703_;
}
v_reusejp_2703_:
{
lean_object* v___x_2706_; 
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 4, v___x_2704_);
lean_ctor_set(v___x_2557_, 3, v___x_2702_);
lean_ctor_set(v___x_2557_, 2, v_v_2696_);
lean_ctor_set(v___x_2557_, 1, v_k_2695_);
lean_ctor_set(v___x_2557_, 0, v___x_2700_);
v___x_2706_ = v___x_2557_;
goto v_reusejp_2705_;
}
else
{
lean_object* v_reuseFailAlloc_2707_; 
v_reuseFailAlloc_2707_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2707_, 0, v___x_2700_);
lean_ctor_set(v_reuseFailAlloc_2707_, 1, v_k_2695_);
lean_ctor_set(v_reuseFailAlloc_2707_, 2, v_v_2696_);
lean_ctor_set(v_reuseFailAlloc_2707_, 3, v___x_2702_);
lean_ctor_set(v_reuseFailAlloc_2707_, 4, v___x_2704_);
v___x_2706_ = v_reuseFailAlloc_2707_;
goto v_reusejp_2705_;
}
v_reusejp_2705_:
{
return v___x_2706_;
}
}
}
}
}
}
else
{
lean_object* v___x_2718_; lean_object* v___x_2720_; 
v___x_2718_ = lean_unsigned_to_nat(2u);
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 4, v_r_2689_);
lean_ctor_set(v___x_2557_, 0, v___x_2718_);
v___x_2720_ = v___x_2557_;
goto v_reusejp_2719_;
}
else
{
lean_object* v_reuseFailAlloc_2721_; 
v_reuseFailAlloc_2721_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2721_, 0, v___x_2718_);
lean_ctor_set(v_reuseFailAlloc_2721_, 1, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_2721_, 2, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_2721_, 3, v_l_2554_);
lean_ctor_set(v_reuseFailAlloc_2721_, 4, v_r_2689_);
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
else
{
lean_object* v___x_2723_; 
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 4, v_l_2554_);
lean_ctor_set(v___x_2557_, 0, v___x_2562_);
v___x_2723_ = v___x_2557_;
goto v_reusejp_2722_;
}
else
{
lean_object* v_reuseFailAlloc_2724_; 
v_reuseFailAlloc_2724_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2724_, 0, v___x_2562_);
lean_ctor_set(v_reuseFailAlloc_2724_, 1, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_2724_, 2, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_2724_, 3, v_l_2554_);
lean_ctor_set(v_reuseFailAlloc_2724_, 4, v_l_2554_);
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
else
{
lean_del_object(v___x_2557_);
lean_dec(v_v_2553_);
lean_dec(v_k_2552_);
if (lean_obj_tag(v_l_2554_) == 0)
{
if (lean_obj_tag(v_r_2555_) == 0)
{
lean_object* v_size_2725_; lean_object* v_k_2726_; lean_object* v_v_2727_; lean_object* v_l_2728_; lean_object* v_r_2729_; lean_object* v_size_2730_; lean_object* v_k_2731_; lean_object* v_v_2732_; lean_object* v_l_2733_; lean_object* v_r_2734_; lean_object* v___x_2735_; uint8_t v___x_2736_; 
v_size_2725_ = lean_ctor_get(v_l_2554_, 0);
v_k_2726_ = lean_ctor_get(v_l_2554_, 1);
v_v_2727_ = lean_ctor_get(v_l_2554_, 2);
v_l_2728_ = lean_ctor_get(v_l_2554_, 3);
v_r_2729_ = lean_ctor_get(v_l_2554_, 4);
lean_inc(v_r_2729_);
v_size_2730_ = lean_ctor_get(v_r_2555_, 0);
v_k_2731_ = lean_ctor_get(v_r_2555_, 1);
v_v_2732_ = lean_ctor_get(v_r_2555_, 2);
v_l_2733_ = lean_ctor_get(v_r_2555_, 3);
lean_inc(v_l_2733_);
v_r_2734_ = lean_ctor_get(v_r_2555_, 4);
v___x_2735_ = lean_unsigned_to_nat(1u);
v___x_2736_ = lean_nat_dec_lt(v_size_2725_, v_size_2730_);
if (v___x_2736_ == 0)
{
lean_object* v___x_2738_; uint8_t v_isShared_2739_; uint8_t v_isSharedCheck_2872_; 
lean_inc(v_l_2728_);
lean_inc(v_v_2727_);
lean_inc(v_k_2726_);
v_isSharedCheck_2872_ = !lean_is_exclusive(v_l_2554_);
if (v_isSharedCheck_2872_ == 0)
{
lean_object* v_unused_2873_; lean_object* v_unused_2874_; lean_object* v_unused_2875_; lean_object* v_unused_2876_; lean_object* v_unused_2877_; 
v_unused_2873_ = lean_ctor_get(v_l_2554_, 4);
lean_dec(v_unused_2873_);
v_unused_2874_ = lean_ctor_get(v_l_2554_, 3);
lean_dec(v_unused_2874_);
v_unused_2875_ = lean_ctor_get(v_l_2554_, 2);
lean_dec(v_unused_2875_);
v_unused_2876_ = lean_ctor_get(v_l_2554_, 1);
lean_dec(v_unused_2876_);
v_unused_2877_ = lean_ctor_get(v_l_2554_, 0);
lean_dec(v_unused_2877_);
v___x_2738_ = v_l_2554_;
v_isShared_2739_ = v_isSharedCheck_2872_;
goto v_resetjp_2737_;
}
else
{
lean_dec(v_l_2554_);
v___x_2738_ = lean_box(0);
v_isShared_2739_ = v_isSharedCheck_2872_;
goto v_resetjp_2737_;
}
v_resetjp_2737_:
{
lean_object* v___x_2740_; lean_object* v_tree_2741_; 
v___x_2740_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_2726_, v_v_2727_, v_l_2728_, v_r_2729_);
v_tree_2741_ = lean_ctor_get(v___x_2740_, 2);
if (lean_obj_tag(v_tree_2741_) == 0)
{
lean_object* v_k_2742_; lean_object* v_v_2743_; lean_object* v_size_2744_; lean_object* v___x_2745_; lean_object* v___x_2746_; uint8_t v___x_2747_; 
lean_inc_ref(v_tree_2741_);
v_k_2742_ = lean_ctor_get(v___x_2740_, 0);
lean_inc(v_k_2742_);
v_v_2743_ = lean_ctor_get(v___x_2740_, 1);
lean_inc(v_v_2743_);
lean_dec_ref(v___x_2740_);
v_size_2744_ = lean_ctor_get(v_tree_2741_, 0);
v___x_2745_ = lean_unsigned_to_nat(3u);
v___x_2746_ = lean_nat_mul(v___x_2745_, v_size_2744_);
v___x_2747_ = lean_nat_dec_lt(v___x_2746_, v_size_2730_);
lean_dec(v___x_2746_);
if (v___x_2747_ == 0)
{
lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2751_; 
lean_dec(v_l_2733_);
v___x_2748_ = lean_nat_add(v___x_2735_, v_size_2744_);
v___x_2749_ = lean_nat_add(v___x_2748_, v_size_2730_);
lean_dec(v___x_2748_);
if (v_isShared_2739_ == 0)
{
lean_ctor_set(v___x_2738_, 4, v_r_2555_);
lean_ctor_set(v___x_2738_, 3, v_tree_2741_);
lean_ctor_set(v___x_2738_, 2, v_v_2743_);
lean_ctor_set(v___x_2738_, 1, v_k_2742_);
lean_ctor_set(v___x_2738_, 0, v___x_2749_);
v___x_2751_ = v___x_2738_;
goto v_reusejp_2750_;
}
else
{
lean_object* v_reuseFailAlloc_2752_; 
v_reuseFailAlloc_2752_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2752_, 0, v___x_2749_);
lean_ctor_set(v_reuseFailAlloc_2752_, 1, v_k_2742_);
lean_ctor_set(v_reuseFailAlloc_2752_, 2, v_v_2743_);
lean_ctor_set(v_reuseFailAlloc_2752_, 3, v_tree_2741_);
lean_ctor_set(v_reuseFailAlloc_2752_, 4, v_r_2555_);
v___x_2751_ = v_reuseFailAlloc_2752_;
goto v_reusejp_2750_;
}
v_reusejp_2750_:
{
return v___x_2751_;
}
}
else
{
lean_object* v___x_2754_; uint8_t v_isShared_2755_; uint8_t v_isSharedCheck_2807_; 
lean_inc(v_r_2734_);
lean_inc(v_v_2732_);
lean_inc(v_k_2731_);
lean_inc(v_size_2730_);
v_isSharedCheck_2807_ = !lean_is_exclusive(v_r_2555_);
if (v_isSharedCheck_2807_ == 0)
{
lean_object* v_unused_2808_; lean_object* v_unused_2809_; lean_object* v_unused_2810_; lean_object* v_unused_2811_; lean_object* v_unused_2812_; 
v_unused_2808_ = lean_ctor_get(v_r_2555_, 4);
lean_dec(v_unused_2808_);
v_unused_2809_ = lean_ctor_get(v_r_2555_, 3);
lean_dec(v_unused_2809_);
v_unused_2810_ = lean_ctor_get(v_r_2555_, 2);
lean_dec(v_unused_2810_);
v_unused_2811_ = lean_ctor_get(v_r_2555_, 1);
lean_dec(v_unused_2811_);
v_unused_2812_ = lean_ctor_get(v_r_2555_, 0);
lean_dec(v_unused_2812_);
v___x_2754_ = v_r_2555_;
v_isShared_2755_ = v_isSharedCheck_2807_;
goto v_resetjp_2753_;
}
else
{
lean_dec(v_r_2555_);
v___x_2754_ = lean_box(0);
v_isShared_2755_ = v_isSharedCheck_2807_;
goto v_resetjp_2753_;
}
v_resetjp_2753_:
{
lean_object* v_size_2756_; lean_object* v_k_2757_; lean_object* v_v_2758_; lean_object* v_l_2759_; lean_object* v_r_2760_; lean_object* v_size_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; uint8_t v___x_2764_; 
v_size_2756_ = lean_ctor_get(v_l_2733_, 0);
v_k_2757_ = lean_ctor_get(v_l_2733_, 1);
v_v_2758_ = lean_ctor_get(v_l_2733_, 2);
v_l_2759_ = lean_ctor_get(v_l_2733_, 3);
v_r_2760_ = lean_ctor_get(v_l_2733_, 4);
v_size_2761_ = lean_ctor_get(v_r_2734_, 0);
v___x_2762_ = lean_unsigned_to_nat(2u);
v___x_2763_ = lean_nat_mul(v___x_2762_, v_size_2761_);
v___x_2764_ = lean_nat_dec_lt(v_size_2756_, v___x_2763_);
lean_dec(v___x_2763_);
if (v___x_2764_ == 0)
{
lean_object* v___x_2766_; uint8_t v_isShared_2767_; uint8_t v_isSharedCheck_2792_; 
lean_inc(v_r_2760_);
lean_inc(v_l_2759_);
lean_inc(v_v_2758_);
lean_inc(v_k_2757_);
v_isSharedCheck_2792_ = !lean_is_exclusive(v_l_2733_);
if (v_isSharedCheck_2792_ == 0)
{
lean_object* v_unused_2793_; lean_object* v_unused_2794_; lean_object* v_unused_2795_; lean_object* v_unused_2796_; lean_object* v_unused_2797_; 
v_unused_2793_ = lean_ctor_get(v_l_2733_, 4);
lean_dec(v_unused_2793_);
v_unused_2794_ = lean_ctor_get(v_l_2733_, 3);
lean_dec(v_unused_2794_);
v_unused_2795_ = lean_ctor_get(v_l_2733_, 2);
lean_dec(v_unused_2795_);
v_unused_2796_ = lean_ctor_get(v_l_2733_, 1);
lean_dec(v_unused_2796_);
v_unused_2797_ = lean_ctor_get(v_l_2733_, 0);
lean_dec(v_unused_2797_);
v___x_2766_ = v_l_2733_;
v_isShared_2767_ = v_isSharedCheck_2792_;
goto v_resetjp_2765_;
}
else
{
lean_dec(v_l_2733_);
v___x_2766_ = lean_box(0);
v_isShared_2767_ = v_isSharedCheck_2792_;
goto v_resetjp_2765_;
}
v_resetjp_2765_:
{
lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___y_2771_; lean_object* v___y_2772_; lean_object* v___y_2773_; lean_object* v___y_2782_; 
v___x_2768_ = lean_nat_add(v___x_2735_, v_size_2744_);
v___x_2769_ = lean_nat_add(v___x_2768_, v_size_2730_);
lean_dec(v_size_2730_);
if (lean_obj_tag(v_l_2759_) == 0)
{
lean_object* v_size_2790_; 
v_size_2790_ = lean_ctor_get(v_l_2759_, 0);
lean_inc(v_size_2790_);
v___y_2782_ = v_size_2790_;
goto v___jp_2781_;
}
else
{
lean_object* v___x_2791_; 
v___x_2791_ = lean_unsigned_to_nat(0u);
v___y_2782_ = v___x_2791_;
goto v___jp_2781_;
}
v___jp_2770_:
{
lean_object* v___x_2774_; lean_object* v___x_2776_; 
v___x_2774_ = lean_nat_add(v___y_2772_, v___y_2773_);
lean_dec(v___y_2773_);
lean_dec(v___y_2772_);
if (v_isShared_2767_ == 0)
{
lean_ctor_set(v___x_2766_, 4, v_r_2734_);
lean_ctor_set(v___x_2766_, 3, v_r_2760_);
lean_ctor_set(v___x_2766_, 2, v_v_2732_);
lean_ctor_set(v___x_2766_, 1, v_k_2731_);
lean_ctor_set(v___x_2766_, 0, v___x_2774_);
v___x_2776_ = v___x_2766_;
goto v_reusejp_2775_;
}
else
{
lean_object* v_reuseFailAlloc_2780_; 
v_reuseFailAlloc_2780_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2780_, 0, v___x_2774_);
lean_ctor_set(v_reuseFailAlloc_2780_, 1, v_k_2731_);
lean_ctor_set(v_reuseFailAlloc_2780_, 2, v_v_2732_);
lean_ctor_set(v_reuseFailAlloc_2780_, 3, v_r_2760_);
lean_ctor_set(v_reuseFailAlloc_2780_, 4, v_r_2734_);
v___x_2776_ = v_reuseFailAlloc_2780_;
goto v_reusejp_2775_;
}
v_reusejp_2775_:
{
lean_object* v___x_2778_; 
if (v_isShared_2755_ == 0)
{
lean_ctor_set(v___x_2754_, 4, v___x_2776_);
lean_ctor_set(v___x_2754_, 3, v___y_2771_);
lean_ctor_set(v___x_2754_, 2, v_v_2758_);
lean_ctor_set(v___x_2754_, 1, v_k_2757_);
lean_ctor_set(v___x_2754_, 0, v___x_2769_);
v___x_2778_ = v___x_2754_;
goto v_reusejp_2777_;
}
else
{
lean_object* v_reuseFailAlloc_2779_; 
v_reuseFailAlloc_2779_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2779_, 0, v___x_2769_);
lean_ctor_set(v_reuseFailAlloc_2779_, 1, v_k_2757_);
lean_ctor_set(v_reuseFailAlloc_2779_, 2, v_v_2758_);
lean_ctor_set(v_reuseFailAlloc_2779_, 3, v___y_2771_);
lean_ctor_set(v_reuseFailAlloc_2779_, 4, v___x_2776_);
v___x_2778_ = v_reuseFailAlloc_2779_;
goto v_reusejp_2777_;
}
v_reusejp_2777_:
{
return v___x_2778_;
}
}
}
v___jp_2781_:
{
lean_object* v___x_2783_; lean_object* v___x_2785_; 
v___x_2783_ = lean_nat_add(v___x_2768_, v___y_2782_);
lean_dec(v___y_2782_);
lean_dec(v___x_2768_);
if (v_isShared_2739_ == 0)
{
lean_ctor_set(v___x_2738_, 4, v_l_2759_);
lean_ctor_set(v___x_2738_, 3, v_tree_2741_);
lean_ctor_set(v___x_2738_, 2, v_v_2743_);
lean_ctor_set(v___x_2738_, 1, v_k_2742_);
lean_ctor_set(v___x_2738_, 0, v___x_2783_);
v___x_2785_ = v___x_2738_;
goto v_reusejp_2784_;
}
else
{
lean_object* v_reuseFailAlloc_2789_; 
v_reuseFailAlloc_2789_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2789_, 0, v___x_2783_);
lean_ctor_set(v_reuseFailAlloc_2789_, 1, v_k_2742_);
lean_ctor_set(v_reuseFailAlloc_2789_, 2, v_v_2743_);
lean_ctor_set(v_reuseFailAlloc_2789_, 3, v_tree_2741_);
lean_ctor_set(v_reuseFailAlloc_2789_, 4, v_l_2759_);
v___x_2785_ = v_reuseFailAlloc_2789_;
goto v_reusejp_2784_;
}
v_reusejp_2784_:
{
lean_object* v___x_2786_; 
v___x_2786_ = lean_nat_add(v___x_2735_, v_size_2761_);
if (lean_obj_tag(v_r_2760_) == 0)
{
lean_object* v_size_2787_; 
v_size_2787_ = lean_ctor_get(v_r_2760_, 0);
lean_inc(v_size_2787_);
v___y_2771_ = v___x_2785_;
v___y_2772_ = v___x_2786_;
v___y_2773_ = v_size_2787_;
goto v___jp_2770_;
}
else
{
lean_object* v___x_2788_; 
v___x_2788_ = lean_unsigned_to_nat(0u);
v___y_2771_ = v___x_2785_;
v___y_2772_ = v___x_2786_;
v___y_2773_ = v___x_2788_;
goto v___jp_2770_;
}
}
}
}
}
else
{
lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2802_; 
v___x_2798_ = lean_nat_add(v___x_2735_, v_size_2744_);
v___x_2799_ = lean_nat_add(v___x_2798_, v_size_2730_);
lean_dec(v_size_2730_);
v___x_2800_ = lean_nat_add(v___x_2798_, v_size_2756_);
lean_dec(v___x_2798_);
if (v_isShared_2755_ == 0)
{
lean_ctor_set(v___x_2754_, 4, v_l_2733_);
lean_ctor_set(v___x_2754_, 3, v_tree_2741_);
lean_ctor_set(v___x_2754_, 2, v_v_2743_);
lean_ctor_set(v___x_2754_, 1, v_k_2742_);
lean_ctor_set(v___x_2754_, 0, v___x_2800_);
v___x_2802_ = v___x_2754_;
goto v_reusejp_2801_;
}
else
{
lean_object* v_reuseFailAlloc_2806_; 
v_reuseFailAlloc_2806_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2806_, 0, v___x_2800_);
lean_ctor_set(v_reuseFailAlloc_2806_, 1, v_k_2742_);
lean_ctor_set(v_reuseFailAlloc_2806_, 2, v_v_2743_);
lean_ctor_set(v_reuseFailAlloc_2806_, 3, v_tree_2741_);
lean_ctor_set(v_reuseFailAlloc_2806_, 4, v_l_2733_);
v___x_2802_ = v_reuseFailAlloc_2806_;
goto v_reusejp_2801_;
}
v_reusejp_2801_:
{
lean_object* v___x_2804_; 
if (v_isShared_2739_ == 0)
{
lean_ctor_set(v___x_2738_, 4, v_r_2734_);
lean_ctor_set(v___x_2738_, 3, v___x_2802_);
lean_ctor_set(v___x_2738_, 2, v_v_2732_);
lean_ctor_set(v___x_2738_, 1, v_k_2731_);
lean_ctor_set(v___x_2738_, 0, v___x_2799_);
v___x_2804_ = v___x_2738_;
goto v_reusejp_2803_;
}
else
{
lean_object* v_reuseFailAlloc_2805_; 
v_reuseFailAlloc_2805_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2805_, 0, v___x_2799_);
lean_ctor_set(v_reuseFailAlloc_2805_, 1, v_k_2731_);
lean_ctor_set(v_reuseFailAlloc_2805_, 2, v_v_2732_);
lean_ctor_set(v_reuseFailAlloc_2805_, 3, v___x_2802_);
lean_ctor_set(v_reuseFailAlloc_2805_, 4, v_r_2734_);
v___x_2804_ = v_reuseFailAlloc_2805_;
goto v_reusejp_2803_;
}
v_reusejp_2803_:
{
return v___x_2804_;
}
}
}
}
}
}
else
{
lean_object* v___x_2814_; uint8_t v_isShared_2815_; uint8_t v_isSharedCheck_2866_; 
lean_inc(v_r_2734_);
lean_inc(v_v_2732_);
lean_inc(v_k_2731_);
lean_inc(v_size_2730_);
v_isSharedCheck_2866_ = !lean_is_exclusive(v_r_2555_);
if (v_isSharedCheck_2866_ == 0)
{
lean_object* v_unused_2867_; lean_object* v_unused_2868_; lean_object* v_unused_2869_; lean_object* v_unused_2870_; lean_object* v_unused_2871_; 
v_unused_2867_ = lean_ctor_get(v_r_2555_, 4);
lean_dec(v_unused_2867_);
v_unused_2868_ = lean_ctor_get(v_r_2555_, 3);
lean_dec(v_unused_2868_);
v_unused_2869_ = lean_ctor_get(v_r_2555_, 2);
lean_dec(v_unused_2869_);
v_unused_2870_ = lean_ctor_get(v_r_2555_, 1);
lean_dec(v_unused_2870_);
v_unused_2871_ = lean_ctor_get(v_r_2555_, 0);
lean_dec(v_unused_2871_);
v___x_2814_ = v_r_2555_;
v_isShared_2815_ = v_isSharedCheck_2866_;
goto v_resetjp_2813_;
}
else
{
lean_dec(v_r_2555_);
v___x_2814_ = lean_box(0);
v_isShared_2815_ = v_isSharedCheck_2866_;
goto v_resetjp_2813_;
}
v_resetjp_2813_:
{
if (lean_obj_tag(v_l_2733_) == 0)
{
if (lean_obj_tag(v_r_2734_) == 0)
{
lean_object* v_k_2816_; lean_object* v_v_2817_; lean_object* v_size_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v___x_2822_; 
lean_inc(v_tree_2741_);
v_k_2816_ = lean_ctor_get(v___x_2740_, 0);
lean_inc(v_k_2816_);
v_v_2817_ = lean_ctor_get(v___x_2740_, 1);
lean_inc(v_v_2817_);
lean_dec_ref(v___x_2740_);
v_size_2818_ = lean_ctor_get(v_l_2733_, 0);
v___x_2819_ = lean_nat_add(v___x_2735_, v_size_2730_);
lean_dec(v_size_2730_);
v___x_2820_ = lean_nat_add(v___x_2735_, v_size_2818_);
if (v_isShared_2815_ == 0)
{
lean_ctor_set(v___x_2814_, 4, v_l_2733_);
lean_ctor_set(v___x_2814_, 3, v_tree_2741_);
lean_ctor_set(v___x_2814_, 2, v_v_2817_);
lean_ctor_set(v___x_2814_, 1, v_k_2816_);
lean_ctor_set(v___x_2814_, 0, v___x_2820_);
v___x_2822_ = v___x_2814_;
goto v_reusejp_2821_;
}
else
{
lean_object* v_reuseFailAlloc_2826_; 
v_reuseFailAlloc_2826_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2826_, 0, v___x_2820_);
lean_ctor_set(v_reuseFailAlloc_2826_, 1, v_k_2816_);
lean_ctor_set(v_reuseFailAlloc_2826_, 2, v_v_2817_);
lean_ctor_set(v_reuseFailAlloc_2826_, 3, v_tree_2741_);
lean_ctor_set(v_reuseFailAlloc_2826_, 4, v_l_2733_);
v___x_2822_ = v_reuseFailAlloc_2826_;
goto v_reusejp_2821_;
}
v_reusejp_2821_:
{
lean_object* v___x_2824_; 
if (v_isShared_2739_ == 0)
{
lean_ctor_set(v___x_2738_, 4, v_r_2734_);
lean_ctor_set(v___x_2738_, 3, v___x_2822_);
lean_ctor_set(v___x_2738_, 2, v_v_2732_);
lean_ctor_set(v___x_2738_, 1, v_k_2731_);
lean_ctor_set(v___x_2738_, 0, v___x_2819_);
v___x_2824_ = v___x_2738_;
goto v_reusejp_2823_;
}
else
{
lean_object* v_reuseFailAlloc_2825_; 
v_reuseFailAlloc_2825_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2825_, 0, v___x_2819_);
lean_ctor_set(v_reuseFailAlloc_2825_, 1, v_k_2731_);
lean_ctor_set(v_reuseFailAlloc_2825_, 2, v_v_2732_);
lean_ctor_set(v_reuseFailAlloc_2825_, 3, v___x_2822_);
lean_ctor_set(v_reuseFailAlloc_2825_, 4, v_r_2734_);
v___x_2824_ = v_reuseFailAlloc_2825_;
goto v_reusejp_2823_;
}
v_reusejp_2823_:
{
return v___x_2824_;
}
}
}
else
{
lean_object* v_k_2827_; lean_object* v_v_2828_; lean_object* v_k_2829_; lean_object* v_v_2830_; lean_object* v___x_2832_; uint8_t v_isShared_2833_; uint8_t v_isSharedCheck_2844_; 
lean_dec(v_size_2730_);
v_k_2827_ = lean_ctor_get(v___x_2740_, 0);
lean_inc(v_k_2827_);
v_v_2828_ = lean_ctor_get(v___x_2740_, 1);
lean_inc(v_v_2828_);
lean_dec_ref(v___x_2740_);
v_k_2829_ = lean_ctor_get(v_l_2733_, 1);
v_v_2830_ = lean_ctor_get(v_l_2733_, 2);
v_isSharedCheck_2844_ = !lean_is_exclusive(v_l_2733_);
if (v_isSharedCheck_2844_ == 0)
{
lean_object* v_unused_2845_; lean_object* v_unused_2846_; lean_object* v_unused_2847_; 
v_unused_2845_ = lean_ctor_get(v_l_2733_, 4);
lean_dec(v_unused_2845_);
v_unused_2846_ = lean_ctor_get(v_l_2733_, 3);
lean_dec(v_unused_2846_);
v_unused_2847_ = lean_ctor_get(v_l_2733_, 0);
lean_dec(v_unused_2847_);
v___x_2832_ = v_l_2733_;
v_isShared_2833_ = v_isSharedCheck_2844_;
goto v_resetjp_2831_;
}
else
{
lean_inc(v_v_2830_);
lean_inc(v_k_2829_);
lean_dec(v_l_2733_);
v___x_2832_ = lean_box(0);
v_isShared_2833_ = v_isSharedCheck_2844_;
goto v_resetjp_2831_;
}
v_resetjp_2831_:
{
lean_object* v___x_2834_; lean_object* v___x_2836_; 
v___x_2834_ = lean_unsigned_to_nat(3u);
if (v_isShared_2833_ == 0)
{
lean_ctor_set(v___x_2832_, 4, v_r_2734_);
lean_ctor_set(v___x_2832_, 3, v_r_2734_);
lean_ctor_set(v___x_2832_, 2, v_v_2828_);
lean_ctor_set(v___x_2832_, 1, v_k_2827_);
lean_ctor_set(v___x_2832_, 0, v___x_2735_);
v___x_2836_ = v___x_2832_;
goto v_reusejp_2835_;
}
else
{
lean_object* v_reuseFailAlloc_2843_; 
v_reuseFailAlloc_2843_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2843_, 0, v___x_2735_);
lean_ctor_set(v_reuseFailAlloc_2843_, 1, v_k_2827_);
lean_ctor_set(v_reuseFailAlloc_2843_, 2, v_v_2828_);
lean_ctor_set(v_reuseFailAlloc_2843_, 3, v_r_2734_);
lean_ctor_set(v_reuseFailAlloc_2843_, 4, v_r_2734_);
v___x_2836_ = v_reuseFailAlloc_2843_;
goto v_reusejp_2835_;
}
v_reusejp_2835_:
{
lean_object* v___x_2838_; 
if (v_isShared_2815_ == 0)
{
lean_ctor_set(v___x_2814_, 3, v_r_2734_);
lean_ctor_set(v___x_2814_, 0, v___x_2735_);
v___x_2838_ = v___x_2814_;
goto v_reusejp_2837_;
}
else
{
lean_object* v_reuseFailAlloc_2842_; 
v_reuseFailAlloc_2842_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2842_, 0, v___x_2735_);
lean_ctor_set(v_reuseFailAlloc_2842_, 1, v_k_2731_);
lean_ctor_set(v_reuseFailAlloc_2842_, 2, v_v_2732_);
lean_ctor_set(v_reuseFailAlloc_2842_, 3, v_r_2734_);
lean_ctor_set(v_reuseFailAlloc_2842_, 4, v_r_2734_);
v___x_2838_ = v_reuseFailAlloc_2842_;
goto v_reusejp_2837_;
}
v_reusejp_2837_:
{
lean_object* v___x_2840_; 
if (v_isShared_2739_ == 0)
{
lean_ctor_set(v___x_2738_, 4, v___x_2838_);
lean_ctor_set(v___x_2738_, 3, v___x_2836_);
lean_ctor_set(v___x_2738_, 2, v_v_2830_);
lean_ctor_set(v___x_2738_, 1, v_k_2829_);
lean_ctor_set(v___x_2738_, 0, v___x_2834_);
v___x_2840_ = v___x_2738_;
goto v_reusejp_2839_;
}
else
{
lean_object* v_reuseFailAlloc_2841_; 
v_reuseFailAlloc_2841_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2841_, 0, v___x_2834_);
lean_ctor_set(v_reuseFailAlloc_2841_, 1, v_k_2829_);
lean_ctor_set(v_reuseFailAlloc_2841_, 2, v_v_2830_);
lean_ctor_set(v_reuseFailAlloc_2841_, 3, v___x_2836_);
lean_ctor_set(v_reuseFailAlloc_2841_, 4, v___x_2838_);
v___x_2840_ = v_reuseFailAlloc_2841_;
goto v_reusejp_2839_;
}
v_reusejp_2839_:
{
return v___x_2840_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2734_) == 0)
{
lean_object* v_k_2848_; lean_object* v_v_2849_; lean_object* v___x_2850_; lean_object* v___x_2852_; 
lean_dec(v_size_2730_);
v_k_2848_ = lean_ctor_get(v___x_2740_, 0);
lean_inc(v_k_2848_);
v_v_2849_ = lean_ctor_get(v___x_2740_, 1);
lean_inc(v_v_2849_);
lean_dec_ref(v___x_2740_);
v___x_2850_ = lean_unsigned_to_nat(3u);
if (v_isShared_2815_ == 0)
{
lean_ctor_set(v___x_2814_, 4, v_l_2733_);
lean_ctor_set(v___x_2814_, 2, v_v_2849_);
lean_ctor_set(v___x_2814_, 1, v_k_2848_);
lean_ctor_set(v___x_2814_, 0, v___x_2735_);
v___x_2852_ = v___x_2814_;
goto v_reusejp_2851_;
}
else
{
lean_object* v_reuseFailAlloc_2856_; 
v_reuseFailAlloc_2856_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2856_, 0, v___x_2735_);
lean_ctor_set(v_reuseFailAlloc_2856_, 1, v_k_2848_);
lean_ctor_set(v_reuseFailAlloc_2856_, 2, v_v_2849_);
lean_ctor_set(v_reuseFailAlloc_2856_, 3, v_l_2733_);
lean_ctor_set(v_reuseFailAlloc_2856_, 4, v_l_2733_);
v___x_2852_ = v_reuseFailAlloc_2856_;
goto v_reusejp_2851_;
}
v_reusejp_2851_:
{
lean_object* v___x_2854_; 
if (v_isShared_2739_ == 0)
{
lean_ctor_set(v___x_2738_, 4, v_r_2734_);
lean_ctor_set(v___x_2738_, 3, v___x_2852_);
lean_ctor_set(v___x_2738_, 2, v_v_2732_);
lean_ctor_set(v___x_2738_, 1, v_k_2731_);
lean_ctor_set(v___x_2738_, 0, v___x_2850_);
v___x_2854_ = v___x_2738_;
goto v_reusejp_2853_;
}
else
{
lean_object* v_reuseFailAlloc_2855_; 
v_reuseFailAlloc_2855_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2855_, 0, v___x_2850_);
lean_ctor_set(v_reuseFailAlloc_2855_, 1, v_k_2731_);
lean_ctor_set(v_reuseFailAlloc_2855_, 2, v_v_2732_);
lean_ctor_set(v_reuseFailAlloc_2855_, 3, v___x_2852_);
lean_ctor_set(v_reuseFailAlloc_2855_, 4, v_r_2734_);
v___x_2854_ = v_reuseFailAlloc_2855_;
goto v_reusejp_2853_;
}
v_reusejp_2853_:
{
return v___x_2854_;
}
}
}
else
{
lean_object* v_k_2857_; lean_object* v_v_2858_; lean_object* v___x_2860_; 
v_k_2857_ = lean_ctor_get(v___x_2740_, 0);
lean_inc(v_k_2857_);
v_v_2858_ = lean_ctor_get(v___x_2740_, 1);
lean_inc(v_v_2858_);
lean_dec_ref(v___x_2740_);
if (v_isShared_2815_ == 0)
{
lean_ctor_set(v___x_2814_, 3, v_r_2734_);
v___x_2860_ = v___x_2814_;
goto v_reusejp_2859_;
}
else
{
lean_object* v_reuseFailAlloc_2865_; 
v_reuseFailAlloc_2865_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2865_, 0, v_size_2730_);
lean_ctor_set(v_reuseFailAlloc_2865_, 1, v_k_2731_);
lean_ctor_set(v_reuseFailAlloc_2865_, 2, v_v_2732_);
lean_ctor_set(v_reuseFailAlloc_2865_, 3, v_r_2734_);
lean_ctor_set(v_reuseFailAlloc_2865_, 4, v_r_2734_);
v___x_2860_ = v_reuseFailAlloc_2865_;
goto v_reusejp_2859_;
}
v_reusejp_2859_:
{
lean_object* v___x_2861_; lean_object* v___x_2863_; 
v___x_2861_ = lean_unsigned_to_nat(2u);
if (v_isShared_2739_ == 0)
{
lean_ctor_set(v___x_2738_, 4, v___x_2860_);
lean_ctor_set(v___x_2738_, 3, v_r_2734_);
lean_ctor_set(v___x_2738_, 2, v_v_2858_);
lean_ctor_set(v___x_2738_, 1, v_k_2857_);
lean_ctor_set(v___x_2738_, 0, v___x_2861_);
v___x_2863_ = v___x_2738_;
goto v_reusejp_2862_;
}
else
{
lean_object* v_reuseFailAlloc_2864_; 
v_reuseFailAlloc_2864_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2864_, 0, v___x_2861_);
lean_ctor_set(v_reuseFailAlloc_2864_, 1, v_k_2857_);
lean_ctor_set(v_reuseFailAlloc_2864_, 2, v_v_2858_);
lean_ctor_set(v_reuseFailAlloc_2864_, 3, v_r_2734_);
lean_ctor_set(v_reuseFailAlloc_2864_, 4, v___x_2860_);
v___x_2863_ = v_reuseFailAlloc_2864_;
goto v_reusejp_2862_;
}
v_reusejp_2862_:
{
return v___x_2863_;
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
lean_object* v___x_2879_; uint8_t v_isShared_2880_; uint8_t v_isSharedCheck_3030_; 
lean_inc(v_r_2734_);
lean_inc(v_v_2732_);
lean_inc(v_k_2731_);
v_isSharedCheck_3030_ = !lean_is_exclusive(v_r_2555_);
if (v_isSharedCheck_3030_ == 0)
{
lean_object* v_unused_3031_; lean_object* v_unused_3032_; lean_object* v_unused_3033_; lean_object* v_unused_3034_; lean_object* v_unused_3035_; 
v_unused_3031_ = lean_ctor_get(v_r_2555_, 4);
lean_dec(v_unused_3031_);
v_unused_3032_ = lean_ctor_get(v_r_2555_, 3);
lean_dec(v_unused_3032_);
v_unused_3033_ = lean_ctor_get(v_r_2555_, 2);
lean_dec(v_unused_3033_);
v_unused_3034_ = lean_ctor_get(v_r_2555_, 1);
lean_dec(v_unused_3034_);
v_unused_3035_ = lean_ctor_get(v_r_2555_, 0);
lean_dec(v_unused_3035_);
v___x_2879_ = v_r_2555_;
v_isShared_2880_ = v_isSharedCheck_3030_;
goto v_resetjp_2878_;
}
else
{
lean_dec(v_r_2555_);
v___x_2879_ = lean_box(0);
v_isShared_2880_ = v_isSharedCheck_3030_;
goto v_resetjp_2878_;
}
v_resetjp_2878_:
{
lean_object* v___x_2881_; lean_object* v_tree_2882_; 
v___x_2881_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_2731_, v_v_2732_, v_l_2733_, v_r_2734_);
v_tree_2882_ = lean_ctor_get(v___x_2881_, 2);
lean_inc(v_tree_2882_);
if (lean_obj_tag(v_tree_2882_) == 0)
{
lean_object* v_k_2883_; lean_object* v_v_2884_; lean_object* v_size_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; uint8_t v___x_2888_; 
v_k_2883_ = lean_ctor_get(v___x_2881_, 0);
lean_inc(v_k_2883_);
v_v_2884_ = lean_ctor_get(v___x_2881_, 1);
lean_inc(v_v_2884_);
lean_dec_ref(v___x_2881_);
v_size_2885_ = lean_ctor_get(v_tree_2882_, 0);
v___x_2886_ = lean_unsigned_to_nat(3u);
v___x_2887_ = lean_nat_mul(v___x_2886_, v_size_2885_);
v___x_2888_ = lean_nat_dec_lt(v___x_2887_, v_size_2725_);
lean_dec(v___x_2887_);
if (v___x_2888_ == 0)
{
lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2892_; 
lean_dec(v_r_2729_);
v___x_2889_ = lean_nat_add(v___x_2735_, v_size_2725_);
v___x_2890_ = lean_nat_add(v___x_2889_, v_size_2885_);
lean_dec(v___x_2889_);
if (v_isShared_2880_ == 0)
{
lean_ctor_set(v___x_2879_, 4, v_tree_2882_);
lean_ctor_set(v___x_2879_, 3, v_l_2554_);
lean_ctor_set(v___x_2879_, 2, v_v_2884_);
lean_ctor_set(v___x_2879_, 1, v_k_2883_);
lean_ctor_set(v___x_2879_, 0, v___x_2890_);
v___x_2892_ = v___x_2879_;
goto v_reusejp_2891_;
}
else
{
lean_object* v_reuseFailAlloc_2893_; 
v_reuseFailAlloc_2893_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2893_, 0, v___x_2890_);
lean_ctor_set(v_reuseFailAlloc_2893_, 1, v_k_2883_);
lean_ctor_set(v_reuseFailAlloc_2893_, 2, v_v_2884_);
lean_ctor_set(v_reuseFailAlloc_2893_, 3, v_l_2554_);
lean_ctor_set(v_reuseFailAlloc_2893_, 4, v_tree_2882_);
v___x_2892_ = v_reuseFailAlloc_2893_;
goto v_reusejp_2891_;
}
v_reusejp_2891_:
{
return v___x_2892_;
}
}
else
{
lean_object* v___x_2895_; uint8_t v_isShared_2896_; uint8_t v_isSharedCheck_2959_; 
lean_inc(v_l_2728_);
lean_inc(v_v_2727_);
lean_inc(v_k_2726_);
lean_inc(v_size_2725_);
v_isSharedCheck_2959_ = !lean_is_exclusive(v_l_2554_);
if (v_isSharedCheck_2959_ == 0)
{
lean_object* v_unused_2960_; lean_object* v_unused_2961_; lean_object* v_unused_2962_; lean_object* v_unused_2963_; lean_object* v_unused_2964_; 
v_unused_2960_ = lean_ctor_get(v_l_2554_, 4);
lean_dec(v_unused_2960_);
v_unused_2961_ = lean_ctor_get(v_l_2554_, 3);
lean_dec(v_unused_2961_);
v_unused_2962_ = lean_ctor_get(v_l_2554_, 2);
lean_dec(v_unused_2962_);
v_unused_2963_ = lean_ctor_get(v_l_2554_, 1);
lean_dec(v_unused_2963_);
v_unused_2964_ = lean_ctor_get(v_l_2554_, 0);
lean_dec(v_unused_2964_);
v___x_2895_ = v_l_2554_;
v_isShared_2896_ = v_isSharedCheck_2959_;
goto v_resetjp_2894_;
}
else
{
lean_dec(v_l_2554_);
v___x_2895_ = lean_box(0);
v_isShared_2896_ = v_isSharedCheck_2959_;
goto v_resetjp_2894_;
}
v_resetjp_2894_:
{
lean_object* v_size_2897_; lean_object* v_size_2898_; lean_object* v_k_2899_; lean_object* v_v_2900_; lean_object* v_l_2901_; lean_object* v_r_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; uint8_t v___x_2905_; 
v_size_2897_ = lean_ctor_get(v_l_2728_, 0);
v_size_2898_ = lean_ctor_get(v_r_2729_, 0);
v_k_2899_ = lean_ctor_get(v_r_2729_, 1);
v_v_2900_ = lean_ctor_get(v_r_2729_, 2);
v_l_2901_ = lean_ctor_get(v_r_2729_, 3);
v_r_2902_ = lean_ctor_get(v_r_2729_, 4);
v___x_2903_ = lean_unsigned_to_nat(2u);
v___x_2904_ = lean_nat_mul(v___x_2903_, v_size_2897_);
v___x_2905_ = lean_nat_dec_lt(v_size_2898_, v___x_2904_);
lean_dec(v___x_2904_);
if (v___x_2905_ == 0)
{
lean_object* v___x_2907_; uint8_t v_isShared_2908_; uint8_t v_isSharedCheck_2943_; 
lean_inc(v_r_2902_);
lean_inc(v_l_2901_);
lean_inc(v_v_2900_);
lean_inc(v_k_2899_);
lean_del_object(v___x_2895_);
v_isSharedCheck_2943_ = !lean_is_exclusive(v_r_2729_);
if (v_isSharedCheck_2943_ == 0)
{
lean_object* v_unused_2944_; lean_object* v_unused_2945_; lean_object* v_unused_2946_; lean_object* v_unused_2947_; lean_object* v_unused_2948_; 
v_unused_2944_ = lean_ctor_get(v_r_2729_, 4);
lean_dec(v_unused_2944_);
v_unused_2945_ = lean_ctor_get(v_r_2729_, 3);
lean_dec(v_unused_2945_);
v_unused_2946_ = lean_ctor_get(v_r_2729_, 2);
lean_dec(v_unused_2946_);
v_unused_2947_ = lean_ctor_get(v_r_2729_, 1);
lean_dec(v_unused_2947_);
v_unused_2948_ = lean_ctor_get(v_r_2729_, 0);
lean_dec(v_unused_2948_);
v___x_2907_ = v_r_2729_;
v_isShared_2908_ = v_isSharedCheck_2943_;
goto v_resetjp_2906_;
}
else
{
lean_dec(v_r_2729_);
v___x_2907_ = lean_box(0);
v_isShared_2908_ = v_isSharedCheck_2943_;
goto v_resetjp_2906_;
}
v_resetjp_2906_:
{
lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___y_2912_; lean_object* v___y_2913_; lean_object* v___y_2914_; lean_object* v___x_2931_; lean_object* v___y_2933_; 
v___x_2909_ = lean_nat_add(v___x_2735_, v_size_2725_);
lean_dec(v_size_2725_);
v___x_2910_ = lean_nat_add(v___x_2909_, v_size_2885_);
lean_dec(v___x_2909_);
v___x_2931_ = lean_nat_add(v___x_2735_, v_size_2897_);
if (lean_obj_tag(v_l_2901_) == 0)
{
lean_object* v_size_2941_; 
v_size_2941_ = lean_ctor_get(v_l_2901_, 0);
lean_inc(v_size_2941_);
v___y_2933_ = v_size_2941_;
goto v___jp_2932_;
}
else
{
lean_object* v___x_2942_; 
v___x_2942_ = lean_unsigned_to_nat(0u);
v___y_2933_ = v___x_2942_;
goto v___jp_2932_;
}
v___jp_2911_:
{
lean_object* v___x_2915_; lean_object* v___x_2917_; 
v___x_2915_ = lean_nat_add(v___y_2912_, v___y_2914_);
lean_dec(v___y_2914_);
lean_dec(v___y_2912_);
lean_inc_ref(v_tree_2882_);
if (v_isShared_2908_ == 0)
{
lean_ctor_set(v___x_2907_, 4, v_tree_2882_);
lean_ctor_set(v___x_2907_, 3, v_r_2902_);
lean_ctor_set(v___x_2907_, 2, v_v_2884_);
lean_ctor_set(v___x_2907_, 1, v_k_2883_);
lean_ctor_set(v___x_2907_, 0, v___x_2915_);
v___x_2917_ = v___x_2907_;
goto v_reusejp_2916_;
}
else
{
lean_object* v_reuseFailAlloc_2930_; 
v_reuseFailAlloc_2930_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2930_, 0, v___x_2915_);
lean_ctor_set(v_reuseFailAlloc_2930_, 1, v_k_2883_);
lean_ctor_set(v_reuseFailAlloc_2930_, 2, v_v_2884_);
lean_ctor_set(v_reuseFailAlloc_2930_, 3, v_r_2902_);
lean_ctor_set(v_reuseFailAlloc_2930_, 4, v_tree_2882_);
v___x_2917_ = v_reuseFailAlloc_2930_;
goto v_reusejp_2916_;
}
v_reusejp_2916_:
{
lean_object* v___x_2919_; uint8_t v_isShared_2920_; uint8_t v_isSharedCheck_2924_; 
v_isSharedCheck_2924_ = !lean_is_exclusive(v_tree_2882_);
if (v_isSharedCheck_2924_ == 0)
{
lean_object* v_unused_2925_; lean_object* v_unused_2926_; lean_object* v_unused_2927_; lean_object* v_unused_2928_; lean_object* v_unused_2929_; 
v_unused_2925_ = lean_ctor_get(v_tree_2882_, 4);
lean_dec(v_unused_2925_);
v_unused_2926_ = lean_ctor_get(v_tree_2882_, 3);
lean_dec(v_unused_2926_);
v_unused_2927_ = lean_ctor_get(v_tree_2882_, 2);
lean_dec(v_unused_2927_);
v_unused_2928_ = lean_ctor_get(v_tree_2882_, 1);
lean_dec(v_unused_2928_);
v_unused_2929_ = lean_ctor_get(v_tree_2882_, 0);
lean_dec(v_unused_2929_);
v___x_2919_ = v_tree_2882_;
v_isShared_2920_ = v_isSharedCheck_2924_;
goto v_resetjp_2918_;
}
else
{
lean_dec(v_tree_2882_);
v___x_2919_ = lean_box(0);
v_isShared_2920_ = v_isSharedCheck_2924_;
goto v_resetjp_2918_;
}
v_resetjp_2918_:
{
lean_object* v___x_2922_; 
if (v_isShared_2920_ == 0)
{
lean_ctor_set(v___x_2919_, 4, v___x_2917_);
lean_ctor_set(v___x_2919_, 3, v___y_2913_);
lean_ctor_set(v___x_2919_, 2, v_v_2900_);
lean_ctor_set(v___x_2919_, 1, v_k_2899_);
lean_ctor_set(v___x_2919_, 0, v___x_2910_);
v___x_2922_ = v___x_2919_;
goto v_reusejp_2921_;
}
else
{
lean_object* v_reuseFailAlloc_2923_; 
v_reuseFailAlloc_2923_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2923_, 0, v___x_2910_);
lean_ctor_set(v_reuseFailAlloc_2923_, 1, v_k_2899_);
lean_ctor_set(v_reuseFailAlloc_2923_, 2, v_v_2900_);
lean_ctor_set(v_reuseFailAlloc_2923_, 3, v___y_2913_);
lean_ctor_set(v_reuseFailAlloc_2923_, 4, v___x_2917_);
v___x_2922_ = v_reuseFailAlloc_2923_;
goto v_reusejp_2921_;
}
v_reusejp_2921_:
{
return v___x_2922_;
}
}
}
}
v___jp_2932_:
{
lean_object* v___x_2934_; lean_object* v___x_2936_; 
v___x_2934_ = lean_nat_add(v___x_2931_, v___y_2933_);
lean_dec(v___y_2933_);
lean_dec(v___x_2931_);
if (v_isShared_2880_ == 0)
{
lean_ctor_set(v___x_2879_, 4, v_l_2901_);
lean_ctor_set(v___x_2879_, 3, v_l_2728_);
lean_ctor_set(v___x_2879_, 2, v_v_2727_);
lean_ctor_set(v___x_2879_, 1, v_k_2726_);
lean_ctor_set(v___x_2879_, 0, v___x_2934_);
v___x_2936_ = v___x_2879_;
goto v_reusejp_2935_;
}
else
{
lean_object* v_reuseFailAlloc_2940_; 
v_reuseFailAlloc_2940_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2940_, 0, v___x_2934_);
lean_ctor_set(v_reuseFailAlloc_2940_, 1, v_k_2726_);
lean_ctor_set(v_reuseFailAlloc_2940_, 2, v_v_2727_);
lean_ctor_set(v_reuseFailAlloc_2940_, 3, v_l_2728_);
lean_ctor_set(v_reuseFailAlloc_2940_, 4, v_l_2901_);
v___x_2936_ = v_reuseFailAlloc_2940_;
goto v_reusejp_2935_;
}
v_reusejp_2935_:
{
lean_object* v___x_2937_; 
v___x_2937_ = lean_nat_add(v___x_2735_, v_size_2885_);
if (lean_obj_tag(v_r_2902_) == 0)
{
lean_object* v_size_2938_; 
v_size_2938_ = lean_ctor_get(v_r_2902_, 0);
lean_inc(v_size_2938_);
v___y_2912_ = v___x_2937_;
v___y_2913_ = v___x_2936_;
v___y_2914_ = v_size_2938_;
goto v___jp_2911_;
}
else
{
lean_object* v___x_2939_; 
v___x_2939_ = lean_unsigned_to_nat(0u);
v___y_2912_ = v___x_2937_;
v___y_2913_ = v___x_2936_;
v___y_2914_ = v___x_2939_;
goto v___jp_2911_;
}
}
}
}
}
else
{
lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2954_; 
v___x_2949_ = lean_nat_add(v___x_2735_, v_size_2725_);
lean_dec(v_size_2725_);
v___x_2950_ = lean_nat_add(v___x_2949_, v_size_2885_);
lean_dec(v___x_2949_);
v___x_2951_ = lean_nat_add(v___x_2735_, v_size_2885_);
v___x_2952_ = lean_nat_add(v___x_2951_, v_size_2898_);
lean_dec(v___x_2951_);
if (v_isShared_2880_ == 0)
{
lean_ctor_set(v___x_2879_, 4, v_tree_2882_);
lean_ctor_set(v___x_2879_, 3, v_r_2729_);
lean_ctor_set(v___x_2879_, 2, v_v_2884_);
lean_ctor_set(v___x_2879_, 1, v_k_2883_);
lean_ctor_set(v___x_2879_, 0, v___x_2952_);
v___x_2954_ = v___x_2879_;
goto v_reusejp_2953_;
}
else
{
lean_object* v_reuseFailAlloc_2958_; 
v_reuseFailAlloc_2958_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2958_, 0, v___x_2952_);
lean_ctor_set(v_reuseFailAlloc_2958_, 1, v_k_2883_);
lean_ctor_set(v_reuseFailAlloc_2958_, 2, v_v_2884_);
lean_ctor_set(v_reuseFailAlloc_2958_, 3, v_r_2729_);
lean_ctor_set(v_reuseFailAlloc_2958_, 4, v_tree_2882_);
v___x_2954_ = v_reuseFailAlloc_2958_;
goto v_reusejp_2953_;
}
v_reusejp_2953_:
{
lean_object* v___x_2956_; 
if (v_isShared_2896_ == 0)
{
lean_ctor_set(v___x_2895_, 4, v___x_2954_);
lean_ctor_set(v___x_2895_, 0, v___x_2950_);
v___x_2956_ = v___x_2895_;
goto v_reusejp_2955_;
}
else
{
lean_object* v_reuseFailAlloc_2957_; 
v_reuseFailAlloc_2957_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2957_, 0, v___x_2950_);
lean_ctor_set(v_reuseFailAlloc_2957_, 1, v_k_2726_);
lean_ctor_set(v_reuseFailAlloc_2957_, 2, v_v_2727_);
lean_ctor_set(v_reuseFailAlloc_2957_, 3, v_l_2728_);
lean_ctor_set(v_reuseFailAlloc_2957_, 4, v___x_2954_);
v___x_2956_ = v_reuseFailAlloc_2957_;
goto v_reusejp_2955_;
}
v_reusejp_2955_:
{
return v___x_2956_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_2728_) == 0)
{
lean_object* v___x_2966_; uint8_t v_isShared_2967_; uint8_t v_isSharedCheck_2988_; 
lean_inc_ref(v_l_2728_);
lean_inc(v_v_2727_);
lean_inc(v_k_2726_);
lean_inc(v_size_2725_);
v_isSharedCheck_2988_ = !lean_is_exclusive(v_l_2554_);
if (v_isSharedCheck_2988_ == 0)
{
lean_object* v_unused_2989_; lean_object* v_unused_2990_; lean_object* v_unused_2991_; lean_object* v_unused_2992_; lean_object* v_unused_2993_; 
v_unused_2989_ = lean_ctor_get(v_l_2554_, 4);
lean_dec(v_unused_2989_);
v_unused_2990_ = lean_ctor_get(v_l_2554_, 3);
lean_dec(v_unused_2990_);
v_unused_2991_ = lean_ctor_get(v_l_2554_, 2);
lean_dec(v_unused_2991_);
v_unused_2992_ = lean_ctor_get(v_l_2554_, 1);
lean_dec(v_unused_2992_);
v_unused_2993_ = lean_ctor_get(v_l_2554_, 0);
lean_dec(v_unused_2993_);
v___x_2966_ = v_l_2554_;
v_isShared_2967_ = v_isSharedCheck_2988_;
goto v_resetjp_2965_;
}
else
{
lean_dec(v_l_2554_);
v___x_2966_ = lean_box(0);
v_isShared_2967_ = v_isSharedCheck_2988_;
goto v_resetjp_2965_;
}
v_resetjp_2965_:
{
if (lean_obj_tag(v_r_2729_) == 0)
{
lean_object* v_k_2968_; lean_object* v_v_2969_; lean_object* v_size_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2974_; 
v_k_2968_ = lean_ctor_get(v___x_2881_, 0);
lean_inc(v_k_2968_);
v_v_2969_ = lean_ctor_get(v___x_2881_, 1);
lean_inc(v_v_2969_);
lean_dec_ref(v___x_2881_);
v_size_2970_ = lean_ctor_get(v_r_2729_, 0);
v___x_2971_ = lean_nat_add(v___x_2735_, v_size_2725_);
lean_dec(v_size_2725_);
v___x_2972_ = lean_nat_add(v___x_2735_, v_size_2970_);
if (v_isShared_2880_ == 0)
{
lean_ctor_set(v___x_2879_, 4, v_tree_2882_);
lean_ctor_set(v___x_2879_, 3, v_r_2729_);
lean_ctor_set(v___x_2879_, 2, v_v_2969_);
lean_ctor_set(v___x_2879_, 1, v_k_2968_);
lean_ctor_set(v___x_2879_, 0, v___x_2972_);
v___x_2974_ = v___x_2879_;
goto v_reusejp_2973_;
}
else
{
lean_object* v_reuseFailAlloc_2978_; 
v_reuseFailAlloc_2978_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2978_, 0, v___x_2972_);
lean_ctor_set(v_reuseFailAlloc_2978_, 1, v_k_2968_);
lean_ctor_set(v_reuseFailAlloc_2978_, 2, v_v_2969_);
lean_ctor_set(v_reuseFailAlloc_2978_, 3, v_r_2729_);
lean_ctor_set(v_reuseFailAlloc_2978_, 4, v_tree_2882_);
v___x_2974_ = v_reuseFailAlloc_2978_;
goto v_reusejp_2973_;
}
v_reusejp_2973_:
{
lean_object* v___x_2976_; 
if (v_isShared_2967_ == 0)
{
lean_ctor_set(v___x_2966_, 4, v___x_2974_);
lean_ctor_set(v___x_2966_, 0, v___x_2971_);
v___x_2976_ = v___x_2966_;
goto v_reusejp_2975_;
}
else
{
lean_object* v_reuseFailAlloc_2977_; 
v_reuseFailAlloc_2977_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2977_, 0, v___x_2971_);
lean_ctor_set(v_reuseFailAlloc_2977_, 1, v_k_2726_);
lean_ctor_set(v_reuseFailAlloc_2977_, 2, v_v_2727_);
lean_ctor_set(v_reuseFailAlloc_2977_, 3, v_l_2728_);
lean_ctor_set(v_reuseFailAlloc_2977_, 4, v___x_2974_);
v___x_2976_ = v_reuseFailAlloc_2977_;
goto v_reusejp_2975_;
}
v_reusejp_2975_:
{
return v___x_2976_;
}
}
}
else
{
lean_object* v_k_2979_; lean_object* v_v_2980_; lean_object* v___x_2981_; lean_object* v___x_2983_; 
lean_dec(v_size_2725_);
v_k_2979_ = lean_ctor_get(v___x_2881_, 0);
lean_inc(v_k_2979_);
v_v_2980_ = lean_ctor_get(v___x_2881_, 1);
lean_inc(v_v_2980_);
lean_dec_ref(v___x_2881_);
v___x_2981_ = lean_unsigned_to_nat(3u);
if (v_isShared_2880_ == 0)
{
lean_ctor_set(v___x_2879_, 4, v_r_2729_);
lean_ctor_set(v___x_2879_, 3, v_r_2729_);
lean_ctor_set(v___x_2879_, 2, v_v_2980_);
lean_ctor_set(v___x_2879_, 1, v_k_2979_);
lean_ctor_set(v___x_2879_, 0, v___x_2735_);
v___x_2983_ = v___x_2879_;
goto v_reusejp_2982_;
}
else
{
lean_object* v_reuseFailAlloc_2987_; 
v_reuseFailAlloc_2987_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2987_, 0, v___x_2735_);
lean_ctor_set(v_reuseFailAlloc_2987_, 1, v_k_2979_);
lean_ctor_set(v_reuseFailAlloc_2987_, 2, v_v_2980_);
lean_ctor_set(v_reuseFailAlloc_2987_, 3, v_r_2729_);
lean_ctor_set(v_reuseFailAlloc_2987_, 4, v_r_2729_);
v___x_2983_ = v_reuseFailAlloc_2987_;
goto v_reusejp_2982_;
}
v_reusejp_2982_:
{
lean_object* v___x_2985_; 
if (v_isShared_2967_ == 0)
{
lean_ctor_set(v___x_2966_, 4, v___x_2983_);
lean_ctor_set(v___x_2966_, 0, v___x_2981_);
v___x_2985_ = v___x_2966_;
goto v_reusejp_2984_;
}
else
{
lean_object* v_reuseFailAlloc_2986_; 
v_reuseFailAlloc_2986_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2986_, 0, v___x_2981_);
lean_ctor_set(v_reuseFailAlloc_2986_, 1, v_k_2726_);
lean_ctor_set(v_reuseFailAlloc_2986_, 2, v_v_2727_);
lean_ctor_set(v_reuseFailAlloc_2986_, 3, v_l_2728_);
lean_ctor_set(v_reuseFailAlloc_2986_, 4, v___x_2983_);
v___x_2985_ = v_reuseFailAlloc_2986_;
goto v_reusejp_2984_;
}
v_reusejp_2984_:
{
return v___x_2985_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2729_) == 0)
{
lean_object* v___x_2995_; uint8_t v_isShared_2996_; uint8_t v_isSharedCheck_3018_; 
lean_inc(v_l_2728_);
lean_inc(v_v_2727_);
lean_inc(v_k_2726_);
v_isSharedCheck_3018_ = !lean_is_exclusive(v_l_2554_);
if (v_isSharedCheck_3018_ == 0)
{
lean_object* v_unused_3019_; lean_object* v_unused_3020_; lean_object* v_unused_3021_; lean_object* v_unused_3022_; lean_object* v_unused_3023_; 
v_unused_3019_ = lean_ctor_get(v_l_2554_, 4);
lean_dec(v_unused_3019_);
v_unused_3020_ = lean_ctor_get(v_l_2554_, 3);
lean_dec(v_unused_3020_);
v_unused_3021_ = lean_ctor_get(v_l_2554_, 2);
lean_dec(v_unused_3021_);
v_unused_3022_ = lean_ctor_get(v_l_2554_, 1);
lean_dec(v_unused_3022_);
v_unused_3023_ = lean_ctor_get(v_l_2554_, 0);
lean_dec(v_unused_3023_);
v___x_2995_ = v_l_2554_;
v_isShared_2996_ = v_isSharedCheck_3018_;
goto v_resetjp_2994_;
}
else
{
lean_dec(v_l_2554_);
v___x_2995_ = lean_box(0);
v_isShared_2996_ = v_isSharedCheck_3018_;
goto v_resetjp_2994_;
}
v_resetjp_2994_:
{
lean_object* v_k_2997_; lean_object* v_v_2998_; lean_object* v_k_2999_; lean_object* v_v_3000_; lean_object* v___x_3002_; uint8_t v_isShared_3003_; uint8_t v_isSharedCheck_3014_; 
v_k_2997_ = lean_ctor_get(v___x_2881_, 0);
lean_inc(v_k_2997_);
v_v_2998_ = lean_ctor_get(v___x_2881_, 1);
lean_inc(v_v_2998_);
lean_dec_ref(v___x_2881_);
v_k_2999_ = lean_ctor_get(v_r_2729_, 1);
v_v_3000_ = lean_ctor_get(v_r_2729_, 2);
v_isSharedCheck_3014_ = !lean_is_exclusive(v_r_2729_);
if (v_isSharedCheck_3014_ == 0)
{
lean_object* v_unused_3015_; lean_object* v_unused_3016_; lean_object* v_unused_3017_; 
v_unused_3015_ = lean_ctor_get(v_r_2729_, 4);
lean_dec(v_unused_3015_);
v_unused_3016_ = lean_ctor_get(v_r_2729_, 3);
lean_dec(v_unused_3016_);
v_unused_3017_ = lean_ctor_get(v_r_2729_, 0);
lean_dec(v_unused_3017_);
v___x_3002_ = v_r_2729_;
v_isShared_3003_ = v_isSharedCheck_3014_;
goto v_resetjp_3001_;
}
else
{
lean_inc(v_v_3000_);
lean_inc(v_k_2999_);
lean_dec(v_r_2729_);
v___x_3002_ = lean_box(0);
v_isShared_3003_ = v_isSharedCheck_3014_;
goto v_resetjp_3001_;
}
v_resetjp_3001_:
{
lean_object* v___x_3004_; lean_object* v___x_3006_; 
v___x_3004_ = lean_unsigned_to_nat(3u);
if (v_isShared_3003_ == 0)
{
lean_ctor_set(v___x_3002_, 4, v_l_2728_);
lean_ctor_set(v___x_3002_, 3, v_l_2728_);
lean_ctor_set(v___x_3002_, 2, v_v_2727_);
lean_ctor_set(v___x_3002_, 1, v_k_2726_);
lean_ctor_set(v___x_3002_, 0, v___x_2735_);
v___x_3006_ = v___x_3002_;
goto v_reusejp_3005_;
}
else
{
lean_object* v_reuseFailAlloc_3013_; 
v_reuseFailAlloc_3013_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3013_, 0, v___x_2735_);
lean_ctor_set(v_reuseFailAlloc_3013_, 1, v_k_2726_);
lean_ctor_set(v_reuseFailAlloc_3013_, 2, v_v_2727_);
lean_ctor_set(v_reuseFailAlloc_3013_, 3, v_l_2728_);
lean_ctor_set(v_reuseFailAlloc_3013_, 4, v_l_2728_);
v___x_3006_ = v_reuseFailAlloc_3013_;
goto v_reusejp_3005_;
}
v_reusejp_3005_:
{
lean_object* v___x_3008_; 
if (v_isShared_2880_ == 0)
{
lean_ctor_set(v___x_2879_, 4, v_l_2728_);
lean_ctor_set(v___x_2879_, 3, v_l_2728_);
lean_ctor_set(v___x_2879_, 2, v_v_2998_);
lean_ctor_set(v___x_2879_, 1, v_k_2997_);
lean_ctor_set(v___x_2879_, 0, v___x_2735_);
v___x_3008_ = v___x_2879_;
goto v_reusejp_3007_;
}
else
{
lean_object* v_reuseFailAlloc_3012_; 
v_reuseFailAlloc_3012_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3012_, 0, v___x_2735_);
lean_ctor_set(v_reuseFailAlloc_3012_, 1, v_k_2997_);
lean_ctor_set(v_reuseFailAlloc_3012_, 2, v_v_2998_);
lean_ctor_set(v_reuseFailAlloc_3012_, 3, v_l_2728_);
lean_ctor_set(v_reuseFailAlloc_3012_, 4, v_l_2728_);
v___x_3008_ = v_reuseFailAlloc_3012_;
goto v_reusejp_3007_;
}
v_reusejp_3007_:
{
lean_object* v___x_3010_; 
if (v_isShared_2996_ == 0)
{
lean_ctor_set(v___x_2995_, 4, v___x_3008_);
lean_ctor_set(v___x_2995_, 3, v___x_3006_);
lean_ctor_set(v___x_2995_, 2, v_v_3000_);
lean_ctor_set(v___x_2995_, 1, v_k_2999_);
lean_ctor_set(v___x_2995_, 0, v___x_3004_);
v___x_3010_ = v___x_2995_;
goto v_reusejp_3009_;
}
else
{
lean_object* v_reuseFailAlloc_3011_; 
v_reuseFailAlloc_3011_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3011_, 0, v___x_3004_);
lean_ctor_set(v_reuseFailAlloc_3011_, 1, v_k_2999_);
lean_ctor_set(v_reuseFailAlloc_3011_, 2, v_v_3000_);
lean_ctor_set(v_reuseFailAlloc_3011_, 3, v___x_3006_);
lean_ctor_set(v_reuseFailAlloc_3011_, 4, v___x_3008_);
v___x_3010_ = v_reuseFailAlloc_3011_;
goto v_reusejp_3009_;
}
v_reusejp_3009_:
{
return v___x_3010_;
}
}
}
}
}
}
else
{
lean_object* v_k_3024_; lean_object* v_v_3025_; lean_object* v___x_3026_; lean_object* v___x_3028_; 
v_k_3024_ = lean_ctor_get(v___x_2881_, 0);
lean_inc(v_k_3024_);
v_v_3025_ = lean_ctor_get(v___x_2881_, 1);
lean_inc(v_v_3025_);
lean_dec_ref(v___x_2881_);
v___x_3026_ = lean_unsigned_to_nat(2u);
if (v_isShared_2880_ == 0)
{
lean_ctor_set(v___x_2879_, 4, v_r_2729_);
lean_ctor_set(v___x_2879_, 3, v_l_2554_);
lean_ctor_set(v___x_2879_, 2, v_v_3025_);
lean_ctor_set(v___x_2879_, 1, v_k_3024_);
lean_ctor_set(v___x_2879_, 0, v___x_3026_);
v___x_3028_ = v___x_2879_;
goto v_reusejp_3027_;
}
else
{
lean_object* v_reuseFailAlloc_3029_; 
v_reuseFailAlloc_3029_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3029_, 0, v___x_3026_);
lean_ctor_set(v_reuseFailAlloc_3029_, 1, v_k_3024_);
lean_ctor_set(v_reuseFailAlloc_3029_, 2, v_v_3025_);
lean_ctor_set(v_reuseFailAlloc_3029_, 3, v_l_2554_);
lean_ctor_set(v_reuseFailAlloc_3029_, 4, v_r_2729_);
v___x_3028_ = v_reuseFailAlloc_3029_;
goto v_reusejp_3027_;
}
v_reusejp_3027_:
{
return v___x_3028_;
}
}
}
}
}
}
}
else
{
return v_l_2554_;
}
}
else
{
return v_r_2555_;
}
}
}
else
{
lean_object* v_impl_3036_; lean_object* v___x_3037_; 
v_impl_3036_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_2550_, v_l_2554_);
v___x_3037_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_3036_) == 0)
{
if (lean_obj_tag(v_r_2555_) == 0)
{
lean_object* v_size_3038_; lean_object* v_size_3039_; lean_object* v_k_3040_; lean_object* v_v_3041_; lean_object* v_l_3042_; lean_object* v_r_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; uint8_t v___x_3046_; 
v_size_3038_ = lean_ctor_get(v_impl_3036_, 0);
v_size_3039_ = lean_ctor_get(v_r_2555_, 0);
v_k_3040_ = lean_ctor_get(v_r_2555_, 1);
v_v_3041_ = lean_ctor_get(v_r_2555_, 2);
v_l_3042_ = lean_ctor_get(v_r_2555_, 3);
lean_inc(v_l_3042_);
v_r_3043_ = lean_ctor_get(v_r_2555_, 4);
v___x_3044_ = lean_unsigned_to_nat(3u);
v___x_3045_ = lean_nat_mul(v___x_3044_, v_size_3038_);
v___x_3046_ = lean_nat_dec_lt(v___x_3045_, v_size_3039_);
lean_dec(v___x_3045_);
if (v___x_3046_ == 0)
{
lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3050_; 
lean_dec(v_l_3042_);
v___x_3047_ = lean_nat_add(v___x_3037_, v_size_3038_);
v___x_3048_ = lean_nat_add(v___x_3047_, v_size_3039_);
lean_dec(v___x_3047_);
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 3, v_impl_3036_);
lean_ctor_set(v___x_2557_, 0, v___x_3048_);
v___x_3050_ = v___x_2557_;
goto v_reusejp_3049_;
}
else
{
lean_object* v_reuseFailAlloc_3051_; 
v_reuseFailAlloc_3051_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3051_, 0, v___x_3048_);
lean_ctor_set(v_reuseFailAlloc_3051_, 1, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_3051_, 2, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_3051_, 3, v_impl_3036_);
lean_ctor_set(v_reuseFailAlloc_3051_, 4, v_r_2555_);
v___x_3050_ = v_reuseFailAlloc_3051_;
goto v_reusejp_3049_;
}
v_reusejp_3049_:
{
return v___x_3050_;
}
}
else
{
lean_object* v___x_3053_; uint8_t v_isShared_3054_; uint8_t v_isSharedCheck_3115_; 
lean_inc(v_r_3043_);
lean_inc(v_v_3041_);
lean_inc(v_k_3040_);
lean_inc(v_size_3039_);
v_isSharedCheck_3115_ = !lean_is_exclusive(v_r_2555_);
if (v_isSharedCheck_3115_ == 0)
{
lean_object* v_unused_3116_; lean_object* v_unused_3117_; lean_object* v_unused_3118_; lean_object* v_unused_3119_; lean_object* v_unused_3120_; 
v_unused_3116_ = lean_ctor_get(v_r_2555_, 4);
lean_dec(v_unused_3116_);
v_unused_3117_ = lean_ctor_get(v_r_2555_, 3);
lean_dec(v_unused_3117_);
v_unused_3118_ = lean_ctor_get(v_r_2555_, 2);
lean_dec(v_unused_3118_);
v_unused_3119_ = lean_ctor_get(v_r_2555_, 1);
lean_dec(v_unused_3119_);
v_unused_3120_ = lean_ctor_get(v_r_2555_, 0);
lean_dec(v_unused_3120_);
v___x_3053_ = v_r_2555_;
v_isShared_3054_ = v_isSharedCheck_3115_;
goto v_resetjp_3052_;
}
else
{
lean_dec(v_r_2555_);
v___x_3053_ = lean_box(0);
v_isShared_3054_ = v_isSharedCheck_3115_;
goto v_resetjp_3052_;
}
v_resetjp_3052_:
{
lean_object* v_size_3055_; lean_object* v_k_3056_; lean_object* v_v_3057_; lean_object* v_l_3058_; lean_object* v_r_3059_; lean_object* v_size_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; uint8_t v___x_3063_; 
v_size_3055_ = lean_ctor_get(v_l_3042_, 0);
v_k_3056_ = lean_ctor_get(v_l_3042_, 1);
v_v_3057_ = lean_ctor_get(v_l_3042_, 2);
v_l_3058_ = lean_ctor_get(v_l_3042_, 3);
v_r_3059_ = lean_ctor_get(v_l_3042_, 4);
v_size_3060_ = lean_ctor_get(v_r_3043_, 0);
v___x_3061_ = lean_unsigned_to_nat(2u);
v___x_3062_ = lean_nat_mul(v___x_3061_, v_size_3060_);
v___x_3063_ = lean_nat_dec_lt(v_size_3055_, v___x_3062_);
lean_dec(v___x_3062_);
if (v___x_3063_ == 0)
{
lean_object* v___x_3065_; uint8_t v_isShared_3066_; uint8_t v_isSharedCheck_3091_; 
lean_inc(v_r_3059_);
lean_inc(v_l_3058_);
lean_inc(v_v_3057_);
lean_inc(v_k_3056_);
v_isSharedCheck_3091_ = !lean_is_exclusive(v_l_3042_);
if (v_isSharedCheck_3091_ == 0)
{
lean_object* v_unused_3092_; lean_object* v_unused_3093_; lean_object* v_unused_3094_; lean_object* v_unused_3095_; lean_object* v_unused_3096_; 
v_unused_3092_ = lean_ctor_get(v_l_3042_, 4);
lean_dec(v_unused_3092_);
v_unused_3093_ = lean_ctor_get(v_l_3042_, 3);
lean_dec(v_unused_3093_);
v_unused_3094_ = lean_ctor_get(v_l_3042_, 2);
lean_dec(v_unused_3094_);
v_unused_3095_ = lean_ctor_get(v_l_3042_, 1);
lean_dec(v_unused_3095_);
v_unused_3096_ = lean_ctor_get(v_l_3042_, 0);
lean_dec(v_unused_3096_);
v___x_3065_ = v_l_3042_;
v_isShared_3066_ = v_isSharedCheck_3091_;
goto v_resetjp_3064_;
}
else
{
lean_dec(v_l_3042_);
v___x_3065_ = lean_box(0);
v_isShared_3066_ = v_isSharedCheck_3091_;
goto v_resetjp_3064_;
}
v_resetjp_3064_:
{
lean_object* v___x_3067_; lean_object* v___x_3068_; lean_object* v___y_3070_; lean_object* v___y_3071_; lean_object* v___y_3072_; lean_object* v___y_3081_; 
v___x_3067_ = lean_nat_add(v___x_3037_, v_size_3038_);
v___x_3068_ = lean_nat_add(v___x_3067_, v_size_3039_);
lean_dec(v_size_3039_);
if (lean_obj_tag(v_l_3058_) == 0)
{
lean_object* v_size_3089_; 
v_size_3089_ = lean_ctor_get(v_l_3058_, 0);
lean_inc(v_size_3089_);
v___y_3081_ = v_size_3089_;
goto v___jp_3080_;
}
else
{
lean_object* v___x_3090_; 
v___x_3090_ = lean_unsigned_to_nat(0u);
v___y_3081_ = v___x_3090_;
goto v___jp_3080_;
}
v___jp_3069_:
{
lean_object* v___x_3073_; lean_object* v___x_3075_; 
v___x_3073_ = lean_nat_add(v___y_3070_, v___y_3072_);
lean_dec(v___y_3072_);
lean_dec(v___y_3070_);
if (v_isShared_3066_ == 0)
{
lean_ctor_set(v___x_3065_, 4, v_r_3043_);
lean_ctor_set(v___x_3065_, 3, v_r_3059_);
lean_ctor_set(v___x_3065_, 2, v_v_3041_);
lean_ctor_set(v___x_3065_, 1, v_k_3040_);
lean_ctor_set(v___x_3065_, 0, v___x_3073_);
v___x_3075_ = v___x_3065_;
goto v_reusejp_3074_;
}
else
{
lean_object* v_reuseFailAlloc_3079_; 
v_reuseFailAlloc_3079_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3079_, 0, v___x_3073_);
lean_ctor_set(v_reuseFailAlloc_3079_, 1, v_k_3040_);
lean_ctor_set(v_reuseFailAlloc_3079_, 2, v_v_3041_);
lean_ctor_set(v_reuseFailAlloc_3079_, 3, v_r_3059_);
lean_ctor_set(v_reuseFailAlloc_3079_, 4, v_r_3043_);
v___x_3075_ = v_reuseFailAlloc_3079_;
goto v_reusejp_3074_;
}
v_reusejp_3074_:
{
lean_object* v___x_3077_; 
if (v_isShared_3054_ == 0)
{
lean_ctor_set(v___x_3053_, 4, v___x_3075_);
lean_ctor_set(v___x_3053_, 3, v___y_3071_);
lean_ctor_set(v___x_3053_, 2, v_v_3057_);
lean_ctor_set(v___x_3053_, 1, v_k_3056_);
lean_ctor_set(v___x_3053_, 0, v___x_3068_);
v___x_3077_ = v___x_3053_;
goto v_reusejp_3076_;
}
else
{
lean_object* v_reuseFailAlloc_3078_; 
v_reuseFailAlloc_3078_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3078_, 0, v___x_3068_);
lean_ctor_set(v_reuseFailAlloc_3078_, 1, v_k_3056_);
lean_ctor_set(v_reuseFailAlloc_3078_, 2, v_v_3057_);
lean_ctor_set(v_reuseFailAlloc_3078_, 3, v___y_3071_);
lean_ctor_set(v_reuseFailAlloc_3078_, 4, v___x_3075_);
v___x_3077_ = v_reuseFailAlloc_3078_;
goto v_reusejp_3076_;
}
v_reusejp_3076_:
{
return v___x_3077_;
}
}
}
v___jp_3080_:
{
lean_object* v___x_3082_; lean_object* v___x_3084_; 
v___x_3082_ = lean_nat_add(v___x_3067_, v___y_3081_);
lean_dec(v___y_3081_);
lean_dec(v___x_3067_);
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 4, v_l_3058_);
lean_ctor_set(v___x_2557_, 3, v_impl_3036_);
lean_ctor_set(v___x_2557_, 0, v___x_3082_);
v___x_3084_ = v___x_2557_;
goto v_reusejp_3083_;
}
else
{
lean_object* v_reuseFailAlloc_3088_; 
v_reuseFailAlloc_3088_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3088_, 0, v___x_3082_);
lean_ctor_set(v_reuseFailAlloc_3088_, 1, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_3088_, 2, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_3088_, 3, v_impl_3036_);
lean_ctor_set(v_reuseFailAlloc_3088_, 4, v_l_3058_);
v___x_3084_ = v_reuseFailAlloc_3088_;
goto v_reusejp_3083_;
}
v_reusejp_3083_:
{
lean_object* v___x_3085_; 
v___x_3085_ = lean_nat_add(v___x_3037_, v_size_3060_);
if (lean_obj_tag(v_r_3059_) == 0)
{
lean_object* v_size_3086_; 
v_size_3086_ = lean_ctor_get(v_r_3059_, 0);
lean_inc(v_size_3086_);
v___y_3070_ = v___x_3085_;
v___y_3071_ = v___x_3084_;
v___y_3072_ = v_size_3086_;
goto v___jp_3069_;
}
else
{
lean_object* v___x_3087_; 
v___x_3087_ = lean_unsigned_to_nat(0u);
v___y_3070_ = v___x_3085_;
v___y_3071_ = v___x_3084_;
v___y_3072_ = v___x_3087_;
goto v___jp_3069_;
}
}
}
}
}
else
{
lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3101_; 
lean_del_object(v___x_2557_);
v___x_3097_ = lean_nat_add(v___x_3037_, v_size_3038_);
v___x_3098_ = lean_nat_add(v___x_3097_, v_size_3039_);
lean_dec(v_size_3039_);
v___x_3099_ = lean_nat_add(v___x_3097_, v_size_3055_);
lean_dec(v___x_3097_);
lean_inc_ref(v_impl_3036_);
if (v_isShared_3054_ == 0)
{
lean_ctor_set(v___x_3053_, 4, v_l_3042_);
lean_ctor_set(v___x_3053_, 3, v_impl_3036_);
lean_ctor_set(v___x_3053_, 2, v_v_2553_);
lean_ctor_set(v___x_3053_, 1, v_k_2552_);
lean_ctor_set(v___x_3053_, 0, v___x_3099_);
v___x_3101_ = v___x_3053_;
goto v_reusejp_3100_;
}
else
{
lean_object* v_reuseFailAlloc_3114_; 
v_reuseFailAlloc_3114_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3114_, 0, v___x_3099_);
lean_ctor_set(v_reuseFailAlloc_3114_, 1, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_3114_, 2, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_3114_, 3, v_impl_3036_);
lean_ctor_set(v_reuseFailAlloc_3114_, 4, v_l_3042_);
v___x_3101_ = v_reuseFailAlloc_3114_;
goto v_reusejp_3100_;
}
v_reusejp_3100_:
{
lean_object* v___x_3103_; uint8_t v_isShared_3104_; uint8_t v_isSharedCheck_3108_; 
v_isSharedCheck_3108_ = !lean_is_exclusive(v_impl_3036_);
if (v_isSharedCheck_3108_ == 0)
{
lean_object* v_unused_3109_; lean_object* v_unused_3110_; lean_object* v_unused_3111_; lean_object* v_unused_3112_; lean_object* v_unused_3113_; 
v_unused_3109_ = lean_ctor_get(v_impl_3036_, 4);
lean_dec(v_unused_3109_);
v_unused_3110_ = lean_ctor_get(v_impl_3036_, 3);
lean_dec(v_unused_3110_);
v_unused_3111_ = lean_ctor_get(v_impl_3036_, 2);
lean_dec(v_unused_3111_);
v_unused_3112_ = lean_ctor_get(v_impl_3036_, 1);
lean_dec(v_unused_3112_);
v_unused_3113_ = lean_ctor_get(v_impl_3036_, 0);
lean_dec(v_unused_3113_);
v___x_3103_ = v_impl_3036_;
v_isShared_3104_ = v_isSharedCheck_3108_;
goto v_resetjp_3102_;
}
else
{
lean_dec(v_impl_3036_);
v___x_3103_ = lean_box(0);
v_isShared_3104_ = v_isSharedCheck_3108_;
goto v_resetjp_3102_;
}
v_resetjp_3102_:
{
lean_object* v___x_3106_; 
if (v_isShared_3104_ == 0)
{
lean_ctor_set(v___x_3103_, 4, v_r_3043_);
lean_ctor_set(v___x_3103_, 3, v___x_3101_);
lean_ctor_set(v___x_3103_, 2, v_v_3041_);
lean_ctor_set(v___x_3103_, 1, v_k_3040_);
lean_ctor_set(v___x_3103_, 0, v___x_3098_);
v___x_3106_ = v___x_3103_;
goto v_reusejp_3105_;
}
else
{
lean_object* v_reuseFailAlloc_3107_; 
v_reuseFailAlloc_3107_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3107_, 0, v___x_3098_);
lean_ctor_set(v_reuseFailAlloc_3107_, 1, v_k_3040_);
lean_ctor_set(v_reuseFailAlloc_3107_, 2, v_v_3041_);
lean_ctor_set(v_reuseFailAlloc_3107_, 3, v___x_3101_);
lean_ctor_set(v_reuseFailAlloc_3107_, 4, v_r_3043_);
v___x_3106_ = v_reuseFailAlloc_3107_;
goto v_reusejp_3105_;
}
v_reusejp_3105_:
{
return v___x_3106_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_3121_; lean_object* v___x_3122_; lean_object* v___x_3124_; 
v_size_3121_ = lean_ctor_get(v_impl_3036_, 0);
v___x_3122_ = lean_nat_add(v___x_3037_, v_size_3121_);
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 3, v_impl_3036_);
lean_ctor_set(v___x_2557_, 0, v___x_3122_);
v___x_3124_ = v___x_2557_;
goto v_reusejp_3123_;
}
else
{
lean_object* v_reuseFailAlloc_3125_; 
v_reuseFailAlloc_3125_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3125_, 0, v___x_3122_);
lean_ctor_set(v_reuseFailAlloc_3125_, 1, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_3125_, 2, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_3125_, 3, v_impl_3036_);
lean_ctor_set(v_reuseFailAlloc_3125_, 4, v_r_2555_);
v___x_3124_ = v_reuseFailAlloc_3125_;
goto v_reusejp_3123_;
}
v_reusejp_3123_:
{
return v___x_3124_;
}
}
}
else
{
if (lean_obj_tag(v_r_2555_) == 0)
{
lean_object* v_l_3126_; 
v_l_3126_ = lean_ctor_get(v_r_2555_, 3);
lean_inc(v_l_3126_);
if (lean_obj_tag(v_l_3126_) == 0)
{
lean_object* v_r_3127_; 
v_r_3127_ = lean_ctor_get(v_r_2555_, 4);
lean_inc(v_r_3127_);
if (lean_obj_tag(v_r_3127_) == 0)
{
lean_object* v_size_3128_; lean_object* v_k_3129_; lean_object* v_v_3130_; lean_object* v___x_3132_; uint8_t v_isShared_3133_; uint8_t v_isSharedCheck_3143_; 
v_size_3128_ = lean_ctor_get(v_r_2555_, 0);
v_k_3129_ = lean_ctor_get(v_r_2555_, 1);
v_v_3130_ = lean_ctor_get(v_r_2555_, 2);
v_isSharedCheck_3143_ = !lean_is_exclusive(v_r_2555_);
if (v_isSharedCheck_3143_ == 0)
{
lean_object* v_unused_3144_; lean_object* v_unused_3145_; 
v_unused_3144_ = lean_ctor_get(v_r_2555_, 4);
lean_dec(v_unused_3144_);
v_unused_3145_ = lean_ctor_get(v_r_2555_, 3);
lean_dec(v_unused_3145_);
v___x_3132_ = v_r_2555_;
v_isShared_3133_ = v_isSharedCheck_3143_;
goto v_resetjp_3131_;
}
else
{
lean_inc(v_v_3130_);
lean_inc(v_k_3129_);
lean_inc(v_size_3128_);
lean_dec(v_r_2555_);
v___x_3132_ = lean_box(0);
v_isShared_3133_ = v_isSharedCheck_3143_;
goto v_resetjp_3131_;
}
v_resetjp_3131_:
{
lean_object* v_size_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3138_; 
v_size_3134_ = lean_ctor_get(v_l_3126_, 0);
v___x_3135_ = lean_nat_add(v___x_3037_, v_size_3128_);
lean_dec(v_size_3128_);
v___x_3136_ = lean_nat_add(v___x_3037_, v_size_3134_);
if (v_isShared_3133_ == 0)
{
lean_ctor_set(v___x_3132_, 4, v_l_3126_);
lean_ctor_set(v___x_3132_, 3, v_impl_3036_);
lean_ctor_set(v___x_3132_, 2, v_v_2553_);
lean_ctor_set(v___x_3132_, 1, v_k_2552_);
lean_ctor_set(v___x_3132_, 0, v___x_3136_);
v___x_3138_ = v___x_3132_;
goto v_reusejp_3137_;
}
else
{
lean_object* v_reuseFailAlloc_3142_; 
v_reuseFailAlloc_3142_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3142_, 0, v___x_3136_);
lean_ctor_set(v_reuseFailAlloc_3142_, 1, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_3142_, 2, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_3142_, 3, v_impl_3036_);
lean_ctor_set(v_reuseFailAlloc_3142_, 4, v_l_3126_);
v___x_3138_ = v_reuseFailAlloc_3142_;
goto v_reusejp_3137_;
}
v_reusejp_3137_:
{
lean_object* v___x_3140_; 
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 4, v_r_3127_);
lean_ctor_set(v___x_2557_, 3, v___x_3138_);
lean_ctor_set(v___x_2557_, 2, v_v_3130_);
lean_ctor_set(v___x_2557_, 1, v_k_3129_);
lean_ctor_set(v___x_2557_, 0, v___x_3135_);
v___x_3140_ = v___x_2557_;
goto v_reusejp_3139_;
}
else
{
lean_object* v_reuseFailAlloc_3141_; 
v_reuseFailAlloc_3141_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3141_, 0, v___x_3135_);
lean_ctor_set(v_reuseFailAlloc_3141_, 1, v_k_3129_);
lean_ctor_set(v_reuseFailAlloc_3141_, 2, v_v_3130_);
lean_ctor_set(v_reuseFailAlloc_3141_, 3, v___x_3138_);
lean_ctor_set(v_reuseFailAlloc_3141_, 4, v_r_3127_);
v___x_3140_ = v_reuseFailAlloc_3141_;
goto v_reusejp_3139_;
}
v_reusejp_3139_:
{
return v___x_3140_;
}
}
}
}
else
{
lean_object* v_k_3146_; lean_object* v_v_3147_; lean_object* v___x_3149_; uint8_t v_isShared_3150_; uint8_t v_isSharedCheck_3170_; 
v_k_3146_ = lean_ctor_get(v_r_2555_, 1);
v_v_3147_ = lean_ctor_get(v_r_2555_, 2);
v_isSharedCheck_3170_ = !lean_is_exclusive(v_r_2555_);
if (v_isSharedCheck_3170_ == 0)
{
lean_object* v_unused_3171_; lean_object* v_unused_3172_; lean_object* v_unused_3173_; 
v_unused_3171_ = lean_ctor_get(v_r_2555_, 4);
lean_dec(v_unused_3171_);
v_unused_3172_ = lean_ctor_get(v_r_2555_, 3);
lean_dec(v_unused_3172_);
v_unused_3173_ = lean_ctor_get(v_r_2555_, 0);
lean_dec(v_unused_3173_);
v___x_3149_ = v_r_2555_;
v_isShared_3150_ = v_isSharedCheck_3170_;
goto v_resetjp_3148_;
}
else
{
lean_inc(v_v_3147_);
lean_inc(v_k_3146_);
lean_dec(v_r_2555_);
v___x_3149_ = lean_box(0);
v_isShared_3150_ = v_isSharedCheck_3170_;
goto v_resetjp_3148_;
}
v_resetjp_3148_:
{
lean_object* v_k_3151_; lean_object* v_v_3152_; lean_object* v___x_3154_; uint8_t v_isShared_3155_; uint8_t v_isSharedCheck_3166_; 
v_k_3151_ = lean_ctor_get(v_l_3126_, 1);
v_v_3152_ = lean_ctor_get(v_l_3126_, 2);
v_isSharedCheck_3166_ = !lean_is_exclusive(v_l_3126_);
if (v_isSharedCheck_3166_ == 0)
{
lean_object* v_unused_3167_; lean_object* v_unused_3168_; lean_object* v_unused_3169_; 
v_unused_3167_ = lean_ctor_get(v_l_3126_, 4);
lean_dec(v_unused_3167_);
v_unused_3168_ = lean_ctor_get(v_l_3126_, 3);
lean_dec(v_unused_3168_);
v_unused_3169_ = lean_ctor_get(v_l_3126_, 0);
lean_dec(v_unused_3169_);
v___x_3154_ = v_l_3126_;
v_isShared_3155_ = v_isSharedCheck_3166_;
goto v_resetjp_3153_;
}
else
{
lean_inc(v_v_3152_);
lean_inc(v_k_3151_);
lean_dec(v_l_3126_);
v___x_3154_ = lean_box(0);
v_isShared_3155_ = v_isSharedCheck_3166_;
goto v_resetjp_3153_;
}
v_resetjp_3153_:
{
lean_object* v___x_3156_; lean_object* v___x_3158_; 
v___x_3156_ = lean_unsigned_to_nat(3u);
if (v_isShared_3155_ == 0)
{
lean_ctor_set(v___x_3154_, 4, v_r_3127_);
lean_ctor_set(v___x_3154_, 3, v_r_3127_);
lean_ctor_set(v___x_3154_, 2, v_v_2553_);
lean_ctor_set(v___x_3154_, 1, v_k_2552_);
lean_ctor_set(v___x_3154_, 0, v___x_3037_);
v___x_3158_ = v___x_3154_;
goto v_reusejp_3157_;
}
else
{
lean_object* v_reuseFailAlloc_3165_; 
v_reuseFailAlloc_3165_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3165_, 0, v___x_3037_);
lean_ctor_set(v_reuseFailAlloc_3165_, 1, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_3165_, 2, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_3165_, 3, v_r_3127_);
lean_ctor_set(v_reuseFailAlloc_3165_, 4, v_r_3127_);
v___x_3158_ = v_reuseFailAlloc_3165_;
goto v_reusejp_3157_;
}
v_reusejp_3157_:
{
lean_object* v___x_3160_; 
if (v_isShared_3150_ == 0)
{
lean_ctor_set(v___x_3149_, 3, v_r_3127_);
lean_ctor_set(v___x_3149_, 0, v___x_3037_);
v___x_3160_ = v___x_3149_;
goto v_reusejp_3159_;
}
else
{
lean_object* v_reuseFailAlloc_3164_; 
v_reuseFailAlloc_3164_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3164_, 0, v___x_3037_);
lean_ctor_set(v_reuseFailAlloc_3164_, 1, v_k_3146_);
lean_ctor_set(v_reuseFailAlloc_3164_, 2, v_v_3147_);
lean_ctor_set(v_reuseFailAlloc_3164_, 3, v_r_3127_);
lean_ctor_set(v_reuseFailAlloc_3164_, 4, v_r_3127_);
v___x_3160_ = v_reuseFailAlloc_3164_;
goto v_reusejp_3159_;
}
v_reusejp_3159_:
{
lean_object* v___x_3162_; 
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 4, v___x_3160_);
lean_ctor_set(v___x_2557_, 3, v___x_3158_);
lean_ctor_set(v___x_2557_, 2, v_v_3152_);
lean_ctor_set(v___x_2557_, 1, v_k_3151_);
lean_ctor_set(v___x_2557_, 0, v___x_3156_);
v___x_3162_ = v___x_2557_;
goto v_reusejp_3161_;
}
else
{
lean_object* v_reuseFailAlloc_3163_; 
v_reuseFailAlloc_3163_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3163_, 0, v___x_3156_);
lean_ctor_set(v_reuseFailAlloc_3163_, 1, v_k_3151_);
lean_ctor_set(v_reuseFailAlloc_3163_, 2, v_v_3152_);
lean_ctor_set(v_reuseFailAlloc_3163_, 3, v___x_3158_);
lean_ctor_set(v_reuseFailAlloc_3163_, 4, v___x_3160_);
v___x_3162_ = v_reuseFailAlloc_3163_;
goto v_reusejp_3161_;
}
v_reusejp_3161_:
{
return v___x_3162_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_3174_; 
v_r_3174_ = lean_ctor_get(v_r_2555_, 4);
lean_inc(v_r_3174_);
if (lean_obj_tag(v_r_3174_) == 0)
{
lean_object* v_k_3175_; lean_object* v_v_3176_; lean_object* v___x_3178_; uint8_t v_isShared_3179_; uint8_t v_isSharedCheck_3187_; 
v_k_3175_ = lean_ctor_get(v_r_2555_, 1);
v_v_3176_ = lean_ctor_get(v_r_2555_, 2);
v_isSharedCheck_3187_ = !lean_is_exclusive(v_r_2555_);
if (v_isSharedCheck_3187_ == 0)
{
lean_object* v_unused_3188_; lean_object* v_unused_3189_; lean_object* v_unused_3190_; 
v_unused_3188_ = lean_ctor_get(v_r_2555_, 4);
lean_dec(v_unused_3188_);
v_unused_3189_ = lean_ctor_get(v_r_2555_, 3);
lean_dec(v_unused_3189_);
v_unused_3190_ = lean_ctor_get(v_r_2555_, 0);
lean_dec(v_unused_3190_);
v___x_3178_ = v_r_2555_;
v_isShared_3179_ = v_isSharedCheck_3187_;
goto v_resetjp_3177_;
}
else
{
lean_inc(v_v_3176_);
lean_inc(v_k_3175_);
lean_dec(v_r_2555_);
v___x_3178_ = lean_box(0);
v_isShared_3179_ = v_isSharedCheck_3187_;
goto v_resetjp_3177_;
}
v_resetjp_3177_:
{
lean_object* v___x_3180_; lean_object* v___x_3182_; 
v___x_3180_ = lean_unsigned_to_nat(3u);
if (v_isShared_3179_ == 0)
{
lean_ctor_set(v___x_3178_, 4, v_l_3126_);
lean_ctor_set(v___x_3178_, 2, v_v_2553_);
lean_ctor_set(v___x_3178_, 1, v_k_2552_);
lean_ctor_set(v___x_3178_, 0, v___x_3037_);
v___x_3182_ = v___x_3178_;
goto v_reusejp_3181_;
}
else
{
lean_object* v_reuseFailAlloc_3186_; 
v_reuseFailAlloc_3186_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3186_, 0, v___x_3037_);
lean_ctor_set(v_reuseFailAlloc_3186_, 1, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_3186_, 2, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_3186_, 3, v_l_3126_);
lean_ctor_set(v_reuseFailAlloc_3186_, 4, v_l_3126_);
v___x_3182_ = v_reuseFailAlloc_3186_;
goto v_reusejp_3181_;
}
v_reusejp_3181_:
{
lean_object* v___x_3184_; 
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 4, v_r_3174_);
lean_ctor_set(v___x_2557_, 3, v___x_3182_);
lean_ctor_set(v___x_2557_, 2, v_v_3176_);
lean_ctor_set(v___x_2557_, 1, v_k_3175_);
lean_ctor_set(v___x_2557_, 0, v___x_3180_);
v___x_3184_ = v___x_2557_;
goto v_reusejp_3183_;
}
else
{
lean_object* v_reuseFailAlloc_3185_; 
v_reuseFailAlloc_3185_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3185_, 0, v___x_3180_);
lean_ctor_set(v_reuseFailAlloc_3185_, 1, v_k_3175_);
lean_ctor_set(v_reuseFailAlloc_3185_, 2, v_v_3176_);
lean_ctor_set(v_reuseFailAlloc_3185_, 3, v___x_3182_);
lean_ctor_set(v_reuseFailAlloc_3185_, 4, v_r_3174_);
v___x_3184_ = v_reuseFailAlloc_3185_;
goto v_reusejp_3183_;
}
v_reusejp_3183_:
{
return v___x_3184_;
}
}
}
}
else
{
lean_object* v_size_3191_; lean_object* v_k_3192_; lean_object* v_v_3193_; lean_object* v___x_3195_; uint8_t v_isShared_3196_; uint8_t v_isSharedCheck_3204_; 
v_size_3191_ = lean_ctor_get(v_r_2555_, 0);
v_k_3192_ = lean_ctor_get(v_r_2555_, 1);
v_v_3193_ = lean_ctor_get(v_r_2555_, 2);
v_isSharedCheck_3204_ = !lean_is_exclusive(v_r_2555_);
if (v_isSharedCheck_3204_ == 0)
{
lean_object* v_unused_3205_; lean_object* v_unused_3206_; 
v_unused_3205_ = lean_ctor_get(v_r_2555_, 4);
lean_dec(v_unused_3205_);
v_unused_3206_ = lean_ctor_get(v_r_2555_, 3);
lean_dec(v_unused_3206_);
v___x_3195_ = v_r_2555_;
v_isShared_3196_ = v_isSharedCheck_3204_;
goto v_resetjp_3194_;
}
else
{
lean_inc(v_v_3193_);
lean_inc(v_k_3192_);
lean_inc(v_size_3191_);
lean_dec(v_r_2555_);
v___x_3195_ = lean_box(0);
v_isShared_3196_ = v_isSharedCheck_3204_;
goto v_resetjp_3194_;
}
v_resetjp_3194_:
{
lean_object* v___x_3198_; 
if (v_isShared_3196_ == 0)
{
lean_ctor_set(v___x_3195_, 3, v_r_3174_);
v___x_3198_ = v___x_3195_;
goto v_reusejp_3197_;
}
else
{
lean_object* v_reuseFailAlloc_3203_; 
v_reuseFailAlloc_3203_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3203_, 0, v_size_3191_);
lean_ctor_set(v_reuseFailAlloc_3203_, 1, v_k_3192_);
lean_ctor_set(v_reuseFailAlloc_3203_, 2, v_v_3193_);
lean_ctor_set(v_reuseFailAlloc_3203_, 3, v_r_3174_);
lean_ctor_set(v_reuseFailAlloc_3203_, 4, v_r_3174_);
v___x_3198_ = v_reuseFailAlloc_3203_;
goto v_reusejp_3197_;
}
v_reusejp_3197_:
{
lean_object* v___x_3199_; lean_object* v___x_3201_; 
v___x_3199_ = lean_unsigned_to_nat(2u);
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 4, v___x_3198_);
lean_ctor_set(v___x_2557_, 3, v_r_3174_);
lean_ctor_set(v___x_2557_, 0, v___x_3199_);
v___x_3201_ = v___x_2557_;
goto v_reusejp_3200_;
}
else
{
lean_object* v_reuseFailAlloc_3202_; 
v_reuseFailAlloc_3202_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3202_, 0, v___x_3199_);
lean_ctor_set(v_reuseFailAlloc_3202_, 1, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_3202_, 2, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_3202_, 3, v_r_3174_);
lean_ctor_set(v_reuseFailAlloc_3202_, 4, v___x_3198_);
v___x_3201_ = v_reuseFailAlloc_3202_;
goto v_reusejp_3200_;
}
v_reusejp_3200_:
{
return v___x_3201_;
}
}
}
}
}
}
else
{
lean_object* v___x_3208_; 
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 3, v_r_2555_);
lean_ctor_set(v___x_2557_, 0, v___x_3037_);
v___x_3208_ = v___x_2557_;
goto v_reusejp_3207_;
}
else
{
lean_object* v_reuseFailAlloc_3209_; 
v_reuseFailAlloc_3209_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3209_, 0, v___x_3037_);
lean_ctor_set(v_reuseFailAlloc_3209_, 1, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_3209_, 2, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_3209_, 3, v_r_2555_);
lean_ctor_set(v_reuseFailAlloc_3209_, 4, v_r_2555_);
v___x_3208_ = v_reuseFailAlloc_3209_;
goto v_reusejp_3207_;
}
v_reusejp_3207_:
{
return v___x_3208_;
}
}
}
}
}
}
else
{
return v_t_2551_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg___boxed(lean_object* v_k_3212_, lean_object* v_t_3213_){
_start:
{
lean_object* v_res_3214_; 
v_res_3214_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_3212_, v_t_3213_);
lean_dec(v_k_3212_);
return v_res_3214_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_eraseJoinPointDecl(lean_object* v_ctx_3215_, lean_object* v_j_3216_){
_start:
{
lean_object* v_vars_3217_; lean_object* v_jps_3218_; lean_object* v___x_3220_; uint8_t v_isShared_3221_; uint8_t v_isSharedCheck_3226_; 
v_vars_3217_ = lean_ctor_get(v_ctx_3215_, 0);
v_jps_3218_ = lean_ctor_get(v_ctx_3215_, 1);
v_isSharedCheck_3226_ = !lean_is_exclusive(v_ctx_3215_);
if (v_isSharedCheck_3226_ == 0)
{
v___x_3220_ = v_ctx_3215_;
v_isShared_3221_ = v_isSharedCheck_3226_;
goto v_resetjp_3219_;
}
else
{
lean_inc(v_jps_3218_);
lean_inc(v_vars_3217_);
lean_dec(v_ctx_3215_);
v___x_3220_ = lean_box(0);
v_isShared_3221_ = v_isSharedCheck_3226_;
goto v_resetjp_3219_;
}
v_resetjp_3219_:
{
lean_object* v___x_3222_; lean_object* v___x_3224_; 
v___x_3222_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_j_3216_, v_jps_3218_);
if (v_isShared_3221_ == 0)
{
lean_ctor_set(v___x_3220_, 1, v___x_3222_);
v___x_3224_ = v___x_3220_;
goto v_reusejp_3223_;
}
else
{
lean_object* v_reuseFailAlloc_3225_; 
v_reuseFailAlloc_3225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3225_, 0, v_vars_3217_);
lean_ctor_set(v_reuseFailAlloc_3225_, 1, v___x_3222_);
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
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_eraseJoinPointDecl___boxed(lean_object* v_ctx_3227_, lean_object* v_j_3228_){
_start:
{
lean_object* v_res_3229_; 
v_res_3229_ = l_Lean_IR_LocalContext_eraseJoinPointDecl(v_ctx_3227_, v_j_3228_);
lean_dec(v_j_3228_);
return v_res_3229_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0(lean_object* v_00_u03b2_3230_, lean_object* v_k_3231_, lean_object* v_t_3232_, lean_object* v_h_3233_){
_start:
{
lean_object* v___x_3234_; 
v___x_3234_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_3231_, v_t_3232_);
return v___x_3234_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___boxed(lean_object* v_00_u03b2_3235_, lean_object* v_k_3236_, lean_object* v_t_3237_, lean_object* v_h_3238_){
_start:
{
lean_object* v_res_3239_; 
v_res_3239_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0(v_00_u03b2_3235_, v_k_3236_, v_t_3237_, v_h_3238_);
lean_dec(v_k_3236_);
return v_res_3239_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getType(lean_object* v_ctx_3240_, lean_object* v_x_3241_){
_start:
{
lean_object* v_vars_3242_; lean_object* v___x_3243_; 
v_vars_3242_ = lean_ctor_get(v_ctx_3240_, 0);
v___x_3243_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_3242_, v_x_3241_);
if (lean_obj_tag(v___x_3243_) == 1)
{
lean_object* v_val_3244_; lean_object* v___x_3246_; uint8_t v_isShared_3247_; uint8_t v_isSharedCheck_3252_; 
v_val_3244_ = lean_ctor_get(v___x_3243_, 0);
v_isSharedCheck_3252_ = !lean_is_exclusive(v___x_3243_);
if (v_isSharedCheck_3252_ == 0)
{
v___x_3246_ = v___x_3243_;
v_isShared_3247_ = v_isSharedCheck_3252_;
goto v_resetjp_3245_;
}
else
{
lean_inc(v_val_3244_);
lean_dec(v___x_3243_);
v___x_3246_ = lean_box(0);
v_isShared_3247_ = v_isSharedCheck_3252_;
goto v_resetjp_3245_;
}
v_resetjp_3245_:
{
lean_object* v_a_3248_; lean_object* v___x_3250_; 
v_a_3248_ = lean_ctor_get(v_val_3244_, 0);
lean_inc(v_a_3248_);
lean_dec(v_val_3244_);
if (v_isShared_3247_ == 0)
{
lean_ctor_set(v___x_3246_, 0, v_a_3248_);
v___x_3250_ = v___x_3246_;
goto v_reusejp_3249_;
}
else
{
lean_object* v_reuseFailAlloc_3251_; 
v_reuseFailAlloc_3251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3251_, 0, v_a_3248_);
v___x_3250_ = v_reuseFailAlloc_3251_;
goto v_reusejp_3249_;
}
v_reusejp_3249_:
{
return v___x_3250_;
}
}
}
else
{
lean_object* v___x_3253_; 
lean_dec(v___x_3243_);
v___x_3253_ = lean_box(0);
return v___x_3253_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getType___boxed(lean_object* v_ctx_3254_, lean_object* v_x_3255_){
_start:
{
lean_object* v_res_3256_; 
v_res_3256_ = l_Lean_IR_LocalContext_getType(v_ctx_3254_, v_x_3255_);
lean_dec(v_x_3255_);
lean_dec_ref(v_ctx_3254_);
return v_res_3256_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getValue(lean_object* v_ctx_3257_, lean_object* v_x_3258_){
_start:
{
lean_object* v_vars_3259_; lean_object* v___x_3260_; 
v_vars_3259_ = lean_ctor_get(v_ctx_3257_, 0);
v___x_3260_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_3259_, v_x_3258_);
if (lean_obj_tag(v___x_3260_) == 1)
{
lean_object* v_val_3261_; lean_object* v___x_3263_; uint8_t v_isShared_3264_; uint8_t v_isSharedCheck_3270_; 
v_val_3261_ = lean_ctor_get(v___x_3260_, 0);
v_isSharedCheck_3270_ = !lean_is_exclusive(v___x_3260_);
if (v_isSharedCheck_3270_ == 0)
{
v___x_3263_ = v___x_3260_;
v_isShared_3264_ = v_isSharedCheck_3270_;
goto v_resetjp_3262_;
}
else
{
lean_inc(v_val_3261_);
lean_dec(v___x_3260_);
v___x_3263_ = lean_box(0);
v_isShared_3264_ = v_isSharedCheck_3270_;
goto v_resetjp_3262_;
}
v_resetjp_3262_:
{
if (lean_obj_tag(v_val_3261_) == 1)
{
lean_object* v_a_3265_; lean_object* v___x_3267_; 
v_a_3265_ = lean_ctor_get(v_val_3261_, 1);
lean_inc_ref(v_a_3265_);
lean_dec_ref_known(v_val_3261_, 2);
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
else
{
lean_object* v___x_3269_; 
lean_del_object(v___x_3263_);
lean_dec(v_val_3261_);
v___x_3269_ = lean_box(0);
return v___x_3269_;
}
}
}
else
{
lean_object* v___x_3271_; 
lean_dec(v___x_3260_);
v___x_3271_ = lean_box(0);
return v___x_3271_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getValue___boxed(lean_object* v_ctx_3272_, lean_object* v_x_3273_){
_start:
{
lean_object* v_res_3274_; 
v_res_3274_ = l_Lean_IR_LocalContext_getValue(v_ctx_3272_, v_x_3273_);
lean_dec(v_x_3273_);
lean_dec_ref(v_ctx_3272_);
return v_res_3274_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_VarId_alphaEqv(lean_object* v_00_u03c1_3275_, lean_object* v_v_u2081_3276_, lean_object* v_v_u2082_3277_){
_start:
{
lean_object* v___x_3278_; 
v___x_3278_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_00_u03c1_3275_, v_v_u2081_3276_);
if (lean_obj_tag(v___x_3278_) == 0)
{
uint8_t v___x_3279_; 
v___x_3279_ = lean_nat_dec_eq(v_v_u2081_3276_, v_v_u2082_3277_);
return v___x_3279_;
}
else
{
lean_object* v_val_3280_; uint8_t v___x_3281_; 
v_val_3280_ = lean_ctor_get(v___x_3278_, 0);
lean_inc(v_val_3280_);
lean_dec_ref_known(v___x_3278_, 1);
v___x_3281_ = lean_nat_dec_eq(v_val_3280_, v_v_u2082_3277_);
lean_dec(v_val_3280_);
return v___x_3281_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_VarId_alphaEqv___boxed(lean_object* v_00_u03c1_3282_, lean_object* v_v_u2081_3283_, lean_object* v_v_u2082_3284_){
_start:
{
uint8_t v_res_3285_; lean_object* v_r_3286_; 
v_res_3285_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3282_, v_v_u2081_3283_, v_v_u2082_3284_);
lean_dec(v_v_u2082_3284_);
lean_dec(v_v_u2081_3283_);
lean_dec(v_00_u03c1_3282_);
v_r_3286_ = lean_box(v_res_3285_);
return v_r_3286_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Arg_alphaEqv(lean_object* v_00_u03c1_3289_, lean_object* v_x_3290_, lean_object* v_x_3291_){
_start:
{
if (lean_obj_tag(v_x_3290_) == 0)
{
if (lean_obj_tag(v_x_3291_) == 0)
{
lean_object* v_id_3292_; lean_object* v_id_3293_; uint8_t v___x_3294_; 
v_id_3292_ = lean_ctor_get(v_x_3290_, 0);
v_id_3293_ = lean_ctor_get(v_x_3291_, 0);
v___x_3294_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3289_, v_id_3292_, v_id_3293_);
return v___x_3294_;
}
else
{
uint8_t v___x_3295_; 
v___x_3295_ = 0;
return v___x_3295_;
}
}
else
{
if (lean_obj_tag(v_x_3291_) == 1)
{
uint8_t v___x_3296_; 
v___x_3296_ = 1;
return v___x_3296_;
}
else
{
uint8_t v___x_3297_; 
v___x_3297_ = 0;
return v___x_3297_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_alphaEqv___boxed(lean_object* v_00_u03c1_3298_, lean_object* v_x_3299_, lean_object* v_x_3300_){
_start:
{
uint8_t v_res_3301_; lean_object* v_r_3302_; 
v_res_3301_ = l_Lean_IR_Arg_alphaEqv(v_00_u03c1_3298_, v_x_3299_, v_x_3300_);
lean_dec(v_x_3300_);
lean_dec(v_x_3299_);
lean_dec(v_00_u03c1_3298_);
v_r_3302_ = lean_box(v_res_3301_);
return v_r_3302_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(lean_object* v_00_u03c1_3305_, lean_object* v_xs_3306_, lean_object* v_ys_3307_, lean_object* v_x_3308_){
_start:
{
lean_object* v_zero_3309_; uint8_t v_isZero_3310_; 
v_zero_3309_ = lean_unsigned_to_nat(0u);
v_isZero_3310_ = lean_nat_dec_eq(v_x_3308_, v_zero_3309_);
if (v_isZero_3310_ == 1)
{
lean_dec(v_x_3308_);
return v_isZero_3310_;
}
else
{
lean_object* v_one_3311_; lean_object* v_n_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; uint8_t v___x_3315_; 
v_one_3311_ = lean_unsigned_to_nat(1u);
v_n_3312_ = lean_nat_sub(v_x_3308_, v_one_3311_);
lean_dec(v_x_3308_);
v___x_3313_ = lean_array_fget_borrowed(v_xs_3306_, v_n_3312_);
v___x_3314_ = lean_array_fget_borrowed(v_ys_3307_, v_n_3312_);
v___x_3315_ = l_Lean_IR_Arg_alphaEqv(v_00_u03c1_3305_, v___x_3313_, v___x_3314_);
if (v___x_3315_ == 0)
{
lean_dec(v_n_3312_);
return v___x_3315_;
}
else
{
v_x_3308_ = v_n_3312_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg___boxed(lean_object* v_00_u03c1_3317_, lean_object* v_xs_3318_, lean_object* v_ys_3319_, lean_object* v_x_3320_){
_start:
{
uint8_t v_res_3321_; lean_object* v_r_3322_; 
v_res_3321_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(v_00_u03c1_3317_, v_xs_3318_, v_ys_3319_, v_x_3320_);
lean_dec_ref(v_ys_3319_);
lean_dec_ref(v_xs_3318_);
lean_dec(v_00_u03c1_3317_);
v_r_3322_ = lean_box(v_res_3321_);
return v_r_3322_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_args_alphaEqv(lean_object* v_00_u03c1_3323_, lean_object* v_args_u2081_3324_, lean_object* v_args_u2082_3325_){
_start:
{
lean_object* v___x_3326_; lean_object* v___x_3327_; uint8_t v___x_3328_; 
v___x_3326_ = lean_array_get_size(v_args_u2081_3324_);
v___x_3327_ = lean_array_get_size(v_args_u2082_3325_);
v___x_3328_ = lean_nat_dec_eq(v___x_3326_, v___x_3327_);
if (v___x_3328_ == 0)
{
return v___x_3328_;
}
else
{
uint8_t v___x_3329_; 
v___x_3329_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(v_00_u03c1_3323_, v_args_u2081_3324_, v_args_u2082_3325_, v___x_3326_);
return v___x_3329_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_args_alphaEqv___boxed(lean_object* v_00_u03c1_3330_, lean_object* v_args_u2081_3331_, lean_object* v_args_u2082_3332_){
_start:
{
uint8_t v_res_3333_; lean_object* v_r_3334_; 
v_res_3333_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3330_, v_args_u2081_3331_, v_args_u2082_3332_);
lean_dec_ref(v_args_u2082_3332_);
lean_dec_ref(v_args_u2081_3331_);
lean_dec(v_00_u03c1_3330_);
v_r_3334_ = lean_box(v_res_3333_);
return v_r_3334_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0(lean_object* v_00_u03c1_3335_, lean_object* v_xs_3336_, lean_object* v_ys_3337_, lean_object* v_hsz_3338_, lean_object* v_x_3339_, lean_object* v_x_3340_){
_start:
{
uint8_t v___x_3341_; 
v___x_3341_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(v_00_u03c1_3335_, v_xs_3336_, v_ys_3337_, v_x_3339_);
return v___x_3341_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___boxed(lean_object* v_00_u03c1_3342_, lean_object* v_xs_3343_, lean_object* v_ys_3344_, lean_object* v_hsz_3345_, lean_object* v_x_3346_, lean_object* v_x_3347_){
_start:
{
uint8_t v_res_3348_; lean_object* v_r_3349_; 
v_res_3348_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0(v_00_u03c1_3342_, v_xs_3343_, v_ys_3344_, v_hsz_3345_, v_x_3346_, v_x_3347_);
lean_dec_ref(v_ys_3344_);
lean_dec_ref(v_xs_3343_);
lean_dec(v_00_u03c1_3342_);
v_r_3349_ = lean_box(v_res_3348_);
return v_r_3349_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Expr_alphaEqv(lean_object* v_00_u03c1_3352_, lean_object* v_x_3353_, lean_object* v_x_3354_){
_start:
{
lean_object* v_n_u2081_3356_; lean_object* v_x_u2081_3357_; lean_object* v_n_u2082_3358_; lean_object* v_x_u2082_3359_; lean_object* v_c_u2081_3363_; lean_object* v_ys_u2081_3364_; lean_object* v_c_u2082_3365_; lean_object* v_ys_u2082_3366_; 
switch(lean_obj_tag(v_x_3353_))
{
case 0:
{
if (lean_obj_tag(v_x_3354_) == 0)
{
lean_object* v_i_3369_; lean_object* v_ys_3370_; lean_object* v_i_3371_; lean_object* v_ys_3372_; uint8_t v___x_3373_; 
v_i_3369_ = lean_ctor_get(v_x_3353_, 0);
v_ys_3370_ = lean_ctor_get(v_x_3353_, 1);
v_i_3371_ = lean_ctor_get(v_x_3354_, 0);
v_ys_3372_ = lean_ctor_get(v_x_3354_, 1);
v___x_3373_ = l_Lean_IR_instBEqCtorInfo_beq(v_i_3369_, v_i_3371_);
if (v___x_3373_ == 0)
{
return v___x_3373_;
}
else
{
uint8_t v___x_3374_; 
v___x_3374_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3352_, v_ys_3370_, v_ys_3372_);
return v___x_3374_;
}
}
else
{
uint8_t v___x_3375_; 
v___x_3375_ = 0;
return v___x_3375_;
}
}
case 1:
{
if (lean_obj_tag(v_x_3354_) == 1)
{
lean_object* v_n_3376_; lean_object* v_x_3377_; lean_object* v_n_3378_; lean_object* v_x_3379_; 
v_n_3376_ = lean_ctor_get(v_x_3353_, 0);
v_x_3377_ = lean_ctor_get(v_x_3353_, 1);
v_n_3378_ = lean_ctor_get(v_x_3354_, 0);
v_x_3379_ = lean_ctor_get(v_x_3354_, 1);
v_n_u2081_3356_ = v_n_3376_;
v_x_u2081_3357_ = v_x_3377_;
v_n_u2082_3358_ = v_n_3378_;
v_x_u2082_3359_ = v_x_3379_;
goto v___jp_3355_;
}
else
{
uint8_t v___x_3380_; 
v___x_3380_ = 0;
return v___x_3380_;
}
}
case 2:
{
if (lean_obj_tag(v_x_3354_) == 2)
{
lean_object* v_x_3381_; lean_object* v_i_3382_; uint8_t v_updtHeader_3383_; lean_object* v_ys_3384_; lean_object* v_x_3385_; lean_object* v_i_3386_; uint8_t v_updtHeader_3387_; lean_object* v_ys_3388_; uint8_t v___x_3389_; 
v_x_3381_ = lean_ctor_get(v_x_3353_, 0);
v_i_3382_ = lean_ctor_get(v_x_3353_, 1);
v_updtHeader_3383_ = lean_ctor_get_uint8(v_x_3353_, sizeof(void*)*3);
v_ys_3384_ = lean_ctor_get(v_x_3353_, 2);
v_x_3385_ = lean_ctor_get(v_x_3354_, 0);
v_i_3386_ = lean_ctor_get(v_x_3354_, 1);
v_updtHeader_3387_ = lean_ctor_get_uint8(v_x_3354_, sizeof(void*)*3);
v_ys_3388_ = lean_ctor_get(v_x_3354_, 2);
v___x_3389_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3352_, v_x_3381_, v_x_3385_);
if (v___x_3389_ == 0)
{
return v___x_3389_;
}
else
{
uint8_t v___x_3390_; 
v___x_3390_ = l_Lean_IR_instBEqCtorInfo_beq(v_i_3382_, v_i_3386_);
if (v___x_3390_ == 0)
{
return v___x_3390_;
}
else
{
if (v_updtHeader_3387_ == 0)
{
if (v_updtHeader_3383_ == 0)
{
uint8_t v___x_3391_; 
v___x_3391_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3352_, v_ys_3384_, v_ys_3388_);
return v___x_3391_;
}
else
{
return v_updtHeader_3387_;
}
}
else
{
if (v_updtHeader_3383_ == 0)
{
return v_updtHeader_3383_;
}
else
{
uint8_t v___x_3392_; 
v___x_3392_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3352_, v_ys_3384_, v_ys_3388_);
return v___x_3392_;
}
}
}
}
}
else
{
uint8_t v___x_3393_; 
v___x_3393_ = 0;
return v___x_3393_;
}
}
case 3:
{
if (lean_obj_tag(v_x_3354_) == 3)
{
lean_object* v_i_3394_; lean_object* v_x_3395_; lean_object* v_i_3396_; lean_object* v_x_3397_; 
v_i_3394_ = lean_ctor_get(v_x_3353_, 0);
v_x_3395_ = lean_ctor_get(v_x_3353_, 1);
v_i_3396_ = lean_ctor_get(v_x_3354_, 0);
v_x_3397_ = lean_ctor_get(v_x_3354_, 1);
v_n_u2081_3356_ = v_i_3394_;
v_x_u2081_3357_ = v_x_3395_;
v_n_u2082_3358_ = v_i_3396_;
v_x_u2082_3359_ = v_x_3397_;
goto v___jp_3355_;
}
else
{
uint8_t v___x_3398_; 
v___x_3398_ = 0;
return v___x_3398_;
}
}
case 4:
{
if (lean_obj_tag(v_x_3354_) == 4)
{
lean_object* v_i_3399_; lean_object* v_x_3400_; lean_object* v_i_3401_; lean_object* v_x_3402_; 
v_i_3399_ = lean_ctor_get(v_x_3353_, 0);
v_x_3400_ = lean_ctor_get(v_x_3353_, 1);
v_i_3401_ = lean_ctor_get(v_x_3354_, 0);
v_x_3402_ = lean_ctor_get(v_x_3354_, 1);
v_n_u2081_3356_ = v_i_3399_;
v_x_u2081_3357_ = v_x_3400_;
v_n_u2082_3358_ = v_i_3401_;
v_x_u2082_3359_ = v_x_3402_;
goto v___jp_3355_;
}
else
{
uint8_t v___x_3403_; 
v___x_3403_ = 0;
return v___x_3403_;
}
}
case 5:
{
if (lean_obj_tag(v_x_3354_) == 5)
{
lean_object* v_n_3404_; lean_object* v_offset_3405_; lean_object* v_x_3406_; lean_object* v_n_3407_; lean_object* v_offset_3408_; lean_object* v_x_3409_; uint8_t v___x_3410_; 
v_n_3404_ = lean_ctor_get(v_x_3353_, 0);
v_offset_3405_ = lean_ctor_get(v_x_3353_, 1);
v_x_3406_ = lean_ctor_get(v_x_3353_, 2);
v_n_3407_ = lean_ctor_get(v_x_3354_, 0);
v_offset_3408_ = lean_ctor_get(v_x_3354_, 1);
v_x_3409_ = lean_ctor_get(v_x_3354_, 2);
v___x_3410_ = lean_nat_dec_eq(v_n_3404_, v_n_3407_);
if (v___x_3410_ == 0)
{
return v___x_3410_;
}
else
{
uint8_t v___x_3411_; 
v___x_3411_ = lean_nat_dec_eq(v_offset_3405_, v_offset_3408_);
if (v___x_3411_ == 0)
{
return v___x_3411_;
}
else
{
uint8_t v___x_3412_; 
v___x_3412_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3352_, v_x_3406_, v_x_3409_);
return v___x_3412_;
}
}
}
else
{
uint8_t v___x_3413_; 
v___x_3413_ = 0;
return v___x_3413_;
}
}
case 6:
{
if (lean_obj_tag(v_x_3354_) == 6)
{
lean_object* v_c_3414_; lean_object* v_ys_3415_; lean_object* v_c_3416_; lean_object* v_ys_3417_; 
v_c_3414_ = lean_ctor_get(v_x_3353_, 0);
v_ys_3415_ = lean_ctor_get(v_x_3353_, 1);
v_c_3416_ = lean_ctor_get(v_x_3354_, 0);
v_ys_3417_ = lean_ctor_get(v_x_3354_, 1);
v_c_u2081_3363_ = v_c_3414_;
v_ys_u2081_3364_ = v_ys_3415_;
v_c_u2082_3365_ = v_c_3416_;
v_ys_u2082_3366_ = v_ys_3417_;
goto v___jp_3362_;
}
else
{
uint8_t v___x_3418_; 
v___x_3418_ = 0;
return v___x_3418_;
}
}
case 7:
{
if (lean_obj_tag(v_x_3354_) == 7)
{
lean_object* v_c_3419_; lean_object* v_ys_3420_; lean_object* v_c_3421_; lean_object* v_ys_3422_; 
v_c_3419_ = lean_ctor_get(v_x_3353_, 0);
v_ys_3420_ = lean_ctor_get(v_x_3353_, 1);
v_c_3421_ = lean_ctor_get(v_x_3354_, 0);
v_ys_3422_ = lean_ctor_get(v_x_3354_, 1);
v_c_u2081_3363_ = v_c_3419_;
v_ys_u2081_3364_ = v_ys_3420_;
v_c_u2082_3365_ = v_c_3421_;
v_ys_u2082_3366_ = v_ys_3422_;
goto v___jp_3362_;
}
else
{
uint8_t v___x_3423_; 
v___x_3423_ = 0;
return v___x_3423_;
}
}
case 8:
{
if (lean_obj_tag(v_x_3354_) == 8)
{
lean_object* v_x_3424_; lean_object* v_ys_3425_; lean_object* v_x_3426_; lean_object* v_ys_3427_; uint8_t v___x_3428_; 
v_x_3424_ = lean_ctor_get(v_x_3353_, 0);
v_ys_3425_ = lean_ctor_get(v_x_3353_, 1);
v_x_3426_ = lean_ctor_get(v_x_3354_, 0);
v_ys_3427_ = lean_ctor_get(v_x_3354_, 1);
v___x_3428_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3352_, v_x_3424_, v_x_3426_);
if (v___x_3428_ == 0)
{
return v___x_3428_;
}
else
{
uint8_t v___x_3429_; 
v___x_3429_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3352_, v_ys_3425_, v_ys_3427_);
return v___x_3429_;
}
}
else
{
uint8_t v___x_3430_; 
v___x_3430_ = 0;
return v___x_3430_;
}
}
case 9:
{
if (lean_obj_tag(v_x_3354_) == 9)
{
lean_object* v_ty_3431_; lean_object* v_x_3432_; lean_object* v_ty_3433_; lean_object* v_x_3434_; uint8_t v___x_3435_; 
v_ty_3431_ = lean_ctor_get(v_x_3353_, 0);
v_x_3432_ = lean_ctor_get(v_x_3353_, 1);
v_ty_3433_ = lean_ctor_get(v_x_3354_, 0);
v_x_3434_ = lean_ctor_get(v_x_3354_, 1);
v___x_3435_ = l_Lean_IR_instBEqIRType_beq(v_ty_3431_, v_ty_3433_);
if (v___x_3435_ == 0)
{
return v___x_3435_;
}
else
{
uint8_t v___x_3436_; 
v___x_3436_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3352_, v_x_3432_, v_x_3434_);
return v___x_3436_;
}
}
else
{
uint8_t v___x_3437_; 
v___x_3437_ = 0;
return v___x_3437_;
}
}
case 10:
{
if (lean_obj_tag(v_x_3354_) == 10)
{
lean_object* v_x_3438_; lean_object* v_x_3439_; uint8_t v___x_3440_; 
v_x_3438_ = lean_ctor_get(v_x_3353_, 0);
v_x_3439_ = lean_ctor_get(v_x_3354_, 0);
v___x_3440_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3352_, v_x_3438_, v_x_3439_);
return v___x_3440_;
}
else
{
uint8_t v___x_3441_; 
v___x_3441_ = 0;
return v___x_3441_;
}
}
case 11:
{
if (lean_obj_tag(v_x_3354_) == 11)
{
lean_object* v_v_3442_; lean_object* v_v_3443_; uint8_t v___x_3444_; 
v_v_3442_ = lean_ctor_get(v_x_3353_, 0);
v_v_3443_ = lean_ctor_get(v_x_3354_, 0);
v___x_3444_ = l_Lean_IR_instBEqLitVal_beq(v_v_3442_, v_v_3443_);
return v___x_3444_;
}
else
{
uint8_t v___x_3445_; 
v___x_3445_ = 0;
return v___x_3445_;
}
}
default: 
{
if (lean_obj_tag(v_x_3354_) == 12)
{
lean_object* v_x_3446_; lean_object* v_x_3447_; uint8_t v___x_3448_; 
v_x_3446_ = lean_ctor_get(v_x_3353_, 0);
v_x_3447_ = lean_ctor_get(v_x_3354_, 0);
v___x_3448_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3352_, v_x_3446_, v_x_3447_);
return v___x_3448_;
}
else
{
uint8_t v___x_3449_; 
v___x_3449_ = 0;
return v___x_3449_;
}
}
}
v___jp_3355_:
{
uint8_t v___x_3360_; 
v___x_3360_ = lean_nat_dec_eq(v_n_u2081_3356_, v_n_u2082_3358_);
if (v___x_3360_ == 0)
{
return v___x_3360_;
}
else
{
uint8_t v___x_3361_; 
v___x_3361_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3352_, v_x_u2081_3357_, v_x_u2082_3359_);
return v___x_3361_;
}
}
v___jp_3362_:
{
uint8_t v___x_3367_; 
v___x_3367_ = lean_name_eq(v_c_u2081_3363_, v_c_u2082_3365_);
if (v___x_3367_ == 0)
{
return v___x_3367_;
}
else
{
uint8_t v___x_3368_; 
v___x_3368_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3352_, v_ys_u2081_3364_, v_ys_u2082_3366_);
return v___x_3368_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_alphaEqv___boxed(lean_object* v_00_u03c1_3450_, lean_object* v_x_3451_, lean_object* v_x_3452_){
_start:
{
uint8_t v_res_3453_; lean_object* v_r_3454_; 
v_res_3453_ = l_Lean_IR_Expr_alphaEqv(v_00_u03c1_3450_, v_x_3451_, v_x_3452_);
lean_dec_ref(v_x_3452_);
lean_dec_ref(v_x_3451_);
lean_dec(v_00_u03c1_3450_);
v_r_3454_ = lean_box(v_res_3453_);
return v_r_3454_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addVarRename(lean_object* v_00_u03c1_3457_, lean_object* v_x_u2081_3458_, lean_object* v_x_u2082_3459_){
_start:
{
uint8_t v___x_3460_; 
v___x_3460_ = lean_nat_dec_eq(v_x_u2081_3458_, v_x_u2082_3459_);
if (v___x_3460_ == 0)
{
lean_object* v___x_3461_; 
v___x_3461_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_x_u2081_3458_, v_x_u2082_3459_, v_00_u03c1_3457_);
return v___x_3461_;
}
else
{
lean_dec(v_x_u2082_3459_);
lean_dec(v_x_u2081_3458_);
return v_00_u03c1_3457_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addParamRename(lean_object* v_00_u03c1_3462_, lean_object* v_p_u2081_3463_, lean_object* v_p_u2082_3464_){
_start:
{
lean_object* v_x_3465_; uint8_t v_borrow_3466_; lean_object* v_ty_3467_; lean_object* v_x_3468_; uint8_t v_borrow_3469_; lean_object* v_ty_3470_; uint8_t v___x_3474_; 
v_x_3465_ = lean_ctor_get(v_p_u2081_3463_, 0);
lean_inc(v_x_3465_);
v_borrow_3466_ = lean_ctor_get_uint8(v_p_u2081_3463_, sizeof(void*)*2);
v_ty_3467_ = lean_ctor_get(v_p_u2081_3463_, 1);
lean_inc(v_ty_3467_);
lean_dec_ref(v_p_u2081_3463_);
v_x_3468_ = lean_ctor_get(v_p_u2082_3464_, 0);
lean_inc(v_x_3468_);
v_borrow_3469_ = lean_ctor_get_uint8(v_p_u2082_3464_, sizeof(void*)*2);
v_ty_3470_ = lean_ctor_get(v_p_u2082_3464_, 1);
lean_inc(v_ty_3470_);
lean_dec_ref(v_p_u2082_3464_);
v___x_3474_ = l_Lean_IR_instBEqIRType_beq(v_ty_3467_, v_ty_3470_);
lean_dec(v_ty_3470_);
lean_dec(v_ty_3467_);
if (v___x_3474_ == 0)
{
lean_object* v___x_3475_; 
lean_dec(v_x_3468_);
lean_dec(v_x_3465_);
lean_dec(v_00_u03c1_3462_);
v___x_3475_ = lean_box(0);
return v___x_3475_;
}
else
{
if (v_borrow_3469_ == 0)
{
if (v_borrow_3466_ == 0)
{
goto v___jp_3471_;
}
else
{
lean_object* v___x_3476_; 
lean_dec(v_x_3468_);
lean_dec(v_x_3465_);
lean_dec(v_00_u03c1_3462_);
v___x_3476_ = lean_box(0);
return v___x_3476_;
}
}
else
{
if (v_borrow_3466_ == 0)
{
lean_object* v___x_3477_; 
lean_dec(v_x_3468_);
lean_dec(v_x_3465_);
lean_dec(v_00_u03c1_3462_);
v___x_3477_ = lean_box(0);
return v___x_3477_;
}
else
{
goto v___jp_3471_;
}
}
}
v___jp_3471_:
{
lean_object* v___x_3472_; lean_object* v___x_3473_; 
v___x_3472_ = l_Lean_IR_addVarRename(v_00_u03c1_3462_, v_x_3465_, v_x_3468_);
v___x_3473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3473_, 0, v___x_3472_);
return v___x_3473_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(lean_object* v_upperBound_3478_, lean_object* v_ps_u2081_3479_, lean_object* v_ps_u2082_3480_, lean_object* v_a_3481_, lean_object* v_b_3482_){
_start:
{
uint8_t v___x_3483_; 
v___x_3483_ = lean_nat_dec_lt(v_a_3481_, v_upperBound_3478_);
if (v___x_3483_ == 0)
{
lean_object* v___x_3484_; 
lean_dec(v_a_3481_);
v___x_3484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3484_, 0, v_b_3482_);
return v___x_3484_;
}
else
{
lean_object* v___x_3485_; lean_object* v___x_3486_; lean_object* v___x_3487_; lean_object* v___x_3488_; 
v___x_3485_ = ((lean_object*)(l_Lean_IR_instInhabitedParam_default));
v___x_3486_ = lean_array_get_borrowed(v___x_3485_, v_ps_u2081_3479_, v_a_3481_);
v___x_3487_ = lean_array_get_borrowed(v___x_3485_, v_ps_u2082_3480_, v_a_3481_);
lean_inc(v___x_3487_);
lean_inc(v___x_3486_);
v___x_3488_ = l_Lean_IR_addParamRename(v_b_3482_, v___x_3486_, v___x_3487_);
if (lean_obj_tag(v___x_3488_) == 0)
{
lean_dec(v_a_3481_);
return v___x_3488_;
}
else
{
lean_object* v_val_3489_; lean_object* v___x_3490_; lean_object* v___x_3491_; 
v_val_3489_ = lean_ctor_get(v___x_3488_, 0);
lean_inc(v_val_3489_);
lean_dec_ref_known(v___x_3488_, 1);
v___x_3490_ = lean_unsigned_to_nat(1u);
v___x_3491_ = lean_nat_add(v_a_3481_, v___x_3490_);
lean_dec(v_a_3481_);
v_a_3481_ = v___x_3491_;
v_b_3482_ = v_val_3489_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg___boxed(lean_object* v_upperBound_3493_, lean_object* v_ps_u2081_3494_, lean_object* v_ps_u2082_3495_, lean_object* v_a_3496_, lean_object* v_b_3497_){
_start:
{
lean_object* v_res_3498_; 
v_res_3498_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(v_upperBound_3493_, v_ps_u2081_3494_, v_ps_u2082_3495_, v_a_3496_, v_b_3497_);
lean_dec_ref(v_ps_u2082_3495_);
lean_dec_ref(v_ps_u2081_3494_);
lean_dec(v_upperBound_3493_);
return v_res_3498_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addParamsRename(lean_object* v_00_u03c1_3499_, lean_object* v_ps_u2081_3500_, lean_object* v_ps_u2082_3501_){
_start:
{
lean_object* v___x_3502_; lean_object* v___x_3503_; uint8_t v___x_3504_; 
v___x_3502_ = lean_array_get_size(v_ps_u2081_3500_);
v___x_3503_ = lean_array_get_size(v_ps_u2082_3501_);
v___x_3504_ = lean_nat_dec_eq(v___x_3502_, v___x_3503_);
if (v___x_3504_ == 0)
{
lean_object* v___x_3505_; 
lean_dec(v_00_u03c1_3499_);
v___x_3505_ = lean_box(0);
return v___x_3505_;
}
else
{
lean_object* v___x_3506_; lean_object* v___x_3507_; 
v___x_3506_ = lean_unsigned_to_nat(0u);
v___x_3507_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(v___x_3502_, v_ps_u2081_3500_, v_ps_u2082_3501_, v___x_3506_, v_00_u03c1_3499_);
return v___x_3507_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addParamsRename___boxed(lean_object* v_00_u03c1_3508_, lean_object* v_ps_u2081_3509_, lean_object* v_ps_u2082_3510_){
_start:
{
lean_object* v_res_3511_; 
v_res_3511_ = l_Lean_IR_addParamsRename(v_00_u03c1_3508_, v_ps_u2081_3509_, v_ps_u2082_3510_);
lean_dec_ref(v_ps_u2082_3510_);
lean_dec_ref(v_ps_u2081_3509_);
return v_res_3511_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0(lean_object* v_upperBound_3512_, lean_object* v_ps_u2081_3513_, lean_object* v_ps_u2082_3514_, lean_object* v_inst_3515_, lean_object* v_R_3516_, lean_object* v_a_3517_, lean_object* v_b_3518_, lean_object* v_c_3519_){
_start:
{
lean_object* v___x_3520_; 
v___x_3520_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(v_upperBound_3512_, v_ps_u2081_3513_, v_ps_u2082_3514_, v_a_3517_, v_b_3518_);
return v___x_3520_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___boxed(lean_object* v_upperBound_3521_, lean_object* v_ps_u2081_3522_, lean_object* v_ps_u2082_3523_, lean_object* v_inst_3524_, lean_object* v_R_3525_, lean_object* v_a_3526_, lean_object* v_b_3527_, lean_object* v_c_3528_){
_start:
{
lean_object* v_res_3529_; 
v_res_3529_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0(v_upperBound_3521_, v_ps_u2081_3522_, v_ps_u2082_3523_, v_inst_3524_, v_R_3525_, v_a_3526_, v_b_3527_, v_c_3528_);
lean_dec_ref(v_ps_u2082_3523_);
lean_dec_ref(v_ps_u2081_3522_);
lean_dec(v_upperBound_3521_);
return v_res_3529_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_alphaEqv(lean_object* v_x_3530_, lean_object* v_x_3531_, lean_object* v_x_3532_){
_start:
{
lean_object* v___y_3534_; uint8_t v___y_3535_; uint8_t v___y_3536_; lean_object* v___y_3537_; lean_object* v___y_3538_; lean_object* v_00_u03c1_3542_; lean_object* v_x_u2081_3543_; lean_object* v_n_u2081_3544_; uint8_t v_c_u2081_3545_; uint8_t v_p_u2081_3546_; lean_object* v_b_u2081_3547_; lean_object* v_x_u2082_3548_; lean_object* v_n_u2082_3549_; uint8_t v_c_u2082_3550_; uint8_t v_p_u2082_3551_; lean_object* v_b_u2082_3552_; 
switch(lean_obj_tag(v_x_3531_))
{
case 0:
{
if (lean_obj_tag(v_x_3532_) == 0)
{
lean_object* v_x_3555_; lean_object* v_ty_3556_; lean_object* v_e_3557_; lean_object* v_b_3558_; lean_object* v_x_3559_; lean_object* v_ty_3560_; lean_object* v_e_3561_; lean_object* v_b_3562_; uint8_t v___x_3563_; 
v_x_3555_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_x_3555_);
v_ty_3556_ = lean_ctor_get(v_x_3531_, 1);
lean_inc(v_ty_3556_);
v_e_3557_ = lean_ctor_get(v_x_3531_, 2);
lean_inc_ref(v_e_3557_);
v_b_3558_ = lean_ctor_get(v_x_3531_, 3);
lean_inc(v_b_3558_);
lean_dec_ref_known(v_x_3531_, 4);
v_x_3559_ = lean_ctor_get(v_x_3532_, 0);
lean_inc(v_x_3559_);
v_ty_3560_ = lean_ctor_get(v_x_3532_, 1);
lean_inc(v_ty_3560_);
v_e_3561_ = lean_ctor_get(v_x_3532_, 2);
lean_inc_ref(v_e_3561_);
v_b_3562_ = lean_ctor_get(v_x_3532_, 3);
lean_inc(v_b_3562_);
lean_dec_ref_known(v_x_3532_, 4);
v___x_3563_ = l_Lean_IR_instBEqIRType_beq(v_ty_3556_, v_ty_3560_);
lean_dec(v_ty_3560_);
lean_dec(v_ty_3556_);
if (v___x_3563_ == 0)
{
lean_dec(v_b_3562_);
lean_dec_ref(v_e_3561_);
lean_dec(v_x_3559_);
lean_dec(v_b_3558_);
lean_dec_ref(v_e_3557_);
lean_dec(v_x_3555_);
lean_dec(v_x_3530_);
return v___x_3563_;
}
else
{
uint8_t v___x_3564_; 
v___x_3564_ = l_Lean_IR_Expr_alphaEqv(v_x_3530_, v_e_3557_, v_e_3561_);
lean_dec_ref(v_e_3561_);
lean_dec_ref(v_e_3557_);
if (v___x_3564_ == 0)
{
lean_dec(v_b_3562_);
lean_dec(v_x_3559_);
lean_dec(v_b_3558_);
lean_dec(v_x_3555_);
lean_dec(v_x_3530_);
return v___x_3564_;
}
else
{
lean_object* v___x_3565_; 
v___x_3565_ = l_Lean_IR_addVarRename(v_x_3530_, v_x_3555_, v_x_3559_);
v_x_3530_ = v___x_3565_;
v_x_3531_ = v_b_3558_;
v_x_3532_ = v_b_3562_;
goto _start;
}
}
}
else
{
uint8_t v___x_3567_; 
lean_dec_ref_known(v_x_3531_, 4);
lean_dec(v_x_3532_);
lean_dec(v_x_3530_);
v___x_3567_ = 0;
return v___x_3567_;
}
}
case 1:
{
if (lean_obj_tag(v_x_3532_) == 1)
{
lean_object* v_j_3568_; lean_object* v_xs_3569_; lean_object* v_v_3570_; lean_object* v_b_3571_; lean_object* v_j_3572_; lean_object* v_xs_3573_; lean_object* v_v_3574_; lean_object* v_b_3575_; lean_object* v___x_3576_; 
v_j_3568_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_j_3568_);
v_xs_3569_ = lean_ctor_get(v_x_3531_, 1);
lean_inc_ref(v_xs_3569_);
v_v_3570_ = lean_ctor_get(v_x_3531_, 2);
lean_inc(v_v_3570_);
v_b_3571_ = lean_ctor_get(v_x_3531_, 3);
lean_inc(v_b_3571_);
lean_dec_ref_known(v_x_3531_, 4);
v_j_3572_ = lean_ctor_get(v_x_3532_, 0);
lean_inc(v_j_3572_);
v_xs_3573_ = lean_ctor_get(v_x_3532_, 1);
lean_inc_ref(v_xs_3573_);
v_v_3574_ = lean_ctor_get(v_x_3532_, 2);
lean_inc(v_v_3574_);
v_b_3575_ = lean_ctor_get(v_x_3532_, 3);
lean_inc(v_b_3575_);
lean_dec_ref_known(v_x_3532_, 4);
lean_inc(v_x_3530_);
v___x_3576_ = l_Lean_IR_addParamsRename(v_x_3530_, v_xs_3569_, v_xs_3573_);
lean_dec_ref(v_xs_3573_);
lean_dec_ref(v_xs_3569_);
if (lean_obj_tag(v___x_3576_) == 0)
{
uint8_t v___x_3577_; 
lean_dec(v_b_3575_);
lean_dec(v_v_3574_);
lean_dec(v_j_3572_);
lean_dec(v_b_3571_);
lean_dec(v_v_3570_);
lean_dec(v_j_3568_);
lean_dec(v_x_3530_);
v___x_3577_ = 0;
return v___x_3577_;
}
else
{
lean_object* v_val_3578_; uint8_t v___x_3579_; 
v_val_3578_ = lean_ctor_get(v___x_3576_, 0);
lean_inc(v_val_3578_);
lean_dec_ref_known(v___x_3576_, 1);
v___x_3579_ = l_Lean_IR_FnBody_alphaEqv(v_val_3578_, v_v_3570_, v_v_3574_);
if (v___x_3579_ == 0)
{
lean_dec(v_b_3575_);
lean_dec(v_j_3572_);
lean_dec(v_b_3571_);
lean_dec(v_j_3568_);
lean_dec(v_x_3530_);
return v___x_3579_;
}
else
{
lean_object* v___x_3580_; 
v___x_3580_ = l_Lean_IR_addVarRename(v_x_3530_, v_j_3568_, v_j_3572_);
v_x_3530_ = v___x_3580_;
v_x_3531_ = v_b_3571_;
v_x_3532_ = v_b_3575_;
goto _start;
}
}
}
else
{
uint8_t v___x_3582_; 
lean_dec_ref_known(v_x_3531_, 4);
lean_dec(v_x_3532_);
lean_dec(v_x_3530_);
v___x_3582_ = 0;
return v___x_3582_;
}
}
case 2:
{
if (lean_obj_tag(v_x_3532_) == 2)
{
lean_object* v_x_3583_; lean_object* v_i_3584_; lean_object* v_y_3585_; lean_object* v_b_3586_; lean_object* v_x_3587_; lean_object* v_i_3588_; lean_object* v_y_3589_; lean_object* v_b_3590_; uint8_t v___x_3591_; 
v_x_3583_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_x_3583_);
v_i_3584_ = lean_ctor_get(v_x_3531_, 1);
lean_inc(v_i_3584_);
v_y_3585_ = lean_ctor_get(v_x_3531_, 2);
lean_inc(v_y_3585_);
v_b_3586_ = lean_ctor_get(v_x_3531_, 3);
lean_inc(v_b_3586_);
lean_dec_ref_known(v_x_3531_, 4);
v_x_3587_ = lean_ctor_get(v_x_3532_, 0);
lean_inc(v_x_3587_);
v_i_3588_ = lean_ctor_get(v_x_3532_, 1);
lean_inc(v_i_3588_);
v_y_3589_ = lean_ctor_get(v_x_3532_, 2);
lean_inc(v_y_3589_);
v_b_3590_ = lean_ctor_get(v_x_3532_, 3);
lean_inc(v_b_3590_);
lean_dec_ref_known(v_x_3532_, 4);
v___x_3591_ = l_Lean_IR_VarId_alphaEqv(v_x_3530_, v_x_3583_, v_x_3587_);
lean_dec(v_x_3587_);
lean_dec(v_x_3583_);
if (v___x_3591_ == 0)
{
lean_dec(v_b_3590_);
lean_dec(v_y_3589_);
lean_dec(v_i_3588_);
lean_dec(v_b_3586_);
lean_dec(v_y_3585_);
lean_dec(v_i_3584_);
lean_dec(v_x_3530_);
return v___x_3591_;
}
else
{
uint8_t v___x_3592_; 
v___x_3592_ = lean_nat_dec_eq(v_i_3584_, v_i_3588_);
lean_dec(v_i_3588_);
lean_dec(v_i_3584_);
if (v___x_3592_ == 0)
{
lean_dec(v_b_3590_);
lean_dec(v_y_3589_);
lean_dec(v_b_3586_);
lean_dec(v_y_3585_);
lean_dec(v_x_3530_);
return v___x_3592_;
}
else
{
uint8_t v___x_3593_; 
v___x_3593_ = l_Lean_IR_Arg_alphaEqv(v_x_3530_, v_y_3585_, v_y_3589_);
lean_dec(v_y_3589_);
lean_dec(v_y_3585_);
if (v___x_3593_ == 0)
{
lean_dec(v_b_3590_);
lean_dec(v_b_3586_);
lean_dec(v_x_3530_);
return v___x_3593_;
}
else
{
v_x_3531_ = v_b_3586_;
v_x_3532_ = v_b_3590_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_3595_; 
lean_dec_ref_known(v_x_3531_, 4);
lean_dec(v_x_3532_);
lean_dec(v_x_3530_);
v___x_3595_ = 0;
return v___x_3595_;
}
}
case 3:
{
if (lean_obj_tag(v_x_3532_) == 3)
{
lean_object* v_x_3596_; lean_object* v_cidx_3597_; lean_object* v_b_3598_; lean_object* v_x_3599_; lean_object* v_cidx_3600_; lean_object* v_b_3601_; uint8_t v___x_3602_; 
v_x_3596_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_x_3596_);
v_cidx_3597_ = lean_ctor_get(v_x_3531_, 1);
lean_inc(v_cidx_3597_);
v_b_3598_ = lean_ctor_get(v_x_3531_, 2);
lean_inc(v_b_3598_);
lean_dec_ref_known(v_x_3531_, 3);
v_x_3599_ = lean_ctor_get(v_x_3532_, 0);
lean_inc(v_x_3599_);
v_cidx_3600_ = lean_ctor_get(v_x_3532_, 1);
lean_inc(v_cidx_3600_);
v_b_3601_ = lean_ctor_get(v_x_3532_, 2);
lean_inc(v_b_3601_);
lean_dec_ref_known(v_x_3532_, 3);
v___x_3602_ = l_Lean_IR_VarId_alphaEqv(v_x_3530_, v_x_3596_, v_x_3599_);
lean_dec(v_x_3599_);
lean_dec(v_x_3596_);
if (v___x_3602_ == 0)
{
lean_dec(v_b_3601_);
lean_dec(v_cidx_3600_);
lean_dec(v_b_3598_);
lean_dec(v_cidx_3597_);
lean_dec(v_x_3530_);
return v___x_3602_;
}
else
{
uint8_t v___x_3603_; 
v___x_3603_ = lean_nat_dec_eq(v_cidx_3597_, v_cidx_3600_);
lean_dec(v_cidx_3600_);
lean_dec(v_cidx_3597_);
if (v___x_3603_ == 0)
{
lean_dec(v_b_3601_);
lean_dec(v_b_3598_);
lean_dec(v_x_3530_);
return v___x_3603_;
}
else
{
v_x_3531_ = v_b_3598_;
v_x_3532_ = v_b_3601_;
goto _start;
}
}
}
else
{
uint8_t v___x_3605_; 
lean_dec_ref_known(v_x_3531_, 3);
lean_dec(v_x_3532_);
lean_dec(v_x_3530_);
v___x_3605_ = 0;
return v___x_3605_;
}
}
case 4:
{
if (lean_obj_tag(v_x_3532_) == 4)
{
lean_object* v_x_3606_; lean_object* v_i_3607_; lean_object* v_y_3608_; lean_object* v_b_3609_; lean_object* v_x_3610_; lean_object* v_i_3611_; lean_object* v_y_3612_; lean_object* v_b_3613_; uint8_t v___x_3614_; 
v_x_3606_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_x_3606_);
v_i_3607_ = lean_ctor_get(v_x_3531_, 1);
lean_inc(v_i_3607_);
v_y_3608_ = lean_ctor_get(v_x_3531_, 2);
lean_inc(v_y_3608_);
v_b_3609_ = lean_ctor_get(v_x_3531_, 3);
lean_inc(v_b_3609_);
lean_dec_ref_known(v_x_3531_, 4);
v_x_3610_ = lean_ctor_get(v_x_3532_, 0);
lean_inc(v_x_3610_);
v_i_3611_ = lean_ctor_get(v_x_3532_, 1);
lean_inc(v_i_3611_);
v_y_3612_ = lean_ctor_get(v_x_3532_, 2);
lean_inc(v_y_3612_);
v_b_3613_ = lean_ctor_get(v_x_3532_, 3);
lean_inc(v_b_3613_);
lean_dec_ref_known(v_x_3532_, 4);
v___x_3614_ = l_Lean_IR_VarId_alphaEqv(v_x_3530_, v_x_3606_, v_x_3610_);
lean_dec(v_x_3610_);
lean_dec(v_x_3606_);
if (v___x_3614_ == 0)
{
lean_dec(v_b_3613_);
lean_dec(v_y_3612_);
lean_dec(v_i_3611_);
lean_dec(v_b_3609_);
lean_dec(v_y_3608_);
lean_dec(v_i_3607_);
lean_dec(v_x_3530_);
return v___x_3614_;
}
else
{
uint8_t v___x_3615_; 
v___x_3615_ = lean_nat_dec_eq(v_i_3607_, v_i_3611_);
lean_dec(v_i_3611_);
lean_dec(v_i_3607_);
if (v___x_3615_ == 0)
{
lean_dec(v_b_3613_);
lean_dec(v_y_3612_);
lean_dec(v_b_3609_);
lean_dec(v_y_3608_);
lean_dec(v_x_3530_);
return v___x_3615_;
}
else
{
uint8_t v___x_3616_; 
v___x_3616_ = l_Lean_IR_VarId_alphaEqv(v_x_3530_, v_y_3608_, v_y_3612_);
lean_dec(v_y_3612_);
lean_dec(v_y_3608_);
if (v___x_3616_ == 0)
{
lean_dec(v_b_3613_);
lean_dec(v_b_3609_);
lean_dec(v_x_3530_);
return v___x_3616_;
}
else
{
v_x_3531_ = v_b_3609_;
v_x_3532_ = v_b_3613_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_3618_; 
lean_dec_ref_known(v_x_3531_, 4);
lean_dec(v_x_3532_);
lean_dec(v_x_3530_);
v___x_3618_ = 0;
return v___x_3618_;
}
}
case 5:
{
if (lean_obj_tag(v_x_3532_) == 5)
{
lean_object* v_x_3619_; lean_object* v_i_3620_; lean_object* v_offset_3621_; lean_object* v_y_3622_; lean_object* v_ty_3623_; lean_object* v_b_3624_; lean_object* v_x_3625_; lean_object* v_i_3626_; lean_object* v_offset_3627_; lean_object* v_y_3628_; lean_object* v_ty_3629_; lean_object* v_b_3630_; uint8_t v___x_3631_; 
v_x_3619_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_x_3619_);
v_i_3620_ = lean_ctor_get(v_x_3531_, 1);
lean_inc(v_i_3620_);
v_offset_3621_ = lean_ctor_get(v_x_3531_, 2);
lean_inc(v_offset_3621_);
v_y_3622_ = lean_ctor_get(v_x_3531_, 3);
lean_inc(v_y_3622_);
v_ty_3623_ = lean_ctor_get(v_x_3531_, 4);
lean_inc(v_ty_3623_);
v_b_3624_ = lean_ctor_get(v_x_3531_, 5);
lean_inc(v_b_3624_);
lean_dec_ref_known(v_x_3531_, 6);
v_x_3625_ = lean_ctor_get(v_x_3532_, 0);
lean_inc(v_x_3625_);
v_i_3626_ = lean_ctor_get(v_x_3532_, 1);
lean_inc(v_i_3626_);
v_offset_3627_ = lean_ctor_get(v_x_3532_, 2);
lean_inc(v_offset_3627_);
v_y_3628_ = lean_ctor_get(v_x_3532_, 3);
lean_inc(v_y_3628_);
v_ty_3629_ = lean_ctor_get(v_x_3532_, 4);
lean_inc(v_ty_3629_);
v_b_3630_ = lean_ctor_get(v_x_3532_, 5);
lean_inc(v_b_3630_);
lean_dec_ref_known(v_x_3532_, 6);
v___x_3631_ = l_Lean_IR_VarId_alphaEqv(v_x_3530_, v_x_3619_, v_x_3625_);
lean_dec(v_x_3625_);
lean_dec(v_x_3619_);
if (v___x_3631_ == 0)
{
lean_dec(v_b_3630_);
lean_dec(v_ty_3629_);
lean_dec(v_y_3628_);
lean_dec(v_offset_3627_);
lean_dec(v_i_3626_);
lean_dec(v_b_3624_);
lean_dec(v_ty_3623_);
lean_dec(v_y_3622_);
lean_dec(v_offset_3621_);
lean_dec(v_i_3620_);
lean_dec(v_x_3530_);
return v___x_3631_;
}
else
{
uint8_t v___x_3632_; 
v___x_3632_ = lean_nat_dec_eq(v_i_3620_, v_i_3626_);
lean_dec(v_i_3626_);
lean_dec(v_i_3620_);
if (v___x_3632_ == 0)
{
lean_dec(v_b_3630_);
lean_dec(v_ty_3629_);
lean_dec(v_y_3628_);
lean_dec(v_offset_3627_);
lean_dec(v_b_3624_);
lean_dec(v_ty_3623_);
lean_dec(v_y_3622_);
lean_dec(v_offset_3621_);
lean_dec(v_x_3530_);
return v___x_3632_;
}
else
{
uint8_t v___x_3633_; 
v___x_3633_ = lean_nat_dec_eq(v_offset_3621_, v_offset_3627_);
lean_dec(v_offset_3627_);
lean_dec(v_offset_3621_);
if (v___x_3633_ == 0)
{
lean_dec(v_b_3630_);
lean_dec(v_ty_3629_);
lean_dec(v_y_3628_);
lean_dec(v_b_3624_);
lean_dec(v_ty_3623_);
lean_dec(v_y_3622_);
lean_dec(v_x_3530_);
return v___x_3633_;
}
else
{
uint8_t v___x_3634_; 
v___x_3634_ = l_Lean_IR_VarId_alphaEqv(v_x_3530_, v_y_3622_, v_y_3628_);
lean_dec(v_y_3628_);
lean_dec(v_y_3622_);
if (v___x_3634_ == 0)
{
lean_dec(v_b_3630_);
lean_dec(v_ty_3629_);
lean_dec(v_b_3624_);
lean_dec(v_ty_3623_);
lean_dec(v_x_3530_);
return v___x_3634_;
}
else
{
uint8_t v___x_3635_; 
v___x_3635_ = l_Lean_IR_instBEqIRType_beq(v_ty_3623_, v_ty_3629_);
lean_dec(v_ty_3629_);
lean_dec(v_ty_3623_);
if (v___x_3635_ == 0)
{
lean_dec(v_b_3630_);
lean_dec(v_b_3624_);
lean_dec(v_x_3530_);
return v___x_3635_;
}
else
{
v_x_3531_ = v_b_3624_;
v_x_3532_ = v_b_3630_;
goto _start;
}
}
}
}
}
}
else
{
uint8_t v___x_3637_; 
lean_dec_ref_known(v_x_3531_, 6);
lean_dec(v_x_3532_);
lean_dec(v_x_3530_);
v___x_3637_ = 0;
return v___x_3637_;
}
}
case 6:
{
if (lean_obj_tag(v_x_3532_) == 6)
{
lean_object* v_x_3638_; lean_object* v_n_3639_; uint8_t v_c_3640_; uint8_t v_persistent_3641_; lean_object* v_b_3642_; lean_object* v_x_3643_; lean_object* v_n_3644_; uint8_t v_c_3645_; uint8_t v_persistent_3646_; lean_object* v_b_3647_; 
v_x_3638_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_x_3638_);
v_n_3639_ = lean_ctor_get(v_x_3531_, 1);
lean_inc(v_n_3639_);
v_c_3640_ = lean_ctor_get_uint8(v_x_3531_, sizeof(void*)*3);
v_persistent_3641_ = lean_ctor_get_uint8(v_x_3531_, sizeof(void*)*3 + 1);
v_b_3642_ = lean_ctor_get(v_x_3531_, 2);
lean_inc(v_b_3642_);
lean_dec_ref_known(v_x_3531_, 3);
v_x_3643_ = lean_ctor_get(v_x_3532_, 0);
lean_inc(v_x_3643_);
v_n_3644_ = lean_ctor_get(v_x_3532_, 1);
lean_inc(v_n_3644_);
v_c_3645_ = lean_ctor_get_uint8(v_x_3532_, sizeof(void*)*3);
v_persistent_3646_ = lean_ctor_get_uint8(v_x_3532_, sizeof(void*)*3 + 1);
v_b_3647_ = lean_ctor_get(v_x_3532_, 2);
lean_inc(v_b_3647_);
lean_dec_ref_known(v_x_3532_, 3);
v_00_u03c1_3542_ = v_x_3530_;
v_x_u2081_3543_ = v_x_3638_;
v_n_u2081_3544_ = v_n_3639_;
v_c_u2081_3545_ = v_c_3640_;
v_p_u2081_3546_ = v_persistent_3641_;
v_b_u2081_3547_ = v_b_3642_;
v_x_u2082_3548_ = v_x_3643_;
v_n_u2082_3549_ = v_n_3644_;
v_c_u2082_3550_ = v_c_3645_;
v_p_u2082_3551_ = v_persistent_3646_;
v_b_u2082_3552_ = v_b_3647_;
goto v___jp_3541_;
}
else
{
uint8_t v___x_3648_; 
lean_dec_ref_known(v_x_3531_, 3);
lean_dec(v_x_3532_);
lean_dec(v_x_3530_);
v___x_3648_ = 0;
return v___x_3648_;
}
}
case 7:
{
if (lean_obj_tag(v_x_3532_) == 7)
{
lean_object* v_x_3649_; lean_object* v_n_3650_; uint8_t v_c_3651_; uint8_t v_persistent_3652_; lean_object* v_b_3653_; lean_object* v_x_3654_; lean_object* v_n_3655_; uint8_t v_c_3656_; uint8_t v_persistent_3657_; lean_object* v_b_3658_; 
v_x_3649_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_x_3649_);
v_n_3650_ = lean_ctor_get(v_x_3531_, 1);
lean_inc(v_n_3650_);
v_c_3651_ = lean_ctor_get_uint8(v_x_3531_, sizeof(void*)*3);
v_persistent_3652_ = lean_ctor_get_uint8(v_x_3531_, sizeof(void*)*3 + 1);
v_b_3653_ = lean_ctor_get(v_x_3531_, 2);
lean_inc(v_b_3653_);
lean_dec_ref_known(v_x_3531_, 3);
v_x_3654_ = lean_ctor_get(v_x_3532_, 0);
lean_inc(v_x_3654_);
v_n_3655_ = lean_ctor_get(v_x_3532_, 1);
lean_inc(v_n_3655_);
v_c_3656_ = lean_ctor_get_uint8(v_x_3532_, sizeof(void*)*3);
v_persistent_3657_ = lean_ctor_get_uint8(v_x_3532_, sizeof(void*)*3 + 1);
v_b_3658_ = lean_ctor_get(v_x_3532_, 2);
lean_inc(v_b_3658_);
lean_dec_ref_known(v_x_3532_, 3);
v_00_u03c1_3542_ = v_x_3530_;
v_x_u2081_3543_ = v_x_3649_;
v_n_u2081_3544_ = v_n_3650_;
v_c_u2081_3545_ = v_c_3651_;
v_p_u2081_3546_ = v_persistent_3652_;
v_b_u2081_3547_ = v_b_3653_;
v_x_u2082_3548_ = v_x_3654_;
v_n_u2082_3549_ = v_n_3655_;
v_c_u2082_3550_ = v_c_3656_;
v_p_u2082_3551_ = v_persistent_3657_;
v_b_u2082_3552_ = v_b_3658_;
goto v___jp_3541_;
}
else
{
uint8_t v___x_3659_; 
lean_dec_ref_known(v_x_3531_, 3);
lean_dec(v_x_3532_);
lean_dec(v_x_3530_);
v___x_3659_ = 0;
return v___x_3659_;
}
}
case 8:
{
if (lean_obj_tag(v_x_3532_) == 8)
{
lean_object* v_x_3660_; lean_object* v_b_3661_; lean_object* v_x_3662_; lean_object* v_b_3663_; uint8_t v___x_3664_; 
v_x_3660_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_x_3660_);
v_b_3661_ = lean_ctor_get(v_x_3531_, 1);
lean_inc(v_b_3661_);
lean_dec_ref_known(v_x_3531_, 2);
v_x_3662_ = lean_ctor_get(v_x_3532_, 0);
lean_inc(v_x_3662_);
v_b_3663_ = lean_ctor_get(v_x_3532_, 1);
lean_inc(v_b_3663_);
lean_dec_ref_known(v_x_3532_, 2);
v___x_3664_ = l_Lean_IR_VarId_alphaEqv(v_x_3530_, v_x_3660_, v_x_3662_);
lean_dec(v_x_3662_);
lean_dec(v_x_3660_);
if (v___x_3664_ == 0)
{
lean_dec(v_b_3663_);
lean_dec(v_b_3661_);
lean_dec(v_x_3530_);
return v___x_3664_;
}
else
{
v_x_3531_ = v_b_3661_;
v_x_3532_ = v_b_3663_;
goto _start;
}
}
else
{
uint8_t v___x_3666_; 
lean_dec_ref_known(v_x_3531_, 2);
lean_dec(v_x_3532_);
lean_dec(v_x_3530_);
v___x_3666_ = 0;
return v___x_3666_;
}
}
case 9:
{
if (lean_obj_tag(v_x_3532_) == 9)
{
lean_object* v_tid_3667_; lean_object* v_x_3668_; lean_object* v_cs_3669_; lean_object* v_tid_3670_; lean_object* v_x_3671_; lean_object* v_cs_3672_; uint8_t v___x_3673_; 
v_tid_3667_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_tid_3667_);
v_x_3668_ = lean_ctor_get(v_x_3531_, 1);
lean_inc(v_x_3668_);
v_cs_3669_ = lean_ctor_get(v_x_3531_, 3);
lean_inc_ref(v_cs_3669_);
lean_dec_ref_known(v_x_3531_, 4);
v_tid_3670_ = lean_ctor_get(v_x_3532_, 0);
lean_inc(v_tid_3670_);
v_x_3671_ = lean_ctor_get(v_x_3532_, 1);
lean_inc(v_x_3671_);
v_cs_3672_ = lean_ctor_get(v_x_3532_, 3);
lean_inc_ref(v_cs_3672_);
lean_dec_ref_known(v_x_3532_, 4);
v___x_3673_ = lean_name_eq(v_tid_3667_, v_tid_3670_);
lean_dec(v_tid_3670_);
lean_dec(v_tid_3667_);
if (v___x_3673_ == 0)
{
lean_dec_ref(v_cs_3672_);
lean_dec(v_x_3671_);
lean_dec_ref(v_cs_3669_);
lean_dec(v_x_3668_);
lean_dec(v_x_3530_);
return v___x_3673_;
}
else
{
uint8_t v___x_3674_; 
v___x_3674_ = l_Lean_IR_VarId_alphaEqv(v_x_3530_, v_x_3668_, v_x_3671_);
lean_dec(v_x_3671_);
lean_dec(v_x_3668_);
if (v___x_3674_ == 0)
{
lean_dec_ref(v_cs_3672_);
lean_dec_ref(v_cs_3669_);
lean_dec(v_x_3530_);
return v___x_3674_;
}
else
{
lean_object* v___x_3675_; lean_object* v___x_3676_; uint8_t v___x_3677_; 
v___x_3675_ = lean_array_get_size(v_cs_3669_);
v___x_3676_ = lean_array_get_size(v_cs_3672_);
v___x_3677_ = lean_nat_dec_eq(v___x_3675_, v___x_3676_);
if (v___x_3677_ == 0)
{
lean_dec_ref(v_cs_3672_);
lean_dec_ref(v_cs_3669_);
lean_dec(v_x_3530_);
return v___x_3677_;
}
else
{
uint8_t v___x_3678_; 
v___x_3678_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(v_x_3530_, v_cs_3669_, v_cs_3672_, v___x_3675_);
lean_dec_ref(v_cs_3672_);
lean_dec_ref(v_cs_3669_);
return v___x_3678_;
}
}
}
}
else
{
uint8_t v___x_3679_; 
lean_dec_ref_known(v_x_3531_, 4);
lean_dec(v_x_3532_);
lean_dec(v_x_3530_);
v___x_3679_ = 0;
return v___x_3679_;
}
}
case 10:
{
if (lean_obj_tag(v_x_3532_) == 10)
{
lean_object* v_x_3680_; lean_object* v_x_3681_; uint8_t v___x_3682_; 
v_x_3680_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_x_3680_);
lean_dec_ref_known(v_x_3531_, 1);
v_x_3681_ = lean_ctor_get(v_x_3532_, 0);
lean_inc(v_x_3681_);
lean_dec_ref_known(v_x_3532_, 1);
v___x_3682_ = l_Lean_IR_Arg_alphaEqv(v_x_3530_, v_x_3680_, v_x_3681_);
lean_dec(v_x_3681_);
lean_dec(v_x_3680_);
lean_dec(v_x_3530_);
return v___x_3682_;
}
else
{
uint8_t v___x_3683_; 
lean_dec_ref_known(v_x_3531_, 1);
lean_dec(v_x_3532_);
lean_dec(v_x_3530_);
v___x_3683_ = 0;
return v___x_3683_;
}
}
case 11:
{
if (lean_obj_tag(v_x_3532_) == 11)
{
lean_object* v_j_3684_; lean_object* v_ys_3685_; lean_object* v_j_3686_; lean_object* v_ys_3687_; uint8_t v___x_3688_; 
v_j_3684_ = lean_ctor_get(v_x_3531_, 0);
lean_inc(v_j_3684_);
v_ys_3685_ = lean_ctor_get(v_x_3531_, 1);
lean_inc_ref(v_ys_3685_);
lean_dec_ref_known(v_x_3531_, 2);
v_j_3686_ = lean_ctor_get(v_x_3532_, 0);
lean_inc(v_j_3686_);
v_ys_3687_ = lean_ctor_get(v_x_3532_, 1);
lean_inc_ref(v_ys_3687_);
lean_dec_ref_known(v_x_3532_, 2);
v___x_3688_ = lean_nat_dec_eq(v_j_3684_, v_j_3686_);
lean_dec(v_j_3686_);
lean_dec(v_j_3684_);
if (v___x_3688_ == 0)
{
lean_dec_ref(v_ys_3687_);
lean_dec_ref(v_ys_3685_);
lean_dec(v_x_3530_);
return v___x_3688_;
}
else
{
uint8_t v___x_3689_; 
v___x_3689_ = l_Lean_IR_args_alphaEqv(v_x_3530_, v_ys_3685_, v_ys_3687_);
lean_dec_ref(v_ys_3687_);
lean_dec_ref(v_ys_3685_);
lean_dec(v_x_3530_);
return v___x_3689_;
}
}
else
{
uint8_t v___x_3690_; 
lean_dec_ref_known(v_x_3531_, 2);
lean_dec(v_x_3532_);
lean_dec(v_x_3530_);
v___x_3690_ = 0;
return v___x_3690_;
}
}
default: 
{
lean_dec(v_x_3530_);
if (lean_obj_tag(v_x_3532_) == 12)
{
uint8_t v___x_3691_; 
v___x_3691_ = 1;
return v___x_3691_;
}
else
{
uint8_t v___x_3692_; 
lean_dec(v_x_3532_);
v___x_3692_ = 0;
return v___x_3692_;
}
}
}
v___jp_3533_:
{
if (v___y_3536_ == 0)
{
if (v___y_3535_ == 0)
{
v_x_3530_ = v___y_3534_;
v_x_3531_ = v___y_3538_;
v_x_3532_ = v___y_3537_;
goto _start;
}
else
{
lean_dec(v___y_3538_);
lean_dec(v___y_3537_);
lean_dec(v___y_3534_);
return v___y_3536_;
}
}
else
{
if (v___y_3535_ == 0)
{
lean_dec(v___y_3538_);
lean_dec(v___y_3537_);
lean_dec(v___y_3534_);
return v___y_3535_;
}
else
{
v_x_3530_ = v___y_3534_;
v_x_3531_ = v___y_3538_;
v_x_3532_ = v___y_3537_;
goto _start;
}
}
}
v___jp_3541_:
{
uint8_t v___x_3553_; 
v___x_3553_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3542_, v_x_u2081_3543_, v_x_u2082_3548_);
lean_dec(v_x_u2082_3548_);
lean_dec(v_x_u2081_3543_);
if (v___x_3553_ == 0)
{
lean_dec(v_b_u2082_3552_);
lean_dec(v_n_u2082_3549_);
lean_dec(v_b_u2081_3547_);
lean_dec(v_n_u2081_3544_);
lean_dec(v_00_u03c1_3542_);
return v___x_3553_;
}
else
{
uint8_t v___x_3554_; 
v___x_3554_ = lean_nat_dec_eq(v_n_u2081_3544_, v_n_u2082_3549_);
lean_dec(v_n_u2082_3549_);
lean_dec(v_n_u2081_3544_);
if (v___x_3554_ == 0)
{
lean_dec(v_b_u2082_3552_);
lean_dec(v_b_u2081_3547_);
lean_dec(v_00_u03c1_3542_);
return v___x_3554_;
}
else
{
if (v_c_u2082_3550_ == 0)
{
if (v_c_u2081_3545_ == 0)
{
v___y_3534_ = v_00_u03c1_3542_;
v___y_3535_ = v_p_u2081_3546_;
v___y_3536_ = v_p_u2082_3551_;
v___y_3537_ = v_b_u2082_3552_;
v___y_3538_ = v_b_u2081_3547_;
goto v___jp_3533_;
}
else
{
lean_dec(v_b_u2082_3552_);
lean_dec(v_b_u2081_3547_);
lean_dec(v_00_u03c1_3542_);
return v_c_u2082_3550_;
}
}
else
{
if (v_c_u2081_3545_ == 0)
{
lean_dec(v_b_u2082_3552_);
lean_dec(v_b_u2081_3547_);
lean_dec(v_00_u03c1_3542_);
return v_c_u2081_3545_;
}
else
{
v___y_3534_ = v_00_u03c1_3542_;
v___y_3535_ = v_p_u2081_3546_;
v___y_3536_ = v_p_u2082_3551_;
v___y_3537_ = v_b_u2082_3552_;
v___y_3538_ = v_b_u2081_3547_;
goto v___jp_3533_;
}
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(lean_object* v_x_3693_, lean_object* v_xs_3694_, lean_object* v_ys_3695_, lean_object* v_x_3696_){
_start:
{
lean_object* v_zero_3697_; uint8_t v_isZero_3698_; 
v_zero_3697_ = lean_unsigned_to_nat(0u);
v_isZero_3698_ = lean_nat_dec_eq(v_x_3696_, v_zero_3697_);
if (v_isZero_3698_ == 1)
{
lean_dec(v_x_3696_);
lean_dec(v_x_3693_);
return v_isZero_3698_;
}
else
{
lean_object* v_one_3699_; lean_object* v_n_3700_; uint8_t v___y_3702_; lean_object* v___x_3704_; lean_object* v___x_3705_; 
v_one_3699_ = lean_unsigned_to_nat(1u);
v_n_3700_ = lean_nat_sub(v_x_3696_, v_one_3699_);
lean_dec(v_x_3696_);
v___x_3704_ = lean_array_fget_borrowed(v_xs_3694_, v_n_3700_);
v___x_3705_ = lean_array_fget_borrowed(v_ys_3695_, v_n_3700_);
if (lean_obj_tag(v___x_3704_) == 0)
{
if (lean_obj_tag(v___x_3705_) == 0)
{
lean_object* v_info_3706_; lean_object* v_b_3707_; lean_object* v_info_3708_; lean_object* v_b_3709_; uint8_t v___x_3710_; 
v_info_3706_ = lean_ctor_get(v___x_3704_, 0);
v_b_3707_ = lean_ctor_get(v___x_3704_, 1);
v_info_3708_ = lean_ctor_get(v___x_3705_, 0);
v_b_3709_ = lean_ctor_get(v___x_3705_, 1);
v___x_3710_ = l_Lean_IR_instBEqCtorInfo_beq(v_info_3706_, v_info_3708_);
if (v___x_3710_ == 0)
{
lean_dec(v_n_3700_);
lean_dec(v_x_3693_);
return v___x_3710_;
}
else
{
uint8_t v___x_3711_; 
lean_inc(v_b_3709_);
lean_inc(v_b_3707_);
lean_inc(v_x_3693_);
v___x_3711_ = l_Lean_IR_FnBody_alphaEqv(v_x_3693_, v_b_3707_, v_b_3709_);
v___y_3702_ = v___x_3711_;
goto v___jp_3701_;
}
}
else
{
lean_dec(v_n_3700_);
lean_dec(v_x_3693_);
return v_isZero_3698_;
}
}
else
{
if (lean_obj_tag(v___x_3705_) == 1)
{
lean_object* v_b_3712_; lean_object* v_b_3713_; uint8_t v___x_3714_; 
v_b_3712_ = lean_ctor_get(v___x_3704_, 0);
v_b_3713_ = lean_ctor_get(v___x_3705_, 0);
lean_inc(v_b_3713_);
lean_inc(v_b_3712_);
lean_inc(v_x_3693_);
v___x_3714_ = l_Lean_IR_FnBody_alphaEqv(v_x_3693_, v_b_3712_, v_b_3713_);
v___y_3702_ = v___x_3714_;
goto v___jp_3701_;
}
else
{
lean_dec(v_n_3700_);
lean_dec(v_x_3693_);
return v_isZero_3698_;
}
}
v___jp_3701_:
{
if (v___y_3702_ == 0)
{
lean_dec(v_n_3700_);
lean_dec(v_x_3693_);
return v___y_3702_;
}
else
{
v_x_3696_ = v_n_3700_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg___boxed(lean_object* v_x_3715_, lean_object* v_xs_3716_, lean_object* v_ys_3717_, lean_object* v_x_3718_){
_start:
{
uint8_t v_res_3719_; lean_object* v_r_3720_; 
v_res_3719_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(v_x_3715_, v_xs_3716_, v_ys_3717_, v_x_3718_);
lean_dec_ref(v_ys_3717_);
lean_dec_ref(v_xs_3716_);
v_r_3720_ = lean_box(v_res_3719_);
return v_r_3720_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_alphaEqv___boxed(lean_object* v_x_3721_, lean_object* v_x_3722_, lean_object* v_x_3723_){
_start:
{
uint8_t v_res_3724_; lean_object* v_r_3725_; 
v_res_3724_ = l_Lean_IR_FnBody_alphaEqv(v_x_3721_, v_x_3722_, v_x_3723_);
v_r_3725_ = lean_box(v_res_3724_);
return v_r_3725_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0(lean_object* v_x_3726_, lean_object* v_xs_3727_, lean_object* v_ys_3728_, lean_object* v_hsz_3729_, lean_object* v_x_3730_, lean_object* v_x_3731_){
_start:
{
uint8_t v___x_3732_; 
v___x_3732_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(v_x_3726_, v_xs_3727_, v_ys_3728_, v_x_3730_);
return v___x_3732_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___boxed(lean_object* v_x_3733_, lean_object* v_xs_3734_, lean_object* v_ys_3735_, lean_object* v_hsz_3736_, lean_object* v_x_3737_, lean_object* v_x_3738_){
_start:
{
uint8_t v_res_3739_; lean_object* v_r_3740_; 
v_res_3739_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0(v_x_3733_, v_xs_3734_, v_ys_3735_, v_hsz_3736_, v_x_3737_, v_x_3738_);
lean_dec_ref(v_ys_3735_);
lean_dec_ref(v_xs_3734_);
v_r_3740_ = lean_box(v_res_3739_);
return v_r_3740_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_beq(lean_object* v_b_u2081_3741_, lean_object* v_b_u2082_3742_){
_start:
{
lean_object* v___x_3743_; uint8_t v___x_3744_; 
v___x_3743_ = lean_box(1);
v___x_3744_ = l_Lean_IR_FnBody_alphaEqv(v___x_3743_, v_b_u2081_3741_, v_b_u2082_3742_);
return v___x_3744_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_beq___boxed(lean_object* v_b_u2081_3745_, lean_object* v_b_u2082_3746_){
_start:
{
uint8_t v_res_3747_; lean_object* v_r_3748_; 
v_res_3747_ = l_Lean_IR_FnBody_beq(v_b_u2081_3745_, v_b_u2082_3746_);
v_r_3748_ = lean_box(v_res_3747_);
return v_r_3748_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkIf(lean_object* v_x_3769_, lean_object* v_t_3770_, lean_object* v_e_3771_){
_start:
{
lean_object* v___x_3772_; lean_object* v___x_3773_; lean_object* v___x_3774_; lean_object* v___x_3775_; lean_object* v___x_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; lean_object* v___x_3779_; lean_object* v___x_3780_; lean_object* v___x_3781_; lean_object* v___x_3782_; 
v___x_3772_ = ((lean_object*)(l_Lean_IR_mkIf___closed__1));
v___x_3773_ = lean_box(1);
v___x_3774_ = ((lean_object*)(l_Lean_IR_mkIf___closed__4));
v___x_3775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3775_, 0, v___x_3774_);
lean_ctor_set(v___x_3775_, 1, v_e_3771_);
v___x_3776_ = ((lean_object*)(l_Lean_IR_mkIf___closed__7));
v___x_3777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3777_, 0, v___x_3776_);
lean_ctor_set(v___x_3777_, 1, v_t_3770_);
v___x_3778_ = lean_unsigned_to_nat(2u);
v___x_3779_ = lean_mk_empty_array_with_capacity(v___x_3778_);
v___x_3780_ = lean_array_push(v___x_3779_, v___x_3775_);
v___x_3781_ = lean_array_push(v___x_3780_, v___x_3777_);
v___x_3782_ = lean_alloc_ctor(9, 4, 0);
lean_ctor_set(v___x_3782_, 0, v___x_3772_);
lean_ctor_set(v___x_3782_, 1, v_x_3769_);
lean_ctor_set(v___x_3782_, 2, v___x_3773_);
lean_ctor_set(v___x_3782_, 3, v___x_3781_);
return v___x_3782_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getUnboxOpName(lean_object* v_t_3789_){
_start:
{
switch(lean_obj_tag(v_t_3789_))
{
case 5:
{
lean_object* v___x_3790_; 
v___x_3790_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__0));
return v___x_3790_;
}
case 3:
{
lean_object* v___x_3791_; 
v___x_3791_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__1));
return v___x_3791_;
}
case 4:
{
lean_object* v___x_3792_; 
v___x_3792_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__2));
return v___x_3792_;
}
case 0:
{
lean_object* v___x_3793_; 
v___x_3793_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__3));
return v___x_3793_;
}
case 9:
{
lean_object* v___x_3794_; 
v___x_3794_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__4));
return v___x_3794_;
}
default: 
{
lean_object* v___x_3795_; 
v___x_3795_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__5));
return v___x_3795_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getUnboxOpName___boxed(lean_object* v_t_3796_){
_start:
{
lean_object* v_res_3797_; 
v_res_3797_ = l_Lean_IR_getUnboxOpName(v_t_3796_);
lean_dec(v_t_3796_);
return v_res_3797_;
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
