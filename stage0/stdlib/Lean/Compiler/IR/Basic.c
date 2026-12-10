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
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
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
LEAN_EXPORT uint64_t l_Lean_IR_instHashableVarId_hash(lean_object* v_x_12_){
_start:
{
uint64_t v___x_13_; uint64_t v___x_14_; uint64_t v___x_15_; 
v___x_13_ = 0ULL;
v___x_14_ = lean_uint64_of_nat(v_x_12_);
v___x_15_ = lean_uint64_mix_hash(v___x_13_, v___x_14_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instHashableVarId_hash___boxed(lean_object* v_x_16_){
_start:
{
uint64_t v_res_17_; lean_object* v_r_18_; 
v_res_17_ = l_Lean_IR_instHashableVarId_hash(v_x_16_);
lean_dec(v_x_16_);
v_r_18_ = lean_box_uint64(v_res_17_);
return v_r_18_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_IR_instReprVarId_repr_spec__0(lean_object* v_a_21_){
_start:
{
lean_object* v___x_22_; 
v___x_22_ = lean_nat_to_int(v_a_21_);
return v___x_22_;
}
}
static lean_object* _init_l_Lean_IR_instReprVarId_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_36_; lean_object* v___x_37_; 
v___x_36_ = lean_unsigned_to_nat(7u);
v___x_37_ = lean_nat_to_int(v___x_36_);
return v___x_37_;
}
}
static lean_object* _init_l_Lean_IR_instReprVarId_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_39_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__0));
v___x_40_ = lean_string_length(v___x_39_);
return v___x_40_;
}
}
static lean_object* _init_l_Lean_IR_instReprVarId_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_41_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__9, &l_Lean_IR_instReprVarId_repr___redArg___closed__9_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__9);
v___x_42_ = lean_nat_to_int(v___x_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprVarId_repr___redArg(lean_object* v_x_47_){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; uint8_t v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_48_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__6));
v___x_49_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__7, &l_Lean_IR_instReprVarId_repr___redArg___closed__7_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__7);
v___x_50_ = l_Nat_reprFast(v_x_47_);
v___x_51_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_51_, 0, v___x_50_);
v___x_52_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_52_, 0, v___x_49_);
lean_ctor_set(v___x_52_, 1, v___x_51_);
v___x_53_ = 0;
v___x_54_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_54_, 0, v___x_52_);
lean_ctor_set_uint8(v___x_54_, sizeof(void*)*1, v___x_53_);
v___x_55_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_55_, 0, v___x_48_);
lean_ctor_set(v___x_55_, 1, v___x_54_);
v___x_56_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__10, &l_Lean_IR_instReprVarId_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__10);
v___x_57_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__11));
v___x_58_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_58_, 0, v___x_57_);
lean_ctor_set(v___x_58_, 1, v___x_55_);
v___x_59_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__12));
v___x_60_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_60_, 0, v___x_58_);
lean_ctor_set(v___x_60_, 1, v___x_59_);
v___x_61_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_61_, 0, v___x_56_);
lean_ctor_set(v___x_61_, 1, v___x_60_);
v___x_62_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_62_, 0, v___x_61_);
lean_ctor_set_uint8(v___x_62_, sizeof(void*)*1, v___x_53_);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprVarId_repr___redArg___boxed(lean_object* v_x_63_){
_start:
{
lean_object* v_res_64_; 
v_res_64_ = l_Lean_IR_instReprVarId_repr___redArg(v_x_63_);
lean_dec(v_x_63_);
return v_res_64_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprVarId_repr(lean_object* v_x_65_, lean_object* v_prec_66_){
_start:
{
lean_object* v___x_67_; 
v___x_67_ = l_Lean_IR_instReprVarId_repr___redArg(v_x_65_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprVarId_repr___boxed(lean_object* v_x_68_, lean_object* v_prec_69_){
_start:
{
lean_object* v_res_70_; 
v_res_70_ = l_Lean_IR_instReprVarId_repr(v_x_68_, v_prec_69_);
lean_dec(v_prec_69_);
lean_dec(v_x_68_);
return v_res_70_;
}
}
static lean_object* _init_l_Lean_IR_instInhabitedJoinPointId_default(void){
_start:
{
lean_object* v___x_73_; 
v___x_73_ = lean_unsigned_to_nat(0u);
return v___x_73_;
}
}
static lean_object* _init_l_Lean_IR_instInhabitedJoinPointId(void){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = lean_unsigned_to_nat(0u);
return v___x_74_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_instBEqJoinPointId_beq(lean_object* v_x_75_, lean_object* v_x_76_){
_start:
{
uint8_t v___x_77_; 
v___x_77_ = lean_nat_dec_eq(v_x_75_, v_x_76_);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instBEqJoinPointId_beq___boxed(lean_object* v_x_78_, lean_object* v_x_79_){
_start:
{
uint8_t v_res_80_; lean_object* v_r_81_; 
v_res_80_ = l_Lean_IR_instBEqJoinPointId_beq(v_x_78_, v_x_79_);
lean_dec(v_x_79_);
lean_dec(v_x_78_);
v_r_81_ = lean_box(v_res_80_);
return v_r_81_;
}
}
LEAN_EXPORT uint64_t l_Lean_IR_instHashableJoinPointId_hash(lean_object* v_x_84_){
_start:
{
uint64_t v___x_85_; uint64_t v___x_86_; uint64_t v___x_87_; 
v___x_85_ = 0ULL;
v___x_86_ = lean_uint64_of_nat(v_x_84_);
v___x_87_ = lean_uint64_mix_hash(v___x_85_, v___x_86_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instHashableJoinPointId_hash___boxed(lean_object* v_x_88_){
_start:
{
uint64_t v_res_89_; lean_object* v_r_90_; 
v_res_89_ = l_Lean_IR_instHashableJoinPointId_hash(v_x_88_);
lean_dec(v_x_88_);
v_r_90_ = lean_box_uint64(v_res_89_);
return v_r_90_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprJoinPointId_repr___redArg(lean_object* v_x_93_){
_start:
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; uint8_t v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_94_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__6));
v___x_95_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__7, &l_Lean_IR_instReprVarId_repr___redArg___closed__7_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__7);
v___x_96_ = l_Nat_reprFast(v_x_93_);
v___x_97_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_97_, 0, v___x_96_);
v___x_98_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_98_, 0, v___x_95_);
lean_ctor_set(v___x_98_, 1, v___x_97_);
v___x_99_ = 0;
v___x_100_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_100_, 0, v___x_98_);
lean_ctor_set_uint8(v___x_100_, sizeof(void*)*1, v___x_99_);
v___x_101_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_101_, 0, v___x_94_);
lean_ctor_set(v___x_101_, 1, v___x_100_);
v___x_102_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__10, &l_Lean_IR_instReprVarId_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__10);
v___x_103_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__11));
v___x_104_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_104_, 0, v___x_103_);
lean_ctor_set(v___x_104_, 1, v___x_101_);
v___x_105_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__12));
v___x_106_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_106_, 0, v___x_104_);
lean_ctor_set(v___x_106_, 1, v___x_105_);
v___x_107_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_107_, 0, v___x_102_);
lean_ctor_set(v___x_107_, 1, v___x_106_);
v___x_108_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_108_, 0, v___x_107_);
lean_ctor_set_uint8(v___x_108_, sizeof(void*)*1, v___x_99_);
return v___x_108_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprJoinPointId_repr___redArg___boxed(lean_object* v_x_109_){
_start:
{
lean_object* v_res_110_; 
v_res_110_ = l_Lean_IR_instReprJoinPointId_repr___redArg(v_x_109_);
lean_dec(v_x_109_);
return v_res_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprJoinPointId_repr(lean_object* v_x_111_, lean_object* v_prec_112_){
_start:
{
lean_object* v___x_113_; 
v___x_113_ = l_Lean_IR_instReprJoinPointId_repr___redArg(v_x_111_);
return v___x_113_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprJoinPointId_repr___boxed(lean_object* v_x_114_, lean_object* v_prec_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = l_Lean_IR_instReprJoinPointId_repr(v_x_114_, v_prec_115_);
lean_dec(v_prec_115_);
lean_dec(v_x_114_);
return v_res_116_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Index_lt(lean_object* v_a_119_, lean_object* v_b_120_){
_start:
{
uint8_t v___x_121_; 
v___x_121_ = lean_nat_dec_lt(v_a_119_, v_b_120_);
return v___x_121_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Index_lt___boxed(lean_object* v_a_122_, lean_object* v_b_123_){
_start:
{
uint8_t v_res_124_; lean_object* v_r_125_; 
v_res_124_ = l_Lean_IR_Index_lt(v_a_122_, v_b_123_);
lean_dec(v_b_123_);
lean_dec(v_a_122_);
v_r_125_ = lean_box(v_res_124_);
return v_r_125_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instToStringVarId___lam__0(lean_object* v_a_127_){
_start:
{
lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_128_ = ((lean_object*)(l_Lean_IR_instToStringVarId___lam__0___closed__0));
v___x_129_ = l_Nat_reprFast(v_a_127_);
v___x_130_ = lean_string_append(v___x_128_, v___x_129_);
lean_dec_ref(v___x_129_);
return v___x_130_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instToStringVarId___lam__0___boxed(lean_object* v_a_131_){
_start:
{
lean_object* v_res_132_; 
v_res_132_ = l_Lean_IR_instToStringVarId___lam__0(v_a_131_);
lean_dec(v_a_131_);
return v_res_132_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instToStringJoinPointId___lam__0(lean_object* v_a_136_){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; 
v___x_137_ = ((lean_object*)(l_Lean_IR_instToStringJoinPointId___lam__0___closed__0));
v___x_138_ = l_Nat_reprFast(v_a_136_);
v___x_139_ = lean_string_append(v___x_137_, v___x_138_);
lean_dec_ref(v___x_138_);
return v___x_139_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instToStringJoinPointId___lam__0___boxed(lean_object* v_a_140_){
_start:
{
lean_object* v_res_141_; 
v_res_141_ = l_Lean_IR_instToStringJoinPointId___lam__0(v_a_140_);
lean_dec(v_a_140_);
return v_res_141_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_ctorIdx___impl(lean_object* v_x_144_){
_start:
{
lean_object* v___x_145_; 
v___x_145_ = lean_obj_tag_nat(v_x_144_);
return v___x_145_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_ctorIdx___impl___boxed(lean_object* v_x_146_){
_start:
{
lean_object* v_res_147_; 
v_res_147_ = l_Lean_IR_IRType_ctorIdx___impl(v_x_146_);
lean_dec(v_x_146_);
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_ctorElim___redArg(lean_object* v_t_148_, lean_object* v_k_149_){
_start:
{
switch(lean_obj_tag(v_t_148_))
{
case 10:
{
lean_object* v_leanTypeName_150_; lean_object* v_types_151_; lean_object* v___x_152_; 
v_leanTypeName_150_ = lean_ctor_get(v_t_148_, 0);
lean_inc(v_leanTypeName_150_);
v_types_151_ = lean_ctor_get(v_t_148_, 1);
lean_inc_ref(v_types_151_);
lean_dec_ref_known(v_t_148_, 2);
v___x_152_ = lean_apply_2(v_k_149_, v_leanTypeName_150_, v_types_151_);
return v___x_152_;
}
case 11:
{
lean_object* v_leanTypeName_153_; lean_object* v_types_154_; lean_object* v___x_155_; 
v_leanTypeName_153_ = lean_ctor_get(v_t_148_, 0);
lean_inc(v_leanTypeName_153_);
v_types_154_ = lean_ctor_get(v_t_148_, 1);
lean_inc_ref(v_types_154_);
lean_dec_ref_known(v_t_148_, 2);
v___x_155_ = lean_apply_2(v_k_149_, v_leanTypeName_153_, v_types_154_);
return v___x_155_;
}
default: 
{
lean_dec(v_t_148_);
return v_k_149_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_ctorElim(lean_object* v_motive__1_156_, lean_object* v_ctorIdx_157_, lean_object* v_t_158_, lean_object* v_h_159_, lean_object* v_k_160_){
_start:
{
lean_object* v___x_161_; 
v___x_161_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_158_, v_k_160_);
return v___x_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_ctorElim___boxed(lean_object* v_motive__1_162_, lean_object* v_ctorIdx_163_, lean_object* v_t_164_, lean_object* v_h_165_, lean_object* v_k_166_){
_start:
{
lean_object* v_res_167_; 
v_res_167_ = l_Lean_IR_IRType_ctorElim(v_motive__1_162_, v_ctorIdx_163_, v_t_164_, v_h_165_, v_k_166_);
lean_dec(v_ctorIdx_163_);
return v_res_167_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_float_elim___redArg(lean_object* v_t_168_, lean_object* v_float_169_){
_start:
{
lean_object* v___x_170_; 
v___x_170_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_168_, v_float_169_);
return v___x_170_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_float_elim(lean_object* v_motive__1_171_, lean_object* v_t_172_, lean_object* v_h_173_, lean_object* v_float_174_){
_start:
{
lean_object* v___x_175_; 
v___x_175_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_172_, v_float_174_);
return v___x_175_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint8_elim___redArg(lean_object* v_t_176_, lean_object* v_uint8_177_){
_start:
{
lean_object* v___x_178_; 
v___x_178_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_176_, v_uint8_177_);
return v___x_178_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint8_elim(lean_object* v_motive__1_179_, lean_object* v_t_180_, lean_object* v_h_181_, lean_object* v_uint8_182_){
_start:
{
lean_object* v___x_183_; 
v___x_183_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_180_, v_uint8_182_);
return v___x_183_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint16_elim___redArg(lean_object* v_t_184_, lean_object* v_uint16_185_){
_start:
{
lean_object* v___x_186_; 
v___x_186_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_184_, v_uint16_185_);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint16_elim(lean_object* v_motive__1_187_, lean_object* v_t_188_, lean_object* v_h_189_, lean_object* v_uint16_190_){
_start:
{
lean_object* v___x_191_; 
v___x_191_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_188_, v_uint16_190_);
return v___x_191_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint32_elim___redArg(lean_object* v_t_192_, lean_object* v_uint32_193_){
_start:
{
lean_object* v___x_194_; 
v___x_194_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_192_, v_uint32_193_);
return v___x_194_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint32_elim(lean_object* v_motive__1_195_, lean_object* v_t_196_, lean_object* v_h_197_, lean_object* v_uint32_198_){
_start:
{
lean_object* v___x_199_; 
v___x_199_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_196_, v_uint32_198_);
return v___x_199_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint64_elim___redArg(lean_object* v_t_200_, lean_object* v_uint64_201_){
_start:
{
lean_object* v___x_202_; 
v___x_202_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_200_, v_uint64_201_);
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_uint64_elim(lean_object* v_motive__1_203_, lean_object* v_t_204_, lean_object* v_h_205_, lean_object* v_uint64_206_){
_start:
{
lean_object* v___x_207_; 
v___x_207_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_204_, v_uint64_206_);
return v___x_207_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_usize_elim___redArg(lean_object* v_t_208_, lean_object* v_usize_209_){
_start:
{
lean_object* v___x_210_; 
v___x_210_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_208_, v_usize_209_);
return v___x_210_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_usize_elim(lean_object* v_motive__1_211_, lean_object* v_t_212_, lean_object* v_h_213_, lean_object* v_usize_214_){
_start:
{
lean_object* v___x_215_; 
v___x_215_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_212_, v_usize_214_);
return v___x_215_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_erased_elim___redArg(lean_object* v_t_216_, lean_object* v_erased_217_){
_start:
{
lean_object* v___x_218_; 
v___x_218_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_216_, v_erased_217_);
return v___x_218_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_erased_elim(lean_object* v_motive__1_219_, lean_object* v_t_220_, lean_object* v_h_221_, lean_object* v_erased_222_){
_start:
{
lean_object* v___x_223_; 
v___x_223_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_220_, v_erased_222_);
return v___x_223_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_object_elim___redArg(lean_object* v_t_224_, lean_object* v_object_225_){
_start:
{
lean_object* v___x_226_; 
v___x_226_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_224_, v_object_225_);
return v___x_226_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_object_elim(lean_object* v_motive__1_227_, lean_object* v_t_228_, lean_object* v_h_229_, lean_object* v_object_230_){
_start:
{
lean_object* v___x_231_; 
v___x_231_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_228_, v_object_230_);
return v___x_231_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_tobject_elim___redArg(lean_object* v_t_232_, lean_object* v_tobject_233_){
_start:
{
lean_object* v___x_234_; 
v___x_234_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_232_, v_tobject_233_);
return v___x_234_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_tobject_elim(lean_object* v_motive__1_235_, lean_object* v_t_236_, lean_object* v_h_237_, lean_object* v_tobject_238_){
_start:
{
lean_object* v___x_239_; 
v___x_239_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_236_, v_tobject_238_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_float32_elim___redArg(lean_object* v_t_240_, lean_object* v_float32_241_){
_start:
{
lean_object* v___x_242_; 
v___x_242_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_240_, v_float32_241_);
return v___x_242_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_float32_elim(lean_object* v_motive__1_243_, lean_object* v_t_244_, lean_object* v_h_245_, lean_object* v_float32_246_){
_start:
{
lean_object* v___x_247_; 
v___x_247_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_244_, v_float32_246_);
return v___x_247_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_struct_elim___redArg(lean_object* v_t_248_, lean_object* v_struct_249_){
_start:
{
lean_object* v___x_250_; 
v___x_250_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_248_, v_struct_249_);
return v___x_250_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_struct_elim(lean_object* v_motive__1_251_, lean_object* v_t_252_, lean_object* v_h_253_, lean_object* v_struct_254_){
_start:
{
lean_object* v___x_255_; 
v___x_255_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_252_, v_struct_254_);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_union_elim___redArg(lean_object* v_t_256_, lean_object* v_union_257_){
_start:
{
lean_object* v___x_258_; 
v___x_258_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_256_, v_union_257_);
return v___x_258_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_union_elim(lean_object* v_motive__1_259_, lean_object* v_t_260_, lean_object* v_h_261_, lean_object* v_union_262_){
_start:
{
lean_object* v___x_263_; 
v___x_263_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_260_, v_union_262_);
return v___x_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_tagged_elim___redArg(lean_object* v_t_264_, lean_object* v_tagged_265_){
_start:
{
lean_object* v___x_266_; 
v___x_266_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_264_, v_tagged_265_);
return v___x_266_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_tagged_elim(lean_object* v_motive__1_267_, lean_object* v_t_268_, lean_object* v_h_269_, lean_object* v_tagged_270_){
_start:
{
lean_object* v___x_271_; 
v___x_271_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_268_, v_tagged_270_);
return v___x_271_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_void_elim___redArg(lean_object* v_t_272_, lean_object* v_void_273_){
_start:
{
lean_object* v___x_274_; 
v___x_274_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_272_, v_void_273_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_void_elim(lean_object* v_motive__1_275_, lean_object* v_t_276_, lean_object* v_h_277_, lean_object* v_void_278_){
_start:
{
lean_object* v___x_279_; 
v___x_279_ = l_Lean_IR_IRType_ctorElim___redArg(v_t_276_, v_void_278_);
return v___x_279_;
}
}
static lean_object* _init_l_Lean_IR_instInhabitedIRType_default(void){
_start:
{
lean_object* v___x_280_; 
v___x_280_ = lean_box(0);
return v___x_280_;
}
}
static lean_object* _init_l_Lean_IR_instInhabitedIRType(void){
_start:
{
lean_object* v___x_281_; 
v___x_281_ = lean_box(0);
return v___x_281_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_IR_instBEqIRType_beq_spec__0(lean_object* v_x_282_, lean_object* v_x_283_){
_start:
{
if (lean_obj_tag(v_x_282_) == 0)
{
if (lean_obj_tag(v_x_283_) == 0)
{
uint8_t v___x_284_; 
v___x_284_ = 1;
return v___x_284_;
}
else
{
uint8_t v___x_285_; 
v___x_285_ = 0;
return v___x_285_;
}
}
else
{
if (lean_obj_tag(v_x_283_) == 0)
{
uint8_t v___x_286_; 
v___x_286_ = 0;
return v___x_286_;
}
else
{
lean_object* v_val_287_; lean_object* v_val_288_; uint8_t v___x_289_; 
v_val_287_ = lean_ctor_get(v_x_282_, 0);
v_val_288_ = lean_ctor_get(v_x_283_, 0);
v___x_289_ = lean_name_eq(v_val_287_, v_val_288_);
return v___x_289_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_IR_instBEqIRType_beq_spec__0___boxed(lean_object* v_x_290_, lean_object* v_x_291_){
_start:
{
uint8_t v_res_292_; lean_object* v_r_293_; 
v_res_292_ = l_instBEqOption_beq___at___00Lean_IR_instBEqIRType_beq_spec__0(v_x_290_, v_x_291_);
lean_dec(v_x_291_);
lean_dec(v_x_290_);
v_r_293_ = lean_box(v_res_292_);
return v_r_293_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_instBEqIRType_beq(lean_object* v_x_294_, lean_object* v_x_295_){
_start:
{
lean_object* v___x_296_; lean_object* v___x_297_; uint8_t v_decide_298_; 
v___x_296_ = lean_obj_tag_nat(v_x_294_);
v___x_297_ = lean_obj_tag_nat(v_x_295_);
v_decide_298_ = lean_nat_dec_eq(v___x_296_, v___x_297_);
if (v_decide_298_ == 0)
{
return v_decide_298_;
}
else
{
switch(lean_obj_tag(v_x_294_))
{
case 10:
{
lean_object* v_leanTypeName_299_; lean_object* v_types_300_; lean_object* v_leanTypeName_301_; lean_object* v_types_302_; uint8_t v___x_303_; 
v_leanTypeName_299_ = lean_ctor_get(v_x_294_, 0);
v_types_300_ = lean_ctor_get(v_x_294_, 1);
v_leanTypeName_301_ = lean_ctor_get(v_x_295_, 0);
v_types_302_ = lean_ctor_get(v_x_295_, 1);
v___x_303_ = l_instBEqOption_beq___at___00Lean_IR_instBEqIRType_beq_spec__0(v_leanTypeName_299_, v_leanTypeName_301_);
if (v___x_303_ == 0)
{
return v___x_303_;
}
else
{
lean_object* v___x_304_; lean_object* v___x_305_; uint8_t v___x_306_; 
v___x_304_ = lean_array_get_size(v_types_300_);
v___x_305_ = lean_array_get_size(v_types_302_);
v___x_306_ = lean_nat_dec_eq(v___x_304_, v___x_305_);
if (v___x_306_ == 0)
{
return v___x_306_;
}
else
{
uint8_t v___x_307_; 
v___x_307_ = l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1___redArg(v_types_300_, v_types_302_, v___x_304_);
return v___x_307_;
}
}
}
case 11:
{
lean_object* v_leanTypeName_308_; lean_object* v_types_309_; lean_object* v_leanTypeName_310_; lean_object* v_types_311_; uint8_t v___x_312_; 
v_leanTypeName_308_ = lean_ctor_get(v_x_294_, 0);
v_types_309_ = lean_ctor_get(v_x_294_, 1);
v_leanTypeName_310_ = lean_ctor_get(v_x_295_, 0);
v_types_311_ = lean_ctor_get(v_x_295_, 1);
v___x_312_ = lean_name_eq(v_leanTypeName_308_, v_leanTypeName_310_);
if (v___x_312_ == 0)
{
return v___x_312_;
}
else
{
lean_object* v___x_313_; lean_object* v___x_314_; uint8_t v___x_315_; 
v___x_313_ = lean_array_get_size(v_types_309_);
v___x_314_ = lean_array_get_size(v_types_311_);
v___x_315_ = lean_nat_dec_eq(v___x_313_, v___x_314_);
if (v___x_315_ == 0)
{
return v___x_315_;
}
else
{
uint8_t v___x_316_; 
v___x_316_ = l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1___redArg(v_types_309_, v_types_311_, v___x_313_);
return v___x_316_;
}
}
}
default: 
{
return v_decide_298_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1___redArg(lean_object* v_xs_317_, lean_object* v_ys_318_, lean_object* v_x_319_){
_start:
{
lean_object* v_zero_320_; uint8_t v_isZero_321_; 
v_zero_320_ = lean_unsigned_to_nat(0u);
v_isZero_321_ = lean_nat_dec_eq(v_x_319_, v_zero_320_);
if (v_isZero_321_ == 1)
{
lean_dec(v_x_319_);
return v_isZero_321_;
}
else
{
lean_object* v_one_322_; lean_object* v_n_323_; lean_object* v___x_324_; lean_object* v___x_325_; uint8_t v___x_326_; 
v_one_322_ = lean_unsigned_to_nat(1u);
v_n_323_ = lean_nat_sub(v_x_319_, v_one_322_);
lean_dec(v_x_319_);
v___x_324_ = lean_array_fget_borrowed(v_xs_317_, v_n_323_);
v___x_325_ = lean_array_fget_borrowed(v_ys_318_, v_n_323_);
v___x_326_ = l_Lean_IR_instBEqIRType_beq(v___x_324_, v___x_325_);
if (v___x_326_ == 0)
{
lean_dec(v_n_323_);
return v___x_326_;
}
else
{
v_x_319_ = v_n_323_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1___redArg___boxed(lean_object* v_xs_328_, lean_object* v_ys_329_, lean_object* v_x_330_){
_start:
{
uint8_t v_res_331_; lean_object* v_r_332_; 
v_res_331_ = l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1___redArg(v_xs_328_, v_ys_329_, v_x_330_);
lean_dec_ref(v_ys_329_);
lean_dec_ref(v_xs_328_);
v_r_332_ = lean_box(v_res_331_);
return v_r_332_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instBEqIRType_beq___boxed(lean_object* v_x_333_, lean_object* v_x_334_){
_start:
{
uint8_t v_res_335_; lean_object* v_r_336_; 
v_res_335_ = l_Lean_IR_instBEqIRType_beq(v_x_333_, v_x_334_);
lean_dec(v_x_334_);
lean_dec(v_x_333_);
v_r_336_ = lean_box(v_res_335_);
return v_r_336_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1(lean_object* v_xs_337_, lean_object* v_ys_338_, lean_object* v_hsz_339_, lean_object* v_x_340_, lean_object* v_x_341_){
_start:
{
uint8_t v___x_342_; 
v___x_342_ = l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1___redArg(v_xs_337_, v_ys_338_, v_x_340_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1___boxed(lean_object* v_xs_343_, lean_object* v_ys_344_, lean_object* v_hsz_345_, lean_object* v_x_346_, lean_object* v_x_347_){
_start:
{
uint8_t v_res_348_; lean_object* v_r_349_; 
v_res_348_ = l_Array_isEqvAux___at___00Lean_IR_instBEqIRType_beq_spec__1(v_xs_343_, v_ys_344_, v_hsz_345_, v_x_346_, v_x_347_);
lean_dec_ref(v_ys_344_);
lean_dec_ref(v_xs_343_);
v_r_349_ = lean_box(v_res_348_);
return v_r_349_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0(lean_object* v_x_358_, lean_object* v_x_359_){
_start:
{
if (lean_obj_tag(v_x_358_) == 0)
{
lean_object* v___x_360_; 
v___x_360_ = ((lean_object*)(l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__1));
return v___x_360_;
}
else
{
lean_object* v_val_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; 
v_val_361_ = lean_ctor_get(v_x_358_, 0);
lean_inc(v_val_361_);
lean_dec_ref_known(v_x_358_, 1);
v___x_362_ = ((lean_object*)(l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___closed__3));
v___x_363_ = lean_unsigned_to_nat(1024u);
v___x_364_ = l_Lean_Name_reprPrec(v_val_361_, v___x_363_);
v___x_365_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_365_, 0, v___x_362_);
lean_ctor_set(v___x_365_, 1, v___x_364_);
v___x_366_ = l_Repr_addAppParen(v___x_365_, v_x_359_);
return v___x_366_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0___boxed(lean_object* v_x_367_, lean_object* v_x_368_){
_start:
{
lean_object* v_res_369_; 
v_res_369_ = l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0(v_x_367_, v_x_368_);
lean_dec(v_x_368_);
return v_res_369_;
}
}
static lean_object* _init_l_Lean_IR_instReprIRType_repr___closed__24(void){
_start:
{
lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_406_ = lean_unsigned_to_nat(2u);
v___x_407_ = lean_nat_to_int(v___x_406_);
return v___x_407_;
}
}
static lean_object* _init_l_Lean_IR_instReprIRType_repr___closed__25(void){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_408_ = lean_unsigned_to_nat(1u);
v___x_409_ = lean_nat_to_int(v___x_408_);
return v___x_409_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1_spec__2_spec__3(lean_object* v_x_422_, lean_object* v_x_423_, lean_object* v_x_424_){
_start:
{
if (lean_obj_tag(v_x_424_) == 0)
{
lean_dec(v_x_422_);
return v_x_423_;
}
else
{
lean_object* v_head_425_; lean_object* v_tail_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_437_; 
v_head_425_ = lean_ctor_get(v_x_424_, 0);
v_tail_426_ = lean_ctor_get(v_x_424_, 1);
v_isSharedCheck_437_ = !lean_is_exclusive(v_x_424_);
if (v_isSharedCheck_437_ == 0)
{
v___x_428_ = v_x_424_;
v_isShared_429_ = v_isSharedCheck_437_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_tail_426_);
lean_inc(v_head_425_);
lean_dec(v_x_424_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_437_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v___x_431_; 
lean_inc(v_x_422_);
if (v_isShared_429_ == 0)
{
lean_ctor_set_tag(v___x_428_, 5);
lean_ctor_set(v___x_428_, 1, v_x_422_);
lean_ctor_set(v___x_428_, 0, v_x_423_);
v___x_431_ = v___x_428_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_436_; 
v_reuseFailAlloc_436_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_436_, 0, v_x_423_);
lean_ctor_set(v_reuseFailAlloc_436_, 1, v_x_422_);
v___x_431_ = v_reuseFailAlloc_436_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; 
v___x_432_ = lean_unsigned_to_nat(0u);
v___x_433_ = l_Lean_IR_instReprIRType_repr(v_head_425_, v___x_432_);
v___x_434_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_434_, 0, v___x_431_);
lean_ctor_set(v___x_434_, 1, v___x_433_);
v_x_423_ = v___x_434_;
v_x_424_ = v_tail_426_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1_spec__2(lean_object* v_x_438_, lean_object* v_x_439_, lean_object* v_x_440_){
_start:
{
if (lean_obj_tag(v_x_440_) == 0)
{
lean_dec(v_x_438_);
return v_x_439_;
}
else
{
lean_object* v_head_441_; lean_object* v_tail_442_; lean_object* v___x_444_; uint8_t v_isShared_445_; uint8_t v_isSharedCheck_453_; 
v_head_441_ = lean_ctor_get(v_x_440_, 0);
v_tail_442_ = lean_ctor_get(v_x_440_, 1);
v_isSharedCheck_453_ = !lean_is_exclusive(v_x_440_);
if (v_isSharedCheck_453_ == 0)
{
v___x_444_ = v_x_440_;
v_isShared_445_ = v_isSharedCheck_453_;
goto v_resetjp_443_;
}
else
{
lean_inc(v_tail_442_);
lean_inc(v_head_441_);
lean_dec(v_x_440_);
v___x_444_ = lean_box(0);
v_isShared_445_ = v_isSharedCheck_453_;
goto v_resetjp_443_;
}
v_resetjp_443_:
{
lean_object* v___x_447_; 
lean_inc(v_x_438_);
if (v_isShared_445_ == 0)
{
lean_ctor_set_tag(v___x_444_, 5);
lean_ctor_set(v___x_444_, 1, v_x_438_);
lean_ctor_set(v___x_444_, 0, v_x_439_);
v___x_447_ = v___x_444_;
goto v_reusejp_446_;
}
else
{
lean_object* v_reuseFailAlloc_452_; 
v_reuseFailAlloc_452_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_452_, 0, v_x_439_);
lean_ctor_set(v_reuseFailAlloc_452_, 1, v_x_438_);
v___x_447_ = v_reuseFailAlloc_452_;
goto v_reusejp_446_;
}
v_reusejp_446_:
{
lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; 
v___x_448_ = lean_unsigned_to_nat(0u);
v___x_449_ = l_Lean_IR_instReprIRType_repr(v_head_441_, v___x_448_);
v___x_450_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_450_, 0, v___x_447_);
lean_ctor_set(v___x_450_, 1, v___x_449_);
v___x_451_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1_spec__2_spec__3(v_x_438_, v___x_450_, v_tail_442_);
return v___x_451_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1(lean_object* v_x_454_, lean_object* v_x_455_){
_start:
{
if (lean_obj_tag(v_x_454_) == 0)
{
lean_object* v___x_456_; 
lean_dec(v_x_455_);
v___x_456_ = lean_box(0);
return v___x_456_;
}
else
{
lean_object* v_tail_457_; 
v_tail_457_ = lean_ctor_get(v_x_454_, 1);
if (lean_obj_tag(v_tail_457_) == 0)
{
lean_object* v_head_458_; lean_object* v___x_459_; 
lean_dec(v_x_455_);
v_head_458_ = lean_ctor_get(v_x_454_, 0);
lean_inc(v_head_458_);
lean_dec_ref_known(v_x_454_, 2);
v___x_459_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1___lam__0(v_head_458_);
return v___x_459_;
}
else
{
lean_object* v_head_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
lean_inc(v_tail_457_);
v_head_460_ = lean_ctor_get(v_x_454_, 0);
lean_inc(v_head_460_);
lean_dec_ref_known(v_x_454_, 2);
v___x_461_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1___lam__0(v_head_460_);
v___x_462_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1_spec__2(v_x_455_, v___x_461_, v_tail_457_);
return v___x_462_;
}
}
}
}
static lean_object* _init_l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__5(void){
_start:
{
lean_object* v___x_464_; lean_object* v___x_465_; 
v___x_464_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__0));
v___x_465_ = lean_string_length(v___x_464_);
return v___x_465_;
}
}
static lean_object* _init_l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__6(void){
_start:
{
lean_object* v___x_466_; lean_object* v___x_467_; 
v___x_466_ = lean_obj_once(&l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__5, &l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__5_once, _init_l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__5);
v___x_467_ = lean_nat_to_int(v___x_466_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1(lean_object* v_xs_476_){
_start:
{
lean_object* v___x_477_; lean_object* v___x_478_; uint8_t v___x_479_; 
v___x_477_ = lean_array_get_size(v_xs_476_);
v___x_478_ = lean_unsigned_to_nat(0u);
v___x_479_ = lean_nat_dec_eq(v___x_477_, v___x_478_);
if (v___x_479_ == 0)
{
lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_480_ = lean_array_to_list(v_xs_476_);
v___x_481_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__3));
v___x_482_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1(v___x_480_, v___x_481_);
v___x_483_ = lean_obj_once(&l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__6, &l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__6_once, _init_l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__6);
v___x_484_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__7));
v___x_485_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_485_, 0, v___x_484_);
lean_ctor_set(v___x_485_, 1, v___x_482_);
v___x_486_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__8));
v___x_487_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_487_, 0, v___x_485_);
lean_ctor_set(v___x_487_, 1, v___x_486_);
v___x_488_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_488_, 0, v___x_483_);
lean_ctor_set(v___x_488_, 1, v___x_487_);
v___x_489_ = l_Std_Format_fill(v___x_488_);
return v___x_489_;
}
else
{
lean_object* v___x_490_; 
lean_dec_ref(v_xs_476_);
v___x_490_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__10));
return v___x_490_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprIRType_repr(lean_object* v_x_497_, lean_object* v_prec_498_){
_start:
{
lean_object* v___y_500_; lean_object* v___y_507_; lean_object* v___y_514_; lean_object* v___y_521_; lean_object* v___y_528_; lean_object* v___y_535_; lean_object* v___y_542_; lean_object* v___y_549_; lean_object* v___y_556_; lean_object* v___y_563_; lean_object* v___y_570_; lean_object* v___y_577_; 
switch(lean_obj_tag(v_x_497_))
{
case 0:
{
lean_object* v___x_583_; uint8_t v___x_584_; 
v___x_583_ = lean_unsigned_to_nat(1024u);
v___x_584_ = lean_nat_dec_le(v___x_583_, v_prec_498_);
if (v___x_584_ == 0)
{
lean_object* v___x_585_; 
v___x_585_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_500_ = v___x_585_;
goto v___jp_499_;
}
else
{
lean_object* v___x_586_; 
v___x_586_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_500_ = v___x_586_;
goto v___jp_499_;
}
}
case 1:
{
lean_object* v___x_587_; uint8_t v___x_588_; 
v___x_587_ = lean_unsigned_to_nat(1024u);
v___x_588_ = lean_nat_dec_le(v___x_587_, v_prec_498_);
if (v___x_588_ == 0)
{
lean_object* v___x_589_; 
v___x_589_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_507_ = v___x_589_;
goto v___jp_506_;
}
else
{
lean_object* v___x_590_; 
v___x_590_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_507_ = v___x_590_;
goto v___jp_506_;
}
}
case 2:
{
lean_object* v___x_591_; uint8_t v___x_592_; 
v___x_591_ = lean_unsigned_to_nat(1024u);
v___x_592_ = lean_nat_dec_le(v___x_591_, v_prec_498_);
if (v___x_592_ == 0)
{
lean_object* v___x_593_; 
v___x_593_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_514_ = v___x_593_;
goto v___jp_513_;
}
else
{
lean_object* v___x_594_; 
v___x_594_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_514_ = v___x_594_;
goto v___jp_513_;
}
}
case 3:
{
lean_object* v___x_595_; uint8_t v___x_596_; 
v___x_595_ = lean_unsigned_to_nat(1024u);
v___x_596_ = lean_nat_dec_le(v___x_595_, v_prec_498_);
if (v___x_596_ == 0)
{
lean_object* v___x_597_; 
v___x_597_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_521_ = v___x_597_;
goto v___jp_520_;
}
else
{
lean_object* v___x_598_; 
v___x_598_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_521_ = v___x_598_;
goto v___jp_520_;
}
}
case 4:
{
lean_object* v___x_599_; uint8_t v___x_600_; 
v___x_599_ = lean_unsigned_to_nat(1024u);
v___x_600_ = lean_nat_dec_le(v___x_599_, v_prec_498_);
if (v___x_600_ == 0)
{
lean_object* v___x_601_; 
v___x_601_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_528_ = v___x_601_;
goto v___jp_527_;
}
else
{
lean_object* v___x_602_; 
v___x_602_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_528_ = v___x_602_;
goto v___jp_527_;
}
}
case 5:
{
lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_603_ = lean_unsigned_to_nat(1024u);
v___x_604_ = lean_nat_dec_le(v___x_603_, v_prec_498_);
if (v___x_604_ == 0)
{
lean_object* v___x_605_; 
v___x_605_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_535_ = v___x_605_;
goto v___jp_534_;
}
else
{
lean_object* v___x_606_; 
v___x_606_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_535_ = v___x_606_;
goto v___jp_534_;
}
}
case 6:
{
lean_object* v___x_607_; uint8_t v___x_608_; 
v___x_607_ = lean_unsigned_to_nat(1024u);
v___x_608_ = lean_nat_dec_le(v___x_607_, v_prec_498_);
if (v___x_608_ == 0)
{
lean_object* v___x_609_; 
v___x_609_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_542_ = v___x_609_;
goto v___jp_541_;
}
else
{
lean_object* v___x_610_; 
v___x_610_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_542_ = v___x_610_;
goto v___jp_541_;
}
}
case 7:
{
lean_object* v___x_611_; uint8_t v___x_612_; 
v___x_611_ = lean_unsigned_to_nat(1024u);
v___x_612_ = lean_nat_dec_le(v___x_611_, v_prec_498_);
if (v___x_612_ == 0)
{
lean_object* v___x_613_; 
v___x_613_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_549_ = v___x_613_;
goto v___jp_548_;
}
else
{
lean_object* v___x_614_; 
v___x_614_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_549_ = v___x_614_;
goto v___jp_548_;
}
}
case 8:
{
lean_object* v___x_615_; uint8_t v___x_616_; 
v___x_615_ = lean_unsigned_to_nat(1024u);
v___x_616_ = lean_nat_dec_le(v___x_615_, v_prec_498_);
if (v___x_616_ == 0)
{
lean_object* v___x_617_; 
v___x_617_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_556_ = v___x_617_;
goto v___jp_555_;
}
else
{
lean_object* v___x_618_; 
v___x_618_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_556_ = v___x_618_;
goto v___jp_555_;
}
}
case 9:
{
lean_object* v___x_619_; uint8_t v___x_620_; 
v___x_619_ = lean_unsigned_to_nat(1024u);
v___x_620_ = lean_nat_dec_le(v___x_619_, v_prec_498_);
if (v___x_620_ == 0)
{
lean_object* v___x_621_; 
v___x_621_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_563_ = v___x_621_;
goto v___jp_562_;
}
else
{
lean_object* v___x_622_; 
v___x_622_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_563_ = v___x_622_;
goto v___jp_562_;
}
}
case 10:
{
lean_object* v_leanTypeName_623_; lean_object* v_types_624_; lean_object* v___x_626_; uint8_t v_isShared_627_; uint8_t v_isSharedCheck_648_; 
v_leanTypeName_623_ = lean_ctor_get(v_x_497_, 0);
v_types_624_ = lean_ctor_get(v_x_497_, 1);
v_isSharedCheck_648_ = !lean_is_exclusive(v_x_497_);
if (v_isSharedCheck_648_ == 0)
{
v___x_626_ = v_x_497_;
v_isShared_627_ = v_isSharedCheck_648_;
goto v_resetjp_625_;
}
else
{
lean_inc(v_types_624_);
lean_inc(v_leanTypeName_623_);
lean_dec(v_x_497_);
v___x_626_ = lean_box(0);
v_isShared_627_ = v_isSharedCheck_648_;
goto v_resetjp_625_;
}
v_resetjp_625_:
{
lean_object* v___y_629_; lean_object* v___x_644_; uint8_t v___x_645_; 
v___x_644_ = lean_unsigned_to_nat(1024u);
v___x_645_ = lean_nat_dec_le(v___x_644_, v_prec_498_);
if (v___x_645_ == 0)
{
lean_object* v___x_646_; 
v___x_646_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_629_ = v___x_646_;
goto v___jp_628_;
}
else
{
lean_object* v___x_647_; 
v___x_647_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_629_ = v___x_647_;
goto v___jp_628_;
}
v___jp_628_:
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_635_; 
v___x_630_ = lean_box(1);
v___x_631_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__28));
v___x_632_ = lean_unsigned_to_nat(1024u);
v___x_633_ = l_Option_repr___at___00Lean_IR_instReprIRType_repr_spec__0(v_leanTypeName_623_, v___x_632_);
if (v_isShared_627_ == 0)
{
lean_ctor_set_tag(v___x_626_, 5);
lean_ctor_set(v___x_626_, 1, v___x_633_);
lean_ctor_set(v___x_626_, 0, v___x_631_);
v___x_635_ = v___x_626_;
goto v_reusejp_634_;
}
else
{
lean_object* v_reuseFailAlloc_643_; 
v_reuseFailAlloc_643_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_643_, 0, v___x_631_);
lean_ctor_set(v_reuseFailAlloc_643_, 1, v___x_633_);
v___x_635_ = v_reuseFailAlloc_643_;
goto v_reusejp_634_;
}
v_reusejp_634_:
{
lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; uint8_t v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; 
v___x_636_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_636_, 0, v___x_635_);
lean_ctor_set(v___x_636_, 1, v___x_630_);
v___x_637_ = l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1(v_types_624_);
v___x_638_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_638_, 0, v___x_636_);
lean_ctor_set(v___x_638_, 1, v___x_637_);
lean_inc(v___y_629_);
v___x_639_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_639_, 0, v___y_629_);
lean_ctor_set(v___x_639_, 1, v___x_638_);
v___x_640_ = 0;
v___x_641_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_641_, 0, v___x_639_);
lean_ctor_set_uint8(v___x_641_, sizeof(void*)*1, v___x_640_);
v___x_642_ = l_Repr_addAppParen(v___x_641_, v_prec_498_);
return v___x_642_;
}
}
}
}
case 11:
{
lean_object* v_leanTypeName_649_; lean_object* v_types_650_; lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_674_; 
v_leanTypeName_649_ = lean_ctor_get(v_x_497_, 0);
v_types_650_ = lean_ctor_get(v_x_497_, 1);
v_isSharedCheck_674_ = !lean_is_exclusive(v_x_497_);
if (v_isSharedCheck_674_ == 0)
{
v___x_652_ = v_x_497_;
v_isShared_653_ = v_isSharedCheck_674_;
goto v_resetjp_651_;
}
else
{
lean_inc(v_types_650_);
lean_inc(v_leanTypeName_649_);
lean_dec(v_x_497_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_674_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
lean_object* v___y_655_; lean_object* v___x_670_; uint8_t v___x_671_; 
v___x_670_ = lean_unsigned_to_nat(1024u);
v___x_671_ = lean_nat_dec_le(v___x_670_, v_prec_498_);
if (v___x_671_ == 0)
{
lean_object* v___x_672_; 
v___x_672_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_655_ = v___x_672_;
goto v___jp_654_;
}
else
{
lean_object* v___x_673_; 
v___x_673_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_655_ = v___x_673_;
goto v___jp_654_;
}
v___jp_654_:
{
lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_661_; 
v___x_656_ = lean_box(1);
v___x_657_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__31));
v___x_658_ = lean_unsigned_to_nat(1024u);
v___x_659_ = l_Lean_Name_reprPrec(v_leanTypeName_649_, v___x_658_);
if (v_isShared_653_ == 0)
{
lean_ctor_set_tag(v___x_652_, 5);
lean_ctor_set(v___x_652_, 1, v___x_659_);
lean_ctor_set(v___x_652_, 0, v___x_657_);
v___x_661_ = v___x_652_;
goto v_reusejp_660_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v___x_657_);
lean_ctor_set(v_reuseFailAlloc_669_, 1, v___x_659_);
v___x_661_ = v_reuseFailAlloc_669_;
goto v_reusejp_660_;
}
v_reusejp_660_:
{
lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; uint8_t v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; 
v___x_662_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_662_, 0, v___x_661_);
lean_ctor_set(v___x_662_, 1, v___x_656_);
v___x_663_ = l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1(v_types_650_);
v___x_664_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_664_, 0, v___x_662_);
lean_ctor_set(v___x_664_, 1, v___x_663_);
lean_inc(v___y_655_);
v___x_665_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_665_, 0, v___y_655_);
lean_ctor_set(v___x_665_, 1, v___x_664_);
v___x_666_ = 0;
v___x_667_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_667_, 0, v___x_665_);
lean_ctor_set_uint8(v___x_667_, sizeof(void*)*1, v___x_666_);
v___x_668_ = l_Repr_addAppParen(v___x_667_, v_prec_498_);
return v___x_668_;
}
}
}
}
case 12:
{
lean_object* v___x_675_; uint8_t v___x_676_; 
v___x_675_ = lean_unsigned_to_nat(1024u);
v___x_676_ = lean_nat_dec_le(v___x_675_, v_prec_498_);
if (v___x_676_ == 0)
{
lean_object* v___x_677_; 
v___x_677_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_570_ = v___x_677_;
goto v___jp_569_;
}
else
{
lean_object* v___x_678_; 
v___x_678_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_570_ = v___x_678_;
goto v___jp_569_;
}
}
default: 
{
lean_object* v___x_679_; uint8_t v___x_680_; 
v___x_679_ = lean_unsigned_to_nat(1024u);
v___x_680_ = lean_nat_dec_le(v___x_679_, v_prec_498_);
if (v___x_680_ == 0)
{
lean_object* v___x_681_; 
v___x_681_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__24, &l_Lean_IR_instReprIRType_repr___closed__24_once, _init_l_Lean_IR_instReprIRType_repr___closed__24);
v___y_577_ = v___x_681_;
goto v___jp_576_;
}
else
{
lean_object* v___x_682_; 
v___x_682_ = lean_obj_once(&l_Lean_IR_instReprIRType_repr___closed__25, &l_Lean_IR_instReprIRType_repr___closed__25_once, _init_l_Lean_IR_instReprIRType_repr___closed__25);
v___y_577_ = v___x_682_;
goto v___jp_576_;
}
}
}
v___jp_499_:
{
lean_object* v___x_501_; lean_object* v___x_502_; uint8_t v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; 
v___x_501_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__1));
lean_inc(v___y_500_);
v___x_502_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_502_, 0, v___y_500_);
lean_ctor_set(v___x_502_, 1, v___x_501_);
v___x_503_ = 0;
v___x_504_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_504_, 0, v___x_502_);
lean_ctor_set_uint8(v___x_504_, sizeof(void*)*1, v___x_503_);
v___x_505_ = l_Repr_addAppParen(v___x_504_, v_prec_498_);
return v___x_505_;
}
v___jp_506_:
{
lean_object* v___x_508_; lean_object* v___x_509_; uint8_t v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; 
v___x_508_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__3));
lean_inc(v___y_507_);
v___x_509_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_509_, 0, v___y_507_);
lean_ctor_set(v___x_509_, 1, v___x_508_);
v___x_510_ = 0;
v___x_511_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_511_, 0, v___x_509_);
lean_ctor_set_uint8(v___x_511_, sizeof(void*)*1, v___x_510_);
v___x_512_ = l_Repr_addAppParen(v___x_511_, v_prec_498_);
return v___x_512_;
}
v___jp_513_:
{
lean_object* v___x_515_; lean_object* v___x_516_; uint8_t v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; 
v___x_515_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__5));
lean_inc(v___y_514_);
v___x_516_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_516_, 0, v___y_514_);
lean_ctor_set(v___x_516_, 1, v___x_515_);
v___x_517_ = 0;
v___x_518_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_518_, 0, v___x_516_);
lean_ctor_set_uint8(v___x_518_, sizeof(void*)*1, v___x_517_);
v___x_519_ = l_Repr_addAppParen(v___x_518_, v_prec_498_);
return v___x_519_;
}
v___jp_520_:
{
lean_object* v___x_522_; lean_object* v___x_523_; uint8_t v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; 
v___x_522_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__7));
lean_inc(v___y_521_);
v___x_523_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_523_, 0, v___y_521_);
lean_ctor_set(v___x_523_, 1, v___x_522_);
v___x_524_ = 0;
v___x_525_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_525_, 0, v___x_523_);
lean_ctor_set_uint8(v___x_525_, sizeof(void*)*1, v___x_524_);
v___x_526_ = l_Repr_addAppParen(v___x_525_, v_prec_498_);
return v___x_526_;
}
v___jp_527_:
{
lean_object* v___x_529_; lean_object* v___x_530_; uint8_t v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; 
v___x_529_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__9));
lean_inc(v___y_528_);
v___x_530_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_530_, 0, v___y_528_);
lean_ctor_set(v___x_530_, 1, v___x_529_);
v___x_531_ = 0;
v___x_532_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_532_, 0, v___x_530_);
lean_ctor_set_uint8(v___x_532_, sizeof(void*)*1, v___x_531_);
v___x_533_ = l_Repr_addAppParen(v___x_532_, v_prec_498_);
return v___x_533_;
}
v___jp_534_:
{
lean_object* v___x_536_; lean_object* v___x_537_; uint8_t v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; 
v___x_536_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__11));
lean_inc(v___y_535_);
v___x_537_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_537_, 0, v___y_535_);
lean_ctor_set(v___x_537_, 1, v___x_536_);
v___x_538_ = 0;
v___x_539_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_539_, 0, v___x_537_);
lean_ctor_set_uint8(v___x_539_, sizeof(void*)*1, v___x_538_);
v___x_540_ = l_Repr_addAppParen(v___x_539_, v_prec_498_);
return v___x_540_;
}
v___jp_541_:
{
lean_object* v___x_543_; lean_object* v___x_544_; uint8_t v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_543_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__13));
lean_inc(v___y_542_);
v___x_544_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_544_, 0, v___y_542_);
lean_ctor_set(v___x_544_, 1, v___x_543_);
v___x_545_ = 0;
v___x_546_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_546_, 0, v___x_544_);
lean_ctor_set_uint8(v___x_546_, sizeof(void*)*1, v___x_545_);
v___x_547_ = l_Repr_addAppParen(v___x_546_, v_prec_498_);
return v___x_547_;
}
v___jp_548_:
{
lean_object* v___x_550_; lean_object* v___x_551_; uint8_t v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; 
v___x_550_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__15));
lean_inc(v___y_549_);
v___x_551_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_551_, 0, v___y_549_);
lean_ctor_set(v___x_551_, 1, v___x_550_);
v___x_552_ = 0;
v___x_553_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_553_, 0, v___x_551_);
lean_ctor_set_uint8(v___x_553_, sizeof(void*)*1, v___x_552_);
v___x_554_ = l_Repr_addAppParen(v___x_553_, v_prec_498_);
return v___x_554_;
}
v___jp_555_:
{
lean_object* v___x_557_; lean_object* v___x_558_; uint8_t v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; 
v___x_557_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__17));
lean_inc(v___y_556_);
v___x_558_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_558_, 0, v___y_556_);
lean_ctor_set(v___x_558_, 1, v___x_557_);
v___x_559_ = 0;
v___x_560_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_560_, 0, v___x_558_);
lean_ctor_set_uint8(v___x_560_, sizeof(void*)*1, v___x_559_);
v___x_561_ = l_Repr_addAppParen(v___x_560_, v_prec_498_);
return v___x_561_;
}
v___jp_562_:
{
lean_object* v___x_564_; lean_object* v___x_565_; uint8_t v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; 
v___x_564_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__19));
lean_inc(v___y_563_);
v___x_565_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_565_, 0, v___y_563_);
lean_ctor_set(v___x_565_, 1, v___x_564_);
v___x_566_ = 0;
v___x_567_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_567_, 0, v___x_565_);
lean_ctor_set_uint8(v___x_567_, sizeof(void*)*1, v___x_566_);
v___x_568_ = l_Repr_addAppParen(v___x_567_, v_prec_498_);
return v___x_568_;
}
v___jp_569_:
{
lean_object* v___x_571_; lean_object* v___x_572_; uint8_t v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; 
v___x_571_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__21));
lean_inc(v___y_570_);
v___x_572_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_572_, 0, v___y_570_);
lean_ctor_set(v___x_572_, 1, v___x_571_);
v___x_573_ = 0;
v___x_574_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_574_, 0, v___x_572_);
lean_ctor_set_uint8(v___x_574_, sizeof(void*)*1, v___x_573_);
v___x_575_ = l_Repr_addAppParen(v___x_574_, v_prec_498_);
return v___x_575_;
}
v___jp_576_:
{
lean_object* v___x_578_; lean_object* v___x_579_; uint8_t v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
v___x_578_ = ((lean_object*)(l_Lean_IR_instReprIRType_repr___closed__23));
lean_inc(v___y_577_);
v___x_579_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_579_, 0, v___y_577_);
lean_ctor_set(v___x_579_, 1, v___x_578_);
v___x_580_ = 0;
v___x_581_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_581_, 0, v___x_579_);
lean_ctor_set_uint8(v___x_581_, sizeof(void*)*1, v___x_580_);
v___x_582_ = l_Repr_addAppParen(v___x_581_, v_prec_498_);
return v___x_582_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1_spec__1___lam__0(lean_object* v___y_683_){
_start:
{
lean_object* v___x_684_; lean_object* v___x_685_; 
v___x_684_ = lean_unsigned_to_nat(0u);
v___x_685_ = l_Lean_IR_instReprIRType_repr(v___y_683_, v___x_684_);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprIRType_repr___boxed(lean_object* v_x_686_, lean_object* v_prec_687_){
_start:
{
lean_object* v_res_688_; 
v_res_688_ = l_Lean_IR_instReprIRType_repr(v_x_686_, v_prec_687_);
lean_dec(v_prec_687_);
return v_res_688_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_IRType_isScalar(lean_object* v_x_691_){
_start:
{
switch(lean_obj_tag(v_x_691_))
{
case 0:
{
uint8_t v___x_692_; 
v___x_692_ = 1;
return v___x_692_;
}
case 9:
{
uint8_t v___x_693_; 
v___x_693_ = 1;
return v___x_693_;
}
case 1:
{
uint8_t v___x_694_; 
v___x_694_ = 1;
return v___x_694_;
}
case 2:
{
uint8_t v___x_695_; 
v___x_695_ = 1;
return v___x_695_;
}
case 3:
{
uint8_t v___x_696_; 
v___x_696_ = 1;
return v___x_696_;
}
case 4:
{
uint8_t v___x_697_; 
v___x_697_ = 1;
return v___x_697_;
}
case 5:
{
uint8_t v___x_698_; 
v___x_698_ = 1;
return v___x_698_;
}
default: 
{
uint8_t v___x_699_; 
v___x_699_ = 0;
return v___x_699_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_isScalar___boxed(lean_object* v_x_700_){
_start:
{
uint8_t v_res_701_; lean_object* v_r_702_; 
v_res_701_ = l_Lean_IR_IRType_isScalar(v_x_700_);
lean_dec(v_x_700_);
v_r_702_ = lean_box(v_res_701_);
return v_r_702_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_IRType_isObj(lean_object* v_x_703_){
_start:
{
switch(lean_obj_tag(v_x_703_))
{
case 7:
{
uint8_t v___x_704_; 
v___x_704_ = 1;
return v___x_704_;
}
case 12:
{
uint8_t v___x_705_; 
v___x_705_ = 1;
return v___x_705_;
}
case 8:
{
uint8_t v___x_706_; 
v___x_706_ = 1;
return v___x_706_;
}
case 13:
{
uint8_t v___x_707_; 
v___x_707_ = 1;
return v___x_707_;
}
default: 
{
uint8_t v___x_708_; 
v___x_708_ = 0;
return v___x_708_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_isObj___boxed(lean_object* v_x_709_){
_start:
{
uint8_t v_res_710_; lean_object* v_r_711_; 
v_res_710_ = l_Lean_IR_IRType_isObj(v_x_709_);
lean_dec(v_x_709_);
v_r_711_ = lean_box(v_res_710_);
return v_r_711_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_IRType_isPossibleRef(lean_object* v_x_712_){
_start:
{
switch(lean_obj_tag(v_x_712_))
{
case 7:
{
uint8_t v___x_713_; 
v___x_713_ = 1;
return v___x_713_;
}
case 8:
{
uint8_t v___x_714_; 
v___x_714_ = 1;
return v___x_714_;
}
default: 
{
uint8_t v___x_715_; 
v___x_715_ = 0;
return v___x_715_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_isPossibleRef___boxed(lean_object* v_x_716_){
_start:
{
uint8_t v_res_717_; lean_object* v_r_718_; 
v_res_717_ = l_Lean_IR_IRType_isPossibleRef(v_x_716_);
lean_dec(v_x_716_);
v_r_718_ = lean_box(v_res_717_);
return v_r_718_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_IRType_isDefiniteRef(lean_object* v_x_719_){
_start:
{
if (lean_obj_tag(v_x_719_) == 7)
{
uint8_t v___x_720_; 
v___x_720_ = 1;
return v___x_720_;
}
else
{
uint8_t v___x_721_; 
v___x_721_ = 0;
return v___x_721_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_isDefiniteRef___boxed(lean_object* v_x_722_){
_start:
{
uint8_t v_res_723_; lean_object* v_r_724_; 
v_res_723_ = l_Lean_IR_IRType_isDefiniteRef(v_x_722_);
lean_dec(v_x_722_);
v_r_724_ = lean_box(v_res_723_);
return v_r_724_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_IRType_isErased(lean_object* v_x_725_){
_start:
{
if (lean_obj_tag(v_x_725_) == 6)
{
uint8_t v___x_726_; 
v___x_726_ = 1;
return v___x_726_;
}
else
{
uint8_t v___x_727_; 
v___x_727_ = 0;
return v___x_727_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_isErased___boxed(lean_object* v_x_728_){
_start:
{
uint8_t v_res_729_; lean_object* v_r_730_; 
v_res_729_ = l_Lean_IR_IRType_isErased(v_x_728_);
lean_dec(v_x_728_);
v_r_730_ = lean_box(v_res_729_);
return v_r_730_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_IRType_isVoid(lean_object* v_x_731_){
_start:
{
if (lean_obj_tag(v_x_731_) == 13)
{
uint8_t v___x_732_; 
v___x_732_ = 1;
return v___x_732_;
}
else
{
uint8_t v___x_733_; 
v___x_733_ = 0;
return v___x_733_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_isVoid___boxed(lean_object* v_x_734_){
_start:
{
uint8_t v_res_735_; lean_object* v_r_736_; 
v_res_735_ = l_Lean_IR_IRType_isVoid(v_x_734_);
lean_dec(v_x_734_);
v_r_736_ = lean_box(v_res_735_);
return v_r_736_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_IRType_boxed(lean_object* v_x_737_){
_start:
{
switch(lean_obj_tag(v_x_737_))
{
case 7:
{
return v_x_737_;
}
case 0:
{
lean_object* v___x_738_; 
v___x_738_ = lean_box(7);
return v___x_738_;
}
case 9:
{
lean_object* v___x_739_; 
v___x_739_ = lean_box(7);
return v___x_739_;
}
case 13:
{
lean_object* v___x_740_; 
v___x_740_ = lean_box(12);
return v___x_740_;
}
case 12:
{
return v_x_737_;
}
case 1:
{
lean_object* v___x_741_; 
v___x_741_ = lean_box(12);
return v___x_741_;
}
case 2:
{
lean_object* v___x_742_; 
v___x_742_ = lean_box(12);
return v___x_742_;
}
default: 
{
lean_object* v___x_743_; 
v___x_743_ = lean_box(8);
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
if (lean_obj_tag(v_x_787_) == 1)
{
uint8_t v___x_792_; 
v___x_792_ = 1;
return v___x_792_;
}
else
{
uint8_t v___x_793_; 
v___x_793_ = 0;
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
if (lean_obj_tag(v_x_842_) == 1)
{
uint8_t v___x_847_; 
v___x_847_ = 1;
return v___x_847_;
}
else
{
uint8_t v___x_848_; 
v___x_848_ = 0;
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
lean_dec_ref_known(v_t_857_, 1);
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
LEAN_EXPORT uint8_t l_Lean_IR_instBEqLitVal_beq(lean_object* v_x_895_, lean_object* v_x_896_){
_start:
{
if (lean_obj_tag(v_x_895_) == 0)
{
if (lean_obj_tag(v_x_896_) == 0)
{
lean_object* v_v_897_; lean_object* v_v_898_; uint8_t v___x_899_; 
v_v_897_ = lean_ctor_get(v_x_895_, 0);
v_v_898_ = lean_ctor_get(v_x_896_, 0);
v___x_899_ = lean_nat_dec_eq(v_v_897_, v_v_898_);
return v___x_899_;
}
else
{
uint8_t v___x_900_; 
v___x_900_ = 0;
return v___x_900_;
}
}
else
{
if (lean_obj_tag(v_x_896_) == 1)
{
lean_object* v_v_901_; lean_object* v_v_902_; uint8_t v___x_903_; 
v_v_901_ = lean_ctor_get(v_x_895_, 0);
v_v_902_ = lean_ctor_get(v_x_896_, 0);
v___x_903_ = lean_string_dec_eq(v_v_901_, v_v_902_);
return v___x_903_;
}
else
{
uint8_t v___x_904_; 
v___x_904_ = 0;
return v___x_904_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instBEqLitVal_beq___boxed(lean_object* v_x_905_, lean_object* v_x_906_){
_start:
{
uint8_t v_res_907_; lean_object* v_r_908_; 
v_res_907_ = l_Lean_IR_instBEqLitVal_beq(v_x_905_, v_x_906_);
lean_dec_ref(v_x_906_);
lean_dec_ref(v_x_905_);
v_r_908_ = lean_box(v_res_907_);
return v_r_908_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_instBEqCtorInfo_beq(lean_object* v_x_916_, lean_object* v_x_917_){
_start:
{
lean_object* v_name_918_; lean_object* v_cidx_919_; lean_object* v_size_920_; lean_object* v_usize_921_; lean_object* v_ssize_922_; lean_object* v_name_923_; lean_object* v_cidx_924_; lean_object* v_size_925_; lean_object* v_usize_926_; lean_object* v_ssize_927_; uint8_t v___x_928_; 
v_name_918_ = lean_ctor_get(v_x_916_, 0);
v_cidx_919_ = lean_ctor_get(v_x_916_, 1);
v_size_920_ = lean_ctor_get(v_x_916_, 2);
v_usize_921_ = lean_ctor_get(v_x_916_, 3);
v_ssize_922_ = lean_ctor_get(v_x_916_, 4);
v_name_923_ = lean_ctor_get(v_x_917_, 0);
v_cidx_924_ = lean_ctor_get(v_x_917_, 1);
v_size_925_ = lean_ctor_get(v_x_917_, 2);
v_usize_926_ = lean_ctor_get(v_x_917_, 3);
v_ssize_927_ = lean_ctor_get(v_x_917_, 4);
v___x_928_ = lean_name_eq(v_name_918_, v_name_923_);
if (v___x_928_ == 0)
{
return v___x_928_;
}
else
{
uint8_t v___x_929_; 
v___x_929_ = lean_nat_dec_eq(v_cidx_919_, v_cidx_924_);
if (v___x_929_ == 0)
{
return v___x_929_;
}
else
{
uint8_t v___x_930_; 
v___x_930_ = lean_nat_dec_eq(v_size_920_, v_size_925_);
if (v___x_930_ == 0)
{
return v___x_930_;
}
else
{
uint8_t v___x_931_; 
v___x_931_ = lean_nat_dec_eq(v_usize_921_, v_usize_926_);
if (v___x_931_ == 0)
{
return v___x_931_;
}
else
{
uint8_t v___x_932_; 
v___x_932_ = lean_nat_dec_eq(v_ssize_922_, v_ssize_927_);
return v___x_932_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instBEqCtorInfo_beq___boxed(lean_object* v_x_933_, lean_object* v_x_934_){
_start:
{
uint8_t v_res_935_; lean_object* v_r_936_; 
v_res_935_ = l_Lean_IR_instBEqCtorInfo_beq(v_x_933_, v_x_934_);
lean_dec_ref(v_x_934_);
lean_dec_ref(v_x_933_);
v_r_936_ = lean_box(v_res_935_);
return v_r_936_;
}
}
static lean_object* _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_948_; lean_object* v___x_949_; 
v___x_948_ = lean_unsigned_to_nat(8u);
v___x_949_ = lean_nat_to_int(v___x_948_);
return v___x_949_;
}
}
static lean_object* _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11(void){
_start:
{
lean_object* v___x_959_; lean_object* v___x_960_; 
v___x_959_ = lean_unsigned_to_nat(9u);
v___x_960_ = lean_nat_to_int(v___x_959_);
return v___x_960_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprCtorInfo_repr___redArg(lean_object* v_x_964_){
_start:
{
lean_object* v_name_965_; lean_object* v_cidx_966_; lean_object* v_size_967_; lean_object* v_usize_968_; lean_object* v_ssize_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; uint8_t v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; 
v_name_965_ = lean_ctor_get(v_x_964_, 0);
lean_inc(v_name_965_);
v_cidx_966_ = lean_ctor_get(v_x_964_, 1);
lean_inc(v_cidx_966_);
v_size_967_ = lean_ctor_get(v_x_964_, 2);
lean_inc(v_size_967_);
v_usize_968_ = lean_ctor_get(v_x_964_, 3);
lean_inc(v_usize_968_);
v_ssize_969_ = lean_ctor_get(v_x_964_, 4);
lean_inc(v_ssize_969_);
lean_dec_ref(v_x_964_);
v___x_970_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__5));
v___x_971_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__3));
v___x_972_ = lean_obj_once(&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4, &l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4_once, _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__4);
v___x_973_ = lean_unsigned_to_nat(0u);
v___x_974_ = l_Lean_Name_reprPrec(v_name_965_, v___x_973_);
v___x_975_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_975_, 0, v___x_972_);
lean_ctor_set(v___x_975_, 1, v___x_974_);
v___x_976_ = 0;
v___x_977_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_977_, 0, v___x_975_);
lean_ctor_set_uint8(v___x_977_, sizeof(void*)*1, v___x_976_);
v___x_978_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_978_, 0, v___x_971_);
lean_ctor_set(v___x_978_, 1, v___x_977_);
v___x_979_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__2));
v___x_980_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_980_, 0, v___x_978_);
lean_ctor_set(v___x_980_, 1, v___x_979_);
v___x_981_ = lean_box(1);
v___x_982_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_982_, 0, v___x_980_);
lean_ctor_set(v___x_982_, 1, v___x_981_);
v___x_983_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__6));
v___x_984_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_984_, 0, v___x_982_);
lean_ctor_set(v___x_984_, 1, v___x_983_);
v___x_985_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_985_, 0, v___x_984_);
lean_ctor_set(v___x_985_, 1, v___x_970_);
v___x_986_ = l_Nat_reprFast(v_cidx_966_);
lean_dec(v_cidx_966_);
v___x_987_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_987_, 0, v___x_986_);
v___x_988_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_988_, 0, v___x_972_);
lean_ctor_set(v___x_988_, 1, v___x_987_);
v___x_989_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_989_, 0, v___x_988_);
lean_ctor_set_uint8(v___x_989_, sizeof(void*)*1, v___x_976_);
v___x_990_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_990_, 0, v___x_985_);
lean_ctor_set(v___x_990_, 1, v___x_989_);
v___x_991_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_991_, 0, v___x_990_);
lean_ctor_set(v___x_991_, 1, v___x_979_);
v___x_992_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_992_, 0, v___x_991_);
lean_ctor_set(v___x_992_, 1, v___x_981_);
v___x_993_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__8));
v___x_994_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_994_, 0, v___x_992_);
lean_ctor_set(v___x_994_, 1, v___x_993_);
v___x_995_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_995_, 0, v___x_994_);
lean_ctor_set(v___x_995_, 1, v___x_970_);
v___x_996_ = l_Nat_reprFast(v_size_967_);
lean_dec(v_size_967_);
v___x_997_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_997_, 0, v___x_996_);
v___x_998_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_998_, 0, v___x_972_);
lean_ctor_set(v___x_998_, 1, v___x_997_);
v___x_999_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_999_, 0, v___x_998_);
lean_ctor_set_uint8(v___x_999_, sizeof(void*)*1, v___x_976_);
v___x_1000_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1000_, 0, v___x_995_);
lean_ctor_set(v___x_1000_, 1, v___x_999_);
v___x_1001_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1001_, 0, v___x_1000_);
lean_ctor_set(v___x_1001_, 1, v___x_979_);
v___x_1002_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1002_, 0, v___x_1001_);
lean_ctor_set(v___x_1002_, 1, v___x_981_);
v___x_1003_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__10));
v___x_1004_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1004_, 0, v___x_1002_);
lean_ctor_set(v___x_1004_, 1, v___x_1003_);
v___x_1005_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1005_, 0, v___x_1004_);
lean_ctor_set(v___x_1005_, 1, v___x_970_);
v___x_1006_ = lean_obj_once(&l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11, &l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11_once, _init_l_Lean_IR_instReprCtorInfo_repr___redArg___closed__11);
v___x_1007_ = l_Nat_reprFast(v_usize_968_);
lean_dec(v_usize_968_);
v___x_1008_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1008_, 0, v___x_1007_);
v___x_1009_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1009_, 0, v___x_1006_);
lean_ctor_set(v___x_1009_, 1, v___x_1008_);
v___x_1010_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1010_, 0, v___x_1009_);
lean_ctor_set_uint8(v___x_1010_, sizeof(void*)*1, v___x_976_);
v___x_1011_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1011_, 0, v___x_1005_);
lean_ctor_set(v___x_1011_, 1, v___x_1010_);
v___x_1012_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1012_, 0, v___x_1011_);
lean_ctor_set(v___x_1012_, 1, v___x_979_);
v___x_1013_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1013_, 0, v___x_1012_);
lean_ctor_set(v___x_1013_, 1, v___x_981_);
v___x_1014_ = ((lean_object*)(l_Lean_IR_instReprCtorInfo_repr___redArg___closed__13));
v___x_1015_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1015_, 0, v___x_1013_);
lean_ctor_set(v___x_1015_, 1, v___x_1014_);
v___x_1016_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1016_, 0, v___x_1015_);
lean_ctor_set(v___x_1016_, 1, v___x_970_);
v___x_1017_ = l_Nat_reprFast(v_ssize_969_);
lean_dec(v_ssize_969_);
v___x_1018_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1018_, 0, v___x_1017_);
v___x_1019_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1019_, 0, v___x_1006_);
lean_ctor_set(v___x_1019_, 1, v___x_1018_);
v___x_1020_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1020_, 0, v___x_1019_);
lean_ctor_set_uint8(v___x_1020_, sizeof(void*)*1, v___x_976_);
v___x_1021_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1021_, 0, v___x_1016_);
lean_ctor_set(v___x_1021_, 1, v___x_1020_);
v___x_1022_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__10, &l_Lean_IR_instReprVarId_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__10);
v___x_1023_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__11));
v___x_1024_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1023_);
lean_ctor_set(v___x_1024_, 1, v___x_1021_);
v___x_1025_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__12));
v___x_1026_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1024_);
lean_ctor_set(v___x_1026_, 1, v___x_1025_);
v___x_1027_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1027_, 0, v___x_1022_);
lean_ctor_set(v___x_1027_, 1, v___x_1026_);
v___x_1028_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1028_, 0, v___x_1027_);
lean_ctor_set_uint8(v___x_1028_, sizeof(void*)*1, v___x_976_);
return v___x_1028_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprCtorInfo_repr(lean_object* v_x_1029_, lean_object* v_prec_1030_){
_start:
{
lean_object* v___x_1031_; 
v___x_1031_ = l_Lean_IR_instReprCtorInfo_repr___redArg(v_x_1029_);
return v___x_1031_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprCtorInfo_repr___boxed(lean_object* v_x_1032_, lean_object* v_prec_1033_){
_start:
{
lean_object* v_res_1034_; 
v_res_1034_ = l_Lean_IR_instReprCtorInfo_repr(v_x_1032_, v_prec_1033_);
lean_dec(v_prec_1033_);
return v_res_1034_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_CtorInfo_isRef(lean_object* v_info_1037_){
_start:
{
lean_object* v_size_1038_; lean_object* v_usize_1039_; lean_object* v_ssize_1040_; lean_object* v___x_1041_; uint8_t v___x_1042_; 
v_size_1038_ = lean_ctor_get(v_info_1037_, 2);
v_usize_1039_ = lean_ctor_get(v_info_1037_, 3);
v_ssize_1040_ = lean_ctor_get(v_info_1037_, 4);
v___x_1041_ = lean_unsigned_to_nat(0u);
v___x_1042_ = lean_nat_dec_lt(v___x_1041_, v_size_1038_);
if (v___x_1042_ == 0)
{
uint8_t v___x_1043_; 
v___x_1043_ = lean_nat_dec_lt(v___x_1041_, v_usize_1039_);
if (v___x_1043_ == 0)
{
uint8_t v___x_1044_; 
v___x_1044_ = lean_nat_dec_lt(v___x_1041_, v_ssize_1040_);
return v___x_1044_;
}
else
{
return v___x_1043_;
}
}
else
{
return v___x_1042_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_isRef___boxed(lean_object* v_info_1045_){
_start:
{
uint8_t v_res_1046_; lean_object* v_r_1047_; 
v_res_1046_ = l_Lean_IR_CtorInfo_isRef(v_info_1045_);
lean_dec_ref(v_info_1045_);
v_r_1047_ = lean_box(v_res_1046_);
return v_r_1047_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_CtorInfo_isScalar(lean_object* v_info_1048_){
_start:
{
uint8_t v___x_1049_; 
v___x_1049_ = l_Lean_IR_CtorInfo_isRef(v_info_1048_);
if (v___x_1049_ == 0)
{
uint8_t v___x_1050_; 
v___x_1050_ = 1;
return v___x_1050_;
}
else
{
uint8_t v___x_1051_; 
v___x_1051_ = 0;
return v___x_1051_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_isScalar___boxed(lean_object* v_info_1052_){
_start:
{
uint8_t v_res_1053_; lean_object* v_r_1054_; 
v_res_1053_ = l_Lean_IR_CtorInfo_isScalar(v_info_1052_);
lean_dec_ref(v_info_1052_);
v_r_1054_ = lean_box(v_res_1053_);
return v_r_1054_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_type(lean_object* v_info_1055_){
_start:
{
uint8_t v___x_1056_; 
v___x_1056_ = l_Lean_IR_CtorInfo_isRef(v_info_1055_);
if (v___x_1056_ == 0)
{
lean_object* v___x_1057_; 
v___x_1057_ = lean_box(12);
return v___x_1057_;
}
else
{
lean_object* v___x_1058_; 
v___x_1058_ = lean_box(7);
return v___x_1058_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_CtorInfo_type___boxed(lean_object* v_info_1059_){
_start:
{
lean_object* v_res_1060_; 
v_res_1060_ = l_Lean_IR_CtorInfo_type(v_info_1059_);
lean_dec_ref(v_info_1059_);
return v_res_1060_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorIdx___impl(lean_object* v_x_1061_){
_start:
{
lean_object* v___x_1062_; 
v___x_1062_ = lean_obj_tag_nat(v_x_1061_);
return v___x_1062_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorIdx___impl___boxed(lean_object* v_x_1063_){
_start:
{
lean_object* v_res_1064_; 
v_res_1064_ = l_Lean_IR_Expr_ctorIdx___impl(v_x_1063_);
lean_dec_ref(v_x_1063_);
return v_res_1064_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim___redArg(lean_object* v_t_1065_, lean_object* v_k_1066_){
_start:
{
switch(lean_obj_tag(v_t_1065_))
{
case 0:
{
lean_object* v_i_1067_; lean_object* v_ys_1068_; lean_object* v___x_1069_; 
v_i_1067_ = lean_ctor_get(v_t_1065_, 0);
lean_inc_ref(v_i_1067_);
v_ys_1068_ = lean_ctor_get(v_t_1065_, 1);
lean_inc_ref(v_ys_1068_);
lean_dec_ref_known(v_t_1065_, 2);
v___x_1069_ = lean_apply_2(v_k_1066_, v_i_1067_, v_ys_1068_);
return v___x_1069_;
}
case 2:
{
lean_object* v_x_1070_; lean_object* v_i_1071_; uint8_t v_updtHeader_1072_; lean_object* v_ys_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; 
v_x_1070_ = lean_ctor_get(v_t_1065_, 0);
lean_inc(v_x_1070_);
v_i_1071_ = lean_ctor_get(v_t_1065_, 1);
lean_inc_ref(v_i_1071_);
v_updtHeader_1072_ = lean_ctor_get_uint8(v_t_1065_, sizeof(void*)*3);
v_ys_1073_ = lean_ctor_get(v_t_1065_, 2);
lean_inc_ref(v_ys_1073_);
lean_dec_ref_known(v_t_1065_, 3);
v___x_1074_ = lean_box(v_updtHeader_1072_);
v___x_1075_ = lean_apply_4(v_k_1066_, v_x_1070_, v_i_1071_, v___x_1074_, v_ys_1073_);
return v___x_1075_;
}
case 5:
{
lean_object* v_n_1076_; lean_object* v_offset_1077_; lean_object* v_x_1078_; lean_object* v___x_1079_; 
v_n_1076_ = lean_ctor_get(v_t_1065_, 0);
lean_inc(v_n_1076_);
v_offset_1077_ = lean_ctor_get(v_t_1065_, 1);
lean_inc(v_offset_1077_);
v_x_1078_ = lean_ctor_get(v_t_1065_, 2);
lean_inc(v_x_1078_);
lean_dec_ref_known(v_t_1065_, 3);
v___x_1079_ = lean_apply_3(v_k_1066_, v_n_1076_, v_offset_1077_, v_x_1078_);
return v___x_1079_;
}
case 6:
{
lean_object* v_c_1080_; lean_object* v_ys_1081_; lean_object* v___x_1082_; 
v_c_1080_ = lean_ctor_get(v_t_1065_, 0);
lean_inc(v_c_1080_);
v_ys_1081_ = lean_ctor_get(v_t_1065_, 1);
lean_inc_ref(v_ys_1081_);
lean_dec_ref_known(v_t_1065_, 2);
v___x_1082_ = lean_apply_2(v_k_1066_, v_c_1080_, v_ys_1081_);
return v___x_1082_;
}
case 7:
{
lean_object* v_c_1083_; lean_object* v_ys_1084_; lean_object* v___x_1085_; 
v_c_1083_ = lean_ctor_get(v_t_1065_, 0);
lean_inc(v_c_1083_);
v_ys_1084_ = lean_ctor_get(v_t_1065_, 1);
lean_inc_ref(v_ys_1084_);
lean_dec_ref_known(v_t_1065_, 2);
v___x_1085_ = lean_apply_2(v_k_1066_, v_c_1083_, v_ys_1084_);
return v___x_1085_;
}
case 8:
{
lean_object* v_x_1086_; lean_object* v_ys_1087_; lean_object* v___x_1088_; 
v_x_1086_ = lean_ctor_get(v_t_1065_, 0);
lean_inc(v_x_1086_);
v_ys_1087_ = lean_ctor_get(v_t_1065_, 1);
lean_inc_ref(v_ys_1087_);
lean_dec_ref_known(v_t_1065_, 2);
v___x_1088_ = lean_apply_2(v_k_1066_, v_x_1086_, v_ys_1087_);
return v___x_1088_;
}
case 10:
{
lean_object* v_x_1089_; lean_object* v___x_1090_; 
v_x_1089_ = lean_ctor_get(v_t_1065_, 0);
lean_inc(v_x_1089_);
lean_dec_ref_known(v_t_1065_, 1);
v___x_1090_ = lean_apply_1(v_k_1066_, v_x_1089_);
return v___x_1090_;
}
case 11:
{
lean_object* v_v_1091_; lean_object* v___x_1092_; 
v_v_1091_ = lean_ctor_get(v_t_1065_, 0);
lean_inc_ref(v_v_1091_);
lean_dec_ref_known(v_t_1065_, 1);
v___x_1092_ = lean_apply_1(v_k_1066_, v_v_1091_);
return v___x_1092_;
}
case 12:
{
lean_object* v_x_1093_; lean_object* v___x_1094_; 
v_x_1093_ = lean_ctor_get(v_t_1065_, 0);
lean_inc(v_x_1093_);
lean_dec_ref_known(v_t_1065_, 1);
v___x_1094_ = lean_apply_1(v_k_1066_, v_x_1093_);
return v___x_1094_;
}
default: 
{
lean_object* v_n_1095_; lean_object* v_x_1096_; lean_object* v___x_1097_; 
v_n_1095_ = lean_ctor_get(v_t_1065_, 0);
lean_inc(v_n_1095_);
v_x_1096_ = lean_ctor_get(v_t_1065_, 1);
lean_inc(v_x_1096_);
lean_dec_ref(v_t_1065_);
v___x_1097_ = lean_apply_2(v_k_1066_, v_n_1095_, v_x_1096_);
return v___x_1097_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim(lean_object* v_motive_1098_, lean_object* v_ctorIdx_1099_, lean_object* v_t_1100_, lean_object* v_h_1101_, lean_object* v_k_1102_){
_start:
{
lean_object* v___x_1103_; 
v___x_1103_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1100_, v_k_1102_);
return v___x_1103_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctorElim___boxed(lean_object* v_motive_1104_, lean_object* v_ctorIdx_1105_, lean_object* v_t_1106_, lean_object* v_h_1107_, lean_object* v_k_1108_){
_start:
{
lean_object* v_res_1109_; 
v_res_1109_ = l_Lean_IR_Expr_ctorElim(v_motive_1104_, v_ctorIdx_1105_, v_t_1106_, v_h_1107_, v_k_1108_);
lean_dec(v_ctorIdx_1105_);
return v_res_1109_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctor_elim___redArg(lean_object* v_t_1110_, lean_object* v_ctor_1111_){
_start:
{
lean_object* v___x_1112_; 
v___x_1112_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1110_, v_ctor_1111_);
return v___x_1112_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ctor_elim(lean_object* v_motive_1113_, lean_object* v_t_1114_, lean_object* v_h_1115_, lean_object* v_ctor_1116_){
_start:
{
lean_object* v___x_1117_; 
v___x_1117_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1114_, v_ctor_1116_);
return v___x_1117_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reset_elim___redArg(lean_object* v_t_1118_, lean_object* v_reset_1119_){
_start:
{
lean_object* v___x_1120_; 
v___x_1120_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1118_, v_reset_1119_);
return v___x_1120_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reset_elim(lean_object* v_motive_1121_, lean_object* v_t_1122_, lean_object* v_h_1123_, lean_object* v_reset_1124_){
_start:
{
lean_object* v___x_1125_; 
v___x_1125_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1122_, v_reset_1124_);
return v___x_1125_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reuse_elim___redArg(lean_object* v_t_1126_, lean_object* v_reuse_1127_){
_start:
{
lean_object* v___x_1128_; 
v___x_1128_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1126_, v_reuse_1127_);
return v___x_1128_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_reuse_elim(lean_object* v_motive_1129_, lean_object* v_t_1130_, lean_object* v_h_1131_, lean_object* v_reuse_1132_){
_start:
{
lean_object* v___x_1133_; 
v___x_1133_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1130_, v_reuse_1132_);
return v___x_1133_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_proj_elim___redArg(lean_object* v_t_1134_, lean_object* v_proj_1135_){
_start:
{
lean_object* v___x_1136_; 
v___x_1136_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1134_, v_proj_1135_);
return v___x_1136_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_proj_elim(lean_object* v_motive_1137_, lean_object* v_t_1138_, lean_object* v_h_1139_, lean_object* v_proj_1140_){
_start:
{
lean_object* v___x_1141_; 
v___x_1141_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1138_, v_proj_1140_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_uproj_elim___redArg(lean_object* v_t_1142_, lean_object* v_uproj_1143_){
_start:
{
lean_object* v___x_1144_; 
v___x_1144_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1142_, v_uproj_1143_);
return v___x_1144_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_uproj_elim(lean_object* v_motive_1145_, lean_object* v_t_1146_, lean_object* v_h_1147_, lean_object* v_uproj_1148_){
_start:
{
lean_object* v___x_1149_; 
v___x_1149_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1146_, v_uproj_1148_);
return v___x_1149_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_sproj_elim___redArg(lean_object* v_t_1150_, lean_object* v_sproj_1151_){
_start:
{
lean_object* v___x_1152_; 
v___x_1152_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1150_, v_sproj_1151_);
return v___x_1152_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_sproj_elim(lean_object* v_motive_1153_, lean_object* v_t_1154_, lean_object* v_h_1155_, lean_object* v_sproj_1156_){
_start:
{
lean_object* v___x_1157_; 
v___x_1157_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1154_, v_sproj_1156_);
return v___x_1157_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_fap_elim___redArg(lean_object* v_t_1158_, lean_object* v_fap_1159_){
_start:
{
lean_object* v___x_1160_; 
v___x_1160_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1158_, v_fap_1159_);
return v___x_1160_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_fap_elim(lean_object* v_motive_1161_, lean_object* v_t_1162_, lean_object* v_h_1163_, lean_object* v_fap_1164_){
_start:
{
lean_object* v___x_1165_; 
v___x_1165_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1162_, v_fap_1164_);
return v___x_1165_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_pap_elim___redArg(lean_object* v_t_1166_, lean_object* v_pap_1167_){
_start:
{
lean_object* v___x_1168_; 
v___x_1168_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1166_, v_pap_1167_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_pap_elim(lean_object* v_motive_1169_, lean_object* v_t_1170_, lean_object* v_h_1171_, lean_object* v_pap_1172_){
_start:
{
lean_object* v___x_1173_; 
v___x_1173_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1170_, v_pap_1172_);
return v___x_1173_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ap_elim___redArg(lean_object* v_t_1174_, lean_object* v_ap_1175_){
_start:
{
lean_object* v___x_1176_; 
v___x_1176_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1174_, v_ap_1175_);
return v___x_1176_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_ap_elim(lean_object* v_motive_1177_, lean_object* v_t_1178_, lean_object* v_h_1179_, lean_object* v_ap_1180_){
_start:
{
lean_object* v___x_1181_; 
v___x_1181_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1178_, v_ap_1180_);
return v___x_1181_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_box_elim___redArg(lean_object* v_t_1182_, lean_object* v_box_1183_){
_start:
{
lean_object* v___x_1184_; 
v___x_1184_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1182_, v_box_1183_);
return v___x_1184_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_box_elim(lean_object* v_motive_1185_, lean_object* v_t_1186_, lean_object* v_h_1187_, lean_object* v_box_1188_){
_start:
{
lean_object* v___x_1189_; 
v___x_1189_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1186_, v_box_1188_);
return v___x_1189_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_unbox_elim___redArg(lean_object* v_t_1190_, lean_object* v_unbox_1191_){
_start:
{
lean_object* v___x_1192_; 
v___x_1192_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1190_, v_unbox_1191_);
return v___x_1192_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_unbox_elim(lean_object* v_motive_1193_, lean_object* v_t_1194_, lean_object* v_h_1195_, lean_object* v_unbox_1196_){
_start:
{
lean_object* v___x_1197_; 
v___x_1197_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1194_, v_unbox_1196_);
return v___x_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_lit_elim___redArg(lean_object* v_t_1198_, lean_object* v_lit_1199_){
_start:
{
lean_object* v___x_1200_; 
v___x_1200_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1198_, v_lit_1199_);
return v___x_1200_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_lit_elim(lean_object* v_motive_1201_, lean_object* v_t_1202_, lean_object* v_h_1203_, lean_object* v_lit_1204_){
_start:
{
lean_object* v___x_1205_; 
v___x_1205_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1202_, v_lit_1204_);
return v___x_1205_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_isShared_elim___redArg(lean_object* v_t_1206_, lean_object* v_isShared_1207_){
_start:
{
lean_object* v___x_1208_; 
v___x_1208_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1206_, v_isShared_1207_);
return v___x_1208_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_isShared_elim(lean_object* v_motive_1209_, lean_object* v_t_1210_, lean_object* v_h_1211_, lean_object* v_isShared_1212_){
_start:
{
lean_object* v___x_1213_; 
v___x_1213_ = l_Lean_IR_Expr_ctorElim___redArg(v_t_1210_, v_isShared_1212_);
return v___x_1213_;
}
}
static lean_object* _init_l_Lean_IR_instReprParam_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1236_; lean_object* v___x_1237_; 
v___x_1236_ = lean_unsigned_to_nat(5u);
v___x_1237_ = lean_nat_to_int(v___x_1236_);
return v___x_1237_;
}
}
static lean_object* _init_l_Lean_IR_instReprParam_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_1241_; lean_object* v___x_1242_; 
v___x_1241_ = lean_unsigned_to_nat(10u);
v___x_1242_ = lean_nat_to_int(v___x_1241_);
return v___x_1242_;
}
}
static lean_object* _init_l_Lean_IR_instReprParam_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_1246_; lean_object* v___x_1247_; 
v___x_1246_ = lean_unsigned_to_nat(6u);
v___x_1247_ = lean_nat_to_int(v___x_1246_);
return v___x_1247_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr___redArg(lean_object* v_x_1248_){
_start:
{
lean_object* v_x_1249_; uint8_t v_borrow_1250_; lean_object* v_ty_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; uint8_t v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; 
v_x_1249_ = lean_ctor_get(v_x_1248_, 0);
lean_inc(v_x_1249_);
v_borrow_1250_ = lean_ctor_get_uint8(v_x_1248_, sizeof(void*)*2);
v_ty_1251_ = lean_ctor_get(v_x_1248_, 1);
lean_inc(v_ty_1251_);
lean_dec_ref(v_x_1248_);
v___x_1252_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__5));
v___x_1253_ = ((lean_object*)(l_Lean_IR_instReprParam_repr___redArg___closed__3));
v___x_1254_ = lean_obj_once(&l_Lean_IR_instReprParam_repr___redArg___closed__4, &l_Lean_IR_instReprParam_repr___redArg___closed__4_once, _init_l_Lean_IR_instReprParam_repr___redArg___closed__4);
v___x_1255_ = lean_unsigned_to_nat(0u);
v___x_1256_ = l_Lean_IR_instReprVarId_repr___redArg(v_x_1249_);
lean_dec(v_x_1249_);
v___x_1257_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1257_, 0, v___x_1254_);
lean_ctor_set(v___x_1257_, 1, v___x_1256_);
v___x_1258_ = 0;
v___x_1259_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1259_, 0, v___x_1257_);
lean_ctor_set_uint8(v___x_1259_, sizeof(void*)*1, v___x_1258_);
v___x_1260_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1260_, 0, v___x_1253_);
lean_ctor_set(v___x_1260_, 1, v___x_1259_);
v___x_1261_ = ((lean_object*)(l_Array_repr___at___00Lean_IR_instReprIRType_repr_spec__1___closed__2));
v___x_1262_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1262_, 0, v___x_1260_);
lean_ctor_set(v___x_1262_, 1, v___x_1261_);
v___x_1263_ = lean_box(1);
v___x_1264_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1264_, 0, v___x_1262_);
lean_ctor_set(v___x_1264_, 1, v___x_1263_);
v___x_1265_ = ((lean_object*)(l_Lean_IR_instReprParam_repr___redArg___closed__6));
v___x_1266_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1266_, 0, v___x_1264_);
lean_ctor_set(v___x_1266_, 1, v___x_1265_);
v___x_1267_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1267_, 0, v___x_1266_);
lean_ctor_set(v___x_1267_, 1, v___x_1252_);
v___x_1268_ = lean_obj_once(&l_Lean_IR_instReprParam_repr___redArg___closed__7, &l_Lean_IR_instReprParam_repr___redArg___closed__7_once, _init_l_Lean_IR_instReprParam_repr___redArg___closed__7);
v___x_1269_ = l_Bool_repr___redArg(v_borrow_1250_);
v___x_1270_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1270_, 0, v___x_1268_);
lean_ctor_set(v___x_1270_, 1, v___x_1269_);
v___x_1271_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1271_, 0, v___x_1270_);
lean_ctor_set_uint8(v___x_1271_, sizeof(void*)*1, v___x_1258_);
v___x_1272_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1272_, 0, v___x_1267_);
lean_ctor_set(v___x_1272_, 1, v___x_1271_);
v___x_1273_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1273_, 0, v___x_1272_);
lean_ctor_set(v___x_1273_, 1, v___x_1261_);
v___x_1274_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1273_);
lean_ctor_set(v___x_1274_, 1, v___x_1263_);
v___x_1275_ = ((lean_object*)(l_Lean_IR_instReprParam_repr___redArg___closed__9));
v___x_1276_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1276_, 0, v___x_1274_);
lean_ctor_set(v___x_1276_, 1, v___x_1275_);
v___x_1277_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1277_, 0, v___x_1276_);
lean_ctor_set(v___x_1277_, 1, v___x_1252_);
v___x_1278_ = lean_obj_once(&l_Lean_IR_instReprParam_repr___redArg___closed__10, &l_Lean_IR_instReprParam_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprParam_repr___redArg___closed__10);
v___x_1279_ = l_Lean_IR_instReprIRType_repr(v_ty_1251_, v___x_1255_);
v___x_1280_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1280_, 0, v___x_1278_);
lean_ctor_set(v___x_1280_, 1, v___x_1279_);
v___x_1281_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1281_, 0, v___x_1280_);
lean_ctor_set_uint8(v___x_1281_, sizeof(void*)*1, v___x_1258_);
v___x_1282_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1282_, 0, v___x_1277_);
lean_ctor_set(v___x_1282_, 1, v___x_1281_);
v___x_1283_ = lean_obj_once(&l_Lean_IR_instReprVarId_repr___redArg___closed__10, &l_Lean_IR_instReprVarId_repr___redArg___closed__10_once, _init_l_Lean_IR_instReprVarId_repr___redArg___closed__10);
v___x_1284_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__11));
v___x_1285_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1285_, 0, v___x_1284_);
lean_ctor_set(v___x_1285_, 1, v___x_1282_);
v___x_1286_ = ((lean_object*)(l_Lean_IR_instReprVarId_repr___redArg___closed__12));
v___x_1287_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1287_, 0, v___x_1285_);
lean_ctor_set(v___x_1287_, 1, v___x_1286_);
v___x_1288_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1288_, 0, v___x_1283_);
lean_ctor_set(v___x_1288_, 1, v___x_1287_);
v___x_1289_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1289_, 0, v___x_1288_);
lean_ctor_set_uint8(v___x_1289_, sizeof(void*)*1, v___x_1258_);
return v___x_1289_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr(lean_object* v_x_1290_, lean_object* v_prec_1291_){
_start:
{
lean_object* v___x_1292_; 
v___x_1292_ = l_Lean_IR_instReprParam_repr___redArg(v_x_1290_);
return v___x_1292_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_instReprParam_repr___boxed(lean_object* v_x_1293_, lean_object* v_prec_1294_){
_start:
{
lean_object* v_res_1295_; 
v_res_1295_ = l_Lean_IR_instReprParam_repr(v_x_1293_, v_prec_1294_);
lean_dec(v_prec_1294_);
return v_res_1295_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorIdx___impl(lean_object* v_x_1298_){
_start:
{
lean_object* v___x_1299_; 
v___x_1299_ = lean_obj_tag_nat(v_x_1298_);
return v___x_1299_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorIdx___impl___boxed(lean_object* v_x_1300_){
_start:
{
lean_object* v_res_1301_; 
v_res_1301_ = l_Lean_IR_Alt_ctorIdx___impl(v_x_1300_);
lean_dec_ref(v_x_1300_);
return v_res_1301_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim___redArg(lean_object* v_t_1302_, lean_object* v_k_1303_){
_start:
{
if (lean_obj_tag(v_t_1302_) == 0)
{
lean_object* v_info_1304_; lean_object* v_b_1305_; lean_object* v___x_1306_; 
v_info_1304_ = lean_ctor_get(v_t_1302_, 0);
lean_inc_ref(v_info_1304_);
v_b_1305_ = lean_ctor_get(v_t_1302_, 1);
lean_inc(v_b_1305_);
lean_dec_ref_known(v_t_1302_, 2);
v___x_1306_ = lean_apply_2(v_k_1303_, v_info_1304_, v_b_1305_);
return v___x_1306_;
}
else
{
lean_object* v_b_1307_; lean_object* v___x_1308_; 
v_b_1307_ = lean_ctor_get(v_t_1302_, 0);
lean_inc(v_b_1307_);
lean_dec_ref_known(v_t_1302_, 1);
v___x_1308_ = lean_apply_1(v_k_1303_, v_b_1307_);
return v___x_1308_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim(lean_object* v_motive__1_1309_, lean_object* v_ctorIdx_1310_, lean_object* v_t_1311_, lean_object* v_h_1312_, lean_object* v_k_1313_){
_start:
{
lean_object* v___x_1314_; 
v___x_1314_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1311_, v_k_1313_);
return v___x_1314_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctorElim___boxed(lean_object* v_motive__1_1315_, lean_object* v_ctorIdx_1316_, lean_object* v_t_1317_, lean_object* v_h_1318_, lean_object* v_k_1319_){
_start:
{
lean_object* v_res_1320_; 
v_res_1320_ = l_Lean_IR_Alt_ctorElim(v_motive__1_1315_, v_ctorIdx_1316_, v_t_1317_, v_h_1318_, v_k_1319_);
lean_dec(v_ctorIdx_1316_);
return v_res_1320_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctor_elim___redArg(lean_object* v_t_1321_, lean_object* v_ctor_1322_){
_start:
{
lean_object* v___x_1323_; 
v___x_1323_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1321_, v_ctor_1322_);
return v___x_1323_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_ctor_elim(lean_object* v_motive__1_1324_, lean_object* v_t_1325_, lean_object* v_h_1326_, lean_object* v_ctor_1327_){
_start:
{
lean_object* v___x_1328_; 
v___x_1328_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1325_, v_ctor_1327_);
return v___x_1328_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_default_elim___redArg(lean_object* v_t_1329_, lean_object* v_default_1330_){
_start:
{
lean_object* v___x_1331_; 
v___x_1331_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1329_, v_default_1330_);
return v___x_1331_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_default_elim(lean_object* v_motive__1_1332_, lean_object* v_t_1333_, lean_object* v_h_1334_, lean_object* v_default_1335_){
_start:
{
lean_object* v___x_1336_; 
v___x_1336_ = l_Lean_IR_Alt_ctorElim___redArg(v_t_1333_, v_default_1335_);
return v___x_1336_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorIdx___impl(lean_object* v_x_1337_){
_start:
{
lean_object* v___x_1338_; 
v___x_1338_ = lean_obj_tag_nat(v_x_1337_);
return v___x_1338_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorIdx___impl___boxed(lean_object* v_x_1339_){
_start:
{
lean_object* v_res_1340_; 
v_res_1340_ = l_Lean_IR_FnBody_ctorIdx___impl(v_x_1339_);
lean_dec(v_x_1339_);
return v_res_1340_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim___redArg(lean_object* v_t_1341_, lean_object* v_k_1342_){
_start:
{
switch(lean_obj_tag(v_t_1341_))
{
case 0:
{
lean_object* v_x_1343_; lean_object* v_ty_1344_; lean_object* v_e_1345_; lean_object* v_b_1346_; lean_object* v___x_1347_; 
v_x_1343_ = lean_ctor_get(v_t_1341_, 0);
lean_inc(v_x_1343_);
v_ty_1344_ = lean_ctor_get(v_t_1341_, 1);
lean_inc(v_ty_1344_);
v_e_1345_ = lean_ctor_get(v_t_1341_, 2);
lean_inc_ref(v_e_1345_);
v_b_1346_ = lean_ctor_get(v_t_1341_, 3);
lean_inc(v_b_1346_);
lean_dec_ref_known(v_t_1341_, 4);
v___x_1347_ = lean_apply_4(v_k_1342_, v_x_1343_, v_ty_1344_, v_e_1345_, v_b_1346_);
return v___x_1347_;
}
case 1:
{
lean_object* v_j_1348_; lean_object* v_xs_1349_; lean_object* v_v_1350_; lean_object* v_b_1351_; lean_object* v___x_1352_; 
v_j_1348_ = lean_ctor_get(v_t_1341_, 0);
lean_inc(v_j_1348_);
v_xs_1349_ = lean_ctor_get(v_t_1341_, 1);
lean_inc_ref(v_xs_1349_);
v_v_1350_ = lean_ctor_get(v_t_1341_, 2);
lean_inc(v_v_1350_);
v_b_1351_ = lean_ctor_get(v_t_1341_, 3);
lean_inc(v_b_1351_);
lean_dec_ref_known(v_t_1341_, 4);
v___x_1352_ = lean_apply_4(v_k_1342_, v_j_1348_, v_xs_1349_, v_v_1350_, v_b_1351_);
return v___x_1352_;
}
case 3:
{
lean_object* v_x_1353_; lean_object* v_cidx_1354_; lean_object* v_b_1355_; lean_object* v___x_1356_; 
v_x_1353_ = lean_ctor_get(v_t_1341_, 0);
lean_inc(v_x_1353_);
v_cidx_1354_ = lean_ctor_get(v_t_1341_, 1);
lean_inc(v_cidx_1354_);
v_b_1355_ = lean_ctor_get(v_t_1341_, 2);
lean_inc(v_b_1355_);
lean_dec_ref_known(v_t_1341_, 3);
v___x_1356_ = lean_apply_3(v_k_1342_, v_x_1353_, v_cidx_1354_, v_b_1355_);
return v___x_1356_;
}
case 5:
{
lean_object* v_x_1357_; lean_object* v_i_1358_; lean_object* v_offset_1359_; lean_object* v_y_1360_; lean_object* v_ty_1361_; lean_object* v_b_1362_; lean_object* v___x_1363_; 
v_x_1357_ = lean_ctor_get(v_t_1341_, 0);
lean_inc(v_x_1357_);
v_i_1358_ = lean_ctor_get(v_t_1341_, 1);
lean_inc(v_i_1358_);
v_offset_1359_ = lean_ctor_get(v_t_1341_, 2);
lean_inc(v_offset_1359_);
v_y_1360_ = lean_ctor_get(v_t_1341_, 3);
lean_inc(v_y_1360_);
v_ty_1361_ = lean_ctor_get(v_t_1341_, 4);
lean_inc(v_ty_1361_);
v_b_1362_ = lean_ctor_get(v_t_1341_, 5);
lean_inc(v_b_1362_);
lean_dec_ref_known(v_t_1341_, 6);
v___x_1363_ = lean_apply_6(v_k_1342_, v_x_1357_, v_i_1358_, v_offset_1359_, v_y_1360_, v_ty_1361_, v_b_1362_);
return v___x_1363_;
}
case 6:
{
lean_object* v_x_1364_; lean_object* v_n_1365_; uint8_t v_c_1366_; uint8_t v_persistent_1367_; lean_object* v_b_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; 
v_x_1364_ = lean_ctor_get(v_t_1341_, 0);
lean_inc(v_x_1364_);
v_n_1365_ = lean_ctor_get(v_t_1341_, 1);
lean_inc(v_n_1365_);
v_c_1366_ = lean_ctor_get_uint8(v_t_1341_, sizeof(void*)*3);
v_persistent_1367_ = lean_ctor_get_uint8(v_t_1341_, sizeof(void*)*3 + 1);
v_b_1368_ = lean_ctor_get(v_t_1341_, 2);
lean_inc(v_b_1368_);
lean_dec_ref_known(v_t_1341_, 3);
v___x_1369_ = lean_box(v_c_1366_);
v___x_1370_ = lean_box(v_persistent_1367_);
v___x_1371_ = lean_apply_5(v_k_1342_, v_x_1364_, v_n_1365_, v___x_1369_, v___x_1370_, v_b_1368_);
return v___x_1371_;
}
case 7:
{
lean_object* v_x_1372_; lean_object* v_n_1373_; uint8_t v_c_1374_; uint8_t v_persistent_1375_; lean_object* v_b_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; 
v_x_1372_ = lean_ctor_get(v_t_1341_, 0);
lean_inc(v_x_1372_);
v_n_1373_ = lean_ctor_get(v_t_1341_, 1);
lean_inc(v_n_1373_);
v_c_1374_ = lean_ctor_get_uint8(v_t_1341_, sizeof(void*)*3);
v_persistent_1375_ = lean_ctor_get_uint8(v_t_1341_, sizeof(void*)*3 + 1);
v_b_1376_ = lean_ctor_get(v_t_1341_, 2);
lean_inc(v_b_1376_);
lean_dec_ref_known(v_t_1341_, 3);
v___x_1377_ = lean_box(v_c_1374_);
v___x_1378_ = lean_box(v_persistent_1375_);
v___x_1379_ = lean_apply_5(v_k_1342_, v_x_1372_, v_n_1373_, v___x_1377_, v___x_1378_, v_b_1376_);
return v___x_1379_;
}
case 8:
{
lean_object* v_x_1380_; lean_object* v_b_1381_; lean_object* v___x_1382_; 
v_x_1380_ = lean_ctor_get(v_t_1341_, 0);
lean_inc(v_x_1380_);
v_b_1381_ = lean_ctor_get(v_t_1341_, 1);
lean_inc(v_b_1381_);
lean_dec_ref_known(v_t_1341_, 2);
v___x_1382_ = lean_apply_2(v_k_1342_, v_x_1380_, v_b_1381_);
return v___x_1382_;
}
case 9:
{
lean_object* v_tid_1383_; lean_object* v_x_1384_; lean_object* v_xType_1385_; lean_object* v_cs_1386_; lean_object* v___x_1387_; 
v_tid_1383_ = lean_ctor_get(v_t_1341_, 0);
lean_inc(v_tid_1383_);
v_x_1384_ = lean_ctor_get(v_t_1341_, 1);
lean_inc(v_x_1384_);
v_xType_1385_ = lean_ctor_get(v_t_1341_, 2);
lean_inc(v_xType_1385_);
v_cs_1386_ = lean_ctor_get(v_t_1341_, 3);
lean_inc_ref(v_cs_1386_);
lean_dec_ref_known(v_t_1341_, 4);
v___x_1387_ = lean_apply_4(v_k_1342_, v_tid_1383_, v_x_1384_, v_xType_1385_, v_cs_1386_);
return v___x_1387_;
}
case 10:
{
lean_object* v_x_1388_; lean_object* v___x_1389_; 
v_x_1388_ = lean_ctor_get(v_t_1341_, 0);
lean_inc(v_x_1388_);
lean_dec_ref_known(v_t_1341_, 1);
v___x_1389_ = lean_apply_1(v_k_1342_, v_x_1388_);
return v___x_1389_;
}
case 11:
{
lean_object* v_j_1390_; lean_object* v_ys_1391_; lean_object* v___x_1392_; 
v_j_1390_ = lean_ctor_get(v_t_1341_, 0);
lean_inc(v_j_1390_);
v_ys_1391_ = lean_ctor_get(v_t_1341_, 1);
lean_inc_ref(v_ys_1391_);
lean_dec_ref_known(v_t_1341_, 2);
v___x_1392_ = lean_apply_2(v_k_1342_, v_j_1390_, v_ys_1391_);
return v___x_1392_;
}
case 12:
{
return v_k_1342_;
}
default: 
{
lean_object* v_x_1393_; lean_object* v_i_1394_; lean_object* v_y_1395_; lean_object* v_b_1396_; lean_object* v___x_1397_; 
v_x_1393_ = lean_ctor_get(v_t_1341_, 0);
lean_inc(v_x_1393_);
v_i_1394_ = lean_ctor_get(v_t_1341_, 1);
lean_inc(v_i_1394_);
v_y_1395_ = lean_ctor_get(v_t_1341_, 2);
lean_inc(v_y_1395_);
v_b_1396_ = lean_ctor_get(v_t_1341_, 3);
lean_inc(v_b_1396_);
lean_dec(v_t_1341_);
v___x_1397_ = lean_apply_4(v_k_1342_, v_x_1393_, v_i_1394_, v_y_1395_, v_b_1396_);
return v___x_1397_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim(lean_object* v_motive__2_1398_, lean_object* v_ctorIdx_1399_, lean_object* v_t_1400_, lean_object* v_h_1401_, lean_object* v_k_1402_){
_start:
{
lean_object* v___x_1403_; 
v___x_1403_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1400_, v_k_1402_);
return v___x_1403_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ctorElim___boxed(lean_object* v_motive__2_1404_, lean_object* v_ctorIdx_1405_, lean_object* v_t_1406_, lean_object* v_h_1407_, lean_object* v_k_1408_){
_start:
{
lean_object* v_res_1409_; 
v_res_1409_ = l_Lean_IR_FnBody_ctorElim(v_motive__2_1404_, v_ctorIdx_1405_, v_t_1406_, v_h_1407_, v_k_1408_);
lean_dec(v_ctorIdx_1405_);
return v_res_1409_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_vdecl_elim___redArg(lean_object* v_t_1410_, lean_object* v_vdecl_1411_){
_start:
{
lean_object* v___x_1412_; 
v___x_1412_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1410_, v_vdecl_1411_);
return v___x_1412_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_vdecl_elim(lean_object* v_motive__2_1413_, lean_object* v_t_1414_, lean_object* v_h_1415_, lean_object* v_vdecl_1416_){
_start:
{
lean_object* v___x_1417_; 
v___x_1417_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1414_, v_vdecl_1416_);
return v___x_1417_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jdecl_elim___redArg(lean_object* v_t_1418_, lean_object* v_jdecl_1419_){
_start:
{
lean_object* v___x_1420_; 
v___x_1420_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1418_, v_jdecl_1419_);
return v___x_1420_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jdecl_elim(lean_object* v_motive__2_1421_, lean_object* v_t_1422_, lean_object* v_h_1423_, lean_object* v_jdecl_1424_){
_start:
{
lean_object* v___x_1425_; 
v___x_1425_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1422_, v_jdecl_1424_);
return v___x_1425_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_set_elim___redArg(lean_object* v_t_1426_, lean_object* v_set_1427_){
_start:
{
lean_object* v___x_1428_; 
v___x_1428_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1426_, v_set_1427_);
return v___x_1428_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_set_elim(lean_object* v_motive__2_1429_, lean_object* v_t_1430_, lean_object* v_h_1431_, lean_object* v_set_1432_){
_start:
{
lean_object* v___x_1433_; 
v___x_1433_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1430_, v_set_1432_);
return v___x_1433_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setTag_elim___redArg(lean_object* v_t_1434_, lean_object* v_setTag_1435_){
_start:
{
lean_object* v___x_1436_; 
v___x_1436_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1434_, v_setTag_1435_);
return v___x_1436_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setTag_elim(lean_object* v_motive__2_1437_, lean_object* v_t_1438_, lean_object* v_h_1439_, lean_object* v_setTag_1440_){
_start:
{
lean_object* v___x_1441_; 
v___x_1441_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1438_, v_setTag_1440_);
return v___x_1441_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_uset_elim___redArg(lean_object* v_t_1442_, lean_object* v_uset_1443_){
_start:
{
lean_object* v___x_1444_; 
v___x_1444_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1442_, v_uset_1443_);
return v___x_1444_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_uset_elim(lean_object* v_motive__2_1445_, lean_object* v_t_1446_, lean_object* v_h_1447_, lean_object* v_uset_1448_){
_start:
{
lean_object* v___x_1449_; 
v___x_1449_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1446_, v_uset_1448_);
return v___x_1449_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_sset_elim___redArg(lean_object* v_t_1450_, lean_object* v_sset_1451_){
_start:
{
lean_object* v___x_1452_; 
v___x_1452_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1450_, v_sset_1451_);
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_sset_elim(lean_object* v_motive__2_1453_, lean_object* v_t_1454_, lean_object* v_h_1455_, lean_object* v_sset_1456_){
_start:
{
lean_object* v___x_1457_; 
v___x_1457_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1454_, v_sset_1456_);
return v___x_1457_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_inc_elim___redArg(lean_object* v_t_1458_, lean_object* v_inc_1459_){
_start:
{
lean_object* v___x_1460_; 
v___x_1460_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1458_, v_inc_1459_);
return v___x_1460_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_inc_elim(lean_object* v_motive__2_1461_, lean_object* v_t_1462_, lean_object* v_h_1463_, lean_object* v_inc_1464_){
_start:
{
lean_object* v___x_1465_; 
v___x_1465_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1462_, v_inc_1464_);
return v___x_1465_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_dec_elim___redArg(lean_object* v_t_1466_, lean_object* v_dec_1467_){
_start:
{
lean_object* v___x_1468_; 
v___x_1468_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1466_, v_dec_1467_);
return v___x_1468_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_dec_elim(lean_object* v_motive__2_1469_, lean_object* v_t_1470_, lean_object* v_h_1471_, lean_object* v_dec_1472_){
_start:
{
lean_object* v___x_1473_; 
v___x_1473_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1470_, v_dec_1472_);
return v___x_1473_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_del_elim___redArg(lean_object* v_t_1474_, lean_object* v_del_1475_){
_start:
{
lean_object* v___x_1476_; 
v___x_1476_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1474_, v_del_1475_);
return v___x_1476_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_del_elim(lean_object* v_motive__2_1477_, lean_object* v_t_1478_, lean_object* v_h_1479_, lean_object* v_del_1480_){
_start:
{
lean_object* v___x_1481_; 
v___x_1481_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1478_, v_del_1480_);
return v___x_1481_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_case_elim___redArg(lean_object* v_t_1482_, lean_object* v_case_1483_){
_start:
{
lean_object* v___x_1484_; 
v___x_1484_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1482_, v_case_1483_);
return v___x_1484_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_case_elim(lean_object* v_motive__2_1485_, lean_object* v_t_1486_, lean_object* v_h_1487_, lean_object* v_case_1488_){
_start:
{
lean_object* v___x_1489_; 
v___x_1489_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1486_, v_case_1488_);
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ret_elim___redArg(lean_object* v_t_1490_, lean_object* v_ret_1491_){
_start:
{
lean_object* v___x_1492_; 
v___x_1492_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1490_, v_ret_1491_);
return v___x_1492_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_ret_elim(lean_object* v_motive__2_1493_, lean_object* v_t_1494_, lean_object* v_h_1495_, lean_object* v_ret_1496_){
_start:
{
lean_object* v___x_1497_; 
v___x_1497_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1494_, v_ret_1496_);
return v___x_1497_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jmp_elim___redArg(lean_object* v_t_1498_, lean_object* v_jmp_1499_){
_start:
{
lean_object* v___x_1500_; 
v___x_1500_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1498_, v_jmp_1499_);
return v___x_1500_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_jmp_elim(lean_object* v_motive__2_1501_, lean_object* v_t_1502_, lean_object* v_h_1503_, lean_object* v_jmp_1504_){
_start:
{
lean_object* v___x_1505_; 
v___x_1505_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1502_, v_jmp_1504_);
return v___x_1505_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_unreachable_elim___redArg(lean_object* v_t_1506_, lean_object* v_unreachable_1507_){
_start:
{
lean_object* v___x_1508_; 
v___x_1508_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1506_, v_unreachable_1507_);
return v___x_1508_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_unreachable_elim(lean_object* v_motive__2_1509_, lean_object* v_t_1510_, lean_object* v_h_1511_, lean_object* v_unreachable_1512_){
_start:
{
lean_object* v___x_1513_; 
v___x_1513_ = l_Lean_IR_FnBody_ctorElim___redArg(v_t_1510_, v_unreachable_1512_);
return v___x_1513_;
}
}
static lean_object* _init_l_Lean_IR_FnBody_nil(void){
_start:
{
lean_object* v___x_1528_; 
v___x_1528_ = lean_box(12);
return v___x_1528_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_isTerminal(lean_object* v_x_1529_){
_start:
{
switch(lean_obj_tag(v_x_1529_))
{
case 9:
{
uint8_t v___x_1530_; 
v___x_1530_ = 1;
return v___x_1530_;
}
case 10:
{
uint8_t v___x_1531_; 
v___x_1531_ = 1;
return v___x_1531_;
}
case 11:
{
uint8_t v___x_1532_; 
v___x_1532_ = 1;
return v___x_1532_;
}
case 12:
{
uint8_t v___x_1533_; 
v___x_1533_ = 1;
return v___x_1533_;
}
default: 
{
uint8_t v___x_1534_; 
v___x_1534_ = 0;
return v___x_1534_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_isTerminal___boxed(lean_object* v_x_1535_){
_start:
{
uint8_t v_res_1536_; lean_object* v_r_1537_; 
v_res_1536_ = l_Lean_IR_FnBody_isTerminal(v_x_1535_);
lean_dec(v_x_1535_);
v_r_1537_ = lean_box(v_res_1536_);
return v_r_1537_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_body(lean_object* v_x_1538_){
_start:
{
switch(lean_obj_tag(v_x_1538_))
{
case 0:
{
lean_object* v_b_1539_; 
v_b_1539_ = lean_ctor_get(v_x_1538_, 3);
lean_inc(v_b_1539_);
return v_b_1539_;
}
case 1:
{
lean_object* v_b_1540_; 
v_b_1540_ = lean_ctor_get(v_x_1538_, 3);
lean_inc(v_b_1540_);
return v_b_1540_;
}
case 2:
{
lean_object* v_b_1541_; 
v_b_1541_ = lean_ctor_get(v_x_1538_, 3);
lean_inc(v_b_1541_);
return v_b_1541_;
}
case 4:
{
lean_object* v_b_1542_; 
v_b_1542_ = lean_ctor_get(v_x_1538_, 3);
lean_inc(v_b_1542_);
return v_b_1542_;
}
case 5:
{
lean_object* v_b_1543_; 
v_b_1543_ = lean_ctor_get(v_x_1538_, 5);
lean_inc(v_b_1543_);
return v_b_1543_;
}
case 3:
{
lean_object* v_b_1544_; 
v_b_1544_ = lean_ctor_get(v_x_1538_, 2);
lean_inc(v_b_1544_);
return v_b_1544_;
}
case 6:
{
lean_object* v_b_1545_; 
v_b_1545_ = lean_ctor_get(v_x_1538_, 2);
lean_inc(v_b_1545_);
return v_b_1545_;
}
case 7:
{
lean_object* v_b_1546_; 
v_b_1546_ = lean_ctor_get(v_x_1538_, 2);
lean_inc(v_b_1546_);
return v_b_1546_;
}
case 8:
{
lean_object* v_b_1547_; 
v_b_1547_ = lean_ctor_get(v_x_1538_, 1);
lean_inc(v_b_1547_);
return v_b_1547_;
}
default: 
{
lean_inc(v_x_1538_);
return v_x_1538_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_body___boxed(lean_object* v_x_1548_){
_start:
{
lean_object* v_res_1549_; 
v_res_1549_ = l_Lean_IR_FnBody_body(v_x_1548_);
lean_dec(v_x_1548_);
return v_res_1549_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_setBody(lean_object* v_x_1550_, lean_object* v_x_1551_){
_start:
{
switch(lean_obj_tag(v_x_1550_))
{
case 0:
{
lean_object* v_x_1552_; lean_object* v_ty_1553_; lean_object* v_e_1554_; lean_object* v___x_1556_; uint8_t v_isShared_1557_; uint8_t v_isSharedCheck_1561_; 
v_x_1552_ = lean_ctor_get(v_x_1550_, 0);
v_ty_1553_ = lean_ctor_get(v_x_1550_, 1);
v_e_1554_ = lean_ctor_get(v_x_1550_, 2);
v_isSharedCheck_1561_ = !lean_is_exclusive(v_x_1550_);
if (v_isSharedCheck_1561_ == 0)
{
lean_object* v_unused_1562_; 
v_unused_1562_ = lean_ctor_get(v_x_1550_, 3);
lean_dec(v_unused_1562_);
v___x_1556_ = v_x_1550_;
v_isShared_1557_ = v_isSharedCheck_1561_;
goto v_resetjp_1555_;
}
else
{
lean_inc(v_e_1554_);
lean_inc(v_ty_1553_);
lean_inc(v_x_1552_);
lean_dec(v_x_1550_);
v___x_1556_ = lean_box(0);
v_isShared_1557_ = v_isSharedCheck_1561_;
goto v_resetjp_1555_;
}
v_resetjp_1555_:
{
lean_object* v___x_1559_; 
if (v_isShared_1557_ == 0)
{
lean_ctor_set(v___x_1556_, 3, v_x_1551_);
v___x_1559_ = v___x_1556_;
goto v_reusejp_1558_;
}
else
{
lean_object* v_reuseFailAlloc_1560_; 
v_reuseFailAlloc_1560_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1560_, 0, v_x_1552_);
lean_ctor_set(v_reuseFailAlloc_1560_, 1, v_ty_1553_);
lean_ctor_set(v_reuseFailAlloc_1560_, 2, v_e_1554_);
lean_ctor_set(v_reuseFailAlloc_1560_, 3, v_x_1551_);
v___x_1559_ = v_reuseFailAlloc_1560_;
goto v_reusejp_1558_;
}
v_reusejp_1558_:
{
return v___x_1559_;
}
}
}
case 1:
{
lean_object* v_j_1563_; lean_object* v_xs_1564_; lean_object* v_v_1565_; lean_object* v___x_1567_; uint8_t v_isShared_1568_; uint8_t v_isSharedCheck_1572_; 
v_j_1563_ = lean_ctor_get(v_x_1550_, 0);
v_xs_1564_ = lean_ctor_get(v_x_1550_, 1);
v_v_1565_ = lean_ctor_get(v_x_1550_, 2);
v_isSharedCheck_1572_ = !lean_is_exclusive(v_x_1550_);
if (v_isSharedCheck_1572_ == 0)
{
lean_object* v_unused_1573_; 
v_unused_1573_ = lean_ctor_get(v_x_1550_, 3);
lean_dec(v_unused_1573_);
v___x_1567_ = v_x_1550_;
v_isShared_1568_ = v_isSharedCheck_1572_;
goto v_resetjp_1566_;
}
else
{
lean_inc(v_v_1565_);
lean_inc(v_xs_1564_);
lean_inc(v_j_1563_);
lean_dec(v_x_1550_);
v___x_1567_ = lean_box(0);
v_isShared_1568_ = v_isSharedCheck_1572_;
goto v_resetjp_1566_;
}
v_resetjp_1566_:
{
lean_object* v___x_1570_; 
if (v_isShared_1568_ == 0)
{
lean_ctor_set(v___x_1567_, 3, v_x_1551_);
v___x_1570_ = v___x_1567_;
goto v_reusejp_1569_;
}
else
{
lean_object* v_reuseFailAlloc_1571_; 
v_reuseFailAlloc_1571_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1571_, 0, v_j_1563_);
lean_ctor_set(v_reuseFailAlloc_1571_, 1, v_xs_1564_);
lean_ctor_set(v_reuseFailAlloc_1571_, 2, v_v_1565_);
lean_ctor_set(v_reuseFailAlloc_1571_, 3, v_x_1551_);
v___x_1570_ = v_reuseFailAlloc_1571_;
goto v_reusejp_1569_;
}
v_reusejp_1569_:
{
return v___x_1570_;
}
}
}
case 2:
{
lean_object* v_x_1574_; lean_object* v_i_1575_; lean_object* v_y_1576_; lean_object* v___x_1578_; uint8_t v_isShared_1579_; uint8_t v_isSharedCheck_1583_; 
v_x_1574_ = lean_ctor_get(v_x_1550_, 0);
v_i_1575_ = lean_ctor_get(v_x_1550_, 1);
v_y_1576_ = lean_ctor_get(v_x_1550_, 2);
v_isSharedCheck_1583_ = !lean_is_exclusive(v_x_1550_);
if (v_isSharedCheck_1583_ == 0)
{
lean_object* v_unused_1584_; 
v_unused_1584_ = lean_ctor_get(v_x_1550_, 3);
lean_dec(v_unused_1584_);
v___x_1578_ = v_x_1550_;
v_isShared_1579_ = v_isSharedCheck_1583_;
goto v_resetjp_1577_;
}
else
{
lean_inc(v_y_1576_);
lean_inc(v_i_1575_);
lean_inc(v_x_1574_);
lean_dec(v_x_1550_);
v___x_1578_ = lean_box(0);
v_isShared_1579_ = v_isSharedCheck_1583_;
goto v_resetjp_1577_;
}
v_resetjp_1577_:
{
lean_object* v___x_1581_; 
if (v_isShared_1579_ == 0)
{
lean_ctor_set(v___x_1578_, 3, v_x_1551_);
v___x_1581_ = v___x_1578_;
goto v_reusejp_1580_;
}
else
{
lean_object* v_reuseFailAlloc_1582_; 
v_reuseFailAlloc_1582_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1582_, 0, v_x_1574_);
lean_ctor_set(v_reuseFailAlloc_1582_, 1, v_i_1575_);
lean_ctor_set(v_reuseFailAlloc_1582_, 2, v_y_1576_);
lean_ctor_set(v_reuseFailAlloc_1582_, 3, v_x_1551_);
v___x_1581_ = v_reuseFailAlloc_1582_;
goto v_reusejp_1580_;
}
v_reusejp_1580_:
{
return v___x_1581_;
}
}
}
case 4:
{
lean_object* v_x_1585_; lean_object* v_i_1586_; lean_object* v_y_1587_; lean_object* v___x_1589_; uint8_t v_isShared_1590_; uint8_t v_isSharedCheck_1594_; 
v_x_1585_ = lean_ctor_get(v_x_1550_, 0);
v_i_1586_ = lean_ctor_get(v_x_1550_, 1);
v_y_1587_ = lean_ctor_get(v_x_1550_, 2);
v_isSharedCheck_1594_ = !lean_is_exclusive(v_x_1550_);
if (v_isSharedCheck_1594_ == 0)
{
lean_object* v_unused_1595_; 
v_unused_1595_ = lean_ctor_get(v_x_1550_, 3);
lean_dec(v_unused_1595_);
v___x_1589_ = v_x_1550_;
v_isShared_1590_ = v_isSharedCheck_1594_;
goto v_resetjp_1588_;
}
else
{
lean_inc(v_y_1587_);
lean_inc(v_i_1586_);
lean_inc(v_x_1585_);
lean_dec(v_x_1550_);
v___x_1589_ = lean_box(0);
v_isShared_1590_ = v_isSharedCheck_1594_;
goto v_resetjp_1588_;
}
v_resetjp_1588_:
{
lean_object* v___x_1592_; 
if (v_isShared_1590_ == 0)
{
lean_ctor_set(v___x_1589_, 3, v_x_1551_);
v___x_1592_ = v___x_1589_;
goto v_reusejp_1591_;
}
else
{
lean_object* v_reuseFailAlloc_1593_; 
v_reuseFailAlloc_1593_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1593_, 0, v_x_1585_);
lean_ctor_set(v_reuseFailAlloc_1593_, 1, v_i_1586_);
lean_ctor_set(v_reuseFailAlloc_1593_, 2, v_y_1587_);
lean_ctor_set(v_reuseFailAlloc_1593_, 3, v_x_1551_);
v___x_1592_ = v_reuseFailAlloc_1593_;
goto v_reusejp_1591_;
}
v_reusejp_1591_:
{
return v___x_1592_;
}
}
}
case 5:
{
lean_object* v_x_1596_; lean_object* v_i_1597_; lean_object* v_offset_1598_; lean_object* v_y_1599_; lean_object* v_ty_1600_; lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1607_; 
v_x_1596_ = lean_ctor_get(v_x_1550_, 0);
v_i_1597_ = lean_ctor_get(v_x_1550_, 1);
v_offset_1598_ = lean_ctor_get(v_x_1550_, 2);
v_y_1599_ = lean_ctor_get(v_x_1550_, 3);
v_ty_1600_ = lean_ctor_get(v_x_1550_, 4);
v_isSharedCheck_1607_ = !lean_is_exclusive(v_x_1550_);
if (v_isSharedCheck_1607_ == 0)
{
lean_object* v_unused_1608_; 
v_unused_1608_ = lean_ctor_get(v_x_1550_, 5);
lean_dec(v_unused_1608_);
v___x_1602_ = v_x_1550_;
v_isShared_1603_ = v_isSharedCheck_1607_;
goto v_resetjp_1601_;
}
else
{
lean_inc(v_ty_1600_);
lean_inc(v_y_1599_);
lean_inc(v_offset_1598_);
lean_inc(v_i_1597_);
lean_inc(v_x_1596_);
lean_dec(v_x_1550_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1607_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
lean_object* v___x_1605_; 
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 5, v_x_1551_);
v___x_1605_ = v___x_1602_;
goto v_reusejp_1604_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(5, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v_x_1596_);
lean_ctor_set(v_reuseFailAlloc_1606_, 1, v_i_1597_);
lean_ctor_set(v_reuseFailAlloc_1606_, 2, v_offset_1598_);
lean_ctor_set(v_reuseFailAlloc_1606_, 3, v_y_1599_);
lean_ctor_set(v_reuseFailAlloc_1606_, 4, v_ty_1600_);
lean_ctor_set(v_reuseFailAlloc_1606_, 5, v_x_1551_);
v___x_1605_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1604_;
}
v_reusejp_1604_:
{
return v___x_1605_;
}
}
}
case 3:
{
lean_object* v_x_1609_; lean_object* v_cidx_1610_; lean_object* v___x_1612_; uint8_t v_isShared_1613_; uint8_t v_isSharedCheck_1617_; 
v_x_1609_ = lean_ctor_get(v_x_1550_, 0);
v_cidx_1610_ = lean_ctor_get(v_x_1550_, 1);
v_isSharedCheck_1617_ = !lean_is_exclusive(v_x_1550_);
if (v_isSharedCheck_1617_ == 0)
{
lean_object* v_unused_1618_; 
v_unused_1618_ = lean_ctor_get(v_x_1550_, 2);
lean_dec(v_unused_1618_);
v___x_1612_ = v_x_1550_;
v_isShared_1613_ = v_isSharedCheck_1617_;
goto v_resetjp_1611_;
}
else
{
lean_inc(v_cidx_1610_);
lean_inc(v_x_1609_);
lean_dec(v_x_1550_);
v___x_1612_ = lean_box(0);
v_isShared_1613_ = v_isSharedCheck_1617_;
goto v_resetjp_1611_;
}
v_resetjp_1611_:
{
lean_object* v___x_1615_; 
if (v_isShared_1613_ == 0)
{
lean_ctor_set(v___x_1612_, 2, v_x_1551_);
v___x_1615_ = v___x_1612_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v_x_1609_);
lean_ctor_set(v_reuseFailAlloc_1616_, 1, v_cidx_1610_);
lean_ctor_set(v_reuseFailAlloc_1616_, 2, v_x_1551_);
v___x_1615_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
return v___x_1615_;
}
}
}
case 6:
{
lean_object* v_x_1619_; lean_object* v_n_1620_; uint8_t v_c_1621_; uint8_t v_persistent_1622_; lean_object* v___x_1624_; uint8_t v_isShared_1625_; uint8_t v_isSharedCheck_1629_; 
v_x_1619_ = lean_ctor_get(v_x_1550_, 0);
v_n_1620_ = lean_ctor_get(v_x_1550_, 1);
v_c_1621_ = lean_ctor_get_uint8(v_x_1550_, sizeof(void*)*3);
v_persistent_1622_ = lean_ctor_get_uint8(v_x_1550_, sizeof(void*)*3 + 1);
v_isSharedCheck_1629_ = !lean_is_exclusive(v_x_1550_);
if (v_isSharedCheck_1629_ == 0)
{
lean_object* v_unused_1630_; 
v_unused_1630_ = lean_ctor_get(v_x_1550_, 2);
lean_dec(v_unused_1630_);
v___x_1624_ = v_x_1550_;
v_isShared_1625_ = v_isSharedCheck_1629_;
goto v_resetjp_1623_;
}
else
{
lean_inc(v_n_1620_);
lean_inc(v_x_1619_);
lean_dec(v_x_1550_);
v___x_1624_ = lean_box(0);
v_isShared_1625_ = v_isSharedCheck_1629_;
goto v_resetjp_1623_;
}
v_resetjp_1623_:
{
lean_object* v___x_1627_; 
if (v_isShared_1625_ == 0)
{
lean_ctor_set(v___x_1624_, 2, v_x_1551_);
v___x_1627_ = v___x_1624_;
goto v_reusejp_1626_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(6, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v_x_1619_);
lean_ctor_set(v_reuseFailAlloc_1628_, 1, v_n_1620_);
lean_ctor_set(v_reuseFailAlloc_1628_, 2, v_x_1551_);
lean_ctor_set_uint8(v_reuseFailAlloc_1628_, sizeof(void*)*3, v_c_1621_);
lean_ctor_set_uint8(v_reuseFailAlloc_1628_, sizeof(void*)*3 + 1, v_persistent_1622_);
v___x_1627_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1626_;
}
v_reusejp_1626_:
{
return v___x_1627_;
}
}
}
case 7:
{
lean_object* v_x_1631_; lean_object* v_n_1632_; uint8_t v_c_1633_; uint8_t v_persistent_1634_; lean_object* v___x_1636_; uint8_t v_isShared_1637_; uint8_t v_isSharedCheck_1641_; 
v_x_1631_ = lean_ctor_get(v_x_1550_, 0);
v_n_1632_ = lean_ctor_get(v_x_1550_, 1);
v_c_1633_ = lean_ctor_get_uint8(v_x_1550_, sizeof(void*)*3);
v_persistent_1634_ = lean_ctor_get_uint8(v_x_1550_, sizeof(void*)*3 + 1);
v_isSharedCheck_1641_ = !lean_is_exclusive(v_x_1550_);
if (v_isSharedCheck_1641_ == 0)
{
lean_object* v_unused_1642_; 
v_unused_1642_ = lean_ctor_get(v_x_1550_, 2);
lean_dec(v_unused_1642_);
v___x_1636_ = v_x_1550_;
v_isShared_1637_ = v_isSharedCheck_1641_;
goto v_resetjp_1635_;
}
else
{
lean_inc(v_n_1632_);
lean_inc(v_x_1631_);
lean_dec(v_x_1550_);
v___x_1636_ = lean_box(0);
v_isShared_1637_ = v_isSharedCheck_1641_;
goto v_resetjp_1635_;
}
v_resetjp_1635_:
{
lean_object* v___x_1639_; 
if (v_isShared_1637_ == 0)
{
lean_ctor_set(v___x_1636_, 2, v_x_1551_);
v___x_1639_ = v___x_1636_;
goto v_reusejp_1638_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(7, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v_x_1631_);
lean_ctor_set(v_reuseFailAlloc_1640_, 1, v_n_1632_);
lean_ctor_set(v_reuseFailAlloc_1640_, 2, v_x_1551_);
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
case 8:
{
lean_object* v_x_1643_; lean_object* v___x_1645_; uint8_t v_isShared_1646_; uint8_t v_isSharedCheck_1650_; 
v_x_1643_ = lean_ctor_get(v_x_1550_, 0);
v_isSharedCheck_1650_ = !lean_is_exclusive(v_x_1550_);
if (v_isSharedCheck_1650_ == 0)
{
lean_object* v_unused_1651_; 
v_unused_1651_ = lean_ctor_get(v_x_1550_, 1);
lean_dec(v_unused_1651_);
v___x_1645_ = v_x_1550_;
v_isShared_1646_ = v_isSharedCheck_1650_;
goto v_resetjp_1644_;
}
else
{
lean_inc(v_x_1643_);
lean_dec(v_x_1550_);
v___x_1645_ = lean_box(0);
v_isShared_1646_ = v_isSharedCheck_1650_;
goto v_resetjp_1644_;
}
v_resetjp_1644_:
{
lean_object* v___x_1648_; 
if (v_isShared_1646_ == 0)
{
lean_ctor_set(v___x_1645_, 1, v_x_1551_);
v___x_1648_ = v___x_1645_;
goto v_reusejp_1647_;
}
else
{
lean_object* v_reuseFailAlloc_1649_; 
v_reuseFailAlloc_1649_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1649_, 0, v_x_1643_);
lean_ctor_set(v_reuseFailAlloc_1649_, 1, v_x_1551_);
v___x_1648_ = v_reuseFailAlloc_1649_;
goto v_reusejp_1647_;
}
v_reusejp_1647_:
{
return v___x_1648_;
}
}
}
default: 
{
lean_dec(v_x_1551_);
return v_x_1550_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_resetBody(lean_object* v_b_1652_){
_start:
{
lean_object* v___x_1653_; lean_object* v___x_1654_; 
v___x_1653_ = lean_box(12);
v___x_1654_ = l_Lean_IR_FnBody_setBody(v_b_1652_, v___x_1653_);
return v___x_1654_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_split(lean_object* v_b_1655_){
_start:
{
lean_object* v___y_1657_; 
switch(lean_obj_tag(v_b_1655_))
{
case 0:
{
lean_object* v_b_1661_; 
v_b_1661_ = lean_ctor_get(v_b_1655_, 3);
lean_inc(v_b_1661_);
v___y_1657_ = v_b_1661_;
goto v___jp_1656_;
}
case 1:
{
lean_object* v_b_1662_; 
v_b_1662_ = lean_ctor_get(v_b_1655_, 3);
lean_inc(v_b_1662_);
v___y_1657_ = v_b_1662_;
goto v___jp_1656_;
}
case 2:
{
lean_object* v_b_1663_; 
v_b_1663_ = lean_ctor_get(v_b_1655_, 3);
lean_inc(v_b_1663_);
v___y_1657_ = v_b_1663_;
goto v___jp_1656_;
}
case 4:
{
lean_object* v_b_1664_; 
v_b_1664_ = lean_ctor_get(v_b_1655_, 3);
lean_inc(v_b_1664_);
v___y_1657_ = v_b_1664_;
goto v___jp_1656_;
}
case 5:
{
lean_object* v_b_1665_; 
v_b_1665_ = lean_ctor_get(v_b_1655_, 5);
lean_inc(v_b_1665_);
v___y_1657_ = v_b_1665_;
goto v___jp_1656_;
}
case 3:
{
lean_object* v_b_1666_; 
v_b_1666_ = lean_ctor_get(v_b_1655_, 2);
lean_inc(v_b_1666_);
v___y_1657_ = v_b_1666_;
goto v___jp_1656_;
}
case 6:
{
lean_object* v_b_1667_; 
v_b_1667_ = lean_ctor_get(v_b_1655_, 2);
lean_inc(v_b_1667_);
v___y_1657_ = v_b_1667_;
goto v___jp_1656_;
}
case 7:
{
lean_object* v_b_1668_; 
v_b_1668_ = lean_ctor_get(v_b_1655_, 2);
lean_inc(v_b_1668_);
v___y_1657_ = v_b_1668_;
goto v___jp_1656_;
}
case 8:
{
lean_object* v_b_1669_; 
v_b_1669_ = lean_ctor_get(v_b_1655_, 1);
lean_inc(v_b_1669_);
v___y_1657_ = v_b_1669_;
goto v___jp_1656_;
}
default: 
{
lean_inc(v_b_1655_);
v___y_1657_ = v_b_1655_;
goto v___jp_1656_;
}
}
v___jp_1656_:
{
lean_object* v___x_1658_; lean_object* v_c_1659_; lean_object* v___x_1660_; 
v___x_1658_ = lean_box(12);
v_c_1659_ = l_Lean_IR_FnBody_setBody(v_b_1655_, v___x_1658_);
v___x_1660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1660_, 0, v_c_1659_);
lean_ctor_set(v___x_1660_, 1, v___y_1657_);
return v___x_1660_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_body(lean_object* v_x_1670_){
_start:
{
if (lean_obj_tag(v_x_1670_) == 0)
{
lean_object* v_b_1671_; 
v_b_1671_ = lean_ctor_get(v_x_1670_, 1);
lean_inc(v_b_1671_);
return v_b_1671_;
}
else
{
lean_object* v_b_1672_; 
v_b_1672_ = lean_ctor_get(v_x_1670_, 0);
lean_inc(v_b_1672_);
return v_b_1672_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_body___boxed(lean_object* v_x_1673_){
_start:
{
lean_object* v_res_1674_; 
v_res_1674_ = l_Lean_IR_Alt_body(v_x_1673_);
lean_dec_ref(v_x_1673_);
return v_res_1674_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_setBody(lean_object* v_x_1675_, lean_object* v_x_1676_){
_start:
{
if (lean_obj_tag(v_x_1675_) == 0)
{
lean_object* v_info_1677_; lean_object* v___x_1679_; uint8_t v_isShared_1680_; uint8_t v_isSharedCheck_1684_; 
v_info_1677_ = lean_ctor_get(v_x_1675_, 0);
v_isSharedCheck_1684_ = !lean_is_exclusive(v_x_1675_);
if (v_isSharedCheck_1684_ == 0)
{
lean_object* v_unused_1685_; 
v_unused_1685_ = lean_ctor_get(v_x_1675_, 1);
lean_dec(v_unused_1685_);
v___x_1679_ = v_x_1675_;
v_isShared_1680_ = v_isSharedCheck_1684_;
goto v_resetjp_1678_;
}
else
{
lean_inc(v_info_1677_);
lean_dec(v_x_1675_);
v___x_1679_ = lean_box(0);
v_isShared_1680_ = v_isSharedCheck_1684_;
goto v_resetjp_1678_;
}
v_resetjp_1678_:
{
lean_object* v___x_1682_; 
if (v_isShared_1680_ == 0)
{
lean_ctor_set(v___x_1679_, 1, v_x_1676_);
v___x_1682_ = v___x_1679_;
goto v_reusejp_1681_;
}
else
{
lean_object* v_reuseFailAlloc_1683_; 
v_reuseFailAlloc_1683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1683_, 0, v_info_1677_);
lean_ctor_set(v_reuseFailAlloc_1683_, 1, v_x_1676_);
v___x_1682_ = v_reuseFailAlloc_1683_;
goto v_reusejp_1681_;
}
v_reusejp_1681_:
{
return v___x_1682_;
}
}
}
else
{
lean_object* v___x_1687_; uint8_t v_isShared_1688_; uint8_t v_isSharedCheck_1692_; 
v_isSharedCheck_1692_ = !lean_is_exclusive(v_x_1675_);
if (v_isSharedCheck_1692_ == 0)
{
lean_object* v_unused_1693_; 
v_unused_1693_ = lean_ctor_get(v_x_1675_, 0);
lean_dec(v_unused_1693_);
v___x_1687_ = v_x_1675_;
v_isShared_1688_ = v_isSharedCheck_1692_;
goto v_resetjp_1686_;
}
else
{
lean_dec(v_x_1675_);
v___x_1687_ = lean_box(0);
v_isShared_1688_ = v_isSharedCheck_1692_;
goto v_resetjp_1686_;
}
v_resetjp_1686_:
{
lean_object* v___x_1690_; 
if (v_isShared_1688_ == 0)
{
lean_ctor_set(v___x_1687_, 0, v_x_1676_);
v___x_1690_ = v___x_1687_;
goto v_reusejp_1689_;
}
else
{
lean_object* v_reuseFailAlloc_1691_; 
v_reuseFailAlloc_1691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1691_, 0, v_x_1676_);
v___x_1690_ = v_reuseFailAlloc_1691_;
goto v_reusejp_1689_;
}
v_reusejp_1689_:
{
return v___x_1690_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBody(lean_object* v_f_1694_, lean_object* v_x_1695_){
_start:
{
if (lean_obj_tag(v_x_1695_) == 0)
{
lean_object* v_info_1696_; lean_object* v_b_1697_; lean_object* v___x_1699_; uint8_t v_isShared_1700_; uint8_t v_isSharedCheck_1705_; 
v_info_1696_ = lean_ctor_get(v_x_1695_, 0);
v_b_1697_ = lean_ctor_get(v_x_1695_, 1);
v_isSharedCheck_1705_ = !lean_is_exclusive(v_x_1695_);
if (v_isSharedCheck_1705_ == 0)
{
v___x_1699_ = v_x_1695_;
v_isShared_1700_ = v_isSharedCheck_1705_;
goto v_resetjp_1698_;
}
else
{
lean_inc(v_b_1697_);
lean_inc(v_info_1696_);
lean_dec(v_x_1695_);
v___x_1699_ = lean_box(0);
v_isShared_1700_ = v_isSharedCheck_1705_;
goto v_resetjp_1698_;
}
v_resetjp_1698_:
{
lean_object* v___x_1701_; lean_object* v___x_1703_; 
v___x_1701_ = lean_apply_1(v_f_1694_, v_b_1697_);
if (v_isShared_1700_ == 0)
{
lean_ctor_set(v___x_1699_, 1, v___x_1701_);
v___x_1703_ = v___x_1699_;
goto v_reusejp_1702_;
}
else
{
lean_object* v_reuseFailAlloc_1704_; 
v_reuseFailAlloc_1704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1704_, 0, v_info_1696_);
lean_ctor_set(v_reuseFailAlloc_1704_, 1, v___x_1701_);
v___x_1703_ = v_reuseFailAlloc_1704_;
goto v_reusejp_1702_;
}
v_reusejp_1702_:
{
return v___x_1703_;
}
}
}
else
{
lean_object* v_b_1706_; lean_object* v___x_1708_; uint8_t v_isShared_1709_; uint8_t v_isSharedCheck_1714_; 
v_b_1706_ = lean_ctor_get(v_x_1695_, 0);
v_isSharedCheck_1714_ = !lean_is_exclusive(v_x_1695_);
if (v_isSharedCheck_1714_ == 0)
{
v___x_1708_ = v_x_1695_;
v_isShared_1709_ = v_isSharedCheck_1714_;
goto v_resetjp_1707_;
}
else
{
lean_inc(v_b_1706_);
lean_dec(v_x_1695_);
v___x_1708_ = lean_box(0);
v_isShared_1709_ = v_isSharedCheck_1714_;
goto v_resetjp_1707_;
}
v_resetjp_1707_:
{
lean_object* v___x_1710_; lean_object* v___x_1712_; 
v___x_1710_ = lean_apply_1(v_f_1694_, v_b_1706_);
if (v_isShared_1709_ == 0)
{
lean_ctor_set(v___x_1708_, 0, v___x_1710_);
v___x_1712_ = v___x_1708_;
goto v_reusejp_1711_;
}
else
{
lean_object* v_reuseFailAlloc_1713_; 
v_reuseFailAlloc_1713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1713_, 0, v___x_1710_);
v___x_1712_ = v_reuseFailAlloc_1713_;
goto v_reusejp_1711_;
}
v_reusejp_1711_:
{
return v___x_1712_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg___lam__0(lean_object* v_info_1715_, lean_object* v_b_1716_){
_start:
{
lean_object* v___x_1717_; 
v___x_1717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1717_, 0, v_info_1715_);
lean_ctor_set(v___x_1717_, 1, v_b_1716_);
return v___x_1717_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg___lam__1(lean_object* v_b_1718_){
_start:
{
lean_object* v___x_1719_; 
v___x_1719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1719_, 0, v_b_1718_);
return v___x_1719_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM___redArg(lean_object* v_inst_1721_, lean_object* v_f_1722_, lean_object* v_x_1723_){
_start:
{
lean_object* v_toApplicative_1724_; 
v_toApplicative_1724_ = lean_ctor_get(v_inst_1721_, 0);
lean_inc_ref(v_toApplicative_1724_);
lean_dec_ref(v_inst_1721_);
if (lean_obj_tag(v_x_1723_) == 0)
{
lean_object* v_toFunctor_1725_; lean_object* v_info_1726_; lean_object* v_b_1727_; lean_object* v_map_1728_; lean_object* v___f_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; 
v_toFunctor_1725_ = lean_ctor_get(v_toApplicative_1724_, 0);
lean_inc_ref(v_toFunctor_1725_);
lean_dec_ref(v_toApplicative_1724_);
v_info_1726_ = lean_ctor_get(v_x_1723_, 0);
lean_inc_ref(v_info_1726_);
v_b_1727_ = lean_ctor_get(v_x_1723_, 1);
lean_inc(v_b_1727_);
lean_dec_ref_known(v_x_1723_, 2);
v_map_1728_ = lean_ctor_get(v_toFunctor_1725_, 0);
lean_inc(v_map_1728_);
lean_dec_ref(v_toFunctor_1725_);
v___f_1729_ = lean_alloc_closure((void*)(l_Lean_IR_Alt_modifyBodyM___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1729_, 0, v_info_1726_);
v___x_1730_ = lean_apply_1(v_f_1722_, v_b_1727_);
v___x_1731_ = lean_apply_4(v_map_1728_, lean_box(0), lean_box(0), v___f_1729_, v___x_1730_);
return v___x_1731_;
}
else
{
lean_object* v_toFunctor_1732_; lean_object* v_b_1733_; lean_object* v_map_1734_; lean_object* v___f_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; 
v_toFunctor_1732_ = lean_ctor_get(v_toApplicative_1724_, 0);
lean_inc_ref(v_toFunctor_1732_);
lean_dec_ref(v_toApplicative_1724_);
v_b_1733_ = lean_ctor_get(v_x_1723_, 0);
lean_inc(v_b_1733_);
lean_dec_ref_known(v_x_1723_, 1);
v_map_1734_ = lean_ctor_get(v_toFunctor_1732_, 0);
lean_inc(v_map_1734_);
lean_dec_ref(v_toFunctor_1732_);
v___f_1735_ = ((lean_object*)(l_Lean_IR_Alt_modifyBodyM___redArg___closed__0));
v___x_1736_ = lean_apply_1(v_f_1722_, v_b_1733_);
v___x_1737_ = lean_apply_4(v_map_1734_, lean_box(0), lean_box(0), v___f_1735_, v___x_1736_);
return v___x_1737_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_modifyBodyM(lean_object* v_m_1738_, lean_object* v_inst_1739_, lean_object* v_f_1740_, lean_object* v_x_1741_){
_start:
{
lean_object* v_toApplicative_1742_; 
v_toApplicative_1742_ = lean_ctor_get(v_inst_1739_, 0);
lean_inc_ref(v_toApplicative_1742_);
lean_dec_ref(v_inst_1739_);
if (lean_obj_tag(v_x_1741_) == 0)
{
lean_object* v_toFunctor_1743_; lean_object* v_info_1744_; lean_object* v_b_1745_; lean_object* v_map_1746_; lean_object* v___f_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; 
v_toFunctor_1743_ = lean_ctor_get(v_toApplicative_1742_, 0);
lean_inc_ref(v_toFunctor_1743_);
lean_dec_ref(v_toApplicative_1742_);
v_info_1744_ = lean_ctor_get(v_x_1741_, 0);
lean_inc_ref(v_info_1744_);
v_b_1745_ = lean_ctor_get(v_x_1741_, 1);
lean_inc(v_b_1745_);
lean_dec_ref_known(v_x_1741_, 2);
v_map_1746_ = lean_ctor_get(v_toFunctor_1743_, 0);
lean_inc(v_map_1746_);
lean_dec_ref(v_toFunctor_1743_);
v___f_1747_ = lean_alloc_closure((void*)(l_Lean_IR_Alt_modifyBodyM___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1747_, 0, v_info_1744_);
v___x_1748_ = lean_apply_1(v_f_1740_, v_b_1745_);
v___x_1749_ = lean_apply_4(v_map_1746_, lean_box(0), lean_box(0), v___f_1747_, v___x_1748_);
return v___x_1749_;
}
else
{
lean_object* v_toFunctor_1750_; lean_object* v_b_1751_; lean_object* v_map_1752_; lean_object* v___f_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; 
v_toFunctor_1750_ = lean_ctor_get(v_toApplicative_1742_, 0);
lean_inc_ref(v_toFunctor_1750_);
lean_dec_ref(v_toApplicative_1742_);
v_b_1751_ = lean_ctor_get(v_x_1741_, 0);
lean_inc(v_b_1751_);
lean_dec_ref_known(v_x_1741_, 1);
v_map_1752_ = lean_ctor_get(v_toFunctor_1750_, 0);
lean_inc(v_map_1752_);
lean_dec_ref(v_toFunctor_1750_);
v___f_1753_ = ((lean_object*)(l_Lean_IR_Alt_modifyBodyM___redArg___closed__0));
v___x_1754_ = lean_apply_1(v_f_1740_, v_b_1751_);
v___x_1755_ = lean_apply_4(v_map_1752_, lean_box(0), lean_box(0), v___f_1753_, v___x_1754_);
return v___x_1755_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Alt_isDefault(lean_object* v_x_1756_){
_start:
{
if (lean_obj_tag(v_x_1756_) == 0)
{
uint8_t v___x_1757_; 
v___x_1757_ = 0;
return v___x_1757_;
}
else
{
uint8_t v___x_1758_; 
v___x_1758_ = 1;
return v___x_1758_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Alt_isDefault___boxed(lean_object* v_x_1759_){
_start:
{
uint8_t v_res_1760_; lean_object* v_r_1761_; 
v_res_1760_ = l_Lean_IR_Alt_isDefault(v_x_1759_);
lean_dec_ref(v_x_1759_);
v_r_1761_ = lean_box(v_res_1760_);
return v_r_1761_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_push(lean_object* v_bs_1762_, lean_object* v_b_1763_){
_start:
{
lean_object* v___x_1764_; lean_object* v_b_1765_; lean_object* v___x_1766_; 
v___x_1764_ = lean_box(12);
v_b_1765_ = l_Lean_IR_FnBody_setBody(v_b_1763_, v___x_1764_);
v___x_1766_ = lean_array_push(v_bs_1762_, v_b_1765_);
return v___x_1766_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_flattenAux(lean_object* v_b_1767_, lean_object* v_r_1768_){
_start:
{
lean_object* v___y_1770_; uint8_t v___x_1773_; 
v___x_1773_ = l_Lean_IR_FnBody_isTerminal(v_b_1767_);
if (v___x_1773_ == 0)
{
switch(lean_obj_tag(v_b_1767_))
{
case 0:
{
lean_object* v_b_1774_; 
v_b_1774_ = lean_ctor_get(v_b_1767_, 3);
lean_inc(v_b_1774_);
v___y_1770_ = v_b_1774_;
goto v___jp_1769_;
}
case 1:
{
lean_object* v_b_1775_; 
v_b_1775_ = lean_ctor_get(v_b_1767_, 3);
lean_inc(v_b_1775_);
v___y_1770_ = v_b_1775_;
goto v___jp_1769_;
}
case 2:
{
lean_object* v_b_1776_; 
v_b_1776_ = lean_ctor_get(v_b_1767_, 3);
lean_inc(v_b_1776_);
v___y_1770_ = v_b_1776_;
goto v___jp_1769_;
}
case 4:
{
lean_object* v_b_1777_; 
v_b_1777_ = lean_ctor_get(v_b_1767_, 3);
lean_inc(v_b_1777_);
v___y_1770_ = v_b_1777_;
goto v___jp_1769_;
}
case 5:
{
lean_object* v_b_1778_; 
v_b_1778_ = lean_ctor_get(v_b_1767_, 5);
lean_inc(v_b_1778_);
v___y_1770_ = v_b_1778_;
goto v___jp_1769_;
}
case 3:
{
lean_object* v_b_1779_; 
v_b_1779_ = lean_ctor_get(v_b_1767_, 2);
lean_inc(v_b_1779_);
v___y_1770_ = v_b_1779_;
goto v___jp_1769_;
}
case 6:
{
lean_object* v_b_1780_; 
v_b_1780_ = lean_ctor_get(v_b_1767_, 2);
lean_inc(v_b_1780_);
v___y_1770_ = v_b_1780_;
goto v___jp_1769_;
}
case 7:
{
lean_object* v_b_1781_; 
v_b_1781_ = lean_ctor_get(v_b_1767_, 2);
lean_inc(v_b_1781_);
v___y_1770_ = v_b_1781_;
goto v___jp_1769_;
}
case 8:
{
lean_object* v_b_1782_; 
v_b_1782_ = lean_ctor_get(v_b_1767_, 1);
lean_inc(v_b_1782_);
v___y_1770_ = v_b_1782_;
goto v___jp_1769_;
}
default: 
{
lean_inc(v_b_1767_);
v___y_1770_ = v_b_1767_;
goto v___jp_1769_;
}
}
}
else
{
lean_object* v___x_1783_; 
v___x_1783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1783_, 0, v_r_1768_);
lean_ctor_set(v___x_1783_, 1, v_b_1767_);
return v___x_1783_;
}
v___jp_1769_:
{
lean_object* v___x_1771_; 
v___x_1771_ = l_Lean_IR_push(v_r_1768_, v_b_1767_);
v_b_1767_ = v___y_1770_;
v_r_1768_ = v___x_1771_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_flatten(lean_object* v_b_1786_){
_start:
{
lean_object* v___x_1787_; lean_object* v___x_1788_; 
v___x_1787_ = ((lean_object*)(l_Lean_IR_FnBody_flatten___closed__0));
v___x_1788_ = l_Lean_IR_flattenAux(v_b_1786_, v___x_1787_);
return v___x_1788_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_reshapeAux_spec__0(lean_object* v___x_1789_, lean_object* v_msg_1790_){
_start:
{
lean_object* v___x_1791_; 
v___x_1791_ = lean_panic_fn_borrowed(v___x_1789_, v_msg_1790_);
return v___x_1791_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_reshapeAux_spec__0___boxed(lean_object* v___x_1792_, lean_object* v_msg_1793_){
_start:
{
lean_object* v_res_1794_; 
v_res_1794_ = l_panic___at___00Lean_IR_reshapeAux_spec__0(v___x_1792_, v_msg_1793_);
lean_dec_ref(v___x_1792_);
return v_res_1794_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_reshapeAux(lean_object* v_a_1799_, lean_object* v_i_1800_, lean_object* v_b_1801_){
_start:
{
lean_object* v___x_1802_; uint8_t v___x_1803_; 
v___x_1802_ = lean_unsigned_to_nat(0u);
v___x_1803_ = lean_nat_dec_eq(v_i_1800_, v___x_1802_);
if (v___x_1803_ == 0)
{
lean_object* v___x_1804_; lean_object* v_i_1805_; lean_object* v_fst_1807_; lean_object* v_snd_1808_; lean_object* v___x_1811_; lean_object* v___x_1812_; uint8_t v___x_1813_; 
v___x_1804_ = lean_unsigned_to_nat(1u);
v_i_1805_ = lean_nat_sub(v_i_1800_, v___x_1804_);
lean_dec(v_i_1800_);
v___x_1811_ = ((lean_object*)(l_Lean_IR_instInhabitedFnBody_default__1));
v___x_1812_ = lean_array_get_size(v_a_1799_);
v___x_1813_ = lean_nat_dec_lt(v_i_1805_, v___x_1812_);
if (v___x_1813_ == 0)
{
lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v_fst_1826_; lean_object* v_snd_1827_; 
v___x_1814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1814_, 0, v___x_1811_);
lean_ctor_set(v___x_1814_, 1, v_a_1799_);
v___x_1815_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__0));
v___x_1816_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__1));
v___x_1817_ = lean_unsigned_to_nat(463u);
v___x_1818_ = lean_unsigned_to_nat(4u);
v___x_1819_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__2));
v___x_1820_ = l_Nat_reprFast(v_i_1805_);
v___x_1821_ = lean_string_append(v___x_1819_, v___x_1820_);
lean_dec_ref(v___x_1820_);
v___x_1822_ = ((lean_object*)(l_Lean_IR_reshapeAux___closed__3));
v___x_1823_ = lean_string_append(v___x_1821_, v___x_1822_);
v___x_1824_ = l_mkPanicMessageWithDecl(v___x_1815_, v___x_1816_, v___x_1817_, v___x_1818_, v___x_1823_);
lean_dec_ref(v___x_1823_);
v___x_1825_ = lean_panic_fn_borrowed(v___x_1814_, v___x_1824_);
lean_dec_ref_known(v___x_1814_, 2);
v_fst_1826_ = lean_ctor_get(v___x_1825_, 0);
lean_inc(v_fst_1826_);
v_snd_1827_ = lean_ctor_get(v___x_1825_, 1);
lean_inc(v_snd_1827_);
lean_dec(v___x_1825_);
v_fst_1807_ = v_fst_1826_;
v_snd_1808_ = v_snd_1827_;
goto v___jp_1806_;
}
else
{
lean_object* v_e_1828_; lean_object* v_xs_x27_1829_; 
v_e_1828_ = lean_array_fget(v_a_1799_, v_i_1805_);
v_xs_x27_1829_ = lean_array_fset(v_a_1799_, v_i_1805_, v___x_1811_);
v_fst_1807_ = v_e_1828_;
v_snd_1808_ = v_xs_x27_1829_;
goto v___jp_1806_;
}
v___jp_1806_:
{
lean_object* v_b_1809_; 
v_b_1809_ = l_Lean_IR_FnBody_setBody(v_fst_1807_, v_b_1801_);
v_a_1799_ = v_snd_1808_;
v_i_1800_ = v_i_1805_;
v_b_1801_ = v_b_1809_;
goto _start;
}
}
else
{
lean_dec(v_i_1800_);
lean_dec_ref(v_a_1799_);
return v_b_1801_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_reshape(lean_object* v_bs_1830_, lean_object* v_term_1831_){
_start:
{
lean_object* v___x_1832_; lean_object* v___x_1833_; 
v___x_1832_ = lean_array_get_size(v_bs_1830_);
v___x_1833_ = l_Lean_IR_reshapeAux(v_bs_1830_, v___x_1832_, v_term_1831_);
return v___x_1833_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPs___lam__0(lean_object* v_f_1834_, lean_object* v_x_1835_){
_start:
{
if (lean_obj_tag(v_x_1835_) == 1)
{
lean_object* v_j_1836_; lean_object* v_xs_1837_; lean_object* v_v_1838_; lean_object* v_b_1839_; lean_object* v___x_1841_; uint8_t v_isShared_1842_; uint8_t v_isSharedCheck_1847_; 
v_j_1836_ = lean_ctor_get(v_x_1835_, 0);
v_xs_1837_ = lean_ctor_get(v_x_1835_, 1);
v_v_1838_ = lean_ctor_get(v_x_1835_, 2);
v_b_1839_ = lean_ctor_get(v_x_1835_, 3);
v_isSharedCheck_1847_ = !lean_is_exclusive(v_x_1835_);
if (v_isSharedCheck_1847_ == 0)
{
v___x_1841_ = v_x_1835_;
v_isShared_1842_ = v_isSharedCheck_1847_;
goto v_resetjp_1840_;
}
else
{
lean_inc(v_b_1839_);
lean_inc(v_v_1838_);
lean_inc(v_xs_1837_);
lean_inc(v_j_1836_);
lean_dec(v_x_1835_);
v___x_1841_ = lean_box(0);
v_isShared_1842_ = v_isSharedCheck_1847_;
goto v_resetjp_1840_;
}
v_resetjp_1840_:
{
lean_object* v___x_1843_; lean_object* v___x_1845_; 
v___x_1843_ = lean_apply_1(v_f_1834_, v_v_1838_);
if (v_isShared_1842_ == 0)
{
lean_ctor_set(v___x_1841_, 2, v___x_1843_);
v___x_1845_ = v___x_1841_;
goto v_reusejp_1844_;
}
else
{
lean_object* v_reuseFailAlloc_1846_; 
v_reuseFailAlloc_1846_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1846_, 0, v_j_1836_);
lean_ctor_set(v_reuseFailAlloc_1846_, 1, v_xs_1837_);
lean_ctor_set(v_reuseFailAlloc_1846_, 2, v___x_1843_);
lean_ctor_set(v_reuseFailAlloc_1846_, 3, v_b_1839_);
v___x_1845_ = v_reuseFailAlloc_1846_;
goto v_reusejp_1844_;
}
v_reusejp_1844_:
{
return v___x_1845_;
}
}
}
else
{
lean_dec_ref(v_f_1834_);
return v_x_1835_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPs(lean_object* v_bs_1867_, lean_object* v_f_1868_){
_start:
{
lean_object* v___f_1869_; lean_object* v___x_1870_; size_t v_sz_1871_; size_t v___x_1872_; lean_object* v___x_1873_; 
v___f_1869_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPs___lam__0), 2, 1);
lean_closure_set(v___f_1869_, 0, v_f_1868_);
v___x_1870_ = ((lean_object*)(l_Lean_IR_modifyJPs___closed__9));
v_sz_1871_ = lean_array_size(v_bs_1867_);
v___x_1872_ = ((size_t)0ULL);
v___x_1873_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1870_, v___f_1869_, v_sz_1871_, v___x_1872_, v_bs_1867_);
return v___x_1873_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg___lam__0(lean_object* v_j_1874_, lean_object* v_xs_1875_, lean_object* v_b_1876_, lean_object* v_toPure_1877_, lean_object* v_____do__lift_1878_){
_start:
{
lean_object* v___x_1879_; lean_object* v___x_1880_; 
v___x_1879_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1879_, 0, v_j_1874_);
lean_ctor_set(v___x_1879_, 1, v_xs_1875_);
lean_ctor_set(v___x_1879_, 2, v_____do__lift_1878_);
lean_ctor_set(v___x_1879_, 3, v_b_1876_);
v___x_1880_ = lean_apply_2(v_toPure_1877_, lean_box(0), v___x_1879_);
return v___x_1880_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg___lam__1(lean_object* v_toPure_1881_, lean_object* v_f_1882_, lean_object* v_toBind_1883_, lean_object* v_b_1884_){
_start:
{
if (lean_obj_tag(v_b_1884_) == 1)
{
lean_object* v_j_1885_; lean_object* v_xs_1886_; lean_object* v_v_1887_; lean_object* v_b_1888_; lean_object* v___f_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; 
v_j_1885_ = lean_ctor_get(v_b_1884_, 0);
lean_inc(v_j_1885_);
v_xs_1886_ = lean_ctor_get(v_b_1884_, 1);
lean_inc_ref(v_xs_1886_);
v_v_1887_ = lean_ctor_get(v_b_1884_, 2);
lean_inc(v_v_1887_);
v_b_1888_ = lean_ctor_get(v_b_1884_, 3);
lean_inc(v_b_1888_);
lean_dec_ref_known(v_b_1884_, 4);
v___f_1889_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPsM___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1889_, 0, v_j_1885_);
lean_closure_set(v___f_1889_, 1, v_xs_1886_);
lean_closure_set(v___f_1889_, 2, v_b_1888_);
lean_closure_set(v___f_1889_, 3, v_toPure_1881_);
v___x_1890_ = lean_apply_1(v_f_1882_, v_v_1887_);
v___x_1891_ = lean_apply_4(v_toBind_1883_, lean_box(0), lean_box(0), v___x_1890_, v___f_1889_);
return v___x_1891_;
}
else
{
lean_object* v___x_1892_; 
lean_dec(v_toBind_1883_);
lean_dec(v_f_1882_);
v___x_1892_ = lean_apply_2(v_toPure_1881_, lean_box(0), v_b_1884_);
return v___x_1892_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM___redArg(lean_object* v_inst_1893_, lean_object* v_bs_1894_, lean_object* v_f_1895_){
_start:
{
lean_object* v_toApplicative_1896_; lean_object* v_toBind_1897_; lean_object* v_toPure_1898_; lean_object* v___f_1899_; size_t v_sz_1900_; size_t v___x_1901_; lean_object* v___x_1902_; 
v_toApplicative_1896_ = lean_ctor_get(v_inst_1893_, 0);
v_toBind_1897_ = lean_ctor_get(v_inst_1893_, 1);
v_toPure_1898_ = lean_ctor_get(v_toApplicative_1896_, 1);
lean_inc(v_toBind_1897_);
lean_inc(v_toPure_1898_);
v___f_1899_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPsM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1899_, 0, v_toPure_1898_);
lean_closure_set(v___f_1899_, 1, v_f_1895_);
lean_closure_set(v___f_1899_, 2, v_toBind_1897_);
v_sz_1900_ = lean_array_size(v_bs_1894_);
v___x_1901_ = ((size_t)0ULL);
v___x_1902_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1893_, v___f_1899_, v_sz_1900_, v___x_1901_, v_bs_1894_);
return v___x_1902_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_modifyJPsM(lean_object* v_m_1903_, lean_object* v_inst_1904_, lean_object* v_bs_1905_, lean_object* v_f_1906_){
_start:
{
lean_object* v_toApplicative_1907_; lean_object* v_toBind_1908_; lean_object* v_toPure_1909_; lean_object* v___f_1910_; size_t v_sz_1911_; size_t v___x_1912_; lean_object* v___x_1913_; 
v_toApplicative_1907_ = lean_ctor_get(v_inst_1904_, 0);
v_toBind_1908_ = lean_ctor_get(v_inst_1904_, 1);
v_toPure_1909_ = lean_ctor_get(v_toApplicative_1907_, 1);
lean_inc(v_toBind_1908_);
lean_inc(v_toPure_1909_);
v___f_1910_ = lean_alloc_closure((void*)(l_Lean_IR_modifyJPsM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1910_, 0, v_toPure_1909_);
lean_closure_set(v___f_1910_, 1, v_f_1906_);
lean_closure_set(v___f_1910_, 2, v_toBind_1908_);
v_sz_1911_ = lean_array_size(v_bs_1905_);
v___x_1912_ = ((size_t)0ULL);
v___x_1913_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1904_, v___f_1910_, v_sz_1911_, v___x_1912_, v_bs_1905_);
return v___x_1913_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorIdx___impl(lean_object* v_x_1914_){
_start:
{
lean_object* v___x_1915_; 
v___x_1915_ = lean_obj_tag_nat(v_x_1914_);
return v___x_1915_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorIdx___impl___boxed(lean_object* v_x_1916_){
_start:
{
lean_object* v_res_1917_; 
v_res_1917_ = l_Lean_IR_Decl_ctorIdx___impl(v_x_1916_);
lean_dec_ref(v_x_1916_);
return v_res_1917_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim___redArg(lean_object* v_t_1918_, lean_object* v_k_1919_){
_start:
{
if (lean_obj_tag(v_t_1918_) == 0)
{
lean_object* v_f_1920_; lean_object* v_xs_1921_; lean_object* v_type_1922_; lean_object* v_body_1923_; lean_object* v_info_1924_; lean_object* v___x_1925_; 
v_f_1920_ = lean_ctor_get(v_t_1918_, 0);
lean_inc(v_f_1920_);
v_xs_1921_ = lean_ctor_get(v_t_1918_, 1);
lean_inc_ref(v_xs_1921_);
v_type_1922_ = lean_ctor_get(v_t_1918_, 2);
lean_inc(v_type_1922_);
v_body_1923_ = lean_ctor_get(v_t_1918_, 3);
lean_inc(v_body_1923_);
v_info_1924_ = lean_ctor_get(v_t_1918_, 4);
lean_inc_ref(v_info_1924_);
lean_dec_ref_known(v_t_1918_, 5);
v___x_1925_ = lean_apply_5(v_k_1919_, v_f_1920_, v_xs_1921_, v_type_1922_, v_body_1923_, v_info_1924_);
return v___x_1925_;
}
else
{
lean_object* v_f_1926_; lean_object* v_xs_1927_; lean_object* v_type_1928_; lean_object* v_ext_1929_; lean_object* v___x_1930_; 
v_f_1926_ = lean_ctor_get(v_t_1918_, 0);
lean_inc(v_f_1926_);
v_xs_1927_ = lean_ctor_get(v_t_1918_, 1);
lean_inc_ref(v_xs_1927_);
v_type_1928_ = lean_ctor_get(v_t_1918_, 2);
lean_inc(v_type_1928_);
v_ext_1929_ = lean_ctor_get(v_t_1918_, 3);
lean_inc(v_ext_1929_);
lean_dec_ref_known(v_t_1918_, 4);
v___x_1930_ = lean_apply_4(v_k_1919_, v_f_1926_, v_xs_1927_, v_type_1928_, v_ext_1929_);
return v___x_1930_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim(lean_object* v_motive_1931_, lean_object* v_ctorIdx_1932_, lean_object* v_t_1933_, lean_object* v_h_1934_, lean_object* v_k_1935_){
_start:
{
lean_object* v___x_1936_; 
v___x_1936_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1933_, v_k_1935_);
return v___x_1936_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_ctorElim___boxed(lean_object* v_motive_1937_, lean_object* v_ctorIdx_1938_, lean_object* v_t_1939_, lean_object* v_h_1940_, lean_object* v_k_1941_){
_start:
{
lean_object* v_res_1942_; 
v_res_1942_ = l_Lean_IR_Decl_ctorElim(v_motive_1937_, v_ctorIdx_1938_, v_t_1939_, v_h_1940_, v_k_1941_);
lean_dec(v_ctorIdx_1938_);
return v_res_1942_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_fdecl_elim___redArg(lean_object* v_t_1943_, lean_object* v_fdecl_1944_){
_start:
{
lean_object* v___x_1945_; 
v___x_1945_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1943_, v_fdecl_1944_);
return v___x_1945_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_fdecl_elim(lean_object* v_motive_1946_, lean_object* v_t_1947_, lean_object* v_h_1948_, lean_object* v_fdecl_1949_){
_start:
{
lean_object* v___x_1950_; 
v___x_1950_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1947_, v_fdecl_1949_);
return v___x_1950_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_extern_elim___redArg(lean_object* v_t_1951_, lean_object* v_extern_1952_){
_start:
{
lean_object* v___x_1953_; 
v___x_1953_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1951_, v_extern_1952_);
return v___x_1953_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_extern_elim(lean_object* v_motive_1954_, lean_object* v_t_1955_, lean_object* v_h_1956_, lean_object* v_extern_1957_){
_start:
{
lean_object* v___x_1958_; 
v___x_1958_ = l_Lean_IR_Decl_ctorElim___redArg(v_t_1955_, v_extern_1957_);
return v___x_1958_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_name(lean_object* v_x_1968_){
_start:
{
lean_object* v_f_1969_; 
v_f_1969_ = lean_ctor_get(v_x_1968_, 0);
lean_inc(v_f_1969_);
return v_f_1969_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_name___boxed(lean_object* v_x_1970_){
_start:
{
lean_object* v_res_1971_; 
v_res_1971_ = l_Lean_IR_Decl_name(v_x_1970_);
lean_dec_ref(v_x_1970_);
return v_res_1971_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_params(lean_object* v_x_1972_){
_start:
{
lean_object* v_xs_1973_; 
v_xs_1973_ = lean_ctor_get(v_x_1972_, 1);
lean_inc_ref(v_xs_1973_);
return v_xs_1973_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_params___boxed(lean_object* v_x_1974_){
_start:
{
lean_object* v_res_1975_; 
v_res_1975_ = l_Lean_IR_Decl_params(v_x_1974_);
lean_dec_ref(v_x_1974_);
return v_res_1975_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_resultType(lean_object* v_x_1976_){
_start:
{
lean_object* v_type_1977_; 
v_type_1977_ = lean_ctor_get(v_x_1976_, 2);
lean_inc(v_type_1977_);
return v_type_1977_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_resultType___boxed(lean_object* v_x_1978_){
_start:
{
lean_object* v_res_1979_; 
v_res_1979_ = l_Lean_IR_Decl_resultType(v_x_1978_);
lean_dec_ref(v_x_1978_);
return v_res_1979_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Decl_isExtern(lean_object* v_x_1980_){
_start:
{
if (lean_obj_tag(v_x_1980_) == 1)
{
uint8_t v___x_1981_; 
v___x_1981_ = 1;
return v___x_1981_;
}
else
{
uint8_t v___x_1982_; 
v___x_1982_ = 0;
return v___x_1982_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_isExtern___boxed(lean_object* v_x_1983_){
_start:
{
uint8_t v_res_1984_; lean_object* v_r_1985_; 
v_res_1984_ = l_Lean_IR_Decl_isExtern(v_x_1983_);
lean_dec_ref(v_x_1983_);
v_r_1985_ = lean_box(v_res_1984_);
return v_r_1985_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_getInfo(lean_object* v_x_1989_){
_start:
{
if (lean_obj_tag(v_x_1989_) == 0)
{
lean_object* v_info_1990_; 
v_info_1990_ = lean_ctor_get(v_x_1989_, 4);
lean_inc_ref(v_info_1990_);
return v_info_1990_;
}
else
{
lean_object* v___x_1991_; 
v___x_1991_ = ((lean_object*)(l_Lean_IR_Decl_getInfo___closed__0));
return v___x_1991_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_getInfo___boxed(lean_object* v_x_1992_){
_start:
{
lean_object* v_res_1993_; 
v_res_1993_ = l_Lean_IR_Decl_getInfo(v_x_1992_);
lean_dec_ref(v_x_1992_);
return v_res_1993_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_Decl_updateBody_x21_spec__0(lean_object* v_msg_1994_){
_start:
{
lean_object* v___x_1995_; lean_object* v___x_1996_; 
v___x_1995_ = ((lean_object*)(l_Lean_IR_instInhabitedDecl_default));
v___x_1996_ = lean_panic_fn_borrowed(v___x_1995_, v_msg_1994_);
return v___x_1996_;
}
}
static lean_object* _init_l_Lean_IR_Decl_updateBody_x21___closed__3(void){
_start:
{
lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; 
v___x_2000_ = ((lean_object*)(l_Lean_IR_Decl_updateBody_x21___closed__2));
v___x_2001_ = lean_unsigned_to_nat(9u);
v___x_2002_ = lean_unsigned_to_nat(384u);
v___x_2003_ = ((lean_object*)(l_Lean_IR_Decl_updateBody_x21___closed__1));
v___x_2004_ = ((lean_object*)(l_Lean_IR_Decl_updateBody_x21___closed__0));
v___x_2005_ = l_mkPanicMessageWithDecl(v___x_2004_, v___x_2003_, v___x_2002_, v___x_2001_, v___x_2000_);
return v___x_2005_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_updateBody_x21(lean_object* v_d_2006_, lean_object* v_bNew_2007_){
_start:
{
if (lean_obj_tag(v_d_2006_) == 0)
{
lean_object* v_f_2008_; lean_object* v_xs_2009_; lean_object* v_type_2010_; lean_object* v_info_2011_; lean_object* v___x_2013_; uint8_t v_isShared_2014_; uint8_t v_isSharedCheck_2018_; 
v_f_2008_ = lean_ctor_get(v_d_2006_, 0);
v_xs_2009_ = lean_ctor_get(v_d_2006_, 1);
v_type_2010_ = lean_ctor_get(v_d_2006_, 2);
v_info_2011_ = lean_ctor_get(v_d_2006_, 4);
v_isSharedCheck_2018_ = !lean_is_exclusive(v_d_2006_);
if (v_isSharedCheck_2018_ == 0)
{
lean_object* v_unused_2019_; 
v_unused_2019_ = lean_ctor_get(v_d_2006_, 3);
lean_dec(v_unused_2019_);
v___x_2013_ = v_d_2006_;
v_isShared_2014_ = v_isSharedCheck_2018_;
goto v_resetjp_2012_;
}
else
{
lean_inc(v_info_2011_);
lean_inc(v_type_2010_);
lean_inc(v_xs_2009_);
lean_inc(v_f_2008_);
lean_dec(v_d_2006_);
v___x_2013_ = lean_box(0);
v_isShared_2014_ = v_isSharedCheck_2018_;
goto v_resetjp_2012_;
}
v_resetjp_2012_:
{
lean_object* v___x_2016_; 
if (v_isShared_2014_ == 0)
{
lean_ctor_set(v___x_2013_, 3, v_bNew_2007_);
v___x_2016_ = v___x_2013_;
goto v_reusejp_2015_;
}
else
{
lean_object* v_reuseFailAlloc_2017_; 
v_reuseFailAlloc_2017_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2017_, 0, v_f_2008_);
lean_ctor_set(v_reuseFailAlloc_2017_, 1, v_xs_2009_);
lean_ctor_set(v_reuseFailAlloc_2017_, 2, v_type_2010_);
lean_ctor_set(v_reuseFailAlloc_2017_, 3, v_bNew_2007_);
lean_ctor_set(v_reuseFailAlloc_2017_, 4, v_info_2011_);
v___x_2016_ = v_reuseFailAlloc_2017_;
goto v_reusejp_2015_;
}
v_reusejp_2015_:
{
return v___x_2016_;
}
}
}
else
{
lean_object* v___x_2020_; lean_object* v___x_2021_; 
lean_dec(v_bNew_2007_);
lean_dec_ref(v_d_2006_);
v___x_2020_ = lean_obj_once(&l_Lean_IR_Decl_updateBody_x21___closed__3, &l_Lean_IR_Decl_updateBody_x21___closed__3_once, _init_l_Lean_IR_Decl_updateBody_x21___closed__3);
v___x_2021_ = l_panic___at___00Lean_IR_Decl_updateBody_x21_spec__0(v___x_2020_);
return v___x_2021_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkDummyExternDecl(lean_object* v_f_2022_, lean_object* v_xs_2023_, lean_object* v_ty_2024_){
_start:
{
lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; 
v___x_2025_ = lean_box(12);
v___x_2026_ = ((lean_object*)(l_Lean_IR_Decl_getInfo___closed__0));
v___x_2027_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2027_, 0, v_f_2022_);
lean_ctor_set(v___x_2027_, 1, v_xs_2023_);
lean_ctor_set(v___x_2027_, 2, v_ty_2024_);
lean_ctor_set(v___x_2027_, 3, v___x_2025_);
lean_ctor_set(v___x_2027_, 4, v___x_2026_);
return v___x_2027_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(lean_object* v_k_2028_, lean_object* v_v_2029_, lean_object* v_t_2030_){
_start:
{
if (lean_obj_tag(v_t_2030_) == 0)
{
lean_object* v_size_2031_; lean_object* v_k_2032_; lean_object* v_v_2033_; lean_object* v_l_2034_; lean_object* v_r_2035_; lean_object* v___x_2037_; uint8_t v_isShared_2038_; uint8_t v_isSharedCheck_2316_; 
v_size_2031_ = lean_ctor_get(v_t_2030_, 0);
v_k_2032_ = lean_ctor_get(v_t_2030_, 1);
v_v_2033_ = lean_ctor_get(v_t_2030_, 2);
v_l_2034_ = lean_ctor_get(v_t_2030_, 3);
v_r_2035_ = lean_ctor_get(v_t_2030_, 4);
v_isSharedCheck_2316_ = !lean_is_exclusive(v_t_2030_);
if (v_isSharedCheck_2316_ == 0)
{
v___x_2037_ = v_t_2030_;
v_isShared_2038_ = v_isSharedCheck_2316_;
goto v_resetjp_2036_;
}
else
{
lean_inc(v_r_2035_);
lean_inc(v_l_2034_);
lean_inc(v_v_2033_);
lean_inc(v_k_2032_);
lean_inc(v_size_2031_);
lean_dec(v_t_2030_);
v___x_2037_ = lean_box(0);
v_isShared_2038_ = v_isSharedCheck_2316_;
goto v_resetjp_2036_;
}
v_resetjp_2036_:
{
uint8_t v___x_2039_; 
v___x_2039_ = lean_nat_dec_lt(v_k_2028_, v_k_2032_);
if (v___x_2039_ == 0)
{
uint8_t v___x_2040_; 
v___x_2040_ = lean_nat_dec_eq(v_k_2028_, v_k_2032_);
if (v___x_2040_ == 0)
{
lean_object* v_impl_2041_; lean_object* v___x_2042_; 
lean_dec(v_size_2031_);
v_impl_2041_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_k_2028_, v_v_2029_, v_r_2035_);
v___x_2042_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_2034_) == 0)
{
lean_object* v_size_2043_; lean_object* v_size_2044_; lean_object* v_k_2045_; lean_object* v_v_2046_; lean_object* v_l_2047_; lean_object* v_r_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; uint8_t v___x_2051_; 
v_size_2043_ = lean_ctor_get(v_l_2034_, 0);
v_size_2044_ = lean_ctor_get(v_impl_2041_, 0);
v_k_2045_ = lean_ctor_get(v_impl_2041_, 1);
v_v_2046_ = lean_ctor_get(v_impl_2041_, 2);
v_l_2047_ = lean_ctor_get(v_impl_2041_, 3);
lean_inc(v_l_2047_);
v_r_2048_ = lean_ctor_get(v_impl_2041_, 4);
v___x_2049_ = lean_unsigned_to_nat(3u);
v___x_2050_ = lean_nat_mul(v___x_2049_, v_size_2043_);
v___x_2051_ = lean_nat_dec_lt(v___x_2050_, v_size_2044_);
lean_dec(v___x_2050_);
if (v___x_2051_ == 0)
{
lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2055_; 
lean_dec(v_l_2047_);
v___x_2052_ = lean_nat_add(v___x_2042_, v_size_2043_);
v___x_2053_ = lean_nat_add(v___x_2052_, v_size_2044_);
lean_dec(v___x_2052_);
if (v_isShared_2038_ == 0)
{
lean_ctor_set(v___x_2037_, 4, v_impl_2041_);
lean_ctor_set(v___x_2037_, 0, v___x_2053_);
v___x_2055_ = v___x_2037_;
goto v_reusejp_2054_;
}
else
{
lean_object* v_reuseFailAlloc_2056_; 
v_reuseFailAlloc_2056_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2056_, 0, v___x_2053_);
lean_ctor_set(v_reuseFailAlloc_2056_, 1, v_k_2032_);
lean_ctor_set(v_reuseFailAlloc_2056_, 2, v_v_2033_);
lean_ctor_set(v_reuseFailAlloc_2056_, 3, v_l_2034_);
lean_ctor_set(v_reuseFailAlloc_2056_, 4, v_impl_2041_);
v___x_2055_ = v_reuseFailAlloc_2056_;
goto v_reusejp_2054_;
}
v_reusejp_2054_:
{
return v___x_2055_;
}
}
else
{
lean_object* v___x_2058_; uint8_t v_isShared_2059_; uint8_t v_isSharedCheck_2120_; 
lean_inc(v_r_2048_);
lean_inc(v_v_2046_);
lean_inc(v_k_2045_);
lean_inc(v_size_2044_);
v_isSharedCheck_2120_ = !lean_is_exclusive(v_impl_2041_);
if (v_isSharedCheck_2120_ == 0)
{
lean_object* v_unused_2121_; lean_object* v_unused_2122_; lean_object* v_unused_2123_; lean_object* v_unused_2124_; lean_object* v_unused_2125_; 
v_unused_2121_ = lean_ctor_get(v_impl_2041_, 4);
lean_dec(v_unused_2121_);
v_unused_2122_ = lean_ctor_get(v_impl_2041_, 3);
lean_dec(v_unused_2122_);
v_unused_2123_ = lean_ctor_get(v_impl_2041_, 2);
lean_dec(v_unused_2123_);
v_unused_2124_ = lean_ctor_get(v_impl_2041_, 1);
lean_dec(v_unused_2124_);
v_unused_2125_ = lean_ctor_get(v_impl_2041_, 0);
lean_dec(v_unused_2125_);
v___x_2058_ = v_impl_2041_;
v_isShared_2059_ = v_isSharedCheck_2120_;
goto v_resetjp_2057_;
}
else
{
lean_dec(v_impl_2041_);
v___x_2058_ = lean_box(0);
v_isShared_2059_ = v_isSharedCheck_2120_;
goto v_resetjp_2057_;
}
v_resetjp_2057_:
{
lean_object* v_size_2060_; lean_object* v_k_2061_; lean_object* v_v_2062_; lean_object* v_l_2063_; lean_object* v_r_2064_; lean_object* v_size_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; uint8_t v___x_2068_; 
v_size_2060_ = lean_ctor_get(v_l_2047_, 0);
v_k_2061_ = lean_ctor_get(v_l_2047_, 1);
v_v_2062_ = lean_ctor_get(v_l_2047_, 2);
v_l_2063_ = lean_ctor_get(v_l_2047_, 3);
v_r_2064_ = lean_ctor_get(v_l_2047_, 4);
v_size_2065_ = lean_ctor_get(v_r_2048_, 0);
v___x_2066_ = lean_unsigned_to_nat(2u);
v___x_2067_ = lean_nat_mul(v___x_2066_, v_size_2065_);
v___x_2068_ = lean_nat_dec_lt(v_size_2060_, v___x_2067_);
lean_dec(v___x_2067_);
if (v___x_2068_ == 0)
{
lean_object* v___x_2070_; uint8_t v_isShared_2071_; uint8_t v_isSharedCheck_2096_; 
lean_inc(v_r_2064_);
lean_inc(v_l_2063_);
lean_inc(v_v_2062_);
lean_inc(v_k_2061_);
v_isSharedCheck_2096_ = !lean_is_exclusive(v_l_2047_);
if (v_isSharedCheck_2096_ == 0)
{
lean_object* v_unused_2097_; lean_object* v_unused_2098_; lean_object* v_unused_2099_; lean_object* v_unused_2100_; lean_object* v_unused_2101_; 
v_unused_2097_ = lean_ctor_get(v_l_2047_, 4);
lean_dec(v_unused_2097_);
v_unused_2098_ = lean_ctor_get(v_l_2047_, 3);
lean_dec(v_unused_2098_);
v_unused_2099_ = lean_ctor_get(v_l_2047_, 2);
lean_dec(v_unused_2099_);
v_unused_2100_ = lean_ctor_get(v_l_2047_, 1);
lean_dec(v_unused_2100_);
v_unused_2101_ = lean_ctor_get(v_l_2047_, 0);
lean_dec(v_unused_2101_);
v___x_2070_ = v_l_2047_;
v_isShared_2071_ = v_isSharedCheck_2096_;
goto v_resetjp_2069_;
}
else
{
lean_dec(v_l_2047_);
v___x_2070_ = lean_box(0);
v_isShared_2071_ = v_isSharedCheck_2096_;
goto v_resetjp_2069_;
}
v_resetjp_2069_:
{
lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___y_2075_; lean_object* v___y_2076_; lean_object* v___y_2077_; lean_object* v___y_2086_; 
v___x_2072_ = lean_nat_add(v___x_2042_, v_size_2043_);
v___x_2073_ = lean_nat_add(v___x_2072_, v_size_2044_);
lean_dec(v_size_2044_);
if (lean_obj_tag(v_l_2063_) == 0)
{
lean_object* v_size_2094_; 
v_size_2094_ = lean_ctor_get(v_l_2063_, 0);
lean_inc(v_size_2094_);
v___y_2086_ = v_size_2094_;
goto v___jp_2085_;
}
else
{
lean_object* v___x_2095_; 
v___x_2095_ = lean_unsigned_to_nat(0u);
v___y_2086_ = v___x_2095_;
goto v___jp_2085_;
}
v___jp_2074_:
{
lean_object* v___x_2078_; lean_object* v___x_2080_; 
v___x_2078_ = lean_nat_add(v___y_2076_, v___y_2077_);
lean_dec(v___y_2077_);
lean_dec(v___y_2076_);
if (v_isShared_2071_ == 0)
{
lean_ctor_set(v___x_2070_, 4, v_r_2048_);
lean_ctor_set(v___x_2070_, 3, v_r_2064_);
lean_ctor_set(v___x_2070_, 2, v_v_2046_);
lean_ctor_set(v___x_2070_, 1, v_k_2045_);
lean_ctor_set(v___x_2070_, 0, v___x_2078_);
v___x_2080_ = v___x_2070_;
goto v_reusejp_2079_;
}
else
{
lean_object* v_reuseFailAlloc_2084_; 
v_reuseFailAlloc_2084_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2084_, 0, v___x_2078_);
lean_ctor_set(v_reuseFailAlloc_2084_, 1, v_k_2045_);
lean_ctor_set(v_reuseFailAlloc_2084_, 2, v_v_2046_);
lean_ctor_set(v_reuseFailAlloc_2084_, 3, v_r_2064_);
lean_ctor_set(v_reuseFailAlloc_2084_, 4, v_r_2048_);
v___x_2080_ = v_reuseFailAlloc_2084_;
goto v_reusejp_2079_;
}
v_reusejp_2079_:
{
lean_object* v___x_2082_; 
if (v_isShared_2059_ == 0)
{
lean_ctor_set(v___x_2058_, 4, v___x_2080_);
lean_ctor_set(v___x_2058_, 3, v___y_2075_);
lean_ctor_set(v___x_2058_, 2, v_v_2062_);
lean_ctor_set(v___x_2058_, 1, v_k_2061_);
lean_ctor_set(v___x_2058_, 0, v___x_2073_);
v___x_2082_ = v___x_2058_;
goto v_reusejp_2081_;
}
else
{
lean_object* v_reuseFailAlloc_2083_; 
v_reuseFailAlloc_2083_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2083_, 0, v___x_2073_);
lean_ctor_set(v_reuseFailAlloc_2083_, 1, v_k_2061_);
lean_ctor_set(v_reuseFailAlloc_2083_, 2, v_v_2062_);
lean_ctor_set(v_reuseFailAlloc_2083_, 3, v___y_2075_);
lean_ctor_set(v_reuseFailAlloc_2083_, 4, v___x_2080_);
v___x_2082_ = v_reuseFailAlloc_2083_;
goto v_reusejp_2081_;
}
v_reusejp_2081_:
{
return v___x_2082_;
}
}
}
v___jp_2085_:
{
lean_object* v___x_2087_; lean_object* v___x_2089_; 
v___x_2087_ = lean_nat_add(v___x_2072_, v___y_2086_);
lean_dec(v___y_2086_);
lean_dec(v___x_2072_);
if (v_isShared_2038_ == 0)
{
lean_ctor_set(v___x_2037_, 4, v_l_2063_);
lean_ctor_set(v___x_2037_, 0, v___x_2087_);
v___x_2089_ = v___x_2037_;
goto v_reusejp_2088_;
}
else
{
lean_object* v_reuseFailAlloc_2093_; 
v_reuseFailAlloc_2093_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2093_, 0, v___x_2087_);
lean_ctor_set(v_reuseFailAlloc_2093_, 1, v_k_2032_);
lean_ctor_set(v_reuseFailAlloc_2093_, 2, v_v_2033_);
lean_ctor_set(v_reuseFailAlloc_2093_, 3, v_l_2034_);
lean_ctor_set(v_reuseFailAlloc_2093_, 4, v_l_2063_);
v___x_2089_ = v_reuseFailAlloc_2093_;
goto v_reusejp_2088_;
}
v_reusejp_2088_:
{
lean_object* v___x_2090_; 
v___x_2090_ = lean_nat_add(v___x_2042_, v_size_2065_);
if (lean_obj_tag(v_r_2064_) == 0)
{
lean_object* v_size_2091_; 
v_size_2091_ = lean_ctor_get(v_r_2064_, 0);
lean_inc(v_size_2091_);
v___y_2075_ = v___x_2089_;
v___y_2076_ = v___x_2090_;
v___y_2077_ = v_size_2091_;
goto v___jp_2074_;
}
else
{
lean_object* v___x_2092_; 
v___x_2092_ = lean_unsigned_to_nat(0u);
v___y_2075_ = v___x_2089_;
v___y_2076_ = v___x_2090_;
v___y_2077_ = v___x_2092_;
goto v___jp_2074_;
}
}
}
}
}
else
{
lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2106_; 
lean_del_object(v___x_2037_);
v___x_2102_ = lean_nat_add(v___x_2042_, v_size_2043_);
v___x_2103_ = lean_nat_add(v___x_2102_, v_size_2044_);
lean_dec(v_size_2044_);
v___x_2104_ = lean_nat_add(v___x_2102_, v_size_2060_);
lean_dec(v___x_2102_);
lean_inc_ref(v_l_2034_);
if (v_isShared_2059_ == 0)
{
lean_ctor_set(v___x_2058_, 4, v_l_2047_);
lean_ctor_set(v___x_2058_, 3, v_l_2034_);
lean_ctor_set(v___x_2058_, 2, v_v_2033_);
lean_ctor_set(v___x_2058_, 1, v_k_2032_);
lean_ctor_set(v___x_2058_, 0, v___x_2104_);
v___x_2106_ = v___x_2058_;
goto v_reusejp_2105_;
}
else
{
lean_object* v_reuseFailAlloc_2119_; 
v_reuseFailAlloc_2119_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2119_, 0, v___x_2104_);
lean_ctor_set(v_reuseFailAlloc_2119_, 1, v_k_2032_);
lean_ctor_set(v_reuseFailAlloc_2119_, 2, v_v_2033_);
lean_ctor_set(v_reuseFailAlloc_2119_, 3, v_l_2034_);
lean_ctor_set(v_reuseFailAlloc_2119_, 4, v_l_2047_);
v___x_2106_ = v_reuseFailAlloc_2119_;
goto v_reusejp_2105_;
}
v_reusejp_2105_:
{
lean_object* v___x_2108_; uint8_t v_isShared_2109_; uint8_t v_isSharedCheck_2113_; 
v_isSharedCheck_2113_ = !lean_is_exclusive(v_l_2034_);
if (v_isSharedCheck_2113_ == 0)
{
lean_object* v_unused_2114_; lean_object* v_unused_2115_; lean_object* v_unused_2116_; lean_object* v_unused_2117_; lean_object* v_unused_2118_; 
v_unused_2114_ = lean_ctor_get(v_l_2034_, 4);
lean_dec(v_unused_2114_);
v_unused_2115_ = lean_ctor_get(v_l_2034_, 3);
lean_dec(v_unused_2115_);
v_unused_2116_ = lean_ctor_get(v_l_2034_, 2);
lean_dec(v_unused_2116_);
v_unused_2117_ = lean_ctor_get(v_l_2034_, 1);
lean_dec(v_unused_2117_);
v_unused_2118_ = lean_ctor_get(v_l_2034_, 0);
lean_dec(v_unused_2118_);
v___x_2108_ = v_l_2034_;
v_isShared_2109_ = v_isSharedCheck_2113_;
goto v_resetjp_2107_;
}
else
{
lean_dec(v_l_2034_);
v___x_2108_ = lean_box(0);
v_isShared_2109_ = v_isSharedCheck_2113_;
goto v_resetjp_2107_;
}
v_resetjp_2107_:
{
lean_object* v___x_2111_; 
if (v_isShared_2109_ == 0)
{
lean_ctor_set(v___x_2108_, 4, v_r_2048_);
lean_ctor_set(v___x_2108_, 3, v___x_2106_);
lean_ctor_set(v___x_2108_, 2, v_v_2046_);
lean_ctor_set(v___x_2108_, 1, v_k_2045_);
lean_ctor_set(v___x_2108_, 0, v___x_2103_);
v___x_2111_ = v___x_2108_;
goto v_reusejp_2110_;
}
else
{
lean_object* v_reuseFailAlloc_2112_; 
v_reuseFailAlloc_2112_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2112_, 0, v___x_2103_);
lean_ctor_set(v_reuseFailAlloc_2112_, 1, v_k_2045_);
lean_ctor_set(v_reuseFailAlloc_2112_, 2, v_v_2046_);
lean_ctor_set(v_reuseFailAlloc_2112_, 3, v___x_2106_);
lean_ctor_set(v_reuseFailAlloc_2112_, 4, v_r_2048_);
v___x_2111_ = v_reuseFailAlloc_2112_;
goto v_reusejp_2110_;
}
v_reusejp_2110_:
{
return v___x_2111_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2126_; 
v_l_2126_ = lean_ctor_get(v_impl_2041_, 3);
lean_inc(v_l_2126_);
if (lean_obj_tag(v_l_2126_) == 0)
{
lean_object* v_r_2127_; lean_object* v_k_2128_; lean_object* v_v_2129_; lean_object* v___x_2131_; uint8_t v_isShared_2132_; uint8_t v_isSharedCheck_2152_; 
v_r_2127_ = lean_ctor_get(v_impl_2041_, 4);
v_k_2128_ = lean_ctor_get(v_impl_2041_, 1);
v_v_2129_ = lean_ctor_get(v_impl_2041_, 2);
v_isSharedCheck_2152_ = !lean_is_exclusive(v_impl_2041_);
if (v_isSharedCheck_2152_ == 0)
{
lean_object* v_unused_2153_; lean_object* v_unused_2154_; 
v_unused_2153_ = lean_ctor_get(v_impl_2041_, 3);
lean_dec(v_unused_2153_);
v_unused_2154_ = lean_ctor_get(v_impl_2041_, 0);
lean_dec(v_unused_2154_);
v___x_2131_ = v_impl_2041_;
v_isShared_2132_ = v_isSharedCheck_2152_;
goto v_resetjp_2130_;
}
else
{
lean_inc(v_r_2127_);
lean_inc(v_v_2129_);
lean_inc(v_k_2128_);
lean_dec(v_impl_2041_);
v___x_2131_ = lean_box(0);
v_isShared_2132_ = v_isSharedCheck_2152_;
goto v_resetjp_2130_;
}
v_resetjp_2130_:
{
lean_object* v_k_2133_; lean_object* v_v_2134_; lean_object* v___x_2136_; uint8_t v_isShared_2137_; uint8_t v_isSharedCheck_2148_; 
v_k_2133_ = lean_ctor_get(v_l_2126_, 1);
v_v_2134_ = lean_ctor_get(v_l_2126_, 2);
v_isSharedCheck_2148_ = !lean_is_exclusive(v_l_2126_);
if (v_isSharedCheck_2148_ == 0)
{
lean_object* v_unused_2149_; lean_object* v_unused_2150_; lean_object* v_unused_2151_; 
v_unused_2149_ = lean_ctor_get(v_l_2126_, 4);
lean_dec(v_unused_2149_);
v_unused_2150_ = lean_ctor_get(v_l_2126_, 3);
lean_dec(v_unused_2150_);
v_unused_2151_ = lean_ctor_get(v_l_2126_, 0);
lean_dec(v_unused_2151_);
v___x_2136_ = v_l_2126_;
v_isShared_2137_ = v_isSharedCheck_2148_;
goto v_resetjp_2135_;
}
else
{
lean_inc(v_v_2134_);
lean_inc(v_k_2133_);
lean_dec(v_l_2126_);
v___x_2136_ = lean_box(0);
v_isShared_2137_ = v_isSharedCheck_2148_;
goto v_resetjp_2135_;
}
v_resetjp_2135_:
{
lean_object* v___x_2138_; lean_object* v___x_2140_; 
v___x_2138_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2127_, 2);
if (v_isShared_2137_ == 0)
{
lean_ctor_set(v___x_2136_, 4, v_r_2127_);
lean_ctor_set(v___x_2136_, 3, v_r_2127_);
lean_ctor_set(v___x_2136_, 2, v_v_2033_);
lean_ctor_set(v___x_2136_, 1, v_k_2032_);
lean_ctor_set(v___x_2136_, 0, v___x_2042_);
v___x_2140_ = v___x_2136_;
goto v_reusejp_2139_;
}
else
{
lean_object* v_reuseFailAlloc_2147_; 
v_reuseFailAlloc_2147_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2147_, 0, v___x_2042_);
lean_ctor_set(v_reuseFailAlloc_2147_, 1, v_k_2032_);
lean_ctor_set(v_reuseFailAlloc_2147_, 2, v_v_2033_);
lean_ctor_set(v_reuseFailAlloc_2147_, 3, v_r_2127_);
lean_ctor_set(v_reuseFailAlloc_2147_, 4, v_r_2127_);
v___x_2140_ = v_reuseFailAlloc_2147_;
goto v_reusejp_2139_;
}
v_reusejp_2139_:
{
lean_object* v___x_2142_; 
lean_inc(v_r_2127_);
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 3, v_r_2127_);
lean_ctor_set(v___x_2131_, 0, v___x_2042_);
v___x_2142_ = v___x_2131_;
goto v_reusejp_2141_;
}
else
{
lean_object* v_reuseFailAlloc_2146_; 
v_reuseFailAlloc_2146_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2146_, 0, v___x_2042_);
lean_ctor_set(v_reuseFailAlloc_2146_, 1, v_k_2128_);
lean_ctor_set(v_reuseFailAlloc_2146_, 2, v_v_2129_);
lean_ctor_set(v_reuseFailAlloc_2146_, 3, v_r_2127_);
lean_ctor_set(v_reuseFailAlloc_2146_, 4, v_r_2127_);
v___x_2142_ = v_reuseFailAlloc_2146_;
goto v_reusejp_2141_;
}
v_reusejp_2141_:
{
lean_object* v___x_2144_; 
if (v_isShared_2038_ == 0)
{
lean_ctor_set(v___x_2037_, 4, v___x_2142_);
lean_ctor_set(v___x_2037_, 3, v___x_2140_);
lean_ctor_set(v___x_2037_, 2, v_v_2134_);
lean_ctor_set(v___x_2037_, 1, v_k_2133_);
lean_ctor_set(v___x_2037_, 0, v___x_2138_);
v___x_2144_ = v___x_2037_;
goto v_reusejp_2143_;
}
else
{
lean_object* v_reuseFailAlloc_2145_; 
v_reuseFailAlloc_2145_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2145_, 0, v___x_2138_);
lean_ctor_set(v_reuseFailAlloc_2145_, 1, v_k_2133_);
lean_ctor_set(v_reuseFailAlloc_2145_, 2, v_v_2134_);
lean_ctor_set(v_reuseFailAlloc_2145_, 3, v___x_2140_);
lean_ctor_set(v_reuseFailAlloc_2145_, 4, v___x_2142_);
v___x_2144_ = v_reuseFailAlloc_2145_;
goto v_reusejp_2143_;
}
v_reusejp_2143_:
{
return v___x_2144_;
}
}
}
}
}
}
else
{
lean_object* v_r_2155_; 
v_r_2155_ = lean_ctor_get(v_impl_2041_, 4);
lean_inc(v_r_2155_);
if (lean_obj_tag(v_r_2155_) == 0)
{
lean_object* v_k_2156_; lean_object* v_v_2157_; lean_object* v___x_2159_; uint8_t v_isShared_2160_; uint8_t v_isSharedCheck_2168_; 
v_k_2156_ = lean_ctor_get(v_impl_2041_, 1);
v_v_2157_ = lean_ctor_get(v_impl_2041_, 2);
v_isSharedCheck_2168_ = !lean_is_exclusive(v_impl_2041_);
if (v_isSharedCheck_2168_ == 0)
{
lean_object* v_unused_2169_; lean_object* v_unused_2170_; lean_object* v_unused_2171_; 
v_unused_2169_ = lean_ctor_get(v_impl_2041_, 4);
lean_dec(v_unused_2169_);
v_unused_2170_ = lean_ctor_get(v_impl_2041_, 3);
lean_dec(v_unused_2170_);
v_unused_2171_ = lean_ctor_get(v_impl_2041_, 0);
lean_dec(v_unused_2171_);
v___x_2159_ = v_impl_2041_;
v_isShared_2160_ = v_isSharedCheck_2168_;
goto v_resetjp_2158_;
}
else
{
lean_inc(v_v_2157_);
lean_inc(v_k_2156_);
lean_dec(v_impl_2041_);
v___x_2159_ = lean_box(0);
v_isShared_2160_ = v_isSharedCheck_2168_;
goto v_resetjp_2158_;
}
v_resetjp_2158_:
{
lean_object* v___x_2161_; lean_object* v___x_2163_; 
v___x_2161_ = lean_unsigned_to_nat(3u);
if (v_isShared_2160_ == 0)
{
lean_ctor_set(v___x_2159_, 4, v_l_2126_);
lean_ctor_set(v___x_2159_, 2, v_v_2033_);
lean_ctor_set(v___x_2159_, 1, v_k_2032_);
lean_ctor_set(v___x_2159_, 0, v___x_2042_);
v___x_2163_ = v___x_2159_;
goto v_reusejp_2162_;
}
else
{
lean_object* v_reuseFailAlloc_2167_; 
v_reuseFailAlloc_2167_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2167_, 0, v___x_2042_);
lean_ctor_set(v_reuseFailAlloc_2167_, 1, v_k_2032_);
lean_ctor_set(v_reuseFailAlloc_2167_, 2, v_v_2033_);
lean_ctor_set(v_reuseFailAlloc_2167_, 3, v_l_2126_);
lean_ctor_set(v_reuseFailAlloc_2167_, 4, v_l_2126_);
v___x_2163_ = v_reuseFailAlloc_2167_;
goto v_reusejp_2162_;
}
v_reusejp_2162_:
{
lean_object* v___x_2165_; 
if (v_isShared_2038_ == 0)
{
lean_ctor_set(v___x_2037_, 4, v_r_2155_);
lean_ctor_set(v___x_2037_, 3, v___x_2163_);
lean_ctor_set(v___x_2037_, 2, v_v_2157_);
lean_ctor_set(v___x_2037_, 1, v_k_2156_);
lean_ctor_set(v___x_2037_, 0, v___x_2161_);
v___x_2165_ = v___x_2037_;
goto v_reusejp_2164_;
}
else
{
lean_object* v_reuseFailAlloc_2166_; 
v_reuseFailAlloc_2166_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2166_, 0, v___x_2161_);
lean_ctor_set(v_reuseFailAlloc_2166_, 1, v_k_2156_);
lean_ctor_set(v_reuseFailAlloc_2166_, 2, v_v_2157_);
lean_ctor_set(v_reuseFailAlloc_2166_, 3, v___x_2163_);
lean_ctor_set(v_reuseFailAlloc_2166_, 4, v_r_2155_);
v___x_2165_ = v_reuseFailAlloc_2166_;
goto v_reusejp_2164_;
}
v_reusejp_2164_:
{
return v___x_2165_;
}
}
}
}
else
{
lean_object* v___x_2172_; lean_object* v___x_2174_; 
v___x_2172_ = lean_unsigned_to_nat(2u);
if (v_isShared_2038_ == 0)
{
lean_ctor_set(v___x_2037_, 4, v_impl_2041_);
lean_ctor_set(v___x_2037_, 3, v_r_2155_);
lean_ctor_set(v___x_2037_, 0, v___x_2172_);
v___x_2174_ = v___x_2037_;
goto v_reusejp_2173_;
}
else
{
lean_object* v_reuseFailAlloc_2175_; 
v_reuseFailAlloc_2175_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2175_, 0, v___x_2172_);
lean_ctor_set(v_reuseFailAlloc_2175_, 1, v_k_2032_);
lean_ctor_set(v_reuseFailAlloc_2175_, 2, v_v_2033_);
lean_ctor_set(v_reuseFailAlloc_2175_, 3, v_r_2155_);
lean_ctor_set(v_reuseFailAlloc_2175_, 4, v_impl_2041_);
v___x_2174_ = v_reuseFailAlloc_2175_;
goto v_reusejp_2173_;
}
v_reusejp_2173_:
{
return v___x_2174_;
}
}
}
}
}
else
{
lean_object* v___x_2177_; 
lean_dec(v_v_2033_);
lean_dec(v_k_2032_);
if (v_isShared_2038_ == 0)
{
lean_ctor_set(v___x_2037_, 2, v_v_2029_);
lean_ctor_set(v___x_2037_, 1, v_k_2028_);
v___x_2177_ = v___x_2037_;
goto v_reusejp_2176_;
}
else
{
lean_object* v_reuseFailAlloc_2178_; 
v_reuseFailAlloc_2178_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2178_, 0, v_size_2031_);
lean_ctor_set(v_reuseFailAlloc_2178_, 1, v_k_2028_);
lean_ctor_set(v_reuseFailAlloc_2178_, 2, v_v_2029_);
lean_ctor_set(v_reuseFailAlloc_2178_, 3, v_l_2034_);
lean_ctor_set(v_reuseFailAlloc_2178_, 4, v_r_2035_);
v___x_2177_ = v_reuseFailAlloc_2178_;
goto v_reusejp_2176_;
}
v_reusejp_2176_:
{
return v___x_2177_;
}
}
}
else
{
lean_object* v_impl_2179_; lean_object* v___x_2180_; 
lean_dec(v_size_2031_);
v_impl_2179_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_k_2028_, v_v_2029_, v_l_2034_);
v___x_2180_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_2035_) == 0)
{
lean_object* v_size_2181_; lean_object* v_size_2182_; lean_object* v_k_2183_; lean_object* v_v_2184_; lean_object* v_l_2185_; lean_object* v_r_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; uint8_t v___x_2189_; 
v_size_2181_ = lean_ctor_get(v_r_2035_, 0);
v_size_2182_ = lean_ctor_get(v_impl_2179_, 0);
v_k_2183_ = lean_ctor_get(v_impl_2179_, 1);
v_v_2184_ = lean_ctor_get(v_impl_2179_, 2);
v_l_2185_ = lean_ctor_get(v_impl_2179_, 3);
v_r_2186_ = lean_ctor_get(v_impl_2179_, 4);
lean_inc(v_r_2186_);
v___x_2187_ = lean_unsigned_to_nat(3u);
v___x_2188_ = lean_nat_mul(v___x_2187_, v_size_2181_);
v___x_2189_ = lean_nat_dec_lt(v___x_2188_, v_size_2182_);
lean_dec(v___x_2188_);
if (v___x_2189_ == 0)
{
lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2193_; 
lean_dec(v_r_2186_);
v___x_2190_ = lean_nat_add(v___x_2180_, v_size_2182_);
v___x_2191_ = lean_nat_add(v___x_2190_, v_size_2181_);
lean_dec(v___x_2190_);
if (v_isShared_2038_ == 0)
{
lean_ctor_set(v___x_2037_, 3, v_impl_2179_);
lean_ctor_set(v___x_2037_, 0, v___x_2191_);
v___x_2193_ = v___x_2037_;
goto v_reusejp_2192_;
}
else
{
lean_object* v_reuseFailAlloc_2194_; 
v_reuseFailAlloc_2194_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2194_, 0, v___x_2191_);
lean_ctor_set(v_reuseFailAlloc_2194_, 1, v_k_2032_);
lean_ctor_set(v_reuseFailAlloc_2194_, 2, v_v_2033_);
lean_ctor_set(v_reuseFailAlloc_2194_, 3, v_impl_2179_);
lean_ctor_set(v_reuseFailAlloc_2194_, 4, v_r_2035_);
v___x_2193_ = v_reuseFailAlloc_2194_;
goto v_reusejp_2192_;
}
v_reusejp_2192_:
{
return v___x_2193_;
}
}
else
{
lean_object* v___x_2196_; uint8_t v_isShared_2197_; uint8_t v_isSharedCheck_2260_; 
lean_inc(v_l_2185_);
lean_inc(v_v_2184_);
lean_inc(v_k_2183_);
lean_inc(v_size_2182_);
v_isSharedCheck_2260_ = !lean_is_exclusive(v_impl_2179_);
if (v_isSharedCheck_2260_ == 0)
{
lean_object* v_unused_2261_; lean_object* v_unused_2262_; lean_object* v_unused_2263_; lean_object* v_unused_2264_; lean_object* v_unused_2265_; 
v_unused_2261_ = lean_ctor_get(v_impl_2179_, 4);
lean_dec(v_unused_2261_);
v_unused_2262_ = lean_ctor_get(v_impl_2179_, 3);
lean_dec(v_unused_2262_);
v_unused_2263_ = lean_ctor_get(v_impl_2179_, 2);
lean_dec(v_unused_2263_);
v_unused_2264_ = lean_ctor_get(v_impl_2179_, 1);
lean_dec(v_unused_2264_);
v_unused_2265_ = lean_ctor_get(v_impl_2179_, 0);
lean_dec(v_unused_2265_);
v___x_2196_ = v_impl_2179_;
v_isShared_2197_ = v_isSharedCheck_2260_;
goto v_resetjp_2195_;
}
else
{
lean_dec(v_impl_2179_);
v___x_2196_ = lean_box(0);
v_isShared_2197_ = v_isSharedCheck_2260_;
goto v_resetjp_2195_;
}
v_resetjp_2195_:
{
lean_object* v_size_2198_; lean_object* v_size_2199_; lean_object* v_k_2200_; lean_object* v_v_2201_; lean_object* v_l_2202_; lean_object* v_r_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; uint8_t v___x_2206_; 
v_size_2198_ = lean_ctor_get(v_l_2185_, 0);
v_size_2199_ = lean_ctor_get(v_r_2186_, 0);
v_k_2200_ = lean_ctor_get(v_r_2186_, 1);
v_v_2201_ = lean_ctor_get(v_r_2186_, 2);
v_l_2202_ = lean_ctor_get(v_r_2186_, 3);
v_r_2203_ = lean_ctor_get(v_r_2186_, 4);
v___x_2204_ = lean_unsigned_to_nat(2u);
v___x_2205_ = lean_nat_mul(v___x_2204_, v_size_2198_);
v___x_2206_ = lean_nat_dec_lt(v_size_2199_, v___x_2205_);
lean_dec(v___x_2205_);
if (v___x_2206_ == 0)
{
lean_object* v___x_2208_; uint8_t v_isShared_2209_; uint8_t v_isSharedCheck_2235_; 
lean_inc(v_r_2203_);
lean_inc(v_l_2202_);
lean_inc(v_v_2201_);
lean_inc(v_k_2200_);
v_isSharedCheck_2235_ = !lean_is_exclusive(v_r_2186_);
if (v_isSharedCheck_2235_ == 0)
{
lean_object* v_unused_2236_; lean_object* v_unused_2237_; lean_object* v_unused_2238_; lean_object* v_unused_2239_; lean_object* v_unused_2240_; 
v_unused_2236_ = lean_ctor_get(v_r_2186_, 4);
lean_dec(v_unused_2236_);
v_unused_2237_ = lean_ctor_get(v_r_2186_, 3);
lean_dec(v_unused_2237_);
v_unused_2238_ = lean_ctor_get(v_r_2186_, 2);
lean_dec(v_unused_2238_);
v_unused_2239_ = lean_ctor_get(v_r_2186_, 1);
lean_dec(v_unused_2239_);
v_unused_2240_ = lean_ctor_get(v_r_2186_, 0);
lean_dec(v_unused_2240_);
v___x_2208_ = v_r_2186_;
v_isShared_2209_ = v_isSharedCheck_2235_;
goto v_resetjp_2207_;
}
else
{
lean_dec(v_r_2186_);
v___x_2208_ = lean_box(0);
v_isShared_2209_ = v_isSharedCheck_2235_;
goto v_resetjp_2207_;
}
v_resetjp_2207_:
{
lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___y_2213_; lean_object* v___y_2214_; lean_object* v___y_2215_; lean_object* v___x_2223_; lean_object* v___y_2225_; 
v___x_2210_ = lean_nat_add(v___x_2180_, v_size_2182_);
lean_dec(v_size_2182_);
v___x_2211_ = lean_nat_add(v___x_2210_, v_size_2181_);
lean_dec(v___x_2210_);
v___x_2223_ = lean_nat_add(v___x_2180_, v_size_2198_);
if (lean_obj_tag(v_l_2202_) == 0)
{
lean_object* v_size_2233_; 
v_size_2233_ = lean_ctor_get(v_l_2202_, 0);
lean_inc(v_size_2233_);
v___y_2225_ = v_size_2233_;
goto v___jp_2224_;
}
else
{
lean_object* v___x_2234_; 
v___x_2234_ = lean_unsigned_to_nat(0u);
v___y_2225_ = v___x_2234_;
goto v___jp_2224_;
}
v___jp_2212_:
{
lean_object* v___x_2216_; lean_object* v___x_2218_; 
v___x_2216_ = lean_nat_add(v___y_2213_, v___y_2215_);
lean_dec(v___y_2215_);
lean_dec(v___y_2213_);
if (v_isShared_2209_ == 0)
{
lean_ctor_set(v___x_2208_, 4, v_r_2035_);
lean_ctor_set(v___x_2208_, 3, v_r_2203_);
lean_ctor_set(v___x_2208_, 2, v_v_2033_);
lean_ctor_set(v___x_2208_, 1, v_k_2032_);
lean_ctor_set(v___x_2208_, 0, v___x_2216_);
v___x_2218_ = v___x_2208_;
goto v_reusejp_2217_;
}
else
{
lean_object* v_reuseFailAlloc_2222_; 
v_reuseFailAlloc_2222_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2222_, 0, v___x_2216_);
lean_ctor_set(v_reuseFailAlloc_2222_, 1, v_k_2032_);
lean_ctor_set(v_reuseFailAlloc_2222_, 2, v_v_2033_);
lean_ctor_set(v_reuseFailAlloc_2222_, 3, v_r_2203_);
lean_ctor_set(v_reuseFailAlloc_2222_, 4, v_r_2035_);
v___x_2218_ = v_reuseFailAlloc_2222_;
goto v_reusejp_2217_;
}
v_reusejp_2217_:
{
lean_object* v___x_2220_; 
if (v_isShared_2197_ == 0)
{
lean_ctor_set(v___x_2196_, 4, v___x_2218_);
lean_ctor_set(v___x_2196_, 3, v___y_2214_);
lean_ctor_set(v___x_2196_, 2, v_v_2201_);
lean_ctor_set(v___x_2196_, 1, v_k_2200_);
lean_ctor_set(v___x_2196_, 0, v___x_2211_);
v___x_2220_ = v___x_2196_;
goto v_reusejp_2219_;
}
else
{
lean_object* v_reuseFailAlloc_2221_; 
v_reuseFailAlloc_2221_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2221_, 0, v___x_2211_);
lean_ctor_set(v_reuseFailAlloc_2221_, 1, v_k_2200_);
lean_ctor_set(v_reuseFailAlloc_2221_, 2, v_v_2201_);
lean_ctor_set(v_reuseFailAlloc_2221_, 3, v___y_2214_);
lean_ctor_set(v_reuseFailAlloc_2221_, 4, v___x_2218_);
v___x_2220_ = v_reuseFailAlloc_2221_;
goto v_reusejp_2219_;
}
v_reusejp_2219_:
{
return v___x_2220_;
}
}
}
v___jp_2224_:
{
lean_object* v___x_2226_; lean_object* v___x_2228_; 
v___x_2226_ = lean_nat_add(v___x_2223_, v___y_2225_);
lean_dec(v___y_2225_);
lean_dec(v___x_2223_);
if (v_isShared_2038_ == 0)
{
lean_ctor_set(v___x_2037_, 4, v_l_2202_);
lean_ctor_set(v___x_2037_, 3, v_l_2185_);
lean_ctor_set(v___x_2037_, 2, v_v_2184_);
lean_ctor_set(v___x_2037_, 1, v_k_2183_);
lean_ctor_set(v___x_2037_, 0, v___x_2226_);
v___x_2228_ = v___x_2037_;
goto v_reusejp_2227_;
}
else
{
lean_object* v_reuseFailAlloc_2232_; 
v_reuseFailAlloc_2232_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2232_, 0, v___x_2226_);
lean_ctor_set(v_reuseFailAlloc_2232_, 1, v_k_2183_);
lean_ctor_set(v_reuseFailAlloc_2232_, 2, v_v_2184_);
lean_ctor_set(v_reuseFailAlloc_2232_, 3, v_l_2185_);
lean_ctor_set(v_reuseFailAlloc_2232_, 4, v_l_2202_);
v___x_2228_ = v_reuseFailAlloc_2232_;
goto v_reusejp_2227_;
}
v_reusejp_2227_:
{
lean_object* v___x_2229_; 
v___x_2229_ = lean_nat_add(v___x_2180_, v_size_2181_);
if (lean_obj_tag(v_r_2203_) == 0)
{
lean_object* v_size_2230_; 
v_size_2230_ = lean_ctor_get(v_r_2203_, 0);
lean_inc(v_size_2230_);
v___y_2213_ = v___x_2229_;
v___y_2214_ = v___x_2228_;
v___y_2215_ = v_size_2230_;
goto v___jp_2212_;
}
else
{
lean_object* v___x_2231_; 
v___x_2231_ = lean_unsigned_to_nat(0u);
v___y_2213_ = v___x_2229_;
v___y_2214_ = v___x_2228_;
v___y_2215_ = v___x_2231_;
goto v___jp_2212_;
}
}
}
}
}
else
{
lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2246_; 
lean_del_object(v___x_2037_);
v___x_2241_ = lean_nat_add(v___x_2180_, v_size_2182_);
lean_dec(v_size_2182_);
v___x_2242_ = lean_nat_add(v___x_2241_, v_size_2181_);
lean_dec(v___x_2241_);
v___x_2243_ = lean_nat_add(v___x_2180_, v_size_2181_);
v___x_2244_ = lean_nat_add(v___x_2243_, v_size_2199_);
lean_dec(v___x_2243_);
lean_inc_ref(v_r_2035_);
if (v_isShared_2197_ == 0)
{
lean_ctor_set(v___x_2196_, 4, v_r_2035_);
lean_ctor_set(v___x_2196_, 3, v_r_2186_);
lean_ctor_set(v___x_2196_, 2, v_v_2033_);
lean_ctor_set(v___x_2196_, 1, v_k_2032_);
lean_ctor_set(v___x_2196_, 0, v___x_2244_);
v___x_2246_ = v___x_2196_;
goto v_reusejp_2245_;
}
else
{
lean_object* v_reuseFailAlloc_2259_; 
v_reuseFailAlloc_2259_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2259_, 0, v___x_2244_);
lean_ctor_set(v_reuseFailAlloc_2259_, 1, v_k_2032_);
lean_ctor_set(v_reuseFailAlloc_2259_, 2, v_v_2033_);
lean_ctor_set(v_reuseFailAlloc_2259_, 3, v_r_2186_);
lean_ctor_set(v_reuseFailAlloc_2259_, 4, v_r_2035_);
v___x_2246_ = v_reuseFailAlloc_2259_;
goto v_reusejp_2245_;
}
v_reusejp_2245_:
{
lean_object* v___x_2248_; uint8_t v_isShared_2249_; uint8_t v_isSharedCheck_2253_; 
v_isSharedCheck_2253_ = !lean_is_exclusive(v_r_2035_);
if (v_isSharedCheck_2253_ == 0)
{
lean_object* v_unused_2254_; lean_object* v_unused_2255_; lean_object* v_unused_2256_; lean_object* v_unused_2257_; lean_object* v_unused_2258_; 
v_unused_2254_ = lean_ctor_get(v_r_2035_, 4);
lean_dec(v_unused_2254_);
v_unused_2255_ = lean_ctor_get(v_r_2035_, 3);
lean_dec(v_unused_2255_);
v_unused_2256_ = lean_ctor_get(v_r_2035_, 2);
lean_dec(v_unused_2256_);
v_unused_2257_ = lean_ctor_get(v_r_2035_, 1);
lean_dec(v_unused_2257_);
v_unused_2258_ = lean_ctor_get(v_r_2035_, 0);
lean_dec(v_unused_2258_);
v___x_2248_ = v_r_2035_;
v_isShared_2249_ = v_isSharedCheck_2253_;
goto v_resetjp_2247_;
}
else
{
lean_dec(v_r_2035_);
v___x_2248_ = lean_box(0);
v_isShared_2249_ = v_isSharedCheck_2253_;
goto v_resetjp_2247_;
}
v_resetjp_2247_:
{
lean_object* v___x_2251_; 
if (v_isShared_2249_ == 0)
{
lean_ctor_set(v___x_2248_, 4, v___x_2246_);
lean_ctor_set(v___x_2248_, 3, v_l_2185_);
lean_ctor_set(v___x_2248_, 2, v_v_2184_);
lean_ctor_set(v___x_2248_, 1, v_k_2183_);
lean_ctor_set(v___x_2248_, 0, v___x_2242_);
v___x_2251_ = v___x_2248_;
goto v_reusejp_2250_;
}
else
{
lean_object* v_reuseFailAlloc_2252_; 
v_reuseFailAlloc_2252_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2252_, 0, v___x_2242_);
lean_ctor_set(v_reuseFailAlloc_2252_, 1, v_k_2183_);
lean_ctor_set(v_reuseFailAlloc_2252_, 2, v_v_2184_);
lean_ctor_set(v_reuseFailAlloc_2252_, 3, v_l_2185_);
lean_ctor_set(v_reuseFailAlloc_2252_, 4, v___x_2246_);
v___x_2251_ = v_reuseFailAlloc_2252_;
goto v_reusejp_2250_;
}
v_reusejp_2250_:
{
return v___x_2251_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2266_; 
v_l_2266_ = lean_ctor_get(v_impl_2179_, 3);
if (lean_obj_tag(v_l_2266_) == 0)
{
lean_object* v_r_2267_; lean_object* v_k_2268_; lean_object* v_v_2269_; lean_object* v___x_2271_; uint8_t v_isShared_2272_; uint8_t v_isSharedCheck_2280_; 
lean_inc_ref(v_l_2266_);
v_r_2267_ = lean_ctor_get(v_impl_2179_, 4);
v_k_2268_ = lean_ctor_get(v_impl_2179_, 1);
v_v_2269_ = lean_ctor_get(v_impl_2179_, 2);
v_isSharedCheck_2280_ = !lean_is_exclusive(v_impl_2179_);
if (v_isSharedCheck_2280_ == 0)
{
lean_object* v_unused_2281_; lean_object* v_unused_2282_; 
v_unused_2281_ = lean_ctor_get(v_impl_2179_, 3);
lean_dec(v_unused_2281_);
v_unused_2282_ = lean_ctor_get(v_impl_2179_, 0);
lean_dec(v_unused_2282_);
v___x_2271_ = v_impl_2179_;
v_isShared_2272_ = v_isSharedCheck_2280_;
goto v_resetjp_2270_;
}
else
{
lean_inc(v_r_2267_);
lean_inc(v_v_2269_);
lean_inc(v_k_2268_);
lean_dec(v_impl_2179_);
v___x_2271_ = lean_box(0);
v_isShared_2272_ = v_isSharedCheck_2280_;
goto v_resetjp_2270_;
}
v_resetjp_2270_:
{
lean_object* v___x_2273_; lean_object* v___x_2275_; 
v___x_2273_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2267_);
if (v_isShared_2272_ == 0)
{
lean_ctor_set(v___x_2271_, 3, v_r_2267_);
lean_ctor_set(v___x_2271_, 2, v_v_2033_);
lean_ctor_set(v___x_2271_, 1, v_k_2032_);
lean_ctor_set(v___x_2271_, 0, v___x_2180_);
v___x_2275_ = v___x_2271_;
goto v_reusejp_2274_;
}
else
{
lean_object* v_reuseFailAlloc_2279_; 
v_reuseFailAlloc_2279_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2279_, 0, v___x_2180_);
lean_ctor_set(v_reuseFailAlloc_2279_, 1, v_k_2032_);
lean_ctor_set(v_reuseFailAlloc_2279_, 2, v_v_2033_);
lean_ctor_set(v_reuseFailAlloc_2279_, 3, v_r_2267_);
lean_ctor_set(v_reuseFailAlloc_2279_, 4, v_r_2267_);
v___x_2275_ = v_reuseFailAlloc_2279_;
goto v_reusejp_2274_;
}
v_reusejp_2274_:
{
lean_object* v___x_2277_; 
if (v_isShared_2038_ == 0)
{
lean_ctor_set(v___x_2037_, 4, v___x_2275_);
lean_ctor_set(v___x_2037_, 3, v_l_2266_);
lean_ctor_set(v___x_2037_, 2, v_v_2269_);
lean_ctor_set(v___x_2037_, 1, v_k_2268_);
lean_ctor_set(v___x_2037_, 0, v___x_2273_);
v___x_2277_ = v___x_2037_;
goto v_reusejp_2276_;
}
else
{
lean_object* v_reuseFailAlloc_2278_; 
v_reuseFailAlloc_2278_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2278_, 0, v___x_2273_);
lean_ctor_set(v_reuseFailAlloc_2278_, 1, v_k_2268_);
lean_ctor_set(v_reuseFailAlloc_2278_, 2, v_v_2269_);
lean_ctor_set(v_reuseFailAlloc_2278_, 3, v_l_2266_);
lean_ctor_set(v_reuseFailAlloc_2278_, 4, v___x_2275_);
v___x_2277_ = v_reuseFailAlloc_2278_;
goto v_reusejp_2276_;
}
v_reusejp_2276_:
{
return v___x_2277_;
}
}
}
}
else
{
lean_object* v_r_2283_; 
v_r_2283_ = lean_ctor_get(v_impl_2179_, 4);
lean_inc(v_r_2283_);
if (lean_obj_tag(v_r_2283_) == 0)
{
lean_object* v_k_2284_; lean_object* v_v_2285_; lean_object* v___x_2287_; uint8_t v_isShared_2288_; uint8_t v_isSharedCheck_2308_; 
lean_inc(v_l_2266_);
v_k_2284_ = lean_ctor_get(v_impl_2179_, 1);
v_v_2285_ = lean_ctor_get(v_impl_2179_, 2);
v_isSharedCheck_2308_ = !lean_is_exclusive(v_impl_2179_);
if (v_isSharedCheck_2308_ == 0)
{
lean_object* v_unused_2309_; lean_object* v_unused_2310_; lean_object* v_unused_2311_; 
v_unused_2309_ = lean_ctor_get(v_impl_2179_, 4);
lean_dec(v_unused_2309_);
v_unused_2310_ = lean_ctor_get(v_impl_2179_, 3);
lean_dec(v_unused_2310_);
v_unused_2311_ = lean_ctor_get(v_impl_2179_, 0);
lean_dec(v_unused_2311_);
v___x_2287_ = v_impl_2179_;
v_isShared_2288_ = v_isSharedCheck_2308_;
goto v_resetjp_2286_;
}
else
{
lean_inc(v_v_2285_);
lean_inc(v_k_2284_);
lean_dec(v_impl_2179_);
v___x_2287_ = lean_box(0);
v_isShared_2288_ = v_isSharedCheck_2308_;
goto v_resetjp_2286_;
}
v_resetjp_2286_:
{
lean_object* v_k_2289_; lean_object* v_v_2290_; lean_object* v___x_2292_; uint8_t v_isShared_2293_; uint8_t v_isSharedCheck_2304_; 
v_k_2289_ = lean_ctor_get(v_r_2283_, 1);
v_v_2290_ = lean_ctor_get(v_r_2283_, 2);
v_isSharedCheck_2304_ = !lean_is_exclusive(v_r_2283_);
if (v_isSharedCheck_2304_ == 0)
{
lean_object* v_unused_2305_; lean_object* v_unused_2306_; lean_object* v_unused_2307_; 
v_unused_2305_ = lean_ctor_get(v_r_2283_, 4);
lean_dec(v_unused_2305_);
v_unused_2306_ = lean_ctor_get(v_r_2283_, 3);
lean_dec(v_unused_2306_);
v_unused_2307_ = lean_ctor_get(v_r_2283_, 0);
lean_dec(v_unused_2307_);
v___x_2292_ = v_r_2283_;
v_isShared_2293_ = v_isSharedCheck_2304_;
goto v_resetjp_2291_;
}
else
{
lean_inc(v_v_2290_);
lean_inc(v_k_2289_);
lean_dec(v_r_2283_);
v___x_2292_ = lean_box(0);
v_isShared_2293_ = v_isSharedCheck_2304_;
goto v_resetjp_2291_;
}
v_resetjp_2291_:
{
lean_object* v___x_2294_; lean_object* v___x_2296_; 
v___x_2294_ = lean_unsigned_to_nat(3u);
if (v_isShared_2293_ == 0)
{
lean_ctor_set(v___x_2292_, 4, v_l_2266_);
lean_ctor_set(v___x_2292_, 3, v_l_2266_);
lean_ctor_set(v___x_2292_, 2, v_v_2285_);
lean_ctor_set(v___x_2292_, 1, v_k_2284_);
lean_ctor_set(v___x_2292_, 0, v___x_2180_);
v___x_2296_ = v___x_2292_;
goto v_reusejp_2295_;
}
else
{
lean_object* v_reuseFailAlloc_2303_; 
v_reuseFailAlloc_2303_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2303_, 0, v___x_2180_);
lean_ctor_set(v_reuseFailAlloc_2303_, 1, v_k_2284_);
lean_ctor_set(v_reuseFailAlloc_2303_, 2, v_v_2285_);
lean_ctor_set(v_reuseFailAlloc_2303_, 3, v_l_2266_);
lean_ctor_set(v_reuseFailAlloc_2303_, 4, v_l_2266_);
v___x_2296_ = v_reuseFailAlloc_2303_;
goto v_reusejp_2295_;
}
v_reusejp_2295_:
{
lean_object* v___x_2298_; 
if (v_isShared_2288_ == 0)
{
lean_ctor_set(v___x_2287_, 4, v_l_2266_);
lean_ctor_set(v___x_2287_, 2, v_v_2033_);
lean_ctor_set(v___x_2287_, 1, v_k_2032_);
lean_ctor_set(v___x_2287_, 0, v___x_2180_);
v___x_2298_ = v___x_2287_;
goto v_reusejp_2297_;
}
else
{
lean_object* v_reuseFailAlloc_2302_; 
v_reuseFailAlloc_2302_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2302_, 0, v___x_2180_);
lean_ctor_set(v_reuseFailAlloc_2302_, 1, v_k_2032_);
lean_ctor_set(v_reuseFailAlloc_2302_, 2, v_v_2033_);
lean_ctor_set(v_reuseFailAlloc_2302_, 3, v_l_2266_);
lean_ctor_set(v_reuseFailAlloc_2302_, 4, v_l_2266_);
v___x_2298_ = v_reuseFailAlloc_2302_;
goto v_reusejp_2297_;
}
v_reusejp_2297_:
{
lean_object* v___x_2300_; 
if (v_isShared_2038_ == 0)
{
lean_ctor_set(v___x_2037_, 4, v___x_2298_);
lean_ctor_set(v___x_2037_, 3, v___x_2296_);
lean_ctor_set(v___x_2037_, 2, v_v_2290_);
lean_ctor_set(v___x_2037_, 1, v_k_2289_);
lean_ctor_set(v___x_2037_, 0, v___x_2294_);
v___x_2300_ = v___x_2037_;
goto v_reusejp_2299_;
}
else
{
lean_object* v_reuseFailAlloc_2301_; 
v_reuseFailAlloc_2301_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2301_, 0, v___x_2294_);
lean_ctor_set(v_reuseFailAlloc_2301_, 1, v_k_2289_);
lean_ctor_set(v_reuseFailAlloc_2301_, 2, v_v_2290_);
lean_ctor_set(v_reuseFailAlloc_2301_, 3, v___x_2296_);
lean_ctor_set(v_reuseFailAlloc_2301_, 4, v___x_2298_);
v___x_2300_ = v_reuseFailAlloc_2301_;
goto v_reusejp_2299_;
}
v_reusejp_2299_:
{
return v___x_2300_;
}
}
}
}
}
}
else
{
lean_object* v___x_2312_; lean_object* v___x_2314_; 
v___x_2312_ = lean_unsigned_to_nat(2u);
if (v_isShared_2038_ == 0)
{
lean_ctor_set(v___x_2037_, 4, v_r_2283_);
lean_ctor_set(v___x_2037_, 3, v_impl_2179_);
lean_ctor_set(v___x_2037_, 0, v___x_2312_);
v___x_2314_ = v___x_2037_;
goto v_reusejp_2313_;
}
else
{
lean_object* v_reuseFailAlloc_2315_; 
v_reuseFailAlloc_2315_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2315_, 0, v___x_2312_);
lean_ctor_set(v_reuseFailAlloc_2315_, 1, v_k_2032_);
lean_ctor_set(v_reuseFailAlloc_2315_, 2, v_v_2033_);
lean_ctor_set(v_reuseFailAlloc_2315_, 3, v_impl_2179_);
lean_ctor_set(v_reuseFailAlloc_2315_, 4, v_r_2283_);
v___x_2314_ = v_reuseFailAlloc_2315_;
goto v_reusejp_2313_;
}
v_reusejp_2313_:
{
return v___x_2314_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2317_; lean_object* v___x_2318_; 
v___x_2317_ = lean_unsigned_to_nat(1u);
v___x_2318_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2318_, 0, v___x_2317_);
lean_ctor_set(v___x_2318_, 1, v_k_2028_);
lean_ctor_set(v___x_2318_, 2, v_v_2029_);
lean_ctor_set(v___x_2318_, 3, v_t_2030_);
lean_ctor_set(v___x_2318_, 4, v_t_2030_);
return v___x_2318_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(lean_object* v_k_2319_, lean_object* v_t_2320_){
_start:
{
if (lean_obj_tag(v_t_2320_) == 0)
{
lean_object* v_k_2321_; lean_object* v_l_2322_; lean_object* v_r_2323_; uint8_t v___x_2324_; 
v_k_2321_ = lean_ctor_get(v_t_2320_, 1);
v_l_2322_ = lean_ctor_get(v_t_2320_, 3);
v_r_2323_ = lean_ctor_get(v_t_2320_, 4);
v___x_2324_ = lean_nat_dec_lt(v_k_2319_, v_k_2321_);
if (v___x_2324_ == 0)
{
uint8_t v___x_2325_; 
v___x_2325_ = lean_nat_dec_eq(v_k_2319_, v_k_2321_);
if (v___x_2325_ == 0)
{
v_t_2320_ = v_r_2323_;
goto _start;
}
else
{
return v___x_2325_;
}
}
else
{
v_t_2320_ = v_l_2322_;
goto _start;
}
}
else
{
uint8_t v___x_2328_; 
v___x_2328_ = 0;
return v___x_2328_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg___boxed(lean_object* v_k_2329_, lean_object* v_t_2330_){
_start:
{
uint8_t v_res_2331_; lean_object* v_r_2332_; 
v_res_2331_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_k_2329_, v_t_2330_);
lean_dec(v_t_2330_);
lean_dec(v_k_2329_);
v_r_2332_ = lean_box(v_res_2331_);
return v_r_2332_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkIndexSet(lean_object* v_idx_2333_){
_start:
{
lean_object* v___x_2334_; uint8_t v___x_2335_; 
v___x_2334_ = lean_box(1);
v___x_2335_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_idx_2333_, v___x_2334_);
if (v___x_2335_ == 0)
{
lean_object* v___x_2336_; lean_object* v___x_2337_; 
v___x_2336_ = lean_box(0);
v___x_2337_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_idx_2333_, v___x_2336_, v___x_2334_);
return v___x_2337_;
}
else
{
lean_dec(v_idx_2333_);
return v___x_2334_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0(lean_object* v_00_u03b2_2338_, lean_object* v_k_2339_, lean_object* v_t_2340_){
_start:
{
uint8_t v___x_2341_; 
v___x_2341_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_k_2339_, v_t_2340_);
return v___x_2341_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___boxed(lean_object* v_00_u03b2_2342_, lean_object* v_k_2343_, lean_object* v_t_2344_){
_start:
{
uint8_t v_res_2345_; lean_object* v_r_2346_; 
v_res_2345_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0(v_00_u03b2_2342_, v_k_2343_, v_t_2344_);
lean_dec(v_t_2344_);
lean_dec(v_k_2343_);
v_r_2346_ = lean_box(v_res_2345_);
return v_r_2346_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1(lean_object* v_00_u03b2_2347_, lean_object* v_k_2348_, lean_object* v_v_2349_, lean_object* v_t_2350_, lean_object* v_hl_2351_){
_start:
{
lean_object* v___x_2352_; 
v___x_2352_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_k_2348_, v_v_2349_, v_t_2350_);
return v___x_2352_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorIdx___impl(lean_object* v_x_2353_){
_start:
{
lean_object* v___x_2354_; 
v___x_2354_ = lean_obj_tag_nat(v_x_2353_);
return v___x_2354_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorIdx___impl___boxed(lean_object* v_x_2355_){
_start:
{
lean_object* v_res_2356_; 
v_res_2356_ = l_Lean_IR_LocalContextEntry_ctorIdx___impl(v_x_2355_);
lean_dec_ref(v_x_2355_);
return v_res_2356_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim___redArg(lean_object* v_t_2357_, lean_object* v_k_2358_){
_start:
{
if (lean_obj_tag(v_t_2357_) == 0)
{
lean_object* v_a_2359_; lean_object* v___x_2360_; 
v_a_2359_ = lean_ctor_get(v_t_2357_, 0);
lean_inc(v_a_2359_);
lean_dec_ref_known(v_t_2357_, 1);
v___x_2360_ = lean_apply_1(v_k_2358_, v_a_2359_);
return v___x_2360_;
}
else
{
lean_object* v_a_2361_; lean_object* v_a_2362_; lean_object* v___x_2363_; 
v_a_2361_ = lean_ctor_get(v_t_2357_, 0);
lean_inc(v_a_2361_);
v_a_2362_ = lean_ctor_get(v_t_2357_, 1);
lean_inc_ref(v_a_2362_);
lean_dec_ref_known(v_t_2357_, 2);
v___x_2363_ = lean_apply_2(v_k_2358_, v_a_2361_, v_a_2362_);
return v___x_2363_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim(lean_object* v_motive_2364_, lean_object* v_ctorIdx_2365_, lean_object* v_t_2366_, lean_object* v_h_2367_, lean_object* v_k_2368_){
_start:
{
lean_object* v___x_2369_; 
v___x_2369_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2366_, v_k_2368_);
return v___x_2369_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_ctorElim___boxed(lean_object* v_motive_2370_, lean_object* v_ctorIdx_2371_, lean_object* v_t_2372_, lean_object* v_h_2373_, lean_object* v_k_2374_){
_start:
{
lean_object* v_res_2375_; 
v_res_2375_ = l_Lean_IR_LocalContextEntry_ctorElim(v_motive_2370_, v_ctorIdx_2371_, v_t_2372_, v_h_2373_, v_k_2374_);
lean_dec(v_ctorIdx_2371_);
return v_res_2375_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_param_elim___redArg(lean_object* v_t_2376_, lean_object* v_param_2377_){
_start:
{
lean_object* v___x_2378_; 
v___x_2378_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2376_, v_param_2377_);
return v___x_2378_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_param_elim(lean_object* v_motive_2379_, lean_object* v_t_2380_, lean_object* v_h_2381_, lean_object* v_param_2382_){
_start:
{
lean_object* v___x_2383_; 
v___x_2383_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2380_, v_param_2382_);
return v___x_2383_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_localVar_elim___redArg(lean_object* v_t_2384_, lean_object* v_localVar_2385_){
_start:
{
lean_object* v___x_2386_; 
v___x_2386_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2384_, v_localVar_2385_);
return v___x_2386_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContextEntry_localVar_elim(lean_object* v_motive_2387_, lean_object* v_t_2388_, lean_object* v_h_2389_, lean_object* v_localVar_2390_){
_start:
{
lean_object* v___x_2391_; 
v___x_2391_ = l_Lean_IR_LocalContextEntry_ctorElim___redArg(v_t_2388_, v_localVar_2390_);
return v___x_2391_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addLocal(lean_object* v_ctx_2392_, lean_object* v_x_2393_, lean_object* v_t_2394_, lean_object* v_v_2395_){
_start:
{
lean_object* v_vars_2396_; lean_object* v_jps_2397_; lean_object* v___x_2399_; uint8_t v_isShared_2400_; uint8_t v_isSharedCheck_2406_; 
v_vars_2396_ = lean_ctor_get(v_ctx_2392_, 0);
v_jps_2397_ = lean_ctor_get(v_ctx_2392_, 1);
v_isSharedCheck_2406_ = !lean_is_exclusive(v_ctx_2392_);
if (v_isSharedCheck_2406_ == 0)
{
v___x_2399_ = v_ctx_2392_;
v_isShared_2400_ = v_isSharedCheck_2406_;
goto v_resetjp_2398_;
}
else
{
lean_inc(v_jps_2397_);
lean_inc(v_vars_2396_);
lean_dec(v_ctx_2392_);
v___x_2399_ = lean_box(0);
v_isShared_2400_ = v_isSharedCheck_2406_;
goto v_resetjp_2398_;
}
v_resetjp_2398_:
{
lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2404_; 
v___x_2401_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2401_, 0, v_t_2394_);
lean_ctor_set(v___x_2401_, 1, v_v_2395_);
v___x_2402_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_x_2393_, v___x_2401_, v_vars_2396_);
if (v_isShared_2400_ == 0)
{
lean_ctor_set(v___x_2399_, 0, v___x_2402_);
v___x_2404_ = v___x_2399_;
goto v_reusejp_2403_;
}
else
{
lean_object* v_reuseFailAlloc_2405_; 
v_reuseFailAlloc_2405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2405_, 0, v___x_2402_);
lean_ctor_set(v_reuseFailAlloc_2405_, 1, v_jps_2397_);
v___x_2404_ = v_reuseFailAlloc_2405_;
goto v_reusejp_2403_;
}
v_reusejp_2403_:
{
return v___x_2404_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addJP(lean_object* v_ctx_2407_, lean_object* v_j_2408_, lean_object* v_xs_2409_, lean_object* v_b_2410_){
_start:
{
lean_object* v_vars_2411_; lean_object* v_jps_2412_; lean_object* v___x_2414_; uint8_t v_isShared_2415_; uint8_t v_isSharedCheck_2421_; 
v_vars_2411_ = lean_ctor_get(v_ctx_2407_, 0);
v_jps_2412_ = lean_ctor_get(v_ctx_2407_, 1);
v_isSharedCheck_2421_ = !lean_is_exclusive(v_ctx_2407_);
if (v_isSharedCheck_2421_ == 0)
{
v___x_2414_ = v_ctx_2407_;
v_isShared_2415_ = v_isSharedCheck_2421_;
goto v_resetjp_2413_;
}
else
{
lean_inc(v_jps_2412_);
lean_inc(v_vars_2411_);
lean_dec(v_ctx_2407_);
v___x_2414_ = lean_box(0);
v_isShared_2415_ = v_isSharedCheck_2421_;
goto v_resetjp_2413_;
}
v_resetjp_2413_:
{
lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2419_; 
v___x_2416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2416_, 0, v_xs_2409_);
lean_ctor_set(v___x_2416_, 1, v_b_2410_);
v___x_2417_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_j_2408_, v___x_2416_, v_jps_2412_);
if (v_isShared_2415_ == 0)
{
lean_ctor_set(v___x_2414_, 1, v___x_2417_);
v___x_2419_ = v___x_2414_;
goto v_reusejp_2418_;
}
else
{
lean_object* v_reuseFailAlloc_2420_; 
v_reuseFailAlloc_2420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2420_, 0, v_vars_2411_);
lean_ctor_set(v_reuseFailAlloc_2420_, 1, v___x_2417_);
v___x_2419_ = v_reuseFailAlloc_2420_;
goto v_reusejp_2418_;
}
v_reusejp_2418_:
{
return v___x_2419_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParam(lean_object* v_ctx_2422_, lean_object* v_p_2423_){
_start:
{
lean_object* v_vars_2424_; lean_object* v_jps_2425_; lean_object* v___x_2427_; uint8_t v_isShared_2428_; uint8_t v_isSharedCheck_2436_; 
v_vars_2424_ = lean_ctor_get(v_ctx_2422_, 0);
v_jps_2425_ = lean_ctor_get(v_ctx_2422_, 1);
v_isSharedCheck_2436_ = !lean_is_exclusive(v_ctx_2422_);
if (v_isSharedCheck_2436_ == 0)
{
v___x_2427_ = v_ctx_2422_;
v_isShared_2428_ = v_isSharedCheck_2436_;
goto v_resetjp_2426_;
}
else
{
lean_inc(v_jps_2425_);
lean_inc(v_vars_2424_);
lean_dec(v_ctx_2422_);
v___x_2427_ = lean_box(0);
v_isShared_2428_ = v_isSharedCheck_2436_;
goto v_resetjp_2426_;
}
v_resetjp_2426_:
{
lean_object* v_x_2429_; lean_object* v_ty_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2434_; 
v_x_2429_ = lean_ctor_get(v_p_2423_, 0);
lean_inc(v_x_2429_);
v_ty_2430_ = lean_ctor_get(v_p_2423_, 1);
lean_inc(v_ty_2430_);
lean_dec_ref(v_p_2423_);
v___x_2431_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2431_, 0, v_ty_2430_);
v___x_2432_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_x_2429_, v___x_2431_, v_vars_2424_);
if (v_isShared_2428_ == 0)
{
lean_ctor_set(v___x_2427_, 0, v___x_2432_);
v___x_2434_ = v___x_2427_;
goto v_reusejp_2433_;
}
else
{
lean_object* v_reuseFailAlloc_2435_; 
v_reuseFailAlloc_2435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2435_, 0, v___x_2432_);
lean_ctor_set(v_reuseFailAlloc_2435_, 1, v_jps_2425_);
v___x_2434_ = v_reuseFailAlloc_2435_;
goto v_reusejp_2433_;
}
v_reusejp_2433_:
{
return v___x_2434_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(lean_object* v_as_2437_, size_t v_i_2438_, size_t v_stop_2439_, lean_object* v_b_2440_){
_start:
{
uint8_t v___x_2441_; 
v___x_2441_ = lean_usize_dec_eq(v_i_2438_, v_stop_2439_);
if (v___x_2441_ == 0)
{
lean_object* v___x_2442_; lean_object* v___x_2443_; size_t v___x_2444_; size_t v___x_2445_; 
v___x_2442_ = lean_array_uget_borrowed(v_as_2437_, v_i_2438_);
lean_inc(v___x_2442_);
v___x_2443_ = l_Lean_IR_LocalContext_addParam(v_b_2440_, v___x_2442_);
v___x_2444_ = ((size_t)1ULL);
v___x_2445_ = lean_usize_add(v_i_2438_, v___x_2444_);
v_i_2438_ = v___x_2445_;
v_b_2440_ = v___x_2443_;
goto _start;
}
else
{
return v_b_2440_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0___boxed(lean_object* v_as_2447_, lean_object* v_i_2448_, lean_object* v_stop_2449_, lean_object* v_b_2450_){
_start:
{
size_t v_i_boxed_2451_; size_t v_stop_boxed_2452_; lean_object* v_res_2453_; 
v_i_boxed_2451_ = lean_unbox_usize(v_i_2448_);
lean_dec(v_i_2448_);
v_stop_boxed_2452_ = lean_unbox_usize(v_stop_2449_);
lean_dec(v_stop_2449_);
v_res_2453_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(v_as_2447_, v_i_boxed_2451_, v_stop_boxed_2452_, v_b_2450_);
lean_dec_ref(v_as_2447_);
return v_res_2453_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParams(lean_object* v_ctx_2454_, lean_object* v_ps_2455_){
_start:
{
lean_object* v___x_2456_; lean_object* v___x_2457_; uint8_t v___x_2458_; 
v___x_2456_ = lean_unsigned_to_nat(0u);
v___x_2457_ = lean_array_get_size(v_ps_2455_);
v___x_2458_ = lean_nat_dec_lt(v___x_2456_, v___x_2457_);
if (v___x_2458_ == 0)
{
return v_ctx_2454_;
}
else
{
size_t v___x_2459_; size_t v___x_2460_; lean_object* v___x_2461_; 
v___x_2459_ = ((size_t)0ULL);
v___x_2460_ = lean_usize_of_nat(v___x_2457_);
v___x_2461_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LocalContext_addParams_spec__0(v_ps_2455_, v___x_2459_, v___x_2460_, v_ctx_2454_);
return v___x_2461_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_addParams___boxed(lean_object* v_ctx_2462_, lean_object* v_ps_2463_){
_start:
{
lean_object* v_res_2464_; 
v_res_2464_ = l_Lean_IR_LocalContext_addParams(v_ctx_2462_, v_ps_2463_);
lean_dec_ref(v_ps_2463_);
return v_res_2464_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isJP(lean_object* v_ctx_2465_, lean_object* v_j_2466_){
_start:
{
lean_object* v_jps_2467_; uint8_t v___x_2468_; 
v_jps_2467_ = lean_ctor_get(v_ctx_2465_, 1);
v___x_2468_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_mkIndexSet_spec__0___redArg(v_j_2466_, v_jps_2467_);
return v___x_2468_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isJP___boxed(lean_object* v_ctx_2469_, lean_object* v_j_2470_){
_start:
{
uint8_t v_res_2471_; lean_object* v_r_2472_; 
v_res_2471_ = l_Lean_IR_LocalContext_isJP(v_ctx_2469_, v_j_2470_);
lean_dec(v_j_2470_);
lean_dec_ref(v_ctx_2469_);
v_r_2472_ = lean_box(v_res_2471_);
return v_r_2472_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(lean_object* v_t_2473_, lean_object* v_k_2474_){
_start:
{
if (lean_obj_tag(v_t_2473_) == 0)
{
lean_object* v_k_2475_; lean_object* v_v_2476_; lean_object* v_l_2477_; lean_object* v_r_2478_; uint8_t v___x_2479_; 
v_k_2475_ = lean_ctor_get(v_t_2473_, 1);
v_v_2476_ = lean_ctor_get(v_t_2473_, 2);
v_l_2477_ = lean_ctor_get(v_t_2473_, 3);
v_r_2478_ = lean_ctor_get(v_t_2473_, 4);
v___x_2479_ = lean_nat_dec_lt(v_k_2474_, v_k_2475_);
if (v___x_2479_ == 0)
{
uint8_t v___x_2480_; 
v___x_2480_ = lean_nat_dec_eq(v_k_2474_, v_k_2475_);
if (v___x_2480_ == 0)
{
v_t_2473_ = v_r_2478_;
goto _start;
}
else
{
lean_object* v___x_2482_; 
lean_inc(v_v_2476_);
v___x_2482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2482_, 0, v_v_2476_);
return v___x_2482_;
}
}
else
{
v_t_2473_ = v_l_2477_;
goto _start;
}
}
else
{
lean_object* v___x_2484_; 
v___x_2484_ = lean_box(0);
return v___x_2484_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg___boxed(lean_object* v_t_2485_, lean_object* v_k_2486_){
_start:
{
lean_object* v_res_2487_; 
v_res_2487_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_t_2485_, v_k_2486_);
lean_dec(v_k_2486_);
lean_dec(v_t_2485_);
return v_res_2487_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPBody(lean_object* v_ctx_2488_, lean_object* v_j_2489_){
_start:
{
lean_object* v_jps_2490_; lean_object* v___x_2491_; 
v_jps_2490_ = lean_ctor_get(v_ctx_2488_, 1);
v___x_2491_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_jps_2490_, v_j_2489_);
if (lean_obj_tag(v___x_2491_) == 0)
{
lean_object* v___x_2492_; 
v___x_2492_ = lean_box(0);
return v___x_2492_;
}
else
{
lean_object* v_val_2493_; lean_object* v___x_2495_; uint8_t v_isShared_2496_; uint8_t v_isSharedCheck_2501_; 
v_val_2493_ = lean_ctor_get(v___x_2491_, 0);
v_isSharedCheck_2501_ = !lean_is_exclusive(v___x_2491_);
if (v_isSharedCheck_2501_ == 0)
{
v___x_2495_ = v___x_2491_;
v_isShared_2496_ = v_isSharedCheck_2501_;
goto v_resetjp_2494_;
}
else
{
lean_inc(v_val_2493_);
lean_dec(v___x_2491_);
v___x_2495_ = lean_box(0);
v_isShared_2496_ = v_isSharedCheck_2501_;
goto v_resetjp_2494_;
}
v_resetjp_2494_:
{
lean_object* v_snd_2497_; lean_object* v___x_2499_; 
v_snd_2497_ = lean_ctor_get(v_val_2493_, 1);
lean_inc(v_snd_2497_);
lean_dec(v_val_2493_);
if (v_isShared_2496_ == 0)
{
lean_ctor_set(v___x_2495_, 0, v_snd_2497_);
v___x_2499_ = v___x_2495_;
goto v_reusejp_2498_;
}
else
{
lean_object* v_reuseFailAlloc_2500_; 
v_reuseFailAlloc_2500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2500_, 0, v_snd_2497_);
v___x_2499_ = v_reuseFailAlloc_2500_;
goto v_reusejp_2498_;
}
v_reusejp_2498_:
{
return v___x_2499_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPBody___boxed(lean_object* v_ctx_2502_, lean_object* v_j_2503_){
_start:
{
lean_object* v_res_2504_; 
v_res_2504_ = l_Lean_IR_LocalContext_getJPBody(v_ctx_2502_, v_j_2503_);
lean_dec(v_j_2503_);
lean_dec_ref(v_ctx_2502_);
return v_res_2504_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0(lean_object* v_00_u03b4_2505_, lean_object* v_t_2506_, lean_object* v_k_2507_){
_start:
{
lean_object* v___x_2508_; 
v___x_2508_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_t_2506_, v_k_2507_);
return v___x_2508_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___boxed(lean_object* v_00_u03b4_2509_, lean_object* v_t_2510_, lean_object* v_k_2511_){
_start:
{
lean_object* v_res_2512_; 
v_res_2512_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0(v_00_u03b4_2509_, v_t_2510_, v_k_2511_);
lean_dec(v_k_2511_);
lean_dec(v_t_2510_);
return v_res_2512_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPParams(lean_object* v_ctx_2513_, lean_object* v_j_2514_){
_start:
{
lean_object* v_jps_2515_; lean_object* v___x_2516_; 
v_jps_2515_ = lean_ctor_get(v_ctx_2513_, 1);
v___x_2516_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_jps_2515_, v_j_2514_);
if (lean_obj_tag(v___x_2516_) == 0)
{
lean_object* v___x_2517_; 
v___x_2517_ = lean_box(0);
return v___x_2517_;
}
else
{
lean_object* v_val_2518_; lean_object* v___x_2520_; uint8_t v_isShared_2521_; uint8_t v_isSharedCheck_2526_; 
v_val_2518_ = lean_ctor_get(v___x_2516_, 0);
v_isSharedCheck_2526_ = !lean_is_exclusive(v___x_2516_);
if (v_isSharedCheck_2526_ == 0)
{
v___x_2520_ = v___x_2516_;
v_isShared_2521_ = v_isSharedCheck_2526_;
goto v_resetjp_2519_;
}
else
{
lean_inc(v_val_2518_);
lean_dec(v___x_2516_);
v___x_2520_ = lean_box(0);
v_isShared_2521_ = v_isSharedCheck_2526_;
goto v_resetjp_2519_;
}
v_resetjp_2519_:
{
lean_object* v_fst_2522_; lean_object* v___x_2524_; 
v_fst_2522_ = lean_ctor_get(v_val_2518_, 0);
lean_inc(v_fst_2522_);
lean_dec(v_val_2518_);
if (v_isShared_2521_ == 0)
{
lean_ctor_set(v___x_2520_, 0, v_fst_2522_);
v___x_2524_ = v___x_2520_;
goto v_reusejp_2523_;
}
else
{
lean_object* v_reuseFailAlloc_2525_; 
v_reuseFailAlloc_2525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2525_, 0, v_fst_2522_);
v___x_2524_ = v_reuseFailAlloc_2525_;
goto v_reusejp_2523_;
}
v_reusejp_2523_:
{
return v___x_2524_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getJPParams___boxed(lean_object* v_ctx_2527_, lean_object* v_j_2528_){
_start:
{
lean_object* v_res_2529_; 
v_res_2529_ = l_Lean_IR_LocalContext_getJPParams(v_ctx_2527_, v_j_2528_);
lean_dec(v_j_2528_);
lean_dec_ref(v_ctx_2527_);
return v_res_2529_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isParam(lean_object* v_ctx_2530_, lean_object* v_x_2531_){
_start:
{
lean_object* v_vars_2532_; lean_object* v___x_2533_; 
v_vars_2532_ = lean_ctor_get(v_ctx_2530_, 0);
v___x_2533_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_2532_, v_x_2531_);
if (lean_obj_tag(v___x_2533_) == 1)
{
lean_object* v_val_2534_; 
v_val_2534_ = lean_ctor_get(v___x_2533_, 0);
lean_inc(v_val_2534_);
lean_dec_ref_known(v___x_2533_, 1);
if (lean_obj_tag(v_val_2534_) == 0)
{
uint8_t v___x_2535_; 
lean_dec_ref_known(v_val_2534_, 1);
v___x_2535_ = 1;
return v___x_2535_;
}
else
{
uint8_t v___x_2536_; 
lean_dec(v_val_2534_);
v___x_2536_ = 0;
return v___x_2536_;
}
}
else
{
uint8_t v___x_2537_; 
lean_dec(v___x_2533_);
v___x_2537_ = 0;
return v___x_2537_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isParam___boxed(lean_object* v_ctx_2538_, lean_object* v_x_2539_){
_start:
{
uint8_t v_res_2540_; lean_object* v_r_2541_; 
v_res_2540_ = l_Lean_IR_LocalContext_isParam(v_ctx_2538_, v_x_2539_);
lean_dec(v_x_2539_);
lean_dec_ref(v_ctx_2538_);
v_r_2541_ = lean_box(v_res_2540_);
return v_r_2541_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_LocalContext_isLocalVar(lean_object* v_ctx_2542_, lean_object* v_x_2543_){
_start:
{
lean_object* v_vars_2544_; lean_object* v___x_2545_; 
v_vars_2544_ = lean_ctor_get(v_ctx_2542_, 0);
v___x_2545_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_2544_, v_x_2543_);
if (lean_obj_tag(v___x_2545_) == 1)
{
lean_object* v_val_2546_; 
v_val_2546_ = lean_ctor_get(v___x_2545_, 0);
lean_inc(v_val_2546_);
lean_dec_ref_known(v___x_2545_, 1);
if (lean_obj_tag(v_val_2546_) == 1)
{
uint8_t v___x_2547_; 
lean_dec_ref_known(v_val_2546_, 2);
v___x_2547_ = 1;
return v___x_2547_;
}
else
{
uint8_t v___x_2548_; 
lean_dec(v_val_2546_);
v___x_2548_ = 0;
return v___x_2548_;
}
}
else
{
uint8_t v___x_2549_; 
lean_dec(v___x_2545_);
v___x_2549_ = 0;
return v___x_2549_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_isLocalVar___boxed(lean_object* v_ctx_2550_, lean_object* v_x_2551_){
_start:
{
uint8_t v_res_2552_; lean_object* v_r_2553_; 
v_res_2552_ = l_Lean_IR_LocalContext_isLocalVar(v_ctx_2550_, v_x_2551_);
lean_dec(v_x_2551_);
lean_dec_ref(v_ctx_2550_);
v_r_2553_ = lean_box(v_res_2552_);
return v_r_2553_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(lean_object* v_k_2554_, lean_object* v_t_2555_){
_start:
{
if (lean_obj_tag(v_t_2555_) == 0)
{
lean_object* v_k_2556_; lean_object* v_v_2557_; lean_object* v_l_2558_; lean_object* v_r_2559_; lean_object* v___x_2561_; uint8_t v_isShared_2562_; uint8_t v_isSharedCheck_3214_; 
v_k_2556_ = lean_ctor_get(v_t_2555_, 1);
v_v_2557_ = lean_ctor_get(v_t_2555_, 2);
v_l_2558_ = lean_ctor_get(v_t_2555_, 3);
v_r_2559_ = lean_ctor_get(v_t_2555_, 4);
v_isSharedCheck_3214_ = !lean_is_exclusive(v_t_2555_);
if (v_isSharedCheck_3214_ == 0)
{
lean_object* v_unused_3215_; 
v_unused_3215_ = lean_ctor_get(v_t_2555_, 0);
lean_dec(v_unused_3215_);
v___x_2561_ = v_t_2555_;
v_isShared_2562_ = v_isSharedCheck_3214_;
goto v_resetjp_2560_;
}
else
{
lean_inc(v_r_2559_);
lean_inc(v_l_2558_);
lean_inc(v_v_2557_);
lean_inc(v_k_2556_);
lean_dec(v_t_2555_);
v___x_2561_ = lean_box(0);
v_isShared_2562_ = v_isSharedCheck_3214_;
goto v_resetjp_2560_;
}
v_resetjp_2560_:
{
uint8_t v___x_2563_; 
v___x_2563_ = lean_nat_dec_lt(v_k_2554_, v_k_2556_);
if (v___x_2563_ == 0)
{
uint8_t v___x_2564_; 
v___x_2564_ = lean_nat_dec_eq(v_k_2554_, v_k_2556_);
if (v___x_2564_ == 0)
{
lean_object* v_impl_2565_; lean_object* v___x_2566_; 
v_impl_2565_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_2554_, v_r_2559_);
v___x_2566_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_2565_) == 0)
{
if (lean_obj_tag(v_l_2558_) == 0)
{
lean_object* v_size_2567_; lean_object* v_size_2568_; lean_object* v_k_2569_; lean_object* v_v_2570_; lean_object* v_l_2571_; lean_object* v_r_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; uint8_t v___x_2575_; 
v_size_2567_ = lean_ctor_get(v_impl_2565_, 0);
v_size_2568_ = lean_ctor_get(v_l_2558_, 0);
v_k_2569_ = lean_ctor_get(v_l_2558_, 1);
v_v_2570_ = lean_ctor_get(v_l_2558_, 2);
v_l_2571_ = lean_ctor_get(v_l_2558_, 3);
v_r_2572_ = lean_ctor_get(v_l_2558_, 4);
lean_inc(v_r_2572_);
v___x_2573_ = lean_unsigned_to_nat(3u);
v___x_2574_ = lean_nat_mul(v___x_2573_, v_size_2567_);
v___x_2575_ = lean_nat_dec_lt(v___x_2574_, v_size_2568_);
lean_dec(v___x_2574_);
if (v___x_2575_ == 0)
{
lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2579_; 
lean_dec(v_r_2572_);
v___x_2576_ = lean_nat_add(v___x_2566_, v_size_2568_);
v___x_2577_ = lean_nat_add(v___x_2576_, v_size_2567_);
lean_dec(v___x_2576_);
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 4, v_impl_2565_);
lean_ctor_set(v___x_2561_, 0, v___x_2577_);
v___x_2579_ = v___x_2561_;
goto v_reusejp_2578_;
}
else
{
lean_object* v_reuseFailAlloc_2580_; 
v_reuseFailAlloc_2580_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2580_, 0, v___x_2577_);
lean_ctor_set(v_reuseFailAlloc_2580_, 1, v_k_2556_);
lean_ctor_set(v_reuseFailAlloc_2580_, 2, v_v_2557_);
lean_ctor_set(v_reuseFailAlloc_2580_, 3, v_l_2558_);
lean_ctor_set(v_reuseFailAlloc_2580_, 4, v_impl_2565_);
v___x_2579_ = v_reuseFailAlloc_2580_;
goto v_reusejp_2578_;
}
v_reusejp_2578_:
{
return v___x_2579_;
}
}
else
{
lean_object* v___x_2582_; uint8_t v_isShared_2583_; uint8_t v_isSharedCheck_2646_; 
lean_inc(v_l_2571_);
lean_inc(v_v_2570_);
lean_inc(v_k_2569_);
lean_inc(v_size_2568_);
v_isSharedCheck_2646_ = !lean_is_exclusive(v_l_2558_);
if (v_isSharedCheck_2646_ == 0)
{
lean_object* v_unused_2647_; lean_object* v_unused_2648_; lean_object* v_unused_2649_; lean_object* v_unused_2650_; lean_object* v_unused_2651_; 
v_unused_2647_ = lean_ctor_get(v_l_2558_, 4);
lean_dec(v_unused_2647_);
v_unused_2648_ = lean_ctor_get(v_l_2558_, 3);
lean_dec(v_unused_2648_);
v_unused_2649_ = lean_ctor_get(v_l_2558_, 2);
lean_dec(v_unused_2649_);
v_unused_2650_ = lean_ctor_get(v_l_2558_, 1);
lean_dec(v_unused_2650_);
v_unused_2651_ = lean_ctor_get(v_l_2558_, 0);
lean_dec(v_unused_2651_);
v___x_2582_ = v_l_2558_;
v_isShared_2583_ = v_isSharedCheck_2646_;
goto v_resetjp_2581_;
}
else
{
lean_dec(v_l_2558_);
v___x_2582_ = lean_box(0);
v_isShared_2583_ = v_isSharedCheck_2646_;
goto v_resetjp_2581_;
}
v_resetjp_2581_:
{
lean_object* v_size_2584_; lean_object* v_size_2585_; lean_object* v_k_2586_; lean_object* v_v_2587_; lean_object* v_l_2588_; lean_object* v_r_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; uint8_t v___x_2592_; 
v_size_2584_ = lean_ctor_get(v_l_2571_, 0);
v_size_2585_ = lean_ctor_get(v_r_2572_, 0);
v_k_2586_ = lean_ctor_get(v_r_2572_, 1);
v_v_2587_ = lean_ctor_get(v_r_2572_, 2);
v_l_2588_ = lean_ctor_get(v_r_2572_, 3);
v_r_2589_ = lean_ctor_get(v_r_2572_, 4);
v___x_2590_ = lean_unsigned_to_nat(2u);
v___x_2591_ = lean_nat_mul(v___x_2590_, v_size_2584_);
v___x_2592_ = lean_nat_dec_lt(v_size_2585_, v___x_2591_);
lean_dec(v___x_2591_);
if (v___x_2592_ == 0)
{
lean_object* v___x_2594_; uint8_t v_isShared_2595_; uint8_t v_isSharedCheck_2621_; 
lean_inc(v_r_2589_);
lean_inc(v_l_2588_);
lean_inc(v_v_2587_);
lean_inc(v_k_2586_);
v_isSharedCheck_2621_ = !lean_is_exclusive(v_r_2572_);
if (v_isSharedCheck_2621_ == 0)
{
lean_object* v_unused_2622_; lean_object* v_unused_2623_; lean_object* v_unused_2624_; lean_object* v_unused_2625_; lean_object* v_unused_2626_; 
v_unused_2622_ = lean_ctor_get(v_r_2572_, 4);
lean_dec(v_unused_2622_);
v_unused_2623_ = lean_ctor_get(v_r_2572_, 3);
lean_dec(v_unused_2623_);
v_unused_2624_ = lean_ctor_get(v_r_2572_, 2);
lean_dec(v_unused_2624_);
v_unused_2625_ = lean_ctor_get(v_r_2572_, 1);
lean_dec(v_unused_2625_);
v_unused_2626_ = lean_ctor_get(v_r_2572_, 0);
lean_dec(v_unused_2626_);
v___x_2594_ = v_r_2572_;
v_isShared_2595_ = v_isSharedCheck_2621_;
goto v_resetjp_2593_;
}
else
{
lean_dec(v_r_2572_);
v___x_2594_ = lean_box(0);
v_isShared_2595_ = v_isSharedCheck_2621_;
goto v_resetjp_2593_;
}
v_resetjp_2593_:
{
lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___y_2599_; lean_object* v___y_2600_; lean_object* v___y_2601_; lean_object* v___x_2609_; lean_object* v___y_2611_; 
v___x_2596_ = lean_nat_add(v___x_2566_, v_size_2568_);
lean_dec(v_size_2568_);
v___x_2597_ = lean_nat_add(v___x_2596_, v_size_2567_);
lean_dec(v___x_2596_);
v___x_2609_ = lean_nat_add(v___x_2566_, v_size_2584_);
if (lean_obj_tag(v_l_2588_) == 0)
{
lean_object* v_size_2619_; 
v_size_2619_ = lean_ctor_get(v_l_2588_, 0);
lean_inc(v_size_2619_);
v___y_2611_ = v_size_2619_;
goto v___jp_2610_;
}
else
{
lean_object* v___x_2620_; 
v___x_2620_ = lean_unsigned_to_nat(0u);
v___y_2611_ = v___x_2620_;
goto v___jp_2610_;
}
v___jp_2598_:
{
lean_object* v___x_2602_; lean_object* v___x_2604_; 
v___x_2602_ = lean_nat_add(v___y_2599_, v___y_2601_);
lean_dec(v___y_2601_);
lean_dec(v___y_2599_);
if (v_isShared_2595_ == 0)
{
lean_ctor_set(v___x_2594_, 4, v_impl_2565_);
lean_ctor_set(v___x_2594_, 3, v_r_2589_);
lean_ctor_set(v___x_2594_, 2, v_v_2557_);
lean_ctor_set(v___x_2594_, 1, v_k_2556_);
lean_ctor_set(v___x_2594_, 0, v___x_2602_);
v___x_2604_ = v___x_2594_;
goto v_reusejp_2603_;
}
else
{
lean_object* v_reuseFailAlloc_2608_; 
v_reuseFailAlloc_2608_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2608_, 0, v___x_2602_);
lean_ctor_set(v_reuseFailAlloc_2608_, 1, v_k_2556_);
lean_ctor_set(v_reuseFailAlloc_2608_, 2, v_v_2557_);
lean_ctor_set(v_reuseFailAlloc_2608_, 3, v_r_2589_);
lean_ctor_set(v_reuseFailAlloc_2608_, 4, v_impl_2565_);
v___x_2604_ = v_reuseFailAlloc_2608_;
goto v_reusejp_2603_;
}
v_reusejp_2603_:
{
lean_object* v___x_2606_; 
if (v_isShared_2583_ == 0)
{
lean_ctor_set(v___x_2582_, 4, v___x_2604_);
lean_ctor_set(v___x_2582_, 3, v___y_2600_);
lean_ctor_set(v___x_2582_, 2, v_v_2587_);
lean_ctor_set(v___x_2582_, 1, v_k_2586_);
lean_ctor_set(v___x_2582_, 0, v___x_2597_);
v___x_2606_ = v___x_2582_;
goto v_reusejp_2605_;
}
else
{
lean_object* v_reuseFailAlloc_2607_; 
v_reuseFailAlloc_2607_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2607_, 0, v___x_2597_);
lean_ctor_set(v_reuseFailAlloc_2607_, 1, v_k_2586_);
lean_ctor_set(v_reuseFailAlloc_2607_, 2, v_v_2587_);
lean_ctor_set(v_reuseFailAlloc_2607_, 3, v___y_2600_);
lean_ctor_set(v_reuseFailAlloc_2607_, 4, v___x_2604_);
v___x_2606_ = v_reuseFailAlloc_2607_;
goto v_reusejp_2605_;
}
v_reusejp_2605_:
{
return v___x_2606_;
}
}
}
v___jp_2610_:
{
lean_object* v___x_2612_; lean_object* v___x_2614_; 
v___x_2612_ = lean_nat_add(v___x_2609_, v___y_2611_);
lean_dec(v___y_2611_);
lean_dec(v___x_2609_);
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 4, v_l_2588_);
lean_ctor_set(v___x_2561_, 3, v_l_2571_);
lean_ctor_set(v___x_2561_, 2, v_v_2570_);
lean_ctor_set(v___x_2561_, 1, v_k_2569_);
lean_ctor_set(v___x_2561_, 0, v___x_2612_);
v___x_2614_ = v___x_2561_;
goto v_reusejp_2613_;
}
else
{
lean_object* v_reuseFailAlloc_2618_; 
v_reuseFailAlloc_2618_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2618_, 0, v___x_2612_);
lean_ctor_set(v_reuseFailAlloc_2618_, 1, v_k_2569_);
lean_ctor_set(v_reuseFailAlloc_2618_, 2, v_v_2570_);
lean_ctor_set(v_reuseFailAlloc_2618_, 3, v_l_2571_);
lean_ctor_set(v_reuseFailAlloc_2618_, 4, v_l_2588_);
v___x_2614_ = v_reuseFailAlloc_2618_;
goto v_reusejp_2613_;
}
v_reusejp_2613_:
{
lean_object* v___x_2615_; 
v___x_2615_ = lean_nat_add(v___x_2566_, v_size_2567_);
if (lean_obj_tag(v_r_2589_) == 0)
{
lean_object* v_size_2616_; 
v_size_2616_ = lean_ctor_get(v_r_2589_, 0);
lean_inc(v_size_2616_);
v___y_2599_ = v___x_2615_;
v___y_2600_ = v___x_2614_;
v___y_2601_ = v_size_2616_;
goto v___jp_2598_;
}
else
{
lean_object* v___x_2617_; 
v___x_2617_ = lean_unsigned_to_nat(0u);
v___y_2599_ = v___x_2615_;
v___y_2600_ = v___x_2614_;
v___y_2601_ = v___x_2617_;
goto v___jp_2598_;
}
}
}
}
}
else
{
lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2632_; 
lean_del_object(v___x_2561_);
v___x_2627_ = lean_nat_add(v___x_2566_, v_size_2568_);
lean_dec(v_size_2568_);
v___x_2628_ = lean_nat_add(v___x_2627_, v_size_2567_);
lean_dec(v___x_2627_);
v___x_2629_ = lean_nat_add(v___x_2566_, v_size_2567_);
v___x_2630_ = lean_nat_add(v___x_2629_, v_size_2585_);
lean_dec(v___x_2629_);
lean_inc_ref(v_impl_2565_);
if (v_isShared_2583_ == 0)
{
lean_ctor_set(v___x_2582_, 4, v_impl_2565_);
lean_ctor_set(v___x_2582_, 3, v_r_2572_);
lean_ctor_set(v___x_2582_, 2, v_v_2557_);
lean_ctor_set(v___x_2582_, 1, v_k_2556_);
lean_ctor_set(v___x_2582_, 0, v___x_2630_);
v___x_2632_ = v___x_2582_;
goto v_reusejp_2631_;
}
else
{
lean_object* v_reuseFailAlloc_2645_; 
v_reuseFailAlloc_2645_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2645_, 0, v___x_2630_);
lean_ctor_set(v_reuseFailAlloc_2645_, 1, v_k_2556_);
lean_ctor_set(v_reuseFailAlloc_2645_, 2, v_v_2557_);
lean_ctor_set(v_reuseFailAlloc_2645_, 3, v_r_2572_);
lean_ctor_set(v_reuseFailAlloc_2645_, 4, v_impl_2565_);
v___x_2632_ = v_reuseFailAlloc_2645_;
goto v_reusejp_2631_;
}
v_reusejp_2631_:
{
lean_object* v___x_2634_; uint8_t v_isShared_2635_; uint8_t v_isSharedCheck_2639_; 
v_isSharedCheck_2639_ = !lean_is_exclusive(v_impl_2565_);
if (v_isSharedCheck_2639_ == 0)
{
lean_object* v_unused_2640_; lean_object* v_unused_2641_; lean_object* v_unused_2642_; lean_object* v_unused_2643_; lean_object* v_unused_2644_; 
v_unused_2640_ = lean_ctor_get(v_impl_2565_, 4);
lean_dec(v_unused_2640_);
v_unused_2641_ = lean_ctor_get(v_impl_2565_, 3);
lean_dec(v_unused_2641_);
v_unused_2642_ = lean_ctor_get(v_impl_2565_, 2);
lean_dec(v_unused_2642_);
v_unused_2643_ = lean_ctor_get(v_impl_2565_, 1);
lean_dec(v_unused_2643_);
v_unused_2644_ = lean_ctor_get(v_impl_2565_, 0);
lean_dec(v_unused_2644_);
v___x_2634_ = v_impl_2565_;
v_isShared_2635_ = v_isSharedCheck_2639_;
goto v_resetjp_2633_;
}
else
{
lean_dec(v_impl_2565_);
v___x_2634_ = lean_box(0);
v_isShared_2635_ = v_isSharedCheck_2639_;
goto v_resetjp_2633_;
}
v_resetjp_2633_:
{
lean_object* v___x_2637_; 
if (v_isShared_2635_ == 0)
{
lean_ctor_set(v___x_2634_, 4, v___x_2632_);
lean_ctor_set(v___x_2634_, 3, v_l_2571_);
lean_ctor_set(v___x_2634_, 2, v_v_2570_);
lean_ctor_set(v___x_2634_, 1, v_k_2569_);
lean_ctor_set(v___x_2634_, 0, v___x_2628_);
v___x_2637_ = v___x_2634_;
goto v_reusejp_2636_;
}
else
{
lean_object* v_reuseFailAlloc_2638_; 
v_reuseFailAlloc_2638_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2638_, 0, v___x_2628_);
lean_ctor_set(v_reuseFailAlloc_2638_, 1, v_k_2569_);
lean_ctor_set(v_reuseFailAlloc_2638_, 2, v_v_2570_);
lean_ctor_set(v_reuseFailAlloc_2638_, 3, v_l_2571_);
lean_ctor_set(v_reuseFailAlloc_2638_, 4, v___x_2632_);
v___x_2637_ = v_reuseFailAlloc_2638_;
goto v_reusejp_2636_;
}
v_reusejp_2636_:
{
return v___x_2637_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_2652_; lean_object* v___x_2653_; lean_object* v___x_2655_; 
v_size_2652_ = lean_ctor_get(v_impl_2565_, 0);
v___x_2653_ = lean_nat_add(v___x_2566_, v_size_2652_);
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 4, v_impl_2565_);
lean_ctor_set(v___x_2561_, 0, v___x_2653_);
v___x_2655_ = v___x_2561_;
goto v_reusejp_2654_;
}
else
{
lean_object* v_reuseFailAlloc_2656_; 
v_reuseFailAlloc_2656_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2656_, 0, v___x_2653_);
lean_ctor_set(v_reuseFailAlloc_2656_, 1, v_k_2556_);
lean_ctor_set(v_reuseFailAlloc_2656_, 2, v_v_2557_);
lean_ctor_set(v_reuseFailAlloc_2656_, 3, v_l_2558_);
lean_ctor_set(v_reuseFailAlloc_2656_, 4, v_impl_2565_);
v___x_2655_ = v_reuseFailAlloc_2656_;
goto v_reusejp_2654_;
}
v_reusejp_2654_:
{
return v___x_2655_;
}
}
}
else
{
if (lean_obj_tag(v_l_2558_) == 0)
{
lean_object* v_l_2657_; 
v_l_2657_ = lean_ctor_get(v_l_2558_, 3);
if (lean_obj_tag(v_l_2657_) == 0)
{
lean_object* v_r_2658_; 
lean_inc_ref(v_l_2657_);
v_r_2658_ = lean_ctor_get(v_l_2558_, 4);
lean_inc(v_r_2658_);
if (lean_obj_tag(v_r_2658_) == 0)
{
lean_object* v_size_2659_; lean_object* v_k_2660_; lean_object* v_v_2661_; lean_object* v___x_2663_; uint8_t v_isShared_2664_; uint8_t v_isSharedCheck_2674_; 
v_size_2659_ = lean_ctor_get(v_l_2558_, 0);
v_k_2660_ = lean_ctor_get(v_l_2558_, 1);
v_v_2661_ = lean_ctor_get(v_l_2558_, 2);
v_isSharedCheck_2674_ = !lean_is_exclusive(v_l_2558_);
if (v_isSharedCheck_2674_ == 0)
{
lean_object* v_unused_2675_; lean_object* v_unused_2676_; 
v_unused_2675_ = lean_ctor_get(v_l_2558_, 4);
lean_dec(v_unused_2675_);
v_unused_2676_ = lean_ctor_get(v_l_2558_, 3);
lean_dec(v_unused_2676_);
v___x_2663_ = v_l_2558_;
v_isShared_2664_ = v_isSharedCheck_2674_;
goto v_resetjp_2662_;
}
else
{
lean_inc(v_v_2661_);
lean_inc(v_k_2660_);
lean_inc(v_size_2659_);
lean_dec(v_l_2558_);
v___x_2663_ = lean_box(0);
v_isShared_2664_ = v_isSharedCheck_2674_;
goto v_resetjp_2662_;
}
v_resetjp_2662_:
{
lean_object* v_size_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2669_; 
v_size_2665_ = lean_ctor_get(v_r_2658_, 0);
v___x_2666_ = lean_nat_add(v___x_2566_, v_size_2659_);
lean_dec(v_size_2659_);
v___x_2667_ = lean_nat_add(v___x_2566_, v_size_2665_);
if (v_isShared_2664_ == 0)
{
lean_ctor_set(v___x_2663_, 4, v_impl_2565_);
lean_ctor_set(v___x_2663_, 3, v_r_2658_);
lean_ctor_set(v___x_2663_, 2, v_v_2557_);
lean_ctor_set(v___x_2663_, 1, v_k_2556_);
lean_ctor_set(v___x_2663_, 0, v___x_2667_);
v___x_2669_ = v___x_2663_;
goto v_reusejp_2668_;
}
else
{
lean_object* v_reuseFailAlloc_2673_; 
v_reuseFailAlloc_2673_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2673_, 0, v___x_2667_);
lean_ctor_set(v_reuseFailAlloc_2673_, 1, v_k_2556_);
lean_ctor_set(v_reuseFailAlloc_2673_, 2, v_v_2557_);
lean_ctor_set(v_reuseFailAlloc_2673_, 3, v_r_2658_);
lean_ctor_set(v_reuseFailAlloc_2673_, 4, v_impl_2565_);
v___x_2669_ = v_reuseFailAlloc_2673_;
goto v_reusejp_2668_;
}
v_reusejp_2668_:
{
lean_object* v___x_2671_; 
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 4, v___x_2669_);
lean_ctor_set(v___x_2561_, 3, v_l_2657_);
lean_ctor_set(v___x_2561_, 2, v_v_2661_);
lean_ctor_set(v___x_2561_, 1, v_k_2660_);
lean_ctor_set(v___x_2561_, 0, v___x_2666_);
v___x_2671_ = v___x_2561_;
goto v_reusejp_2670_;
}
else
{
lean_object* v_reuseFailAlloc_2672_; 
v_reuseFailAlloc_2672_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2672_, 0, v___x_2666_);
lean_ctor_set(v_reuseFailAlloc_2672_, 1, v_k_2660_);
lean_ctor_set(v_reuseFailAlloc_2672_, 2, v_v_2661_);
lean_ctor_set(v_reuseFailAlloc_2672_, 3, v_l_2657_);
lean_ctor_set(v_reuseFailAlloc_2672_, 4, v___x_2669_);
v___x_2671_ = v_reuseFailAlloc_2672_;
goto v_reusejp_2670_;
}
v_reusejp_2670_:
{
return v___x_2671_;
}
}
}
}
else
{
lean_object* v_k_2677_; lean_object* v_v_2678_; lean_object* v___x_2680_; uint8_t v_isShared_2681_; uint8_t v_isSharedCheck_2689_; 
v_k_2677_ = lean_ctor_get(v_l_2558_, 1);
v_v_2678_ = lean_ctor_get(v_l_2558_, 2);
v_isSharedCheck_2689_ = !lean_is_exclusive(v_l_2558_);
if (v_isSharedCheck_2689_ == 0)
{
lean_object* v_unused_2690_; lean_object* v_unused_2691_; lean_object* v_unused_2692_; 
v_unused_2690_ = lean_ctor_get(v_l_2558_, 4);
lean_dec(v_unused_2690_);
v_unused_2691_ = lean_ctor_get(v_l_2558_, 3);
lean_dec(v_unused_2691_);
v_unused_2692_ = lean_ctor_get(v_l_2558_, 0);
lean_dec(v_unused_2692_);
v___x_2680_ = v_l_2558_;
v_isShared_2681_ = v_isSharedCheck_2689_;
goto v_resetjp_2679_;
}
else
{
lean_inc(v_v_2678_);
lean_inc(v_k_2677_);
lean_dec(v_l_2558_);
v___x_2680_ = lean_box(0);
v_isShared_2681_ = v_isSharedCheck_2689_;
goto v_resetjp_2679_;
}
v_resetjp_2679_:
{
lean_object* v___x_2682_; lean_object* v___x_2684_; 
v___x_2682_ = lean_unsigned_to_nat(3u);
if (v_isShared_2681_ == 0)
{
lean_ctor_set(v___x_2680_, 3, v_r_2658_);
lean_ctor_set(v___x_2680_, 2, v_v_2557_);
lean_ctor_set(v___x_2680_, 1, v_k_2556_);
lean_ctor_set(v___x_2680_, 0, v___x_2566_);
v___x_2684_ = v___x_2680_;
goto v_reusejp_2683_;
}
else
{
lean_object* v_reuseFailAlloc_2688_; 
v_reuseFailAlloc_2688_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2688_, 0, v___x_2566_);
lean_ctor_set(v_reuseFailAlloc_2688_, 1, v_k_2556_);
lean_ctor_set(v_reuseFailAlloc_2688_, 2, v_v_2557_);
lean_ctor_set(v_reuseFailAlloc_2688_, 3, v_r_2658_);
lean_ctor_set(v_reuseFailAlloc_2688_, 4, v_r_2658_);
v___x_2684_ = v_reuseFailAlloc_2688_;
goto v_reusejp_2683_;
}
v_reusejp_2683_:
{
lean_object* v___x_2686_; 
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 4, v___x_2684_);
lean_ctor_set(v___x_2561_, 3, v_l_2657_);
lean_ctor_set(v___x_2561_, 2, v_v_2678_);
lean_ctor_set(v___x_2561_, 1, v_k_2677_);
lean_ctor_set(v___x_2561_, 0, v___x_2682_);
v___x_2686_ = v___x_2561_;
goto v_reusejp_2685_;
}
else
{
lean_object* v_reuseFailAlloc_2687_; 
v_reuseFailAlloc_2687_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2687_, 0, v___x_2682_);
lean_ctor_set(v_reuseFailAlloc_2687_, 1, v_k_2677_);
lean_ctor_set(v_reuseFailAlloc_2687_, 2, v_v_2678_);
lean_ctor_set(v_reuseFailAlloc_2687_, 3, v_l_2657_);
lean_ctor_set(v_reuseFailAlloc_2687_, 4, v___x_2684_);
v___x_2686_ = v_reuseFailAlloc_2687_;
goto v_reusejp_2685_;
}
v_reusejp_2685_:
{
return v___x_2686_;
}
}
}
}
}
else
{
lean_object* v_r_2693_; 
v_r_2693_ = lean_ctor_get(v_l_2558_, 4);
lean_inc(v_r_2693_);
if (lean_obj_tag(v_r_2693_) == 0)
{
lean_object* v_k_2694_; lean_object* v_v_2695_; lean_object* v___x_2697_; uint8_t v_isShared_2698_; uint8_t v_isSharedCheck_2718_; 
lean_inc(v_l_2657_);
v_k_2694_ = lean_ctor_get(v_l_2558_, 1);
v_v_2695_ = lean_ctor_get(v_l_2558_, 2);
v_isSharedCheck_2718_ = !lean_is_exclusive(v_l_2558_);
if (v_isSharedCheck_2718_ == 0)
{
lean_object* v_unused_2719_; lean_object* v_unused_2720_; lean_object* v_unused_2721_; 
v_unused_2719_ = lean_ctor_get(v_l_2558_, 4);
lean_dec(v_unused_2719_);
v_unused_2720_ = lean_ctor_get(v_l_2558_, 3);
lean_dec(v_unused_2720_);
v_unused_2721_ = lean_ctor_get(v_l_2558_, 0);
lean_dec(v_unused_2721_);
v___x_2697_ = v_l_2558_;
v_isShared_2698_ = v_isSharedCheck_2718_;
goto v_resetjp_2696_;
}
else
{
lean_inc(v_v_2695_);
lean_inc(v_k_2694_);
lean_dec(v_l_2558_);
v___x_2697_ = lean_box(0);
v_isShared_2698_ = v_isSharedCheck_2718_;
goto v_resetjp_2696_;
}
v_resetjp_2696_:
{
lean_object* v_k_2699_; lean_object* v_v_2700_; lean_object* v___x_2702_; uint8_t v_isShared_2703_; uint8_t v_isSharedCheck_2714_; 
v_k_2699_ = lean_ctor_get(v_r_2693_, 1);
v_v_2700_ = lean_ctor_get(v_r_2693_, 2);
v_isSharedCheck_2714_ = !lean_is_exclusive(v_r_2693_);
if (v_isSharedCheck_2714_ == 0)
{
lean_object* v_unused_2715_; lean_object* v_unused_2716_; lean_object* v_unused_2717_; 
v_unused_2715_ = lean_ctor_get(v_r_2693_, 4);
lean_dec(v_unused_2715_);
v_unused_2716_ = lean_ctor_get(v_r_2693_, 3);
lean_dec(v_unused_2716_);
v_unused_2717_ = lean_ctor_get(v_r_2693_, 0);
lean_dec(v_unused_2717_);
v___x_2702_ = v_r_2693_;
v_isShared_2703_ = v_isSharedCheck_2714_;
goto v_resetjp_2701_;
}
else
{
lean_inc(v_v_2700_);
lean_inc(v_k_2699_);
lean_dec(v_r_2693_);
v___x_2702_ = lean_box(0);
v_isShared_2703_ = v_isSharedCheck_2714_;
goto v_resetjp_2701_;
}
v_resetjp_2701_:
{
lean_object* v___x_2704_; lean_object* v___x_2706_; 
v___x_2704_ = lean_unsigned_to_nat(3u);
if (v_isShared_2703_ == 0)
{
lean_ctor_set(v___x_2702_, 4, v_l_2657_);
lean_ctor_set(v___x_2702_, 3, v_l_2657_);
lean_ctor_set(v___x_2702_, 2, v_v_2695_);
lean_ctor_set(v___x_2702_, 1, v_k_2694_);
lean_ctor_set(v___x_2702_, 0, v___x_2566_);
v___x_2706_ = v___x_2702_;
goto v_reusejp_2705_;
}
else
{
lean_object* v_reuseFailAlloc_2713_; 
v_reuseFailAlloc_2713_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2713_, 0, v___x_2566_);
lean_ctor_set(v_reuseFailAlloc_2713_, 1, v_k_2694_);
lean_ctor_set(v_reuseFailAlloc_2713_, 2, v_v_2695_);
lean_ctor_set(v_reuseFailAlloc_2713_, 3, v_l_2657_);
lean_ctor_set(v_reuseFailAlloc_2713_, 4, v_l_2657_);
v___x_2706_ = v_reuseFailAlloc_2713_;
goto v_reusejp_2705_;
}
v_reusejp_2705_:
{
lean_object* v___x_2708_; 
if (v_isShared_2698_ == 0)
{
lean_ctor_set(v___x_2697_, 4, v_l_2657_);
lean_ctor_set(v___x_2697_, 2, v_v_2557_);
lean_ctor_set(v___x_2697_, 1, v_k_2556_);
lean_ctor_set(v___x_2697_, 0, v___x_2566_);
v___x_2708_ = v___x_2697_;
goto v_reusejp_2707_;
}
else
{
lean_object* v_reuseFailAlloc_2712_; 
v_reuseFailAlloc_2712_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2712_, 0, v___x_2566_);
lean_ctor_set(v_reuseFailAlloc_2712_, 1, v_k_2556_);
lean_ctor_set(v_reuseFailAlloc_2712_, 2, v_v_2557_);
lean_ctor_set(v_reuseFailAlloc_2712_, 3, v_l_2657_);
lean_ctor_set(v_reuseFailAlloc_2712_, 4, v_l_2657_);
v___x_2708_ = v_reuseFailAlloc_2712_;
goto v_reusejp_2707_;
}
v_reusejp_2707_:
{
lean_object* v___x_2710_; 
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 4, v___x_2708_);
lean_ctor_set(v___x_2561_, 3, v___x_2706_);
lean_ctor_set(v___x_2561_, 2, v_v_2700_);
lean_ctor_set(v___x_2561_, 1, v_k_2699_);
lean_ctor_set(v___x_2561_, 0, v___x_2704_);
v___x_2710_ = v___x_2561_;
goto v_reusejp_2709_;
}
else
{
lean_object* v_reuseFailAlloc_2711_; 
v_reuseFailAlloc_2711_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2711_, 0, v___x_2704_);
lean_ctor_set(v_reuseFailAlloc_2711_, 1, v_k_2699_);
lean_ctor_set(v_reuseFailAlloc_2711_, 2, v_v_2700_);
lean_ctor_set(v_reuseFailAlloc_2711_, 3, v___x_2706_);
lean_ctor_set(v_reuseFailAlloc_2711_, 4, v___x_2708_);
v___x_2710_ = v_reuseFailAlloc_2711_;
goto v_reusejp_2709_;
}
v_reusejp_2709_:
{
return v___x_2710_;
}
}
}
}
}
}
else
{
lean_object* v___x_2722_; lean_object* v___x_2724_; 
v___x_2722_ = lean_unsigned_to_nat(2u);
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 4, v_r_2693_);
lean_ctor_set(v___x_2561_, 0, v___x_2722_);
v___x_2724_ = v___x_2561_;
goto v_reusejp_2723_;
}
else
{
lean_object* v_reuseFailAlloc_2725_; 
v_reuseFailAlloc_2725_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2725_, 0, v___x_2722_);
lean_ctor_set(v_reuseFailAlloc_2725_, 1, v_k_2556_);
lean_ctor_set(v_reuseFailAlloc_2725_, 2, v_v_2557_);
lean_ctor_set(v_reuseFailAlloc_2725_, 3, v_l_2558_);
lean_ctor_set(v_reuseFailAlloc_2725_, 4, v_r_2693_);
v___x_2724_ = v_reuseFailAlloc_2725_;
goto v_reusejp_2723_;
}
v_reusejp_2723_:
{
return v___x_2724_;
}
}
}
}
else
{
lean_object* v___x_2727_; 
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 4, v_l_2558_);
lean_ctor_set(v___x_2561_, 0, v___x_2566_);
v___x_2727_ = v___x_2561_;
goto v_reusejp_2726_;
}
else
{
lean_object* v_reuseFailAlloc_2728_; 
v_reuseFailAlloc_2728_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2728_, 0, v___x_2566_);
lean_ctor_set(v_reuseFailAlloc_2728_, 1, v_k_2556_);
lean_ctor_set(v_reuseFailAlloc_2728_, 2, v_v_2557_);
lean_ctor_set(v_reuseFailAlloc_2728_, 3, v_l_2558_);
lean_ctor_set(v_reuseFailAlloc_2728_, 4, v_l_2558_);
v___x_2727_ = v_reuseFailAlloc_2728_;
goto v_reusejp_2726_;
}
v_reusejp_2726_:
{
return v___x_2727_;
}
}
}
}
else
{
lean_del_object(v___x_2561_);
lean_dec(v_v_2557_);
lean_dec(v_k_2556_);
if (lean_obj_tag(v_l_2558_) == 0)
{
if (lean_obj_tag(v_r_2559_) == 0)
{
lean_object* v_size_2729_; lean_object* v_k_2730_; lean_object* v_v_2731_; lean_object* v_l_2732_; lean_object* v_r_2733_; lean_object* v_size_2734_; lean_object* v_k_2735_; lean_object* v_v_2736_; lean_object* v_l_2737_; lean_object* v_r_2738_; lean_object* v___x_2739_; uint8_t v___x_2740_; 
v_size_2729_ = lean_ctor_get(v_l_2558_, 0);
v_k_2730_ = lean_ctor_get(v_l_2558_, 1);
v_v_2731_ = lean_ctor_get(v_l_2558_, 2);
v_l_2732_ = lean_ctor_get(v_l_2558_, 3);
v_r_2733_ = lean_ctor_get(v_l_2558_, 4);
lean_inc(v_r_2733_);
v_size_2734_ = lean_ctor_get(v_r_2559_, 0);
v_k_2735_ = lean_ctor_get(v_r_2559_, 1);
v_v_2736_ = lean_ctor_get(v_r_2559_, 2);
v_l_2737_ = lean_ctor_get(v_r_2559_, 3);
lean_inc(v_l_2737_);
v_r_2738_ = lean_ctor_get(v_r_2559_, 4);
v___x_2739_ = lean_unsigned_to_nat(1u);
v___x_2740_ = lean_nat_dec_lt(v_size_2729_, v_size_2734_);
if (v___x_2740_ == 0)
{
lean_object* v___x_2742_; uint8_t v_isShared_2743_; uint8_t v_isSharedCheck_2876_; 
lean_inc(v_l_2732_);
lean_inc(v_v_2731_);
lean_inc(v_k_2730_);
v_isSharedCheck_2876_ = !lean_is_exclusive(v_l_2558_);
if (v_isSharedCheck_2876_ == 0)
{
lean_object* v_unused_2877_; lean_object* v_unused_2878_; lean_object* v_unused_2879_; lean_object* v_unused_2880_; lean_object* v_unused_2881_; 
v_unused_2877_ = lean_ctor_get(v_l_2558_, 4);
lean_dec(v_unused_2877_);
v_unused_2878_ = lean_ctor_get(v_l_2558_, 3);
lean_dec(v_unused_2878_);
v_unused_2879_ = lean_ctor_get(v_l_2558_, 2);
lean_dec(v_unused_2879_);
v_unused_2880_ = lean_ctor_get(v_l_2558_, 1);
lean_dec(v_unused_2880_);
v_unused_2881_ = lean_ctor_get(v_l_2558_, 0);
lean_dec(v_unused_2881_);
v___x_2742_ = v_l_2558_;
v_isShared_2743_ = v_isSharedCheck_2876_;
goto v_resetjp_2741_;
}
else
{
lean_dec(v_l_2558_);
v___x_2742_ = lean_box(0);
v_isShared_2743_ = v_isSharedCheck_2876_;
goto v_resetjp_2741_;
}
v_resetjp_2741_:
{
lean_object* v___x_2744_; lean_object* v_tree_2745_; 
v___x_2744_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_2730_, v_v_2731_, v_l_2732_, v_r_2733_);
v_tree_2745_ = lean_ctor_get(v___x_2744_, 2);
if (lean_obj_tag(v_tree_2745_) == 0)
{
lean_object* v_k_2746_; lean_object* v_v_2747_; lean_object* v_size_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; uint8_t v___x_2751_; 
lean_inc_ref(v_tree_2745_);
v_k_2746_ = lean_ctor_get(v___x_2744_, 0);
lean_inc(v_k_2746_);
v_v_2747_ = lean_ctor_get(v___x_2744_, 1);
lean_inc(v_v_2747_);
lean_dec_ref(v___x_2744_);
v_size_2748_ = lean_ctor_get(v_tree_2745_, 0);
v___x_2749_ = lean_unsigned_to_nat(3u);
v___x_2750_ = lean_nat_mul(v___x_2749_, v_size_2748_);
v___x_2751_ = lean_nat_dec_lt(v___x_2750_, v_size_2734_);
lean_dec(v___x_2750_);
if (v___x_2751_ == 0)
{
lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v___x_2755_; 
lean_dec(v_l_2737_);
v___x_2752_ = lean_nat_add(v___x_2739_, v_size_2748_);
v___x_2753_ = lean_nat_add(v___x_2752_, v_size_2734_);
lean_dec(v___x_2752_);
if (v_isShared_2743_ == 0)
{
lean_ctor_set(v___x_2742_, 4, v_r_2559_);
lean_ctor_set(v___x_2742_, 3, v_tree_2745_);
lean_ctor_set(v___x_2742_, 2, v_v_2747_);
lean_ctor_set(v___x_2742_, 1, v_k_2746_);
lean_ctor_set(v___x_2742_, 0, v___x_2753_);
v___x_2755_ = v___x_2742_;
goto v_reusejp_2754_;
}
else
{
lean_object* v_reuseFailAlloc_2756_; 
v_reuseFailAlloc_2756_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2756_, 0, v___x_2753_);
lean_ctor_set(v_reuseFailAlloc_2756_, 1, v_k_2746_);
lean_ctor_set(v_reuseFailAlloc_2756_, 2, v_v_2747_);
lean_ctor_set(v_reuseFailAlloc_2756_, 3, v_tree_2745_);
lean_ctor_set(v_reuseFailAlloc_2756_, 4, v_r_2559_);
v___x_2755_ = v_reuseFailAlloc_2756_;
goto v_reusejp_2754_;
}
v_reusejp_2754_:
{
return v___x_2755_;
}
}
else
{
lean_object* v___x_2758_; uint8_t v_isShared_2759_; uint8_t v_isSharedCheck_2811_; 
lean_inc(v_r_2738_);
lean_inc(v_v_2736_);
lean_inc(v_k_2735_);
lean_inc(v_size_2734_);
v_isSharedCheck_2811_ = !lean_is_exclusive(v_r_2559_);
if (v_isSharedCheck_2811_ == 0)
{
lean_object* v_unused_2812_; lean_object* v_unused_2813_; lean_object* v_unused_2814_; lean_object* v_unused_2815_; lean_object* v_unused_2816_; 
v_unused_2812_ = lean_ctor_get(v_r_2559_, 4);
lean_dec(v_unused_2812_);
v_unused_2813_ = lean_ctor_get(v_r_2559_, 3);
lean_dec(v_unused_2813_);
v_unused_2814_ = lean_ctor_get(v_r_2559_, 2);
lean_dec(v_unused_2814_);
v_unused_2815_ = lean_ctor_get(v_r_2559_, 1);
lean_dec(v_unused_2815_);
v_unused_2816_ = lean_ctor_get(v_r_2559_, 0);
lean_dec(v_unused_2816_);
v___x_2758_ = v_r_2559_;
v_isShared_2759_ = v_isSharedCheck_2811_;
goto v_resetjp_2757_;
}
else
{
lean_dec(v_r_2559_);
v___x_2758_ = lean_box(0);
v_isShared_2759_ = v_isSharedCheck_2811_;
goto v_resetjp_2757_;
}
v_resetjp_2757_:
{
lean_object* v_size_2760_; lean_object* v_k_2761_; lean_object* v_v_2762_; lean_object* v_l_2763_; lean_object* v_r_2764_; lean_object* v_size_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; uint8_t v___x_2768_; 
v_size_2760_ = lean_ctor_get(v_l_2737_, 0);
v_k_2761_ = lean_ctor_get(v_l_2737_, 1);
v_v_2762_ = lean_ctor_get(v_l_2737_, 2);
v_l_2763_ = lean_ctor_get(v_l_2737_, 3);
v_r_2764_ = lean_ctor_get(v_l_2737_, 4);
v_size_2765_ = lean_ctor_get(v_r_2738_, 0);
v___x_2766_ = lean_unsigned_to_nat(2u);
v___x_2767_ = lean_nat_mul(v___x_2766_, v_size_2765_);
v___x_2768_ = lean_nat_dec_lt(v_size_2760_, v___x_2767_);
lean_dec(v___x_2767_);
if (v___x_2768_ == 0)
{
lean_object* v___x_2770_; uint8_t v_isShared_2771_; uint8_t v_isSharedCheck_2796_; 
lean_inc(v_r_2764_);
lean_inc(v_l_2763_);
lean_inc(v_v_2762_);
lean_inc(v_k_2761_);
v_isSharedCheck_2796_ = !lean_is_exclusive(v_l_2737_);
if (v_isSharedCheck_2796_ == 0)
{
lean_object* v_unused_2797_; lean_object* v_unused_2798_; lean_object* v_unused_2799_; lean_object* v_unused_2800_; lean_object* v_unused_2801_; 
v_unused_2797_ = lean_ctor_get(v_l_2737_, 4);
lean_dec(v_unused_2797_);
v_unused_2798_ = lean_ctor_get(v_l_2737_, 3);
lean_dec(v_unused_2798_);
v_unused_2799_ = lean_ctor_get(v_l_2737_, 2);
lean_dec(v_unused_2799_);
v_unused_2800_ = lean_ctor_get(v_l_2737_, 1);
lean_dec(v_unused_2800_);
v_unused_2801_ = lean_ctor_get(v_l_2737_, 0);
lean_dec(v_unused_2801_);
v___x_2770_ = v_l_2737_;
v_isShared_2771_ = v_isSharedCheck_2796_;
goto v_resetjp_2769_;
}
else
{
lean_dec(v_l_2737_);
v___x_2770_ = lean_box(0);
v_isShared_2771_ = v_isSharedCheck_2796_;
goto v_resetjp_2769_;
}
v_resetjp_2769_:
{
lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___y_2775_; lean_object* v___y_2776_; lean_object* v___y_2777_; lean_object* v___y_2786_; 
v___x_2772_ = lean_nat_add(v___x_2739_, v_size_2748_);
v___x_2773_ = lean_nat_add(v___x_2772_, v_size_2734_);
lean_dec(v_size_2734_);
if (lean_obj_tag(v_l_2763_) == 0)
{
lean_object* v_size_2794_; 
v_size_2794_ = lean_ctor_get(v_l_2763_, 0);
lean_inc(v_size_2794_);
v___y_2786_ = v_size_2794_;
goto v___jp_2785_;
}
else
{
lean_object* v___x_2795_; 
v___x_2795_ = lean_unsigned_to_nat(0u);
v___y_2786_ = v___x_2795_;
goto v___jp_2785_;
}
v___jp_2774_:
{
lean_object* v___x_2778_; lean_object* v___x_2780_; 
v___x_2778_ = lean_nat_add(v___y_2776_, v___y_2777_);
lean_dec(v___y_2777_);
lean_dec(v___y_2776_);
if (v_isShared_2771_ == 0)
{
lean_ctor_set(v___x_2770_, 4, v_r_2738_);
lean_ctor_set(v___x_2770_, 3, v_r_2764_);
lean_ctor_set(v___x_2770_, 2, v_v_2736_);
lean_ctor_set(v___x_2770_, 1, v_k_2735_);
lean_ctor_set(v___x_2770_, 0, v___x_2778_);
v___x_2780_ = v___x_2770_;
goto v_reusejp_2779_;
}
else
{
lean_object* v_reuseFailAlloc_2784_; 
v_reuseFailAlloc_2784_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2784_, 0, v___x_2778_);
lean_ctor_set(v_reuseFailAlloc_2784_, 1, v_k_2735_);
lean_ctor_set(v_reuseFailAlloc_2784_, 2, v_v_2736_);
lean_ctor_set(v_reuseFailAlloc_2784_, 3, v_r_2764_);
lean_ctor_set(v_reuseFailAlloc_2784_, 4, v_r_2738_);
v___x_2780_ = v_reuseFailAlloc_2784_;
goto v_reusejp_2779_;
}
v_reusejp_2779_:
{
lean_object* v___x_2782_; 
if (v_isShared_2759_ == 0)
{
lean_ctor_set(v___x_2758_, 4, v___x_2780_);
lean_ctor_set(v___x_2758_, 3, v___y_2775_);
lean_ctor_set(v___x_2758_, 2, v_v_2762_);
lean_ctor_set(v___x_2758_, 1, v_k_2761_);
lean_ctor_set(v___x_2758_, 0, v___x_2773_);
v___x_2782_ = v___x_2758_;
goto v_reusejp_2781_;
}
else
{
lean_object* v_reuseFailAlloc_2783_; 
v_reuseFailAlloc_2783_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2783_, 0, v___x_2773_);
lean_ctor_set(v_reuseFailAlloc_2783_, 1, v_k_2761_);
lean_ctor_set(v_reuseFailAlloc_2783_, 2, v_v_2762_);
lean_ctor_set(v_reuseFailAlloc_2783_, 3, v___y_2775_);
lean_ctor_set(v_reuseFailAlloc_2783_, 4, v___x_2780_);
v___x_2782_ = v_reuseFailAlloc_2783_;
goto v_reusejp_2781_;
}
v_reusejp_2781_:
{
return v___x_2782_;
}
}
}
v___jp_2785_:
{
lean_object* v___x_2787_; lean_object* v___x_2789_; 
v___x_2787_ = lean_nat_add(v___x_2772_, v___y_2786_);
lean_dec(v___y_2786_);
lean_dec(v___x_2772_);
if (v_isShared_2743_ == 0)
{
lean_ctor_set(v___x_2742_, 4, v_l_2763_);
lean_ctor_set(v___x_2742_, 3, v_tree_2745_);
lean_ctor_set(v___x_2742_, 2, v_v_2747_);
lean_ctor_set(v___x_2742_, 1, v_k_2746_);
lean_ctor_set(v___x_2742_, 0, v___x_2787_);
v___x_2789_ = v___x_2742_;
goto v_reusejp_2788_;
}
else
{
lean_object* v_reuseFailAlloc_2793_; 
v_reuseFailAlloc_2793_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2793_, 0, v___x_2787_);
lean_ctor_set(v_reuseFailAlloc_2793_, 1, v_k_2746_);
lean_ctor_set(v_reuseFailAlloc_2793_, 2, v_v_2747_);
lean_ctor_set(v_reuseFailAlloc_2793_, 3, v_tree_2745_);
lean_ctor_set(v_reuseFailAlloc_2793_, 4, v_l_2763_);
v___x_2789_ = v_reuseFailAlloc_2793_;
goto v_reusejp_2788_;
}
v_reusejp_2788_:
{
lean_object* v___x_2790_; 
v___x_2790_ = lean_nat_add(v___x_2739_, v_size_2765_);
if (lean_obj_tag(v_r_2764_) == 0)
{
lean_object* v_size_2791_; 
v_size_2791_ = lean_ctor_get(v_r_2764_, 0);
lean_inc(v_size_2791_);
v___y_2775_ = v___x_2789_;
v___y_2776_ = v___x_2790_;
v___y_2777_ = v_size_2791_;
goto v___jp_2774_;
}
else
{
lean_object* v___x_2792_; 
v___x_2792_ = lean_unsigned_to_nat(0u);
v___y_2775_ = v___x_2789_;
v___y_2776_ = v___x_2790_;
v___y_2777_ = v___x_2792_;
goto v___jp_2774_;
}
}
}
}
}
else
{
lean_object* v___x_2802_; lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2806_; 
v___x_2802_ = lean_nat_add(v___x_2739_, v_size_2748_);
v___x_2803_ = lean_nat_add(v___x_2802_, v_size_2734_);
lean_dec(v_size_2734_);
v___x_2804_ = lean_nat_add(v___x_2802_, v_size_2760_);
lean_dec(v___x_2802_);
if (v_isShared_2759_ == 0)
{
lean_ctor_set(v___x_2758_, 4, v_l_2737_);
lean_ctor_set(v___x_2758_, 3, v_tree_2745_);
lean_ctor_set(v___x_2758_, 2, v_v_2747_);
lean_ctor_set(v___x_2758_, 1, v_k_2746_);
lean_ctor_set(v___x_2758_, 0, v___x_2804_);
v___x_2806_ = v___x_2758_;
goto v_reusejp_2805_;
}
else
{
lean_object* v_reuseFailAlloc_2810_; 
v_reuseFailAlloc_2810_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2810_, 0, v___x_2804_);
lean_ctor_set(v_reuseFailAlloc_2810_, 1, v_k_2746_);
lean_ctor_set(v_reuseFailAlloc_2810_, 2, v_v_2747_);
lean_ctor_set(v_reuseFailAlloc_2810_, 3, v_tree_2745_);
lean_ctor_set(v_reuseFailAlloc_2810_, 4, v_l_2737_);
v___x_2806_ = v_reuseFailAlloc_2810_;
goto v_reusejp_2805_;
}
v_reusejp_2805_:
{
lean_object* v___x_2808_; 
if (v_isShared_2743_ == 0)
{
lean_ctor_set(v___x_2742_, 4, v_r_2738_);
lean_ctor_set(v___x_2742_, 3, v___x_2806_);
lean_ctor_set(v___x_2742_, 2, v_v_2736_);
lean_ctor_set(v___x_2742_, 1, v_k_2735_);
lean_ctor_set(v___x_2742_, 0, v___x_2803_);
v___x_2808_ = v___x_2742_;
goto v_reusejp_2807_;
}
else
{
lean_object* v_reuseFailAlloc_2809_; 
v_reuseFailAlloc_2809_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2809_, 0, v___x_2803_);
lean_ctor_set(v_reuseFailAlloc_2809_, 1, v_k_2735_);
lean_ctor_set(v_reuseFailAlloc_2809_, 2, v_v_2736_);
lean_ctor_set(v_reuseFailAlloc_2809_, 3, v___x_2806_);
lean_ctor_set(v_reuseFailAlloc_2809_, 4, v_r_2738_);
v___x_2808_ = v_reuseFailAlloc_2809_;
goto v_reusejp_2807_;
}
v_reusejp_2807_:
{
return v___x_2808_;
}
}
}
}
}
}
else
{
lean_object* v___x_2818_; uint8_t v_isShared_2819_; uint8_t v_isSharedCheck_2870_; 
lean_inc(v_r_2738_);
lean_inc(v_v_2736_);
lean_inc(v_k_2735_);
lean_inc(v_size_2734_);
v_isSharedCheck_2870_ = !lean_is_exclusive(v_r_2559_);
if (v_isSharedCheck_2870_ == 0)
{
lean_object* v_unused_2871_; lean_object* v_unused_2872_; lean_object* v_unused_2873_; lean_object* v_unused_2874_; lean_object* v_unused_2875_; 
v_unused_2871_ = lean_ctor_get(v_r_2559_, 4);
lean_dec(v_unused_2871_);
v_unused_2872_ = lean_ctor_get(v_r_2559_, 3);
lean_dec(v_unused_2872_);
v_unused_2873_ = lean_ctor_get(v_r_2559_, 2);
lean_dec(v_unused_2873_);
v_unused_2874_ = lean_ctor_get(v_r_2559_, 1);
lean_dec(v_unused_2874_);
v_unused_2875_ = lean_ctor_get(v_r_2559_, 0);
lean_dec(v_unused_2875_);
v___x_2818_ = v_r_2559_;
v_isShared_2819_ = v_isSharedCheck_2870_;
goto v_resetjp_2817_;
}
else
{
lean_dec(v_r_2559_);
v___x_2818_ = lean_box(0);
v_isShared_2819_ = v_isSharedCheck_2870_;
goto v_resetjp_2817_;
}
v_resetjp_2817_:
{
if (lean_obj_tag(v_l_2737_) == 0)
{
if (lean_obj_tag(v_r_2738_) == 0)
{
lean_object* v_k_2820_; lean_object* v_v_2821_; lean_object* v_size_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2826_; 
lean_inc(v_tree_2745_);
v_k_2820_ = lean_ctor_get(v___x_2744_, 0);
lean_inc(v_k_2820_);
v_v_2821_ = lean_ctor_get(v___x_2744_, 1);
lean_inc(v_v_2821_);
lean_dec_ref(v___x_2744_);
v_size_2822_ = lean_ctor_get(v_l_2737_, 0);
v___x_2823_ = lean_nat_add(v___x_2739_, v_size_2734_);
lean_dec(v_size_2734_);
v___x_2824_ = lean_nat_add(v___x_2739_, v_size_2822_);
if (v_isShared_2819_ == 0)
{
lean_ctor_set(v___x_2818_, 4, v_l_2737_);
lean_ctor_set(v___x_2818_, 3, v_tree_2745_);
lean_ctor_set(v___x_2818_, 2, v_v_2821_);
lean_ctor_set(v___x_2818_, 1, v_k_2820_);
lean_ctor_set(v___x_2818_, 0, v___x_2824_);
v___x_2826_ = v___x_2818_;
goto v_reusejp_2825_;
}
else
{
lean_object* v_reuseFailAlloc_2830_; 
v_reuseFailAlloc_2830_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2830_, 0, v___x_2824_);
lean_ctor_set(v_reuseFailAlloc_2830_, 1, v_k_2820_);
lean_ctor_set(v_reuseFailAlloc_2830_, 2, v_v_2821_);
lean_ctor_set(v_reuseFailAlloc_2830_, 3, v_tree_2745_);
lean_ctor_set(v_reuseFailAlloc_2830_, 4, v_l_2737_);
v___x_2826_ = v_reuseFailAlloc_2830_;
goto v_reusejp_2825_;
}
v_reusejp_2825_:
{
lean_object* v___x_2828_; 
if (v_isShared_2743_ == 0)
{
lean_ctor_set(v___x_2742_, 4, v_r_2738_);
lean_ctor_set(v___x_2742_, 3, v___x_2826_);
lean_ctor_set(v___x_2742_, 2, v_v_2736_);
lean_ctor_set(v___x_2742_, 1, v_k_2735_);
lean_ctor_set(v___x_2742_, 0, v___x_2823_);
v___x_2828_ = v___x_2742_;
goto v_reusejp_2827_;
}
else
{
lean_object* v_reuseFailAlloc_2829_; 
v_reuseFailAlloc_2829_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2829_, 0, v___x_2823_);
lean_ctor_set(v_reuseFailAlloc_2829_, 1, v_k_2735_);
lean_ctor_set(v_reuseFailAlloc_2829_, 2, v_v_2736_);
lean_ctor_set(v_reuseFailAlloc_2829_, 3, v___x_2826_);
lean_ctor_set(v_reuseFailAlloc_2829_, 4, v_r_2738_);
v___x_2828_ = v_reuseFailAlloc_2829_;
goto v_reusejp_2827_;
}
v_reusejp_2827_:
{
return v___x_2828_;
}
}
}
else
{
lean_object* v_k_2831_; lean_object* v_v_2832_; lean_object* v_k_2833_; lean_object* v_v_2834_; lean_object* v___x_2836_; uint8_t v_isShared_2837_; uint8_t v_isSharedCheck_2848_; 
lean_dec(v_size_2734_);
v_k_2831_ = lean_ctor_get(v___x_2744_, 0);
lean_inc(v_k_2831_);
v_v_2832_ = lean_ctor_get(v___x_2744_, 1);
lean_inc(v_v_2832_);
lean_dec_ref(v___x_2744_);
v_k_2833_ = lean_ctor_get(v_l_2737_, 1);
v_v_2834_ = lean_ctor_get(v_l_2737_, 2);
v_isSharedCheck_2848_ = !lean_is_exclusive(v_l_2737_);
if (v_isSharedCheck_2848_ == 0)
{
lean_object* v_unused_2849_; lean_object* v_unused_2850_; lean_object* v_unused_2851_; 
v_unused_2849_ = lean_ctor_get(v_l_2737_, 4);
lean_dec(v_unused_2849_);
v_unused_2850_ = lean_ctor_get(v_l_2737_, 3);
lean_dec(v_unused_2850_);
v_unused_2851_ = lean_ctor_get(v_l_2737_, 0);
lean_dec(v_unused_2851_);
v___x_2836_ = v_l_2737_;
v_isShared_2837_ = v_isSharedCheck_2848_;
goto v_resetjp_2835_;
}
else
{
lean_inc(v_v_2834_);
lean_inc(v_k_2833_);
lean_dec(v_l_2737_);
v___x_2836_ = lean_box(0);
v_isShared_2837_ = v_isSharedCheck_2848_;
goto v_resetjp_2835_;
}
v_resetjp_2835_:
{
lean_object* v___x_2838_; lean_object* v___x_2840_; 
v___x_2838_ = lean_unsigned_to_nat(3u);
if (v_isShared_2837_ == 0)
{
lean_ctor_set(v___x_2836_, 4, v_r_2738_);
lean_ctor_set(v___x_2836_, 3, v_r_2738_);
lean_ctor_set(v___x_2836_, 2, v_v_2832_);
lean_ctor_set(v___x_2836_, 1, v_k_2831_);
lean_ctor_set(v___x_2836_, 0, v___x_2739_);
v___x_2840_ = v___x_2836_;
goto v_reusejp_2839_;
}
else
{
lean_object* v_reuseFailAlloc_2847_; 
v_reuseFailAlloc_2847_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2847_, 0, v___x_2739_);
lean_ctor_set(v_reuseFailAlloc_2847_, 1, v_k_2831_);
lean_ctor_set(v_reuseFailAlloc_2847_, 2, v_v_2832_);
lean_ctor_set(v_reuseFailAlloc_2847_, 3, v_r_2738_);
lean_ctor_set(v_reuseFailAlloc_2847_, 4, v_r_2738_);
v___x_2840_ = v_reuseFailAlloc_2847_;
goto v_reusejp_2839_;
}
v_reusejp_2839_:
{
lean_object* v___x_2842_; 
if (v_isShared_2819_ == 0)
{
lean_ctor_set(v___x_2818_, 3, v_r_2738_);
lean_ctor_set(v___x_2818_, 0, v___x_2739_);
v___x_2842_ = v___x_2818_;
goto v_reusejp_2841_;
}
else
{
lean_object* v_reuseFailAlloc_2846_; 
v_reuseFailAlloc_2846_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2846_, 0, v___x_2739_);
lean_ctor_set(v_reuseFailAlloc_2846_, 1, v_k_2735_);
lean_ctor_set(v_reuseFailAlloc_2846_, 2, v_v_2736_);
lean_ctor_set(v_reuseFailAlloc_2846_, 3, v_r_2738_);
lean_ctor_set(v_reuseFailAlloc_2846_, 4, v_r_2738_);
v___x_2842_ = v_reuseFailAlloc_2846_;
goto v_reusejp_2841_;
}
v_reusejp_2841_:
{
lean_object* v___x_2844_; 
if (v_isShared_2743_ == 0)
{
lean_ctor_set(v___x_2742_, 4, v___x_2842_);
lean_ctor_set(v___x_2742_, 3, v___x_2840_);
lean_ctor_set(v___x_2742_, 2, v_v_2834_);
lean_ctor_set(v___x_2742_, 1, v_k_2833_);
lean_ctor_set(v___x_2742_, 0, v___x_2838_);
v___x_2844_ = v___x_2742_;
goto v_reusejp_2843_;
}
else
{
lean_object* v_reuseFailAlloc_2845_; 
v_reuseFailAlloc_2845_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2845_, 0, v___x_2838_);
lean_ctor_set(v_reuseFailAlloc_2845_, 1, v_k_2833_);
lean_ctor_set(v_reuseFailAlloc_2845_, 2, v_v_2834_);
lean_ctor_set(v_reuseFailAlloc_2845_, 3, v___x_2840_);
lean_ctor_set(v_reuseFailAlloc_2845_, 4, v___x_2842_);
v___x_2844_ = v_reuseFailAlloc_2845_;
goto v_reusejp_2843_;
}
v_reusejp_2843_:
{
return v___x_2844_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2738_) == 0)
{
lean_object* v_k_2852_; lean_object* v_v_2853_; lean_object* v___x_2854_; lean_object* v___x_2856_; 
lean_dec(v_size_2734_);
v_k_2852_ = lean_ctor_get(v___x_2744_, 0);
lean_inc(v_k_2852_);
v_v_2853_ = lean_ctor_get(v___x_2744_, 1);
lean_inc(v_v_2853_);
lean_dec_ref(v___x_2744_);
v___x_2854_ = lean_unsigned_to_nat(3u);
if (v_isShared_2819_ == 0)
{
lean_ctor_set(v___x_2818_, 4, v_l_2737_);
lean_ctor_set(v___x_2818_, 2, v_v_2853_);
lean_ctor_set(v___x_2818_, 1, v_k_2852_);
lean_ctor_set(v___x_2818_, 0, v___x_2739_);
v___x_2856_ = v___x_2818_;
goto v_reusejp_2855_;
}
else
{
lean_object* v_reuseFailAlloc_2860_; 
v_reuseFailAlloc_2860_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2860_, 0, v___x_2739_);
lean_ctor_set(v_reuseFailAlloc_2860_, 1, v_k_2852_);
lean_ctor_set(v_reuseFailAlloc_2860_, 2, v_v_2853_);
lean_ctor_set(v_reuseFailAlloc_2860_, 3, v_l_2737_);
lean_ctor_set(v_reuseFailAlloc_2860_, 4, v_l_2737_);
v___x_2856_ = v_reuseFailAlloc_2860_;
goto v_reusejp_2855_;
}
v_reusejp_2855_:
{
lean_object* v___x_2858_; 
if (v_isShared_2743_ == 0)
{
lean_ctor_set(v___x_2742_, 4, v_r_2738_);
lean_ctor_set(v___x_2742_, 3, v___x_2856_);
lean_ctor_set(v___x_2742_, 2, v_v_2736_);
lean_ctor_set(v___x_2742_, 1, v_k_2735_);
lean_ctor_set(v___x_2742_, 0, v___x_2854_);
v___x_2858_ = v___x_2742_;
goto v_reusejp_2857_;
}
else
{
lean_object* v_reuseFailAlloc_2859_; 
v_reuseFailAlloc_2859_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2859_, 0, v___x_2854_);
lean_ctor_set(v_reuseFailAlloc_2859_, 1, v_k_2735_);
lean_ctor_set(v_reuseFailAlloc_2859_, 2, v_v_2736_);
lean_ctor_set(v_reuseFailAlloc_2859_, 3, v___x_2856_);
lean_ctor_set(v_reuseFailAlloc_2859_, 4, v_r_2738_);
v___x_2858_ = v_reuseFailAlloc_2859_;
goto v_reusejp_2857_;
}
v_reusejp_2857_:
{
return v___x_2858_;
}
}
}
else
{
lean_object* v_k_2861_; lean_object* v_v_2862_; lean_object* v___x_2864_; 
v_k_2861_ = lean_ctor_get(v___x_2744_, 0);
lean_inc(v_k_2861_);
v_v_2862_ = lean_ctor_get(v___x_2744_, 1);
lean_inc(v_v_2862_);
lean_dec_ref(v___x_2744_);
if (v_isShared_2819_ == 0)
{
lean_ctor_set(v___x_2818_, 3, v_r_2738_);
v___x_2864_ = v___x_2818_;
goto v_reusejp_2863_;
}
else
{
lean_object* v_reuseFailAlloc_2869_; 
v_reuseFailAlloc_2869_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2869_, 0, v_size_2734_);
lean_ctor_set(v_reuseFailAlloc_2869_, 1, v_k_2735_);
lean_ctor_set(v_reuseFailAlloc_2869_, 2, v_v_2736_);
lean_ctor_set(v_reuseFailAlloc_2869_, 3, v_r_2738_);
lean_ctor_set(v_reuseFailAlloc_2869_, 4, v_r_2738_);
v___x_2864_ = v_reuseFailAlloc_2869_;
goto v_reusejp_2863_;
}
v_reusejp_2863_:
{
lean_object* v___x_2865_; lean_object* v___x_2867_; 
v___x_2865_ = lean_unsigned_to_nat(2u);
if (v_isShared_2743_ == 0)
{
lean_ctor_set(v___x_2742_, 4, v___x_2864_);
lean_ctor_set(v___x_2742_, 3, v_r_2738_);
lean_ctor_set(v___x_2742_, 2, v_v_2862_);
lean_ctor_set(v___x_2742_, 1, v_k_2861_);
lean_ctor_set(v___x_2742_, 0, v___x_2865_);
v___x_2867_ = v___x_2742_;
goto v_reusejp_2866_;
}
else
{
lean_object* v_reuseFailAlloc_2868_; 
v_reuseFailAlloc_2868_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2868_, 0, v___x_2865_);
lean_ctor_set(v_reuseFailAlloc_2868_, 1, v_k_2861_);
lean_ctor_set(v_reuseFailAlloc_2868_, 2, v_v_2862_);
lean_ctor_set(v_reuseFailAlloc_2868_, 3, v_r_2738_);
lean_ctor_set(v_reuseFailAlloc_2868_, 4, v___x_2864_);
v___x_2867_ = v_reuseFailAlloc_2868_;
goto v_reusejp_2866_;
}
v_reusejp_2866_:
{
return v___x_2867_;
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
lean_object* v___x_2883_; uint8_t v_isShared_2884_; uint8_t v_isSharedCheck_3034_; 
lean_inc(v_r_2738_);
lean_inc(v_v_2736_);
lean_inc(v_k_2735_);
v_isSharedCheck_3034_ = !lean_is_exclusive(v_r_2559_);
if (v_isSharedCheck_3034_ == 0)
{
lean_object* v_unused_3035_; lean_object* v_unused_3036_; lean_object* v_unused_3037_; lean_object* v_unused_3038_; lean_object* v_unused_3039_; 
v_unused_3035_ = lean_ctor_get(v_r_2559_, 4);
lean_dec(v_unused_3035_);
v_unused_3036_ = lean_ctor_get(v_r_2559_, 3);
lean_dec(v_unused_3036_);
v_unused_3037_ = lean_ctor_get(v_r_2559_, 2);
lean_dec(v_unused_3037_);
v_unused_3038_ = lean_ctor_get(v_r_2559_, 1);
lean_dec(v_unused_3038_);
v_unused_3039_ = lean_ctor_get(v_r_2559_, 0);
lean_dec(v_unused_3039_);
v___x_2883_ = v_r_2559_;
v_isShared_2884_ = v_isSharedCheck_3034_;
goto v_resetjp_2882_;
}
else
{
lean_dec(v_r_2559_);
v___x_2883_ = lean_box(0);
v_isShared_2884_ = v_isSharedCheck_3034_;
goto v_resetjp_2882_;
}
v_resetjp_2882_:
{
lean_object* v___x_2885_; lean_object* v_tree_2886_; 
v___x_2885_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_2735_, v_v_2736_, v_l_2737_, v_r_2738_);
v_tree_2886_ = lean_ctor_get(v___x_2885_, 2);
lean_inc(v_tree_2886_);
if (lean_obj_tag(v_tree_2886_) == 0)
{
lean_object* v_k_2887_; lean_object* v_v_2888_; lean_object* v_size_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; uint8_t v___x_2892_; 
v_k_2887_ = lean_ctor_get(v___x_2885_, 0);
lean_inc(v_k_2887_);
v_v_2888_ = lean_ctor_get(v___x_2885_, 1);
lean_inc(v_v_2888_);
lean_dec_ref(v___x_2885_);
v_size_2889_ = lean_ctor_get(v_tree_2886_, 0);
v___x_2890_ = lean_unsigned_to_nat(3u);
v___x_2891_ = lean_nat_mul(v___x_2890_, v_size_2889_);
v___x_2892_ = lean_nat_dec_lt(v___x_2891_, v_size_2729_);
lean_dec(v___x_2891_);
if (v___x_2892_ == 0)
{
lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2896_; 
lean_dec(v_r_2733_);
v___x_2893_ = lean_nat_add(v___x_2739_, v_size_2729_);
v___x_2894_ = lean_nat_add(v___x_2893_, v_size_2889_);
lean_dec(v___x_2893_);
if (v_isShared_2884_ == 0)
{
lean_ctor_set(v___x_2883_, 4, v_tree_2886_);
lean_ctor_set(v___x_2883_, 3, v_l_2558_);
lean_ctor_set(v___x_2883_, 2, v_v_2888_);
lean_ctor_set(v___x_2883_, 1, v_k_2887_);
lean_ctor_set(v___x_2883_, 0, v___x_2894_);
v___x_2896_ = v___x_2883_;
goto v_reusejp_2895_;
}
else
{
lean_object* v_reuseFailAlloc_2897_; 
v_reuseFailAlloc_2897_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2897_, 0, v___x_2894_);
lean_ctor_set(v_reuseFailAlloc_2897_, 1, v_k_2887_);
lean_ctor_set(v_reuseFailAlloc_2897_, 2, v_v_2888_);
lean_ctor_set(v_reuseFailAlloc_2897_, 3, v_l_2558_);
lean_ctor_set(v_reuseFailAlloc_2897_, 4, v_tree_2886_);
v___x_2896_ = v_reuseFailAlloc_2897_;
goto v_reusejp_2895_;
}
v_reusejp_2895_:
{
return v___x_2896_;
}
}
else
{
lean_object* v___x_2899_; uint8_t v_isShared_2900_; uint8_t v_isSharedCheck_2963_; 
lean_inc(v_l_2732_);
lean_inc(v_v_2731_);
lean_inc(v_k_2730_);
lean_inc(v_size_2729_);
v_isSharedCheck_2963_ = !lean_is_exclusive(v_l_2558_);
if (v_isSharedCheck_2963_ == 0)
{
lean_object* v_unused_2964_; lean_object* v_unused_2965_; lean_object* v_unused_2966_; lean_object* v_unused_2967_; lean_object* v_unused_2968_; 
v_unused_2964_ = lean_ctor_get(v_l_2558_, 4);
lean_dec(v_unused_2964_);
v_unused_2965_ = lean_ctor_get(v_l_2558_, 3);
lean_dec(v_unused_2965_);
v_unused_2966_ = lean_ctor_get(v_l_2558_, 2);
lean_dec(v_unused_2966_);
v_unused_2967_ = lean_ctor_get(v_l_2558_, 1);
lean_dec(v_unused_2967_);
v_unused_2968_ = lean_ctor_get(v_l_2558_, 0);
lean_dec(v_unused_2968_);
v___x_2899_ = v_l_2558_;
v_isShared_2900_ = v_isSharedCheck_2963_;
goto v_resetjp_2898_;
}
else
{
lean_dec(v_l_2558_);
v___x_2899_ = lean_box(0);
v_isShared_2900_ = v_isSharedCheck_2963_;
goto v_resetjp_2898_;
}
v_resetjp_2898_:
{
lean_object* v_size_2901_; lean_object* v_size_2902_; lean_object* v_k_2903_; lean_object* v_v_2904_; lean_object* v_l_2905_; lean_object* v_r_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; uint8_t v___x_2909_; 
v_size_2901_ = lean_ctor_get(v_l_2732_, 0);
v_size_2902_ = lean_ctor_get(v_r_2733_, 0);
v_k_2903_ = lean_ctor_get(v_r_2733_, 1);
v_v_2904_ = lean_ctor_get(v_r_2733_, 2);
v_l_2905_ = lean_ctor_get(v_r_2733_, 3);
v_r_2906_ = lean_ctor_get(v_r_2733_, 4);
v___x_2907_ = lean_unsigned_to_nat(2u);
v___x_2908_ = lean_nat_mul(v___x_2907_, v_size_2901_);
v___x_2909_ = lean_nat_dec_lt(v_size_2902_, v___x_2908_);
lean_dec(v___x_2908_);
if (v___x_2909_ == 0)
{
lean_object* v___x_2911_; uint8_t v_isShared_2912_; uint8_t v_isSharedCheck_2947_; 
lean_inc(v_r_2906_);
lean_inc(v_l_2905_);
lean_inc(v_v_2904_);
lean_inc(v_k_2903_);
lean_del_object(v___x_2899_);
v_isSharedCheck_2947_ = !lean_is_exclusive(v_r_2733_);
if (v_isSharedCheck_2947_ == 0)
{
lean_object* v_unused_2948_; lean_object* v_unused_2949_; lean_object* v_unused_2950_; lean_object* v_unused_2951_; lean_object* v_unused_2952_; 
v_unused_2948_ = lean_ctor_get(v_r_2733_, 4);
lean_dec(v_unused_2948_);
v_unused_2949_ = lean_ctor_get(v_r_2733_, 3);
lean_dec(v_unused_2949_);
v_unused_2950_ = lean_ctor_get(v_r_2733_, 2);
lean_dec(v_unused_2950_);
v_unused_2951_ = lean_ctor_get(v_r_2733_, 1);
lean_dec(v_unused_2951_);
v_unused_2952_ = lean_ctor_get(v_r_2733_, 0);
lean_dec(v_unused_2952_);
v___x_2911_ = v_r_2733_;
v_isShared_2912_ = v_isSharedCheck_2947_;
goto v_resetjp_2910_;
}
else
{
lean_dec(v_r_2733_);
v___x_2911_ = lean_box(0);
v_isShared_2912_ = v_isSharedCheck_2947_;
goto v_resetjp_2910_;
}
v_resetjp_2910_:
{
lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___y_2916_; lean_object* v___y_2917_; lean_object* v___y_2918_; lean_object* v___x_2935_; lean_object* v___y_2937_; 
v___x_2913_ = lean_nat_add(v___x_2739_, v_size_2729_);
lean_dec(v_size_2729_);
v___x_2914_ = lean_nat_add(v___x_2913_, v_size_2889_);
lean_dec(v___x_2913_);
v___x_2935_ = lean_nat_add(v___x_2739_, v_size_2901_);
if (lean_obj_tag(v_l_2905_) == 0)
{
lean_object* v_size_2945_; 
v_size_2945_ = lean_ctor_get(v_l_2905_, 0);
lean_inc(v_size_2945_);
v___y_2937_ = v_size_2945_;
goto v___jp_2936_;
}
else
{
lean_object* v___x_2946_; 
v___x_2946_ = lean_unsigned_to_nat(0u);
v___y_2937_ = v___x_2946_;
goto v___jp_2936_;
}
v___jp_2915_:
{
lean_object* v___x_2919_; lean_object* v___x_2921_; 
v___x_2919_ = lean_nat_add(v___y_2917_, v___y_2918_);
lean_dec(v___y_2918_);
lean_dec(v___y_2917_);
lean_inc_ref(v_tree_2886_);
if (v_isShared_2912_ == 0)
{
lean_ctor_set(v___x_2911_, 4, v_tree_2886_);
lean_ctor_set(v___x_2911_, 3, v_r_2906_);
lean_ctor_set(v___x_2911_, 2, v_v_2888_);
lean_ctor_set(v___x_2911_, 1, v_k_2887_);
lean_ctor_set(v___x_2911_, 0, v___x_2919_);
v___x_2921_ = v___x_2911_;
goto v_reusejp_2920_;
}
else
{
lean_object* v_reuseFailAlloc_2934_; 
v_reuseFailAlloc_2934_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2934_, 0, v___x_2919_);
lean_ctor_set(v_reuseFailAlloc_2934_, 1, v_k_2887_);
lean_ctor_set(v_reuseFailAlloc_2934_, 2, v_v_2888_);
lean_ctor_set(v_reuseFailAlloc_2934_, 3, v_r_2906_);
lean_ctor_set(v_reuseFailAlloc_2934_, 4, v_tree_2886_);
v___x_2921_ = v_reuseFailAlloc_2934_;
goto v_reusejp_2920_;
}
v_reusejp_2920_:
{
lean_object* v___x_2923_; uint8_t v_isShared_2924_; uint8_t v_isSharedCheck_2928_; 
v_isSharedCheck_2928_ = !lean_is_exclusive(v_tree_2886_);
if (v_isSharedCheck_2928_ == 0)
{
lean_object* v_unused_2929_; lean_object* v_unused_2930_; lean_object* v_unused_2931_; lean_object* v_unused_2932_; lean_object* v_unused_2933_; 
v_unused_2929_ = lean_ctor_get(v_tree_2886_, 4);
lean_dec(v_unused_2929_);
v_unused_2930_ = lean_ctor_get(v_tree_2886_, 3);
lean_dec(v_unused_2930_);
v_unused_2931_ = lean_ctor_get(v_tree_2886_, 2);
lean_dec(v_unused_2931_);
v_unused_2932_ = lean_ctor_get(v_tree_2886_, 1);
lean_dec(v_unused_2932_);
v_unused_2933_ = lean_ctor_get(v_tree_2886_, 0);
lean_dec(v_unused_2933_);
v___x_2923_ = v_tree_2886_;
v_isShared_2924_ = v_isSharedCheck_2928_;
goto v_resetjp_2922_;
}
else
{
lean_dec(v_tree_2886_);
v___x_2923_ = lean_box(0);
v_isShared_2924_ = v_isSharedCheck_2928_;
goto v_resetjp_2922_;
}
v_resetjp_2922_:
{
lean_object* v___x_2926_; 
if (v_isShared_2924_ == 0)
{
lean_ctor_set(v___x_2923_, 4, v___x_2921_);
lean_ctor_set(v___x_2923_, 3, v___y_2916_);
lean_ctor_set(v___x_2923_, 2, v_v_2904_);
lean_ctor_set(v___x_2923_, 1, v_k_2903_);
lean_ctor_set(v___x_2923_, 0, v___x_2914_);
v___x_2926_ = v___x_2923_;
goto v_reusejp_2925_;
}
else
{
lean_object* v_reuseFailAlloc_2927_; 
v_reuseFailAlloc_2927_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2927_, 0, v___x_2914_);
lean_ctor_set(v_reuseFailAlloc_2927_, 1, v_k_2903_);
lean_ctor_set(v_reuseFailAlloc_2927_, 2, v_v_2904_);
lean_ctor_set(v_reuseFailAlloc_2927_, 3, v___y_2916_);
lean_ctor_set(v_reuseFailAlloc_2927_, 4, v___x_2921_);
v___x_2926_ = v_reuseFailAlloc_2927_;
goto v_reusejp_2925_;
}
v_reusejp_2925_:
{
return v___x_2926_;
}
}
}
}
v___jp_2936_:
{
lean_object* v___x_2938_; lean_object* v___x_2940_; 
v___x_2938_ = lean_nat_add(v___x_2935_, v___y_2937_);
lean_dec(v___y_2937_);
lean_dec(v___x_2935_);
if (v_isShared_2884_ == 0)
{
lean_ctor_set(v___x_2883_, 4, v_l_2905_);
lean_ctor_set(v___x_2883_, 3, v_l_2732_);
lean_ctor_set(v___x_2883_, 2, v_v_2731_);
lean_ctor_set(v___x_2883_, 1, v_k_2730_);
lean_ctor_set(v___x_2883_, 0, v___x_2938_);
v___x_2940_ = v___x_2883_;
goto v_reusejp_2939_;
}
else
{
lean_object* v_reuseFailAlloc_2944_; 
v_reuseFailAlloc_2944_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2944_, 0, v___x_2938_);
lean_ctor_set(v_reuseFailAlloc_2944_, 1, v_k_2730_);
lean_ctor_set(v_reuseFailAlloc_2944_, 2, v_v_2731_);
lean_ctor_set(v_reuseFailAlloc_2944_, 3, v_l_2732_);
lean_ctor_set(v_reuseFailAlloc_2944_, 4, v_l_2905_);
v___x_2940_ = v_reuseFailAlloc_2944_;
goto v_reusejp_2939_;
}
v_reusejp_2939_:
{
lean_object* v___x_2941_; 
v___x_2941_ = lean_nat_add(v___x_2739_, v_size_2889_);
if (lean_obj_tag(v_r_2906_) == 0)
{
lean_object* v_size_2942_; 
v_size_2942_ = lean_ctor_get(v_r_2906_, 0);
lean_inc(v_size_2942_);
v___y_2916_ = v___x_2940_;
v___y_2917_ = v___x_2941_;
v___y_2918_ = v_size_2942_;
goto v___jp_2915_;
}
else
{
lean_object* v___x_2943_; 
v___x_2943_ = lean_unsigned_to_nat(0u);
v___y_2916_ = v___x_2940_;
v___y_2917_ = v___x_2941_;
v___y_2918_ = v___x_2943_;
goto v___jp_2915_;
}
}
}
}
}
else
{
lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2958_; 
v___x_2953_ = lean_nat_add(v___x_2739_, v_size_2729_);
lean_dec(v_size_2729_);
v___x_2954_ = lean_nat_add(v___x_2953_, v_size_2889_);
lean_dec(v___x_2953_);
v___x_2955_ = lean_nat_add(v___x_2739_, v_size_2889_);
v___x_2956_ = lean_nat_add(v___x_2955_, v_size_2902_);
lean_dec(v___x_2955_);
if (v_isShared_2884_ == 0)
{
lean_ctor_set(v___x_2883_, 4, v_tree_2886_);
lean_ctor_set(v___x_2883_, 3, v_r_2733_);
lean_ctor_set(v___x_2883_, 2, v_v_2888_);
lean_ctor_set(v___x_2883_, 1, v_k_2887_);
lean_ctor_set(v___x_2883_, 0, v___x_2956_);
v___x_2958_ = v___x_2883_;
goto v_reusejp_2957_;
}
else
{
lean_object* v_reuseFailAlloc_2962_; 
v_reuseFailAlloc_2962_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2962_, 0, v___x_2956_);
lean_ctor_set(v_reuseFailAlloc_2962_, 1, v_k_2887_);
lean_ctor_set(v_reuseFailAlloc_2962_, 2, v_v_2888_);
lean_ctor_set(v_reuseFailAlloc_2962_, 3, v_r_2733_);
lean_ctor_set(v_reuseFailAlloc_2962_, 4, v_tree_2886_);
v___x_2958_ = v_reuseFailAlloc_2962_;
goto v_reusejp_2957_;
}
v_reusejp_2957_:
{
lean_object* v___x_2960_; 
if (v_isShared_2900_ == 0)
{
lean_ctor_set(v___x_2899_, 4, v___x_2958_);
lean_ctor_set(v___x_2899_, 0, v___x_2954_);
v___x_2960_ = v___x_2899_;
goto v_reusejp_2959_;
}
else
{
lean_object* v_reuseFailAlloc_2961_; 
v_reuseFailAlloc_2961_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2961_, 0, v___x_2954_);
lean_ctor_set(v_reuseFailAlloc_2961_, 1, v_k_2730_);
lean_ctor_set(v_reuseFailAlloc_2961_, 2, v_v_2731_);
lean_ctor_set(v_reuseFailAlloc_2961_, 3, v_l_2732_);
lean_ctor_set(v_reuseFailAlloc_2961_, 4, v___x_2958_);
v___x_2960_ = v_reuseFailAlloc_2961_;
goto v_reusejp_2959_;
}
v_reusejp_2959_:
{
return v___x_2960_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_2732_) == 0)
{
lean_object* v___x_2970_; uint8_t v_isShared_2971_; uint8_t v_isSharedCheck_2992_; 
lean_inc_ref(v_l_2732_);
lean_inc(v_v_2731_);
lean_inc(v_k_2730_);
lean_inc(v_size_2729_);
v_isSharedCheck_2992_ = !lean_is_exclusive(v_l_2558_);
if (v_isSharedCheck_2992_ == 0)
{
lean_object* v_unused_2993_; lean_object* v_unused_2994_; lean_object* v_unused_2995_; lean_object* v_unused_2996_; lean_object* v_unused_2997_; 
v_unused_2993_ = lean_ctor_get(v_l_2558_, 4);
lean_dec(v_unused_2993_);
v_unused_2994_ = lean_ctor_get(v_l_2558_, 3);
lean_dec(v_unused_2994_);
v_unused_2995_ = lean_ctor_get(v_l_2558_, 2);
lean_dec(v_unused_2995_);
v_unused_2996_ = lean_ctor_get(v_l_2558_, 1);
lean_dec(v_unused_2996_);
v_unused_2997_ = lean_ctor_get(v_l_2558_, 0);
lean_dec(v_unused_2997_);
v___x_2970_ = v_l_2558_;
v_isShared_2971_ = v_isSharedCheck_2992_;
goto v_resetjp_2969_;
}
else
{
lean_dec(v_l_2558_);
v___x_2970_ = lean_box(0);
v_isShared_2971_ = v_isSharedCheck_2992_;
goto v_resetjp_2969_;
}
v_resetjp_2969_:
{
if (lean_obj_tag(v_r_2733_) == 0)
{
lean_object* v_k_2972_; lean_object* v_v_2973_; lean_object* v_size_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2978_; 
v_k_2972_ = lean_ctor_get(v___x_2885_, 0);
lean_inc(v_k_2972_);
v_v_2973_ = lean_ctor_get(v___x_2885_, 1);
lean_inc(v_v_2973_);
lean_dec_ref(v___x_2885_);
v_size_2974_ = lean_ctor_get(v_r_2733_, 0);
v___x_2975_ = lean_nat_add(v___x_2739_, v_size_2729_);
lean_dec(v_size_2729_);
v___x_2976_ = lean_nat_add(v___x_2739_, v_size_2974_);
if (v_isShared_2884_ == 0)
{
lean_ctor_set(v___x_2883_, 4, v_tree_2886_);
lean_ctor_set(v___x_2883_, 3, v_r_2733_);
lean_ctor_set(v___x_2883_, 2, v_v_2973_);
lean_ctor_set(v___x_2883_, 1, v_k_2972_);
lean_ctor_set(v___x_2883_, 0, v___x_2976_);
v___x_2978_ = v___x_2883_;
goto v_reusejp_2977_;
}
else
{
lean_object* v_reuseFailAlloc_2982_; 
v_reuseFailAlloc_2982_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2982_, 0, v___x_2976_);
lean_ctor_set(v_reuseFailAlloc_2982_, 1, v_k_2972_);
lean_ctor_set(v_reuseFailAlloc_2982_, 2, v_v_2973_);
lean_ctor_set(v_reuseFailAlloc_2982_, 3, v_r_2733_);
lean_ctor_set(v_reuseFailAlloc_2982_, 4, v_tree_2886_);
v___x_2978_ = v_reuseFailAlloc_2982_;
goto v_reusejp_2977_;
}
v_reusejp_2977_:
{
lean_object* v___x_2980_; 
if (v_isShared_2971_ == 0)
{
lean_ctor_set(v___x_2970_, 4, v___x_2978_);
lean_ctor_set(v___x_2970_, 0, v___x_2975_);
v___x_2980_ = v___x_2970_;
goto v_reusejp_2979_;
}
else
{
lean_object* v_reuseFailAlloc_2981_; 
v_reuseFailAlloc_2981_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2981_, 0, v___x_2975_);
lean_ctor_set(v_reuseFailAlloc_2981_, 1, v_k_2730_);
lean_ctor_set(v_reuseFailAlloc_2981_, 2, v_v_2731_);
lean_ctor_set(v_reuseFailAlloc_2981_, 3, v_l_2732_);
lean_ctor_set(v_reuseFailAlloc_2981_, 4, v___x_2978_);
v___x_2980_ = v_reuseFailAlloc_2981_;
goto v_reusejp_2979_;
}
v_reusejp_2979_:
{
return v___x_2980_;
}
}
}
else
{
lean_object* v_k_2983_; lean_object* v_v_2984_; lean_object* v___x_2985_; lean_object* v___x_2987_; 
lean_dec(v_size_2729_);
v_k_2983_ = lean_ctor_get(v___x_2885_, 0);
lean_inc(v_k_2983_);
v_v_2984_ = lean_ctor_get(v___x_2885_, 1);
lean_inc(v_v_2984_);
lean_dec_ref(v___x_2885_);
v___x_2985_ = lean_unsigned_to_nat(3u);
if (v_isShared_2884_ == 0)
{
lean_ctor_set(v___x_2883_, 4, v_r_2733_);
lean_ctor_set(v___x_2883_, 3, v_r_2733_);
lean_ctor_set(v___x_2883_, 2, v_v_2984_);
lean_ctor_set(v___x_2883_, 1, v_k_2983_);
lean_ctor_set(v___x_2883_, 0, v___x_2739_);
v___x_2987_ = v___x_2883_;
goto v_reusejp_2986_;
}
else
{
lean_object* v_reuseFailAlloc_2991_; 
v_reuseFailAlloc_2991_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2991_, 0, v___x_2739_);
lean_ctor_set(v_reuseFailAlloc_2991_, 1, v_k_2983_);
lean_ctor_set(v_reuseFailAlloc_2991_, 2, v_v_2984_);
lean_ctor_set(v_reuseFailAlloc_2991_, 3, v_r_2733_);
lean_ctor_set(v_reuseFailAlloc_2991_, 4, v_r_2733_);
v___x_2987_ = v_reuseFailAlloc_2991_;
goto v_reusejp_2986_;
}
v_reusejp_2986_:
{
lean_object* v___x_2989_; 
if (v_isShared_2971_ == 0)
{
lean_ctor_set(v___x_2970_, 4, v___x_2987_);
lean_ctor_set(v___x_2970_, 0, v___x_2985_);
v___x_2989_ = v___x_2970_;
goto v_reusejp_2988_;
}
else
{
lean_object* v_reuseFailAlloc_2990_; 
v_reuseFailAlloc_2990_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2990_, 0, v___x_2985_);
lean_ctor_set(v_reuseFailAlloc_2990_, 1, v_k_2730_);
lean_ctor_set(v_reuseFailAlloc_2990_, 2, v_v_2731_);
lean_ctor_set(v_reuseFailAlloc_2990_, 3, v_l_2732_);
lean_ctor_set(v_reuseFailAlloc_2990_, 4, v___x_2987_);
v___x_2989_ = v_reuseFailAlloc_2990_;
goto v_reusejp_2988_;
}
v_reusejp_2988_:
{
return v___x_2989_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2733_) == 0)
{
lean_object* v___x_2999_; uint8_t v_isShared_3000_; uint8_t v_isSharedCheck_3022_; 
lean_inc(v_l_2732_);
lean_inc(v_v_2731_);
lean_inc(v_k_2730_);
v_isSharedCheck_3022_ = !lean_is_exclusive(v_l_2558_);
if (v_isSharedCheck_3022_ == 0)
{
lean_object* v_unused_3023_; lean_object* v_unused_3024_; lean_object* v_unused_3025_; lean_object* v_unused_3026_; lean_object* v_unused_3027_; 
v_unused_3023_ = lean_ctor_get(v_l_2558_, 4);
lean_dec(v_unused_3023_);
v_unused_3024_ = lean_ctor_get(v_l_2558_, 3);
lean_dec(v_unused_3024_);
v_unused_3025_ = lean_ctor_get(v_l_2558_, 2);
lean_dec(v_unused_3025_);
v_unused_3026_ = lean_ctor_get(v_l_2558_, 1);
lean_dec(v_unused_3026_);
v_unused_3027_ = lean_ctor_get(v_l_2558_, 0);
lean_dec(v_unused_3027_);
v___x_2999_ = v_l_2558_;
v_isShared_3000_ = v_isSharedCheck_3022_;
goto v_resetjp_2998_;
}
else
{
lean_dec(v_l_2558_);
v___x_2999_ = lean_box(0);
v_isShared_3000_ = v_isSharedCheck_3022_;
goto v_resetjp_2998_;
}
v_resetjp_2998_:
{
lean_object* v_k_3001_; lean_object* v_v_3002_; lean_object* v_k_3003_; lean_object* v_v_3004_; lean_object* v___x_3006_; uint8_t v_isShared_3007_; uint8_t v_isSharedCheck_3018_; 
v_k_3001_ = lean_ctor_get(v___x_2885_, 0);
lean_inc(v_k_3001_);
v_v_3002_ = lean_ctor_get(v___x_2885_, 1);
lean_inc(v_v_3002_);
lean_dec_ref(v___x_2885_);
v_k_3003_ = lean_ctor_get(v_r_2733_, 1);
v_v_3004_ = lean_ctor_get(v_r_2733_, 2);
v_isSharedCheck_3018_ = !lean_is_exclusive(v_r_2733_);
if (v_isSharedCheck_3018_ == 0)
{
lean_object* v_unused_3019_; lean_object* v_unused_3020_; lean_object* v_unused_3021_; 
v_unused_3019_ = lean_ctor_get(v_r_2733_, 4);
lean_dec(v_unused_3019_);
v_unused_3020_ = lean_ctor_get(v_r_2733_, 3);
lean_dec(v_unused_3020_);
v_unused_3021_ = lean_ctor_get(v_r_2733_, 0);
lean_dec(v_unused_3021_);
v___x_3006_ = v_r_2733_;
v_isShared_3007_ = v_isSharedCheck_3018_;
goto v_resetjp_3005_;
}
else
{
lean_inc(v_v_3004_);
lean_inc(v_k_3003_);
lean_dec(v_r_2733_);
v___x_3006_ = lean_box(0);
v_isShared_3007_ = v_isSharedCheck_3018_;
goto v_resetjp_3005_;
}
v_resetjp_3005_:
{
lean_object* v___x_3008_; lean_object* v___x_3010_; 
v___x_3008_ = lean_unsigned_to_nat(3u);
if (v_isShared_3007_ == 0)
{
lean_ctor_set(v___x_3006_, 4, v_l_2732_);
lean_ctor_set(v___x_3006_, 3, v_l_2732_);
lean_ctor_set(v___x_3006_, 2, v_v_2731_);
lean_ctor_set(v___x_3006_, 1, v_k_2730_);
lean_ctor_set(v___x_3006_, 0, v___x_2739_);
v___x_3010_ = v___x_3006_;
goto v_reusejp_3009_;
}
else
{
lean_object* v_reuseFailAlloc_3017_; 
v_reuseFailAlloc_3017_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3017_, 0, v___x_2739_);
lean_ctor_set(v_reuseFailAlloc_3017_, 1, v_k_2730_);
lean_ctor_set(v_reuseFailAlloc_3017_, 2, v_v_2731_);
lean_ctor_set(v_reuseFailAlloc_3017_, 3, v_l_2732_);
lean_ctor_set(v_reuseFailAlloc_3017_, 4, v_l_2732_);
v___x_3010_ = v_reuseFailAlloc_3017_;
goto v_reusejp_3009_;
}
v_reusejp_3009_:
{
lean_object* v___x_3012_; 
if (v_isShared_2884_ == 0)
{
lean_ctor_set(v___x_2883_, 4, v_l_2732_);
lean_ctor_set(v___x_2883_, 3, v_l_2732_);
lean_ctor_set(v___x_2883_, 2, v_v_3002_);
lean_ctor_set(v___x_2883_, 1, v_k_3001_);
lean_ctor_set(v___x_2883_, 0, v___x_2739_);
v___x_3012_ = v___x_2883_;
goto v_reusejp_3011_;
}
else
{
lean_object* v_reuseFailAlloc_3016_; 
v_reuseFailAlloc_3016_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3016_, 0, v___x_2739_);
lean_ctor_set(v_reuseFailAlloc_3016_, 1, v_k_3001_);
lean_ctor_set(v_reuseFailAlloc_3016_, 2, v_v_3002_);
lean_ctor_set(v_reuseFailAlloc_3016_, 3, v_l_2732_);
lean_ctor_set(v_reuseFailAlloc_3016_, 4, v_l_2732_);
v___x_3012_ = v_reuseFailAlloc_3016_;
goto v_reusejp_3011_;
}
v_reusejp_3011_:
{
lean_object* v___x_3014_; 
if (v_isShared_3000_ == 0)
{
lean_ctor_set(v___x_2999_, 4, v___x_3012_);
lean_ctor_set(v___x_2999_, 3, v___x_3010_);
lean_ctor_set(v___x_2999_, 2, v_v_3004_);
lean_ctor_set(v___x_2999_, 1, v_k_3003_);
lean_ctor_set(v___x_2999_, 0, v___x_3008_);
v___x_3014_ = v___x_2999_;
goto v_reusejp_3013_;
}
else
{
lean_object* v_reuseFailAlloc_3015_; 
v_reuseFailAlloc_3015_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3015_, 0, v___x_3008_);
lean_ctor_set(v_reuseFailAlloc_3015_, 1, v_k_3003_);
lean_ctor_set(v_reuseFailAlloc_3015_, 2, v_v_3004_);
lean_ctor_set(v_reuseFailAlloc_3015_, 3, v___x_3010_);
lean_ctor_set(v_reuseFailAlloc_3015_, 4, v___x_3012_);
v___x_3014_ = v_reuseFailAlloc_3015_;
goto v_reusejp_3013_;
}
v_reusejp_3013_:
{
return v___x_3014_;
}
}
}
}
}
}
else
{
lean_object* v_k_3028_; lean_object* v_v_3029_; lean_object* v___x_3030_; lean_object* v___x_3032_; 
v_k_3028_ = lean_ctor_get(v___x_2885_, 0);
lean_inc(v_k_3028_);
v_v_3029_ = lean_ctor_get(v___x_2885_, 1);
lean_inc(v_v_3029_);
lean_dec_ref(v___x_2885_);
v___x_3030_ = lean_unsigned_to_nat(2u);
if (v_isShared_2884_ == 0)
{
lean_ctor_set(v___x_2883_, 4, v_r_2733_);
lean_ctor_set(v___x_2883_, 3, v_l_2558_);
lean_ctor_set(v___x_2883_, 2, v_v_3029_);
lean_ctor_set(v___x_2883_, 1, v_k_3028_);
lean_ctor_set(v___x_2883_, 0, v___x_3030_);
v___x_3032_ = v___x_2883_;
goto v_reusejp_3031_;
}
else
{
lean_object* v_reuseFailAlloc_3033_; 
v_reuseFailAlloc_3033_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3033_, 0, v___x_3030_);
lean_ctor_set(v_reuseFailAlloc_3033_, 1, v_k_3028_);
lean_ctor_set(v_reuseFailAlloc_3033_, 2, v_v_3029_);
lean_ctor_set(v_reuseFailAlloc_3033_, 3, v_l_2558_);
lean_ctor_set(v_reuseFailAlloc_3033_, 4, v_r_2733_);
v___x_3032_ = v_reuseFailAlloc_3033_;
goto v_reusejp_3031_;
}
v_reusejp_3031_:
{
return v___x_3032_;
}
}
}
}
}
}
}
else
{
return v_l_2558_;
}
}
else
{
return v_r_2559_;
}
}
}
else
{
lean_object* v_impl_3040_; lean_object* v___x_3041_; 
v_impl_3040_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_2554_, v_l_2558_);
v___x_3041_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_3040_) == 0)
{
if (lean_obj_tag(v_r_2559_) == 0)
{
lean_object* v_size_3042_; lean_object* v_size_3043_; lean_object* v_k_3044_; lean_object* v_v_3045_; lean_object* v_l_3046_; lean_object* v_r_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; uint8_t v___x_3050_; 
v_size_3042_ = lean_ctor_get(v_impl_3040_, 0);
v_size_3043_ = lean_ctor_get(v_r_2559_, 0);
v_k_3044_ = lean_ctor_get(v_r_2559_, 1);
v_v_3045_ = lean_ctor_get(v_r_2559_, 2);
v_l_3046_ = lean_ctor_get(v_r_2559_, 3);
lean_inc(v_l_3046_);
v_r_3047_ = lean_ctor_get(v_r_2559_, 4);
v___x_3048_ = lean_unsigned_to_nat(3u);
v___x_3049_ = lean_nat_mul(v___x_3048_, v_size_3042_);
v___x_3050_ = lean_nat_dec_lt(v___x_3049_, v_size_3043_);
lean_dec(v___x_3049_);
if (v___x_3050_ == 0)
{
lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___x_3054_; 
lean_dec(v_l_3046_);
v___x_3051_ = lean_nat_add(v___x_3041_, v_size_3042_);
v___x_3052_ = lean_nat_add(v___x_3051_, v_size_3043_);
lean_dec(v___x_3051_);
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 3, v_impl_3040_);
lean_ctor_set(v___x_2561_, 0, v___x_3052_);
v___x_3054_ = v___x_2561_;
goto v_reusejp_3053_;
}
else
{
lean_object* v_reuseFailAlloc_3055_; 
v_reuseFailAlloc_3055_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3055_, 0, v___x_3052_);
lean_ctor_set(v_reuseFailAlloc_3055_, 1, v_k_2556_);
lean_ctor_set(v_reuseFailAlloc_3055_, 2, v_v_2557_);
lean_ctor_set(v_reuseFailAlloc_3055_, 3, v_impl_3040_);
lean_ctor_set(v_reuseFailAlloc_3055_, 4, v_r_2559_);
v___x_3054_ = v_reuseFailAlloc_3055_;
goto v_reusejp_3053_;
}
v_reusejp_3053_:
{
return v___x_3054_;
}
}
else
{
lean_object* v___x_3057_; uint8_t v_isShared_3058_; uint8_t v_isSharedCheck_3119_; 
lean_inc(v_r_3047_);
lean_inc(v_v_3045_);
lean_inc(v_k_3044_);
lean_inc(v_size_3043_);
v_isSharedCheck_3119_ = !lean_is_exclusive(v_r_2559_);
if (v_isSharedCheck_3119_ == 0)
{
lean_object* v_unused_3120_; lean_object* v_unused_3121_; lean_object* v_unused_3122_; lean_object* v_unused_3123_; lean_object* v_unused_3124_; 
v_unused_3120_ = lean_ctor_get(v_r_2559_, 4);
lean_dec(v_unused_3120_);
v_unused_3121_ = lean_ctor_get(v_r_2559_, 3);
lean_dec(v_unused_3121_);
v_unused_3122_ = lean_ctor_get(v_r_2559_, 2);
lean_dec(v_unused_3122_);
v_unused_3123_ = lean_ctor_get(v_r_2559_, 1);
lean_dec(v_unused_3123_);
v_unused_3124_ = lean_ctor_get(v_r_2559_, 0);
lean_dec(v_unused_3124_);
v___x_3057_ = v_r_2559_;
v_isShared_3058_ = v_isSharedCheck_3119_;
goto v_resetjp_3056_;
}
else
{
lean_dec(v_r_2559_);
v___x_3057_ = lean_box(0);
v_isShared_3058_ = v_isSharedCheck_3119_;
goto v_resetjp_3056_;
}
v_resetjp_3056_:
{
lean_object* v_size_3059_; lean_object* v_k_3060_; lean_object* v_v_3061_; lean_object* v_l_3062_; lean_object* v_r_3063_; lean_object* v_size_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; uint8_t v___x_3067_; 
v_size_3059_ = lean_ctor_get(v_l_3046_, 0);
v_k_3060_ = lean_ctor_get(v_l_3046_, 1);
v_v_3061_ = lean_ctor_get(v_l_3046_, 2);
v_l_3062_ = lean_ctor_get(v_l_3046_, 3);
v_r_3063_ = lean_ctor_get(v_l_3046_, 4);
v_size_3064_ = lean_ctor_get(v_r_3047_, 0);
v___x_3065_ = lean_unsigned_to_nat(2u);
v___x_3066_ = lean_nat_mul(v___x_3065_, v_size_3064_);
v___x_3067_ = lean_nat_dec_lt(v_size_3059_, v___x_3066_);
lean_dec(v___x_3066_);
if (v___x_3067_ == 0)
{
lean_object* v___x_3069_; uint8_t v_isShared_3070_; uint8_t v_isSharedCheck_3095_; 
lean_inc(v_r_3063_);
lean_inc(v_l_3062_);
lean_inc(v_v_3061_);
lean_inc(v_k_3060_);
v_isSharedCheck_3095_ = !lean_is_exclusive(v_l_3046_);
if (v_isSharedCheck_3095_ == 0)
{
lean_object* v_unused_3096_; lean_object* v_unused_3097_; lean_object* v_unused_3098_; lean_object* v_unused_3099_; lean_object* v_unused_3100_; 
v_unused_3096_ = lean_ctor_get(v_l_3046_, 4);
lean_dec(v_unused_3096_);
v_unused_3097_ = lean_ctor_get(v_l_3046_, 3);
lean_dec(v_unused_3097_);
v_unused_3098_ = lean_ctor_get(v_l_3046_, 2);
lean_dec(v_unused_3098_);
v_unused_3099_ = lean_ctor_get(v_l_3046_, 1);
lean_dec(v_unused_3099_);
v_unused_3100_ = lean_ctor_get(v_l_3046_, 0);
lean_dec(v_unused_3100_);
v___x_3069_ = v_l_3046_;
v_isShared_3070_ = v_isSharedCheck_3095_;
goto v_resetjp_3068_;
}
else
{
lean_dec(v_l_3046_);
v___x_3069_ = lean_box(0);
v_isShared_3070_ = v_isSharedCheck_3095_;
goto v_resetjp_3068_;
}
v_resetjp_3068_:
{
lean_object* v___x_3071_; lean_object* v___x_3072_; lean_object* v___y_3074_; lean_object* v___y_3075_; lean_object* v___y_3076_; lean_object* v___y_3085_; 
v___x_3071_ = lean_nat_add(v___x_3041_, v_size_3042_);
v___x_3072_ = lean_nat_add(v___x_3071_, v_size_3043_);
lean_dec(v_size_3043_);
if (lean_obj_tag(v_l_3062_) == 0)
{
lean_object* v_size_3093_; 
v_size_3093_ = lean_ctor_get(v_l_3062_, 0);
lean_inc(v_size_3093_);
v___y_3085_ = v_size_3093_;
goto v___jp_3084_;
}
else
{
lean_object* v___x_3094_; 
v___x_3094_ = lean_unsigned_to_nat(0u);
v___y_3085_ = v___x_3094_;
goto v___jp_3084_;
}
v___jp_3073_:
{
lean_object* v___x_3077_; lean_object* v___x_3079_; 
v___x_3077_ = lean_nat_add(v___y_3075_, v___y_3076_);
lean_dec(v___y_3076_);
lean_dec(v___y_3075_);
if (v_isShared_3070_ == 0)
{
lean_ctor_set(v___x_3069_, 4, v_r_3047_);
lean_ctor_set(v___x_3069_, 3, v_r_3063_);
lean_ctor_set(v___x_3069_, 2, v_v_3045_);
lean_ctor_set(v___x_3069_, 1, v_k_3044_);
lean_ctor_set(v___x_3069_, 0, v___x_3077_);
v___x_3079_ = v___x_3069_;
goto v_reusejp_3078_;
}
else
{
lean_object* v_reuseFailAlloc_3083_; 
v_reuseFailAlloc_3083_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3083_, 0, v___x_3077_);
lean_ctor_set(v_reuseFailAlloc_3083_, 1, v_k_3044_);
lean_ctor_set(v_reuseFailAlloc_3083_, 2, v_v_3045_);
lean_ctor_set(v_reuseFailAlloc_3083_, 3, v_r_3063_);
lean_ctor_set(v_reuseFailAlloc_3083_, 4, v_r_3047_);
v___x_3079_ = v_reuseFailAlloc_3083_;
goto v_reusejp_3078_;
}
v_reusejp_3078_:
{
lean_object* v___x_3081_; 
if (v_isShared_3058_ == 0)
{
lean_ctor_set(v___x_3057_, 4, v___x_3079_);
lean_ctor_set(v___x_3057_, 3, v___y_3074_);
lean_ctor_set(v___x_3057_, 2, v_v_3061_);
lean_ctor_set(v___x_3057_, 1, v_k_3060_);
lean_ctor_set(v___x_3057_, 0, v___x_3072_);
v___x_3081_ = v___x_3057_;
goto v_reusejp_3080_;
}
else
{
lean_object* v_reuseFailAlloc_3082_; 
v_reuseFailAlloc_3082_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3082_, 0, v___x_3072_);
lean_ctor_set(v_reuseFailAlloc_3082_, 1, v_k_3060_);
lean_ctor_set(v_reuseFailAlloc_3082_, 2, v_v_3061_);
lean_ctor_set(v_reuseFailAlloc_3082_, 3, v___y_3074_);
lean_ctor_set(v_reuseFailAlloc_3082_, 4, v___x_3079_);
v___x_3081_ = v_reuseFailAlloc_3082_;
goto v_reusejp_3080_;
}
v_reusejp_3080_:
{
return v___x_3081_;
}
}
}
v___jp_3084_:
{
lean_object* v___x_3086_; lean_object* v___x_3088_; 
v___x_3086_ = lean_nat_add(v___x_3071_, v___y_3085_);
lean_dec(v___y_3085_);
lean_dec(v___x_3071_);
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 4, v_l_3062_);
lean_ctor_set(v___x_2561_, 3, v_impl_3040_);
lean_ctor_set(v___x_2561_, 0, v___x_3086_);
v___x_3088_ = v___x_2561_;
goto v_reusejp_3087_;
}
else
{
lean_object* v_reuseFailAlloc_3092_; 
v_reuseFailAlloc_3092_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3092_, 0, v___x_3086_);
lean_ctor_set(v_reuseFailAlloc_3092_, 1, v_k_2556_);
lean_ctor_set(v_reuseFailAlloc_3092_, 2, v_v_2557_);
lean_ctor_set(v_reuseFailAlloc_3092_, 3, v_impl_3040_);
lean_ctor_set(v_reuseFailAlloc_3092_, 4, v_l_3062_);
v___x_3088_ = v_reuseFailAlloc_3092_;
goto v_reusejp_3087_;
}
v_reusejp_3087_:
{
lean_object* v___x_3089_; 
v___x_3089_ = lean_nat_add(v___x_3041_, v_size_3064_);
if (lean_obj_tag(v_r_3063_) == 0)
{
lean_object* v_size_3090_; 
v_size_3090_ = lean_ctor_get(v_r_3063_, 0);
lean_inc(v_size_3090_);
v___y_3074_ = v___x_3088_;
v___y_3075_ = v___x_3089_;
v___y_3076_ = v_size_3090_;
goto v___jp_3073_;
}
else
{
lean_object* v___x_3091_; 
v___x_3091_ = lean_unsigned_to_nat(0u);
v___y_3074_ = v___x_3088_;
v___y_3075_ = v___x_3089_;
v___y_3076_ = v___x_3091_;
goto v___jp_3073_;
}
}
}
}
}
else
{
lean_object* v___x_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3105_; 
lean_del_object(v___x_2561_);
v___x_3101_ = lean_nat_add(v___x_3041_, v_size_3042_);
v___x_3102_ = lean_nat_add(v___x_3101_, v_size_3043_);
lean_dec(v_size_3043_);
v___x_3103_ = lean_nat_add(v___x_3101_, v_size_3059_);
lean_dec(v___x_3101_);
lean_inc_ref(v_impl_3040_);
if (v_isShared_3058_ == 0)
{
lean_ctor_set(v___x_3057_, 4, v_l_3046_);
lean_ctor_set(v___x_3057_, 3, v_impl_3040_);
lean_ctor_set(v___x_3057_, 2, v_v_2557_);
lean_ctor_set(v___x_3057_, 1, v_k_2556_);
lean_ctor_set(v___x_3057_, 0, v___x_3103_);
v___x_3105_ = v___x_3057_;
goto v_reusejp_3104_;
}
else
{
lean_object* v_reuseFailAlloc_3118_; 
v_reuseFailAlloc_3118_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3118_, 0, v___x_3103_);
lean_ctor_set(v_reuseFailAlloc_3118_, 1, v_k_2556_);
lean_ctor_set(v_reuseFailAlloc_3118_, 2, v_v_2557_);
lean_ctor_set(v_reuseFailAlloc_3118_, 3, v_impl_3040_);
lean_ctor_set(v_reuseFailAlloc_3118_, 4, v_l_3046_);
v___x_3105_ = v_reuseFailAlloc_3118_;
goto v_reusejp_3104_;
}
v_reusejp_3104_:
{
lean_object* v___x_3107_; uint8_t v_isShared_3108_; uint8_t v_isSharedCheck_3112_; 
v_isSharedCheck_3112_ = !lean_is_exclusive(v_impl_3040_);
if (v_isSharedCheck_3112_ == 0)
{
lean_object* v_unused_3113_; lean_object* v_unused_3114_; lean_object* v_unused_3115_; lean_object* v_unused_3116_; lean_object* v_unused_3117_; 
v_unused_3113_ = lean_ctor_get(v_impl_3040_, 4);
lean_dec(v_unused_3113_);
v_unused_3114_ = lean_ctor_get(v_impl_3040_, 3);
lean_dec(v_unused_3114_);
v_unused_3115_ = lean_ctor_get(v_impl_3040_, 2);
lean_dec(v_unused_3115_);
v_unused_3116_ = lean_ctor_get(v_impl_3040_, 1);
lean_dec(v_unused_3116_);
v_unused_3117_ = lean_ctor_get(v_impl_3040_, 0);
lean_dec(v_unused_3117_);
v___x_3107_ = v_impl_3040_;
v_isShared_3108_ = v_isSharedCheck_3112_;
goto v_resetjp_3106_;
}
else
{
lean_dec(v_impl_3040_);
v___x_3107_ = lean_box(0);
v_isShared_3108_ = v_isSharedCheck_3112_;
goto v_resetjp_3106_;
}
v_resetjp_3106_:
{
lean_object* v___x_3110_; 
if (v_isShared_3108_ == 0)
{
lean_ctor_set(v___x_3107_, 4, v_r_3047_);
lean_ctor_set(v___x_3107_, 3, v___x_3105_);
lean_ctor_set(v___x_3107_, 2, v_v_3045_);
lean_ctor_set(v___x_3107_, 1, v_k_3044_);
lean_ctor_set(v___x_3107_, 0, v___x_3102_);
v___x_3110_ = v___x_3107_;
goto v_reusejp_3109_;
}
else
{
lean_object* v_reuseFailAlloc_3111_; 
v_reuseFailAlloc_3111_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3111_, 0, v___x_3102_);
lean_ctor_set(v_reuseFailAlloc_3111_, 1, v_k_3044_);
lean_ctor_set(v_reuseFailAlloc_3111_, 2, v_v_3045_);
lean_ctor_set(v_reuseFailAlloc_3111_, 3, v___x_3105_);
lean_ctor_set(v_reuseFailAlloc_3111_, 4, v_r_3047_);
v___x_3110_ = v_reuseFailAlloc_3111_;
goto v_reusejp_3109_;
}
v_reusejp_3109_:
{
return v___x_3110_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_3125_; lean_object* v___x_3126_; lean_object* v___x_3128_; 
v_size_3125_ = lean_ctor_get(v_impl_3040_, 0);
v___x_3126_ = lean_nat_add(v___x_3041_, v_size_3125_);
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 3, v_impl_3040_);
lean_ctor_set(v___x_2561_, 0, v___x_3126_);
v___x_3128_ = v___x_2561_;
goto v_reusejp_3127_;
}
else
{
lean_object* v_reuseFailAlloc_3129_; 
v_reuseFailAlloc_3129_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3129_, 0, v___x_3126_);
lean_ctor_set(v_reuseFailAlloc_3129_, 1, v_k_2556_);
lean_ctor_set(v_reuseFailAlloc_3129_, 2, v_v_2557_);
lean_ctor_set(v_reuseFailAlloc_3129_, 3, v_impl_3040_);
lean_ctor_set(v_reuseFailAlloc_3129_, 4, v_r_2559_);
v___x_3128_ = v_reuseFailAlloc_3129_;
goto v_reusejp_3127_;
}
v_reusejp_3127_:
{
return v___x_3128_;
}
}
}
else
{
if (lean_obj_tag(v_r_2559_) == 0)
{
lean_object* v_l_3130_; 
v_l_3130_ = lean_ctor_get(v_r_2559_, 3);
lean_inc(v_l_3130_);
if (lean_obj_tag(v_l_3130_) == 0)
{
lean_object* v_r_3131_; 
v_r_3131_ = lean_ctor_get(v_r_2559_, 4);
lean_inc(v_r_3131_);
if (lean_obj_tag(v_r_3131_) == 0)
{
lean_object* v_size_3132_; lean_object* v_k_3133_; lean_object* v_v_3134_; lean_object* v___x_3136_; uint8_t v_isShared_3137_; uint8_t v_isSharedCheck_3147_; 
v_size_3132_ = lean_ctor_get(v_r_2559_, 0);
v_k_3133_ = lean_ctor_get(v_r_2559_, 1);
v_v_3134_ = lean_ctor_get(v_r_2559_, 2);
v_isSharedCheck_3147_ = !lean_is_exclusive(v_r_2559_);
if (v_isSharedCheck_3147_ == 0)
{
lean_object* v_unused_3148_; lean_object* v_unused_3149_; 
v_unused_3148_ = lean_ctor_get(v_r_2559_, 4);
lean_dec(v_unused_3148_);
v_unused_3149_ = lean_ctor_get(v_r_2559_, 3);
lean_dec(v_unused_3149_);
v___x_3136_ = v_r_2559_;
v_isShared_3137_ = v_isSharedCheck_3147_;
goto v_resetjp_3135_;
}
else
{
lean_inc(v_v_3134_);
lean_inc(v_k_3133_);
lean_inc(v_size_3132_);
lean_dec(v_r_2559_);
v___x_3136_ = lean_box(0);
v_isShared_3137_ = v_isSharedCheck_3147_;
goto v_resetjp_3135_;
}
v_resetjp_3135_:
{
lean_object* v_size_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3142_; 
v_size_3138_ = lean_ctor_get(v_l_3130_, 0);
v___x_3139_ = lean_nat_add(v___x_3041_, v_size_3132_);
lean_dec(v_size_3132_);
v___x_3140_ = lean_nat_add(v___x_3041_, v_size_3138_);
if (v_isShared_3137_ == 0)
{
lean_ctor_set(v___x_3136_, 4, v_l_3130_);
lean_ctor_set(v___x_3136_, 3, v_impl_3040_);
lean_ctor_set(v___x_3136_, 2, v_v_2557_);
lean_ctor_set(v___x_3136_, 1, v_k_2556_);
lean_ctor_set(v___x_3136_, 0, v___x_3140_);
v___x_3142_ = v___x_3136_;
goto v_reusejp_3141_;
}
else
{
lean_object* v_reuseFailAlloc_3146_; 
v_reuseFailAlloc_3146_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3146_, 0, v___x_3140_);
lean_ctor_set(v_reuseFailAlloc_3146_, 1, v_k_2556_);
lean_ctor_set(v_reuseFailAlloc_3146_, 2, v_v_2557_);
lean_ctor_set(v_reuseFailAlloc_3146_, 3, v_impl_3040_);
lean_ctor_set(v_reuseFailAlloc_3146_, 4, v_l_3130_);
v___x_3142_ = v_reuseFailAlloc_3146_;
goto v_reusejp_3141_;
}
v_reusejp_3141_:
{
lean_object* v___x_3144_; 
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 4, v_r_3131_);
lean_ctor_set(v___x_2561_, 3, v___x_3142_);
lean_ctor_set(v___x_2561_, 2, v_v_3134_);
lean_ctor_set(v___x_2561_, 1, v_k_3133_);
lean_ctor_set(v___x_2561_, 0, v___x_3139_);
v___x_3144_ = v___x_2561_;
goto v_reusejp_3143_;
}
else
{
lean_object* v_reuseFailAlloc_3145_; 
v_reuseFailAlloc_3145_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3145_, 0, v___x_3139_);
lean_ctor_set(v_reuseFailAlloc_3145_, 1, v_k_3133_);
lean_ctor_set(v_reuseFailAlloc_3145_, 2, v_v_3134_);
lean_ctor_set(v_reuseFailAlloc_3145_, 3, v___x_3142_);
lean_ctor_set(v_reuseFailAlloc_3145_, 4, v_r_3131_);
v___x_3144_ = v_reuseFailAlloc_3145_;
goto v_reusejp_3143_;
}
v_reusejp_3143_:
{
return v___x_3144_;
}
}
}
}
else
{
lean_object* v_k_3150_; lean_object* v_v_3151_; lean_object* v___x_3153_; uint8_t v_isShared_3154_; uint8_t v_isSharedCheck_3174_; 
v_k_3150_ = lean_ctor_get(v_r_2559_, 1);
v_v_3151_ = lean_ctor_get(v_r_2559_, 2);
v_isSharedCheck_3174_ = !lean_is_exclusive(v_r_2559_);
if (v_isSharedCheck_3174_ == 0)
{
lean_object* v_unused_3175_; lean_object* v_unused_3176_; lean_object* v_unused_3177_; 
v_unused_3175_ = lean_ctor_get(v_r_2559_, 4);
lean_dec(v_unused_3175_);
v_unused_3176_ = lean_ctor_get(v_r_2559_, 3);
lean_dec(v_unused_3176_);
v_unused_3177_ = lean_ctor_get(v_r_2559_, 0);
lean_dec(v_unused_3177_);
v___x_3153_ = v_r_2559_;
v_isShared_3154_ = v_isSharedCheck_3174_;
goto v_resetjp_3152_;
}
else
{
lean_inc(v_v_3151_);
lean_inc(v_k_3150_);
lean_dec(v_r_2559_);
v___x_3153_ = lean_box(0);
v_isShared_3154_ = v_isSharedCheck_3174_;
goto v_resetjp_3152_;
}
v_resetjp_3152_:
{
lean_object* v_k_3155_; lean_object* v_v_3156_; lean_object* v___x_3158_; uint8_t v_isShared_3159_; uint8_t v_isSharedCheck_3170_; 
v_k_3155_ = lean_ctor_get(v_l_3130_, 1);
v_v_3156_ = lean_ctor_get(v_l_3130_, 2);
v_isSharedCheck_3170_ = !lean_is_exclusive(v_l_3130_);
if (v_isSharedCheck_3170_ == 0)
{
lean_object* v_unused_3171_; lean_object* v_unused_3172_; lean_object* v_unused_3173_; 
v_unused_3171_ = lean_ctor_get(v_l_3130_, 4);
lean_dec(v_unused_3171_);
v_unused_3172_ = lean_ctor_get(v_l_3130_, 3);
lean_dec(v_unused_3172_);
v_unused_3173_ = lean_ctor_get(v_l_3130_, 0);
lean_dec(v_unused_3173_);
v___x_3158_ = v_l_3130_;
v_isShared_3159_ = v_isSharedCheck_3170_;
goto v_resetjp_3157_;
}
else
{
lean_inc(v_v_3156_);
lean_inc(v_k_3155_);
lean_dec(v_l_3130_);
v___x_3158_ = lean_box(0);
v_isShared_3159_ = v_isSharedCheck_3170_;
goto v_resetjp_3157_;
}
v_resetjp_3157_:
{
lean_object* v___x_3160_; lean_object* v___x_3162_; 
v___x_3160_ = lean_unsigned_to_nat(3u);
if (v_isShared_3159_ == 0)
{
lean_ctor_set(v___x_3158_, 4, v_r_3131_);
lean_ctor_set(v___x_3158_, 3, v_r_3131_);
lean_ctor_set(v___x_3158_, 2, v_v_2557_);
lean_ctor_set(v___x_3158_, 1, v_k_2556_);
lean_ctor_set(v___x_3158_, 0, v___x_3041_);
v___x_3162_ = v___x_3158_;
goto v_reusejp_3161_;
}
else
{
lean_object* v_reuseFailAlloc_3169_; 
v_reuseFailAlloc_3169_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3169_, 0, v___x_3041_);
lean_ctor_set(v_reuseFailAlloc_3169_, 1, v_k_2556_);
lean_ctor_set(v_reuseFailAlloc_3169_, 2, v_v_2557_);
lean_ctor_set(v_reuseFailAlloc_3169_, 3, v_r_3131_);
lean_ctor_set(v_reuseFailAlloc_3169_, 4, v_r_3131_);
v___x_3162_ = v_reuseFailAlloc_3169_;
goto v_reusejp_3161_;
}
v_reusejp_3161_:
{
lean_object* v___x_3164_; 
if (v_isShared_3154_ == 0)
{
lean_ctor_set(v___x_3153_, 3, v_r_3131_);
lean_ctor_set(v___x_3153_, 0, v___x_3041_);
v___x_3164_ = v___x_3153_;
goto v_reusejp_3163_;
}
else
{
lean_object* v_reuseFailAlloc_3168_; 
v_reuseFailAlloc_3168_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3168_, 0, v___x_3041_);
lean_ctor_set(v_reuseFailAlloc_3168_, 1, v_k_3150_);
lean_ctor_set(v_reuseFailAlloc_3168_, 2, v_v_3151_);
lean_ctor_set(v_reuseFailAlloc_3168_, 3, v_r_3131_);
lean_ctor_set(v_reuseFailAlloc_3168_, 4, v_r_3131_);
v___x_3164_ = v_reuseFailAlloc_3168_;
goto v_reusejp_3163_;
}
v_reusejp_3163_:
{
lean_object* v___x_3166_; 
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 4, v___x_3164_);
lean_ctor_set(v___x_2561_, 3, v___x_3162_);
lean_ctor_set(v___x_2561_, 2, v_v_3156_);
lean_ctor_set(v___x_2561_, 1, v_k_3155_);
lean_ctor_set(v___x_2561_, 0, v___x_3160_);
v___x_3166_ = v___x_2561_;
goto v_reusejp_3165_;
}
else
{
lean_object* v_reuseFailAlloc_3167_; 
v_reuseFailAlloc_3167_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3167_, 0, v___x_3160_);
lean_ctor_set(v_reuseFailAlloc_3167_, 1, v_k_3155_);
lean_ctor_set(v_reuseFailAlloc_3167_, 2, v_v_3156_);
lean_ctor_set(v_reuseFailAlloc_3167_, 3, v___x_3162_);
lean_ctor_set(v_reuseFailAlloc_3167_, 4, v___x_3164_);
v___x_3166_ = v_reuseFailAlloc_3167_;
goto v_reusejp_3165_;
}
v_reusejp_3165_:
{
return v___x_3166_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_3178_; 
v_r_3178_ = lean_ctor_get(v_r_2559_, 4);
lean_inc(v_r_3178_);
if (lean_obj_tag(v_r_3178_) == 0)
{
lean_object* v_k_3179_; lean_object* v_v_3180_; lean_object* v___x_3182_; uint8_t v_isShared_3183_; uint8_t v_isSharedCheck_3191_; 
v_k_3179_ = lean_ctor_get(v_r_2559_, 1);
v_v_3180_ = lean_ctor_get(v_r_2559_, 2);
v_isSharedCheck_3191_ = !lean_is_exclusive(v_r_2559_);
if (v_isSharedCheck_3191_ == 0)
{
lean_object* v_unused_3192_; lean_object* v_unused_3193_; lean_object* v_unused_3194_; 
v_unused_3192_ = lean_ctor_get(v_r_2559_, 4);
lean_dec(v_unused_3192_);
v_unused_3193_ = lean_ctor_get(v_r_2559_, 3);
lean_dec(v_unused_3193_);
v_unused_3194_ = lean_ctor_get(v_r_2559_, 0);
lean_dec(v_unused_3194_);
v___x_3182_ = v_r_2559_;
v_isShared_3183_ = v_isSharedCheck_3191_;
goto v_resetjp_3181_;
}
else
{
lean_inc(v_v_3180_);
lean_inc(v_k_3179_);
lean_dec(v_r_2559_);
v___x_3182_ = lean_box(0);
v_isShared_3183_ = v_isSharedCheck_3191_;
goto v_resetjp_3181_;
}
v_resetjp_3181_:
{
lean_object* v___x_3184_; lean_object* v___x_3186_; 
v___x_3184_ = lean_unsigned_to_nat(3u);
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 4, v_l_3130_);
lean_ctor_set(v___x_3182_, 2, v_v_2557_);
lean_ctor_set(v___x_3182_, 1, v_k_2556_);
lean_ctor_set(v___x_3182_, 0, v___x_3041_);
v___x_3186_ = v___x_3182_;
goto v_reusejp_3185_;
}
else
{
lean_object* v_reuseFailAlloc_3190_; 
v_reuseFailAlloc_3190_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3190_, 0, v___x_3041_);
lean_ctor_set(v_reuseFailAlloc_3190_, 1, v_k_2556_);
lean_ctor_set(v_reuseFailAlloc_3190_, 2, v_v_2557_);
lean_ctor_set(v_reuseFailAlloc_3190_, 3, v_l_3130_);
lean_ctor_set(v_reuseFailAlloc_3190_, 4, v_l_3130_);
v___x_3186_ = v_reuseFailAlloc_3190_;
goto v_reusejp_3185_;
}
v_reusejp_3185_:
{
lean_object* v___x_3188_; 
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 4, v_r_3178_);
lean_ctor_set(v___x_2561_, 3, v___x_3186_);
lean_ctor_set(v___x_2561_, 2, v_v_3180_);
lean_ctor_set(v___x_2561_, 1, v_k_3179_);
lean_ctor_set(v___x_2561_, 0, v___x_3184_);
v___x_3188_ = v___x_2561_;
goto v_reusejp_3187_;
}
else
{
lean_object* v_reuseFailAlloc_3189_; 
v_reuseFailAlloc_3189_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3189_, 0, v___x_3184_);
lean_ctor_set(v_reuseFailAlloc_3189_, 1, v_k_3179_);
lean_ctor_set(v_reuseFailAlloc_3189_, 2, v_v_3180_);
lean_ctor_set(v_reuseFailAlloc_3189_, 3, v___x_3186_);
lean_ctor_set(v_reuseFailAlloc_3189_, 4, v_r_3178_);
v___x_3188_ = v_reuseFailAlloc_3189_;
goto v_reusejp_3187_;
}
v_reusejp_3187_:
{
return v___x_3188_;
}
}
}
}
else
{
lean_object* v_size_3195_; lean_object* v_k_3196_; lean_object* v_v_3197_; lean_object* v___x_3199_; uint8_t v_isShared_3200_; uint8_t v_isSharedCheck_3208_; 
v_size_3195_ = lean_ctor_get(v_r_2559_, 0);
v_k_3196_ = lean_ctor_get(v_r_2559_, 1);
v_v_3197_ = lean_ctor_get(v_r_2559_, 2);
v_isSharedCheck_3208_ = !lean_is_exclusive(v_r_2559_);
if (v_isSharedCheck_3208_ == 0)
{
lean_object* v_unused_3209_; lean_object* v_unused_3210_; 
v_unused_3209_ = lean_ctor_get(v_r_2559_, 4);
lean_dec(v_unused_3209_);
v_unused_3210_ = lean_ctor_get(v_r_2559_, 3);
lean_dec(v_unused_3210_);
v___x_3199_ = v_r_2559_;
v_isShared_3200_ = v_isSharedCheck_3208_;
goto v_resetjp_3198_;
}
else
{
lean_inc(v_v_3197_);
lean_inc(v_k_3196_);
lean_inc(v_size_3195_);
lean_dec(v_r_2559_);
v___x_3199_ = lean_box(0);
v_isShared_3200_ = v_isSharedCheck_3208_;
goto v_resetjp_3198_;
}
v_resetjp_3198_:
{
lean_object* v___x_3202_; 
if (v_isShared_3200_ == 0)
{
lean_ctor_set(v___x_3199_, 3, v_r_3178_);
v___x_3202_ = v___x_3199_;
goto v_reusejp_3201_;
}
else
{
lean_object* v_reuseFailAlloc_3207_; 
v_reuseFailAlloc_3207_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3207_, 0, v_size_3195_);
lean_ctor_set(v_reuseFailAlloc_3207_, 1, v_k_3196_);
lean_ctor_set(v_reuseFailAlloc_3207_, 2, v_v_3197_);
lean_ctor_set(v_reuseFailAlloc_3207_, 3, v_r_3178_);
lean_ctor_set(v_reuseFailAlloc_3207_, 4, v_r_3178_);
v___x_3202_ = v_reuseFailAlloc_3207_;
goto v_reusejp_3201_;
}
v_reusejp_3201_:
{
lean_object* v___x_3203_; lean_object* v___x_3205_; 
v___x_3203_ = lean_unsigned_to_nat(2u);
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 4, v___x_3202_);
lean_ctor_set(v___x_2561_, 3, v_r_3178_);
lean_ctor_set(v___x_2561_, 0, v___x_3203_);
v___x_3205_ = v___x_2561_;
goto v_reusejp_3204_;
}
else
{
lean_object* v_reuseFailAlloc_3206_; 
v_reuseFailAlloc_3206_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3206_, 0, v___x_3203_);
lean_ctor_set(v_reuseFailAlloc_3206_, 1, v_k_2556_);
lean_ctor_set(v_reuseFailAlloc_3206_, 2, v_v_2557_);
lean_ctor_set(v_reuseFailAlloc_3206_, 3, v_r_3178_);
lean_ctor_set(v_reuseFailAlloc_3206_, 4, v___x_3202_);
v___x_3205_ = v_reuseFailAlloc_3206_;
goto v_reusejp_3204_;
}
v_reusejp_3204_:
{
return v___x_3205_;
}
}
}
}
}
}
else
{
lean_object* v___x_3212_; 
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 3, v_r_2559_);
lean_ctor_set(v___x_2561_, 0, v___x_3041_);
v___x_3212_ = v___x_2561_;
goto v_reusejp_3211_;
}
else
{
lean_object* v_reuseFailAlloc_3213_; 
v_reuseFailAlloc_3213_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3213_, 0, v___x_3041_);
lean_ctor_set(v_reuseFailAlloc_3213_, 1, v_k_2556_);
lean_ctor_set(v_reuseFailAlloc_3213_, 2, v_v_2557_);
lean_ctor_set(v_reuseFailAlloc_3213_, 3, v_r_2559_);
lean_ctor_set(v_reuseFailAlloc_3213_, 4, v_r_2559_);
v___x_3212_ = v_reuseFailAlloc_3213_;
goto v_reusejp_3211_;
}
v_reusejp_3211_:
{
return v___x_3212_;
}
}
}
}
}
}
else
{
return v_t_2555_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg___boxed(lean_object* v_k_3216_, lean_object* v_t_3217_){
_start:
{
lean_object* v_res_3218_; 
v_res_3218_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_3216_, v_t_3217_);
lean_dec(v_k_3216_);
return v_res_3218_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_eraseJoinPointDecl(lean_object* v_ctx_3219_, lean_object* v_j_3220_){
_start:
{
lean_object* v_vars_3221_; lean_object* v_jps_3222_; lean_object* v___x_3224_; uint8_t v_isShared_3225_; uint8_t v_isSharedCheck_3230_; 
v_vars_3221_ = lean_ctor_get(v_ctx_3219_, 0);
v_jps_3222_ = lean_ctor_get(v_ctx_3219_, 1);
v_isSharedCheck_3230_ = !lean_is_exclusive(v_ctx_3219_);
if (v_isSharedCheck_3230_ == 0)
{
v___x_3224_ = v_ctx_3219_;
v_isShared_3225_ = v_isSharedCheck_3230_;
goto v_resetjp_3223_;
}
else
{
lean_inc(v_jps_3222_);
lean_inc(v_vars_3221_);
lean_dec(v_ctx_3219_);
v___x_3224_ = lean_box(0);
v_isShared_3225_ = v_isSharedCheck_3230_;
goto v_resetjp_3223_;
}
v_resetjp_3223_:
{
lean_object* v___x_3226_; lean_object* v___x_3228_; 
v___x_3226_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_j_3220_, v_jps_3222_);
if (v_isShared_3225_ == 0)
{
lean_ctor_set(v___x_3224_, 1, v___x_3226_);
v___x_3228_ = v___x_3224_;
goto v_reusejp_3227_;
}
else
{
lean_object* v_reuseFailAlloc_3229_; 
v_reuseFailAlloc_3229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3229_, 0, v_vars_3221_);
lean_ctor_set(v_reuseFailAlloc_3229_, 1, v___x_3226_);
v___x_3228_ = v_reuseFailAlloc_3229_;
goto v_reusejp_3227_;
}
v_reusejp_3227_:
{
return v___x_3228_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_eraseJoinPointDecl___boxed(lean_object* v_ctx_3231_, lean_object* v_j_3232_){
_start:
{
lean_object* v_res_3233_; 
v_res_3233_ = l_Lean_IR_LocalContext_eraseJoinPointDecl(v_ctx_3231_, v_j_3232_);
lean_dec(v_j_3232_);
return v_res_3233_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0(lean_object* v_00_u03b2_3234_, lean_object* v_k_3235_, lean_object* v_t_3236_, lean_object* v_h_3237_){
_start:
{
lean_object* v___x_3238_; 
v___x_3238_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___redArg(v_k_3235_, v_t_3236_);
return v___x_3238_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0___boxed(lean_object* v_00_u03b2_3239_, lean_object* v_k_3240_, lean_object* v_t_3241_, lean_object* v_h_3242_){
_start:
{
lean_object* v_res_3243_; 
v_res_3243_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_IR_LocalContext_eraseJoinPointDecl_spec__0(v_00_u03b2_3239_, v_k_3240_, v_t_3241_, v_h_3242_);
lean_dec(v_k_3240_);
return v_res_3243_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getType(lean_object* v_ctx_3244_, lean_object* v_x_3245_){
_start:
{
lean_object* v_vars_3246_; lean_object* v___x_3247_; 
v_vars_3246_ = lean_ctor_get(v_ctx_3244_, 0);
v___x_3247_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_3246_, v_x_3245_);
if (lean_obj_tag(v___x_3247_) == 1)
{
lean_object* v_val_3248_; lean_object* v___x_3250_; uint8_t v_isShared_3251_; uint8_t v_isSharedCheck_3256_; 
v_val_3248_ = lean_ctor_get(v___x_3247_, 0);
v_isSharedCheck_3256_ = !lean_is_exclusive(v___x_3247_);
if (v_isSharedCheck_3256_ == 0)
{
v___x_3250_ = v___x_3247_;
v_isShared_3251_ = v_isSharedCheck_3256_;
goto v_resetjp_3249_;
}
else
{
lean_inc(v_val_3248_);
lean_dec(v___x_3247_);
v___x_3250_ = lean_box(0);
v_isShared_3251_ = v_isSharedCheck_3256_;
goto v_resetjp_3249_;
}
v_resetjp_3249_:
{
lean_object* v_a_3252_; lean_object* v___x_3254_; 
v_a_3252_ = lean_ctor_get(v_val_3248_, 0);
lean_inc(v_a_3252_);
lean_dec(v_val_3248_);
if (v_isShared_3251_ == 0)
{
lean_ctor_set(v___x_3250_, 0, v_a_3252_);
v___x_3254_ = v___x_3250_;
goto v_reusejp_3253_;
}
else
{
lean_object* v_reuseFailAlloc_3255_; 
v_reuseFailAlloc_3255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3255_, 0, v_a_3252_);
v___x_3254_ = v_reuseFailAlloc_3255_;
goto v_reusejp_3253_;
}
v_reusejp_3253_:
{
return v___x_3254_;
}
}
}
else
{
lean_object* v___x_3257_; 
lean_dec(v___x_3247_);
v___x_3257_ = lean_box(0);
return v___x_3257_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getType___boxed(lean_object* v_ctx_3258_, lean_object* v_x_3259_){
_start:
{
lean_object* v_res_3260_; 
v_res_3260_ = l_Lean_IR_LocalContext_getType(v_ctx_3258_, v_x_3259_);
lean_dec(v_x_3259_);
lean_dec_ref(v_ctx_3258_);
return v_res_3260_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getValue(lean_object* v_ctx_3261_, lean_object* v_x_3262_){
_start:
{
lean_object* v_vars_3263_; lean_object* v___x_3264_; 
v_vars_3263_ = lean_ctor_get(v_ctx_3261_, 0);
v___x_3264_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_vars_3263_, v_x_3262_);
if (lean_obj_tag(v___x_3264_) == 1)
{
lean_object* v_val_3265_; lean_object* v___x_3267_; uint8_t v_isShared_3268_; uint8_t v_isSharedCheck_3274_; 
v_val_3265_ = lean_ctor_get(v___x_3264_, 0);
v_isSharedCheck_3274_ = !lean_is_exclusive(v___x_3264_);
if (v_isSharedCheck_3274_ == 0)
{
v___x_3267_ = v___x_3264_;
v_isShared_3268_ = v_isSharedCheck_3274_;
goto v_resetjp_3266_;
}
else
{
lean_inc(v_val_3265_);
lean_dec(v___x_3264_);
v___x_3267_ = lean_box(0);
v_isShared_3268_ = v_isSharedCheck_3274_;
goto v_resetjp_3266_;
}
v_resetjp_3266_:
{
if (lean_obj_tag(v_val_3265_) == 1)
{
lean_object* v_a_3269_; lean_object* v___x_3271_; 
v_a_3269_ = lean_ctor_get(v_val_3265_, 1);
lean_inc_ref(v_a_3269_);
lean_dec_ref_known(v_val_3265_, 2);
if (v_isShared_3268_ == 0)
{
lean_ctor_set(v___x_3267_, 0, v_a_3269_);
v___x_3271_ = v___x_3267_;
goto v_reusejp_3270_;
}
else
{
lean_object* v_reuseFailAlloc_3272_; 
v_reuseFailAlloc_3272_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3272_, 0, v_a_3269_);
v___x_3271_ = v_reuseFailAlloc_3272_;
goto v_reusejp_3270_;
}
v_reusejp_3270_:
{
return v___x_3271_;
}
}
else
{
lean_object* v___x_3273_; 
lean_del_object(v___x_3267_);
lean_dec(v_val_3265_);
v___x_3273_ = lean_box(0);
return v___x_3273_;
}
}
}
else
{
lean_object* v___x_3275_; 
lean_dec(v___x_3264_);
v___x_3275_ = lean_box(0);
return v___x_3275_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LocalContext_getValue___boxed(lean_object* v_ctx_3276_, lean_object* v_x_3277_){
_start:
{
lean_object* v_res_3278_; 
v_res_3278_ = l_Lean_IR_LocalContext_getValue(v_ctx_3276_, v_x_3277_);
lean_dec(v_x_3277_);
lean_dec_ref(v_ctx_3276_);
return v_res_3278_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_VarId_alphaEqv(lean_object* v_00_u03c1_3279_, lean_object* v_v_u2081_3280_, lean_object* v_v_u2082_3281_){
_start:
{
lean_object* v___x_3282_; 
v___x_3282_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_LocalContext_getJPBody_spec__0___redArg(v_00_u03c1_3279_, v_v_u2081_3280_);
if (lean_obj_tag(v___x_3282_) == 0)
{
uint8_t v___x_3283_; 
v___x_3283_ = lean_nat_dec_eq(v_v_u2081_3280_, v_v_u2082_3281_);
return v___x_3283_;
}
else
{
lean_object* v_val_3284_; uint8_t v___x_3285_; 
v_val_3284_ = lean_ctor_get(v___x_3282_, 0);
lean_inc(v_val_3284_);
lean_dec_ref_known(v___x_3282_, 1);
v___x_3285_ = lean_nat_dec_eq(v_val_3284_, v_v_u2082_3281_);
lean_dec(v_val_3284_);
return v___x_3285_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_VarId_alphaEqv___boxed(lean_object* v_00_u03c1_3286_, lean_object* v_v_u2081_3287_, lean_object* v_v_u2082_3288_){
_start:
{
uint8_t v_res_3289_; lean_object* v_r_3290_; 
v_res_3289_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3286_, v_v_u2081_3287_, v_v_u2082_3288_);
lean_dec(v_v_u2082_3288_);
lean_dec(v_v_u2081_3287_);
lean_dec(v_00_u03c1_3286_);
v_r_3290_ = lean_box(v_res_3289_);
return v_r_3290_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Arg_alphaEqv(lean_object* v_00_u03c1_3293_, lean_object* v_x_3294_, lean_object* v_x_3295_){
_start:
{
if (lean_obj_tag(v_x_3294_) == 0)
{
if (lean_obj_tag(v_x_3295_) == 0)
{
lean_object* v_id_3296_; lean_object* v_id_3297_; uint8_t v___x_3298_; 
v_id_3296_ = lean_ctor_get(v_x_3294_, 0);
v_id_3297_ = lean_ctor_get(v_x_3295_, 0);
v___x_3298_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3293_, v_id_3296_, v_id_3297_);
return v___x_3298_;
}
else
{
uint8_t v___x_3299_; 
v___x_3299_ = 0;
return v___x_3299_;
}
}
else
{
if (lean_obj_tag(v_x_3295_) == 1)
{
uint8_t v___x_3300_; 
v___x_3300_ = 1;
return v___x_3300_;
}
else
{
uint8_t v___x_3301_; 
v___x_3301_ = 0;
return v___x_3301_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Arg_alphaEqv___boxed(lean_object* v_00_u03c1_3302_, lean_object* v_x_3303_, lean_object* v_x_3304_){
_start:
{
uint8_t v_res_3305_; lean_object* v_r_3306_; 
v_res_3305_ = l_Lean_IR_Arg_alphaEqv(v_00_u03c1_3302_, v_x_3303_, v_x_3304_);
lean_dec(v_x_3304_);
lean_dec(v_x_3303_);
lean_dec(v_00_u03c1_3302_);
v_r_3306_ = lean_box(v_res_3305_);
return v_r_3306_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(lean_object* v_00_u03c1_3309_, lean_object* v_xs_3310_, lean_object* v_ys_3311_, lean_object* v_x_3312_){
_start:
{
lean_object* v_zero_3313_; uint8_t v_isZero_3314_; 
v_zero_3313_ = lean_unsigned_to_nat(0u);
v_isZero_3314_ = lean_nat_dec_eq(v_x_3312_, v_zero_3313_);
if (v_isZero_3314_ == 1)
{
lean_dec(v_x_3312_);
return v_isZero_3314_;
}
else
{
lean_object* v_one_3315_; lean_object* v_n_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; uint8_t v___x_3319_; 
v_one_3315_ = lean_unsigned_to_nat(1u);
v_n_3316_ = lean_nat_sub(v_x_3312_, v_one_3315_);
lean_dec(v_x_3312_);
v___x_3317_ = lean_array_fget_borrowed(v_xs_3310_, v_n_3316_);
v___x_3318_ = lean_array_fget_borrowed(v_ys_3311_, v_n_3316_);
v___x_3319_ = l_Lean_IR_Arg_alphaEqv(v_00_u03c1_3309_, v___x_3317_, v___x_3318_);
if (v___x_3319_ == 0)
{
lean_dec(v_n_3316_);
return v___x_3319_;
}
else
{
v_x_3312_ = v_n_3316_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg___boxed(lean_object* v_00_u03c1_3321_, lean_object* v_xs_3322_, lean_object* v_ys_3323_, lean_object* v_x_3324_){
_start:
{
uint8_t v_res_3325_; lean_object* v_r_3326_; 
v_res_3325_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(v_00_u03c1_3321_, v_xs_3322_, v_ys_3323_, v_x_3324_);
lean_dec_ref(v_ys_3323_);
lean_dec_ref(v_xs_3322_);
lean_dec(v_00_u03c1_3321_);
v_r_3326_ = lean_box(v_res_3325_);
return v_r_3326_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_args_alphaEqv(lean_object* v_00_u03c1_3327_, lean_object* v_args_u2081_3328_, lean_object* v_args_u2082_3329_){
_start:
{
lean_object* v___x_3330_; lean_object* v___x_3331_; uint8_t v___x_3332_; 
v___x_3330_ = lean_array_get_size(v_args_u2081_3328_);
v___x_3331_ = lean_array_get_size(v_args_u2082_3329_);
v___x_3332_ = lean_nat_dec_eq(v___x_3330_, v___x_3331_);
if (v___x_3332_ == 0)
{
return v___x_3332_;
}
else
{
uint8_t v___x_3333_; 
v___x_3333_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(v_00_u03c1_3327_, v_args_u2081_3328_, v_args_u2082_3329_, v___x_3330_);
return v___x_3333_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_args_alphaEqv___boxed(lean_object* v_00_u03c1_3334_, lean_object* v_args_u2081_3335_, lean_object* v_args_u2082_3336_){
_start:
{
uint8_t v_res_3337_; lean_object* v_r_3338_; 
v_res_3337_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3334_, v_args_u2081_3335_, v_args_u2082_3336_);
lean_dec_ref(v_args_u2082_3336_);
lean_dec_ref(v_args_u2081_3335_);
lean_dec(v_00_u03c1_3334_);
v_r_3338_ = lean_box(v_res_3337_);
return v_r_3338_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0(lean_object* v_00_u03c1_3339_, lean_object* v_xs_3340_, lean_object* v_ys_3341_, lean_object* v_hsz_3342_, lean_object* v_x_3343_, lean_object* v_x_3344_){
_start:
{
uint8_t v___x_3345_; 
v___x_3345_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___redArg(v_00_u03c1_3339_, v_xs_3340_, v_ys_3341_, v_x_3343_);
return v___x_3345_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0___boxed(lean_object* v_00_u03c1_3346_, lean_object* v_xs_3347_, lean_object* v_ys_3348_, lean_object* v_hsz_3349_, lean_object* v_x_3350_, lean_object* v_x_3351_){
_start:
{
uint8_t v_res_3352_; lean_object* v_r_3353_; 
v_res_3352_ = l_Array_isEqvAux___at___00Lean_IR_args_alphaEqv_spec__0(v_00_u03c1_3346_, v_xs_3347_, v_ys_3348_, v_hsz_3349_, v_x_3350_, v_x_3351_);
lean_dec_ref(v_ys_3348_);
lean_dec_ref(v_xs_3347_);
lean_dec(v_00_u03c1_3346_);
v_r_3353_ = lean_box(v_res_3352_);
return v_r_3353_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Expr_alphaEqv(lean_object* v_00_u03c1_3356_, lean_object* v_x_3357_, lean_object* v_x_3358_){
_start:
{
lean_object* v_n_u2081_3360_; lean_object* v_x_u2081_3361_; lean_object* v_n_u2082_3362_; lean_object* v_x_u2082_3363_; lean_object* v_c_u2081_3367_; lean_object* v_ys_u2081_3368_; lean_object* v_c_u2082_3369_; lean_object* v_ys_u2082_3370_; 
switch(lean_obj_tag(v_x_3357_))
{
case 0:
{
if (lean_obj_tag(v_x_3358_) == 0)
{
lean_object* v_i_3373_; lean_object* v_ys_3374_; lean_object* v_i_3375_; lean_object* v_ys_3376_; uint8_t v___x_3377_; 
v_i_3373_ = lean_ctor_get(v_x_3357_, 0);
v_ys_3374_ = lean_ctor_get(v_x_3357_, 1);
v_i_3375_ = lean_ctor_get(v_x_3358_, 0);
v_ys_3376_ = lean_ctor_get(v_x_3358_, 1);
v___x_3377_ = l_Lean_IR_instBEqCtorInfo_beq(v_i_3373_, v_i_3375_);
if (v___x_3377_ == 0)
{
return v___x_3377_;
}
else
{
uint8_t v___x_3378_; 
v___x_3378_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3356_, v_ys_3374_, v_ys_3376_);
return v___x_3378_;
}
}
else
{
uint8_t v___x_3379_; 
v___x_3379_ = 0;
return v___x_3379_;
}
}
case 1:
{
if (lean_obj_tag(v_x_3358_) == 1)
{
lean_object* v_n_3380_; lean_object* v_x_3381_; lean_object* v_n_3382_; lean_object* v_x_3383_; 
v_n_3380_ = lean_ctor_get(v_x_3357_, 0);
v_x_3381_ = lean_ctor_get(v_x_3357_, 1);
v_n_3382_ = lean_ctor_get(v_x_3358_, 0);
v_x_3383_ = lean_ctor_get(v_x_3358_, 1);
v_n_u2081_3360_ = v_n_3380_;
v_x_u2081_3361_ = v_x_3381_;
v_n_u2082_3362_ = v_n_3382_;
v_x_u2082_3363_ = v_x_3383_;
goto v___jp_3359_;
}
else
{
uint8_t v___x_3384_; 
v___x_3384_ = 0;
return v___x_3384_;
}
}
case 2:
{
if (lean_obj_tag(v_x_3358_) == 2)
{
lean_object* v_x_3385_; lean_object* v_i_3386_; uint8_t v_updtHeader_3387_; lean_object* v_ys_3388_; lean_object* v_x_3389_; lean_object* v_i_3390_; uint8_t v_updtHeader_3391_; lean_object* v_ys_3392_; uint8_t v___x_3393_; 
v_x_3385_ = lean_ctor_get(v_x_3357_, 0);
v_i_3386_ = lean_ctor_get(v_x_3357_, 1);
v_updtHeader_3387_ = lean_ctor_get_uint8(v_x_3357_, sizeof(void*)*3);
v_ys_3388_ = lean_ctor_get(v_x_3357_, 2);
v_x_3389_ = lean_ctor_get(v_x_3358_, 0);
v_i_3390_ = lean_ctor_get(v_x_3358_, 1);
v_updtHeader_3391_ = lean_ctor_get_uint8(v_x_3358_, sizeof(void*)*3);
v_ys_3392_ = lean_ctor_get(v_x_3358_, 2);
v___x_3393_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3356_, v_x_3385_, v_x_3389_);
if (v___x_3393_ == 0)
{
return v___x_3393_;
}
else
{
uint8_t v___x_3394_; 
v___x_3394_ = l_Lean_IR_instBEqCtorInfo_beq(v_i_3386_, v_i_3390_);
if (v___x_3394_ == 0)
{
return v___x_3394_;
}
else
{
if (v_updtHeader_3391_ == 0)
{
if (v_updtHeader_3387_ == 0)
{
uint8_t v___x_3395_; 
v___x_3395_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3356_, v_ys_3388_, v_ys_3392_);
return v___x_3395_;
}
else
{
return v_updtHeader_3391_;
}
}
else
{
if (v_updtHeader_3387_ == 0)
{
return v_updtHeader_3387_;
}
else
{
uint8_t v___x_3396_; 
v___x_3396_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3356_, v_ys_3388_, v_ys_3392_);
return v___x_3396_;
}
}
}
}
}
else
{
uint8_t v___x_3397_; 
v___x_3397_ = 0;
return v___x_3397_;
}
}
case 3:
{
if (lean_obj_tag(v_x_3358_) == 3)
{
lean_object* v_i_3398_; lean_object* v_x_3399_; lean_object* v_i_3400_; lean_object* v_x_3401_; 
v_i_3398_ = lean_ctor_get(v_x_3357_, 0);
v_x_3399_ = lean_ctor_get(v_x_3357_, 1);
v_i_3400_ = lean_ctor_get(v_x_3358_, 0);
v_x_3401_ = lean_ctor_get(v_x_3358_, 1);
v_n_u2081_3360_ = v_i_3398_;
v_x_u2081_3361_ = v_x_3399_;
v_n_u2082_3362_ = v_i_3400_;
v_x_u2082_3363_ = v_x_3401_;
goto v___jp_3359_;
}
else
{
uint8_t v___x_3402_; 
v___x_3402_ = 0;
return v___x_3402_;
}
}
case 4:
{
if (lean_obj_tag(v_x_3358_) == 4)
{
lean_object* v_i_3403_; lean_object* v_x_3404_; lean_object* v_i_3405_; lean_object* v_x_3406_; 
v_i_3403_ = lean_ctor_get(v_x_3357_, 0);
v_x_3404_ = lean_ctor_get(v_x_3357_, 1);
v_i_3405_ = lean_ctor_get(v_x_3358_, 0);
v_x_3406_ = lean_ctor_get(v_x_3358_, 1);
v_n_u2081_3360_ = v_i_3403_;
v_x_u2081_3361_ = v_x_3404_;
v_n_u2082_3362_ = v_i_3405_;
v_x_u2082_3363_ = v_x_3406_;
goto v___jp_3359_;
}
else
{
uint8_t v___x_3407_; 
v___x_3407_ = 0;
return v___x_3407_;
}
}
case 5:
{
if (lean_obj_tag(v_x_3358_) == 5)
{
lean_object* v_n_3408_; lean_object* v_offset_3409_; lean_object* v_x_3410_; lean_object* v_n_3411_; lean_object* v_offset_3412_; lean_object* v_x_3413_; uint8_t v___x_3414_; 
v_n_3408_ = lean_ctor_get(v_x_3357_, 0);
v_offset_3409_ = lean_ctor_get(v_x_3357_, 1);
v_x_3410_ = lean_ctor_get(v_x_3357_, 2);
v_n_3411_ = lean_ctor_get(v_x_3358_, 0);
v_offset_3412_ = lean_ctor_get(v_x_3358_, 1);
v_x_3413_ = lean_ctor_get(v_x_3358_, 2);
v___x_3414_ = lean_nat_dec_eq(v_n_3408_, v_n_3411_);
if (v___x_3414_ == 0)
{
return v___x_3414_;
}
else
{
uint8_t v___x_3415_; 
v___x_3415_ = lean_nat_dec_eq(v_offset_3409_, v_offset_3412_);
if (v___x_3415_ == 0)
{
return v___x_3415_;
}
else
{
uint8_t v___x_3416_; 
v___x_3416_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3356_, v_x_3410_, v_x_3413_);
return v___x_3416_;
}
}
}
else
{
uint8_t v___x_3417_; 
v___x_3417_ = 0;
return v___x_3417_;
}
}
case 6:
{
if (lean_obj_tag(v_x_3358_) == 6)
{
lean_object* v_c_3418_; lean_object* v_ys_3419_; lean_object* v_c_3420_; lean_object* v_ys_3421_; 
v_c_3418_ = lean_ctor_get(v_x_3357_, 0);
v_ys_3419_ = lean_ctor_get(v_x_3357_, 1);
v_c_3420_ = lean_ctor_get(v_x_3358_, 0);
v_ys_3421_ = lean_ctor_get(v_x_3358_, 1);
v_c_u2081_3367_ = v_c_3418_;
v_ys_u2081_3368_ = v_ys_3419_;
v_c_u2082_3369_ = v_c_3420_;
v_ys_u2082_3370_ = v_ys_3421_;
goto v___jp_3366_;
}
else
{
uint8_t v___x_3422_; 
v___x_3422_ = 0;
return v___x_3422_;
}
}
case 7:
{
if (lean_obj_tag(v_x_3358_) == 7)
{
lean_object* v_c_3423_; lean_object* v_ys_3424_; lean_object* v_c_3425_; lean_object* v_ys_3426_; 
v_c_3423_ = lean_ctor_get(v_x_3357_, 0);
v_ys_3424_ = lean_ctor_get(v_x_3357_, 1);
v_c_3425_ = lean_ctor_get(v_x_3358_, 0);
v_ys_3426_ = lean_ctor_get(v_x_3358_, 1);
v_c_u2081_3367_ = v_c_3423_;
v_ys_u2081_3368_ = v_ys_3424_;
v_c_u2082_3369_ = v_c_3425_;
v_ys_u2082_3370_ = v_ys_3426_;
goto v___jp_3366_;
}
else
{
uint8_t v___x_3427_; 
v___x_3427_ = 0;
return v___x_3427_;
}
}
case 8:
{
if (lean_obj_tag(v_x_3358_) == 8)
{
lean_object* v_x_3428_; lean_object* v_ys_3429_; lean_object* v_x_3430_; lean_object* v_ys_3431_; uint8_t v___x_3432_; 
v_x_3428_ = lean_ctor_get(v_x_3357_, 0);
v_ys_3429_ = lean_ctor_get(v_x_3357_, 1);
v_x_3430_ = lean_ctor_get(v_x_3358_, 0);
v_ys_3431_ = lean_ctor_get(v_x_3358_, 1);
v___x_3432_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3356_, v_x_3428_, v_x_3430_);
if (v___x_3432_ == 0)
{
return v___x_3432_;
}
else
{
uint8_t v___x_3433_; 
v___x_3433_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3356_, v_ys_3429_, v_ys_3431_);
return v___x_3433_;
}
}
else
{
uint8_t v___x_3434_; 
v___x_3434_ = 0;
return v___x_3434_;
}
}
case 9:
{
if (lean_obj_tag(v_x_3358_) == 9)
{
lean_object* v_ty_3435_; lean_object* v_x_3436_; lean_object* v_ty_3437_; lean_object* v_x_3438_; uint8_t v___x_3439_; 
v_ty_3435_ = lean_ctor_get(v_x_3357_, 0);
v_x_3436_ = lean_ctor_get(v_x_3357_, 1);
v_ty_3437_ = lean_ctor_get(v_x_3358_, 0);
v_x_3438_ = lean_ctor_get(v_x_3358_, 1);
v___x_3439_ = l_Lean_IR_instBEqIRType_beq(v_ty_3435_, v_ty_3437_);
if (v___x_3439_ == 0)
{
return v___x_3439_;
}
else
{
uint8_t v___x_3440_; 
v___x_3440_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3356_, v_x_3436_, v_x_3438_);
return v___x_3440_;
}
}
else
{
uint8_t v___x_3441_; 
v___x_3441_ = 0;
return v___x_3441_;
}
}
case 10:
{
if (lean_obj_tag(v_x_3358_) == 10)
{
lean_object* v_x_3442_; lean_object* v_x_3443_; uint8_t v___x_3444_; 
v_x_3442_ = lean_ctor_get(v_x_3357_, 0);
v_x_3443_ = lean_ctor_get(v_x_3358_, 0);
v___x_3444_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3356_, v_x_3442_, v_x_3443_);
return v___x_3444_;
}
else
{
uint8_t v___x_3445_; 
v___x_3445_ = 0;
return v___x_3445_;
}
}
case 11:
{
if (lean_obj_tag(v_x_3358_) == 11)
{
lean_object* v_v_3446_; lean_object* v_v_3447_; uint8_t v___x_3448_; 
v_v_3446_ = lean_ctor_get(v_x_3357_, 0);
v_v_3447_ = lean_ctor_get(v_x_3358_, 0);
v___x_3448_ = l_Lean_IR_instBEqLitVal_beq(v_v_3446_, v_v_3447_);
return v___x_3448_;
}
else
{
uint8_t v___x_3449_; 
v___x_3449_ = 0;
return v___x_3449_;
}
}
default: 
{
if (lean_obj_tag(v_x_3358_) == 12)
{
lean_object* v_x_3450_; lean_object* v_x_3451_; uint8_t v___x_3452_; 
v_x_3450_ = lean_ctor_get(v_x_3357_, 0);
v_x_3451_ = lean_ctor_get(v_x_3358_, 0);
v___x_3452_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3356_, v_x_3450_, v_x_3451_);
return v___x_3452_;
}
else
{
uint8_t v___x_3453_; 
v___x_3453_ = 0;
return v___x_3453_;
}
}
}
v___jp_3359_:
{
uint8_t v___x_3364_; 
v___x_3364_ = lean_nat_dec_eq(v_n_u2081_3360_, v_n_u2082_3362_);
if (v___x_3364_ == 0)
{
return v___x_3364_;
}
else
{
uint8_t v___x_3365_; 
v___x_3365_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3356_, v_x_u2081_3361_, v_x_u2082_3363_);
return v___x_3365_;
}
}
v___jp_3366_:
{
uint8_t v___x_3371_; 
v___x_3371_ = lean_name_eq(v_c_u2081_3367_, v_c_u2082_3369_);
if (v___x_3371_ == 0)
{
return v___x_3371_;
}
else
{
uint8_t v___x_3372_; 
v___x_3372_ = l_Lean_IR_args_alphaEqv(v_00_u03c1_3356_, v_ys_u2081_3368_, v_ys_u2082_3370_);
return v___x_3372_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Expr_alphaEqv___boxed(lean_object* v_00_u03c1_3454_, lean_object* v_x_3455_, lean_object* v_x_3456_){
_start:
{
uint8_t v_res_3457_; lean_object* v_r_3458_; 
v_res_3457_ = l_Lean_IR_Expr_alphaEqv(v_00_u03c1_3454_, v_x_3455_, v_x_3456_);
lean_dec_ref(v_x_3456_);
lean_dec_ref(v_x_3455_);
lean_dec(v_00_u03c1_3454_);
v_r_3458_ = lean_box(v_res_3457_);
return v_r_3458_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addVarRename(lean_object* v_00_u03c1_3461_, lean_object* v_x_u2081_3462_, lean_object* v_x_u2082_3463_){
_start:
{
uint8_t v___x_3464_; 
v___x_3464_ = lean_nat_dec_eq(v_x_u2081_3462_, v_x_u2082_3463_);
if (v___x_3464_ == 0)
{
lean_object* v___x_3465_; 
v___x_3465_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_mkIndexSet_spec__1___redArg(v_x_u2081_3462_, v_x_u2082_3463_, v_00_u03c1_3461_);
return v___x_3465_;
}
else
{
lean_dec(v_x_u2082_3463_);
lean_dec(v_x_u2081_3462_);
return v_00_u03c1_3461_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addParamRename(lean_object* v_00_u03c1_3466_, lean_object* v_p_u2081_3467_, lean_object* v_p_u2082_3468_){
_start:
{
lean_object* v_x_3469_; uint8_t v_borrow_3470_; lean_object* v_ty_3471_; lean_object* v_x_3472_; uint8_t v_borrow_3473_; lean_object* v_ty_3474_; uint8_t v___x_3478_; 
v_x_3469_ = lean_ctor_get(v_p_u2081_3467_, 0);
lean_inc(v_x_3469_);
v_borrow_3470_ = lean_ctor_get_uint8(v_p_u2081_3467_, sizeof(void*)*2);
v_ty_3471_ = lean_ctor_get(v_p_u2081_3467_, 1);
lean_inc(v_ty_3471_);
lean_dec_ref(v_p_u2081_3467_);
v_x_3472_ = lean_ctor_get(v_p_u2082_3468_, 0);
lean_inc(v_x_3472_);
v_borrow_3473_ = lean_ctor_get_uint8(v_p_u2082_3468_, sizeof(void*)*2);
v_ty_3474_ = lean_ctor_get(v_p_u2082_3468_, 1);
lean_inc(v_ty_3474_);
lean_dec_ref(v_p_u2082_3468_);
v___x_3478_ = l_Lean_IR_instBEqIRType_beq(v_ty_3471_, v_ty_3474_);
lean_dec(v_ty_3474_);
lean_dec(v_ty_3471_);
if (v___x_3478_ == 0)
{
lean_object* v___x_3479_; 
lean_dec(v_x_3472_);
lean_dec(v_x_3469_);
lean_dec(v_00_u03c1_3466_);
v___x_3479_ = lean_box(0);
return v___x_3479_;
}
else
{
if (v_borrow_3473_ == 0)
{
if (v_borrow_3470_ == 0)
{
goto v___jp_3475_;
}
else
{
lean_object* v___x_3480_; 
lean_dec(v_x_3472_);
lean_dec(v_x_3469_);
lean_dec(v_00_u03c1_3466_);
v___x_3480_ = lean_box(0);
return v___x_3480_;
}
}
else
{
if (v_borrow_3470_ == 0)
{
lean_object* v___x_3481_; 
lean_dec(v_x_3472_);
lean_dec(v_x_3469_);
lean_dec(v_00_u03c1_3466_);
v___x_3481_ = lean_box(0);
return v___x_3481_;
}
else
{
goto v___jp_3475_;
}
}
}
v___jp_3475_:
{
lean_object* v___x_3476_; lean_object* v___x_3477_; 
v___x_3476_ = l_Lean_IR_addVarRename(v_00_u03c1_3466_, v_x_3469_, v_x_3472_);
v___x_3477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3477_, 0, v___x_3476_);
return v___x_3477_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(lean_object* v_upperBound_3482_, lean_object* v_ps_u2081_3483_, lean_object* v_ps_u2082_3484_, lean_object* v_a_3485_, lean_object* v_b_3486_){
_start:
{
uint8_t v___x_3487_; 
v___x_3487_ = lean_nat_dec_lt(v_a_3485_, v_upperBound_3482_);
if (v___x_3487_ == 0)
{
lean_object* v___x_3488_; 
lean_dec(v_a_3485_);
v___x_3488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3488_, 0, v_b_3486_);
return v___x_3488_;
}
else
{
lean_object* v___x_3489_; lean_object* v___x_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; 
v___x_3489_ = ((lean_object*)(l_Lean_IR_instInhabitedParam_default));
v___x_3490_ = lean_array_get_borrowed(v___x_3489_, v_ps_u2081_3483_, v_a_3485_);
v___x_3491_ = lean_array_get_borrowed(v___x_3489_, v_ps_u2082_3484_, v_a_3485_);
lean_inc(v___x_3491_);
lean_inc(v___x_3490_);
v___x_3492_ = l_Lean_IR_addParamRename(v_b_3486_, v___x_3490_, v___x_3491_);
if (lean_obj_tag(v___x_3492_) == 0)
{
lean_dec(v_a_3485_);
return v___x_3492_;
}
else
{
lean_object* v_val_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; 
v_val_3493_ = lean_ctor_get(v___x_3492_, 0);
lean_inc(v_val_3493_);
lean_dec_ref_known(v___x_3492_, 1);
v___x_3494_ = lean_unsigned_to_nat(1u);
v___x_3495_ = lean_nat_add(v_a_3485_, v___x_3494_);
lean_dec(v_a_3485_);
v_a_3485_ = v___x_3495_;
v_b_3486_ = v_val_3493_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg___boxed(lean_object* v_upperBound_3497_, lean_object* v_ps_u2081_3498_, lean_object* v_ps_u2082_3499_, lean_object* v_a_3500_, lean_object* v_b_3501_){
_start:
{
lean_object* v_res_3502_; 
v_res_3502_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(v_upperBound_3497_, v_ps_u2081_3498_, v_ps_u2082_3499_, v_a_3500_, v_b_3501_);
lean_dec_ref(v_ps_u2082_3499_);
lean_dec_ref(v_ps_u2081_3498_);
lean_dec(v_upperBound_3497_);
return v_res_3502_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addParamsRename(lean_object* v_00_u03c1_3503_, lean_object* v_ps_u2081_3504_, lean_object* v_ps_u2082_3505_){
_start:
{
lean_object* v___x_3506_; lean_object* v___x_3507_; uint8_t v___x_3508_; 
v___x_3506_ = lean_array_get_size(v_ps_u2081_3504_);
v___x_3507_ = lean_array_get_size(v_ps_u2082_3505_);
v___x_3508_ = lean_nat_dec_eq(v___x_3506_, v___x_3507_);
if (v___x_3508_ == 0)
{
lean_object* v___x_3509_; 
lean_dec(v_00_u03c1_3503_);
v___x_3509_ = lean_box(0);
return v___x_3509_;
}
else
{
lean_object* v___x_3510_; lean_object* v___x_3511_; 
v___x_3510_ = lean_unsigned_to_nat(0u);
v___x_3511_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(v___x_3506_, v_ps_u2081_3504_, v_ps_u2082_3505_, v___x_3510_, v_00_u03c1_3503_);
return v___x_3511_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addParamsRename___boxed(lean_object* v_00_u03c1_3512_, lean_object* v_ps_u2081_3513_, lean_object* v_ps_u2082_3514_){
_start:
{
lean_object* v_res_3515_; 
v_res_3515_ = l_Lean_IR_addParamsRename(v_00_u03c1_3512_, v_ps_u2081_3513_, v_ps_u2082_3514_);
lean_dec_ref(v_ps_u2082_3514_);
lean_dec_ref(v_ps_u2081_3513_);
return v_res_3515_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0(lean_object* v_upperBound_3516_, lean_object* v_ps_u2081_3517_, lean_object* v_ps_u2082_3518_, lean_object* v_inst_3519_, lean_object* v_R_3520_, lean_object* v_a_3521_, lean_object* v_b_3522_, lean_object* v_c_3523_){
_start:
{
lean_object* v___x_3524_; 
v___x_3524_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___redArg(v_upperBound_3516_, v_ps_u2081_3517_, v_ps_u2082_3518_, v_a_3521_, v_b_3522_);
return v___x_3524_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0___boxed(lean_object* v_upperBound_3525_, lean_object* v_ps_u2081_3526_, lean_object* v_ps_u2082_3527_, lean_object* v_inst_3528_, lean_object* v_R_3529_, lean_object* v_a_3530_, lean_object* v_b_3531_, lean_object* v_c_3532_){
_start:
{
lean_object* v_res_3533_; 
v_res_3533_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_addParamsRename_spec__0(v_upperBound_3525_, v_ps_u2081_3526_, v_ps_u2082_3527_, v_inst_3528_, v_R_3529_, v_a_3530_, v_b_3531_, v_c_3532_);
lean_dec_ref(v_ps_u2082_3527_);
lean_dec_ref(v_ps_u2081_3526_);
lean_dec(v_upperBound_3525_);
return v_res_3533_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_alphaEqv(lean_object* v_x_3534_, lean_object* v_x_3535_, lean_object* v_x_3536_){
_start:
{
uint8_t v___y_3538_; lean_object* v___y_3539_; lean_object* v___y_3540_; lean_object* v___y_3541_; uint8_t v___y_3542_; lean_object* v_00_u03c1_3546_; lean_object* v_x_u2081_3547_; lean_object* v_n_u2081_3548_; uint8_t v_c_u2081_3549_; uint8_t v_p_u2081_3550_; lean_object* v_b_u2081_3551_; lean_object* v_x_u2082_3552_; lean_object* v_n_u2082_3553_; uint8_t v_c_u2082_3554_; uint8_t v_p_u2082_3555_; lean_object* v_b_u2082_3556_; 
switch(lean_obj_tag(v_x_3535_))
{
case 0:
{
if (lean_obj_tag(v_x_3536_) == 0)
{
lean_object* v_x_3559_; lean_object* v_ty_3560_; lean_object* v_e_3561_; lean_object* v_b_3562_; lean_object* v_x_3563_; lean_object* v_ty_3564_; lean_object* v_e_3565_; lean_object* v_b_3566_; uint8_t v___x_3567_; 
v_x_3559_ = lean_ctor_get(v_x_3535_, 0);
lean_inc(v_x_3559_);
v_ty_3560_ = lean_ctor_get(v_x_3535_, 1);
lean_inc(v_ty_3560_);
v_e_3561_ = lean_ctor_get(v_x_3535_, 2);
lean_inc_ref(v_e_3561_);
v_b_3562_ = lean_ctor_get(v_x_3535_, 3);
lean_inc(v_b_3562_);
lean_dec_ref_known(v_x_3535_, 4);
v_x_3563_ = lean_ctor_get(v_x_3536_, 0);
lean_inc(v_x_3563_);
v_ty_3564_ = lean_ctor_get(v_x_3536_, 1);
lean_inc(v_ty_3564_);
v_e_3565_ = lean_ctor_get(v_x_3536_, 2);
lean_inc_ref(v_e_3565_);
v_b_3566_ = lean_ctor_get(v_x_3536_, 3);
lean_inc(v_b_3566_);
lean_dec_ref_known(v_x_3536_, 4);
v___x_3567_ = l_Lean_IR_instBEqIRType_beq(v_ty_3560_, v_ty_3564_);
lean_dec(v_ty_3564_);
lean_dec(v_ty_3560_);
if (v___x_3567_ == 0)
{
lean_dec(v_b_3566_);
lean_dec_ref(v_e_3565_);
lean_dec(v_x_3563_);
lean_dec(v_b_3562_);
lean_dec_ref(v_e_3561_);
lean_dec(v_x_3559_);
lean_dec(v_x_3534_);
return v___x_3567_;
}
else
{
uint8_t v___x_3568_; 
v___x_3568_ = l_Lean_IR_Expr_alphaEqv(v_x_3534_, v_e_3561_, v_e_3565_);
lean_dec_ref(v_e_3565_);
lean_dec_ref(v_e_3561_);
if (v___x_3568_ == 0)
{
lean_dec(v_b_3566_);
lean_dec(v_x_3563_);
lean_dec(v_b_3562_);
lean_dec(v_x_3559_);
lean_dec(v_x_3534_);
return v___x_3568_;
}
else
{
lean_object* v___x_3569_; 
v___x_3569_ = l_Lean_IR_addVarRename(v_x_3534_, v_x_3559_, v_x_3563_);
v_x_3534_ = v___x_3569_;
v_x_3535_ = v_b_3562_;
v_x_3536_ = v_b_3566_;
goto _start;
}
}
}
else
{
uint8_t v___x_3571_; 
lean_dec_ref_known(v_x_3535_, 4);
lean_dec(v_x_3536_);
lean_dec(v_x_3534_);
v___x_3571_ = 0;
return v___x_3571_;
}
}
case 1:
{
if (lean_obj_tag(v_x_3536_) == 1)
{
lean_object* v_j_3572_; lean_object* v_xs_3573_; lean_object* v_v_3574_; lean_object* v_b_3575_; lean_object* v_j_3576_; lean_object* v_xs_3577_; lean_object* v_v_3578_; lean_object* v_b_3579_; lean_object* v___x_3580_; 
v_j_3572_ = lean_ctor_get(v_x_3535_, 0);
lean_inc(v_j_3572_);
v_xs_3573_ = lean_ctor_get(v_x_3535_, 1);
lean_inc_ref(v_xs_3573_);
v_v_3574_ = lean_ctor_get(v_x_3535_, 2);
lean_inc(v_v_3574_);
v_b_3575_ = lean_ctor_get(v_x_3535_, 3);
lean_inc(v_b_3575_);
lean_dec_ref_known(v_x_3535_, 4);
v_j_3576_ = lean_ctor_get(v_x_3536_, 0);
lean_inc(v_j_3576_);
v_xs_3577_ = lean_ctor_get(v_x_3536_, 1);
lean_inc_ref(v_xs_3577_);
v_v_3578_ = lean_ctor_get(v_x_3536_, 2);
lean_inc(v_v_3578_);
v_b_3579_ = lean_ctor_get(v_x_3536_, 3);
lean_inc(v_b_3579_);
lean_dec_ref_known(v_x_3536_, 4);
lean_inc(v_x_3534_);
v___x_3580_ = l_Lean_IR_addParamsRename(v_x_3534_, v_xs_3573_, v_xs_3577_);
lean_dec_ref(v_xs_3577_);
lean_dec_ref(v_xs_3573_);
if (lean_obj_tag(v___x_3580_) == 0)
{
uint8_t v___x_3581_; 
lean_dec(v_b_3579_);
lean_dec(v_v_3578_);
lean_dec(v_j_3576_);
lean_dec(v_b_3575_);
lean_dec(v_v_3574_);
lean_dec(v_j_3572_);
lean_dec(v_x_3534_);
v___x_3581_ = 0;
return v___x_3581_;
}
else
{
lean_object* v_val_3582_; uint8_t v___x_3583_; 
v_val_3582_ = lean_ctor_get(v___x_3580_, 0);
lean_inc(v_val_3582_);
lean_dec_ref_known(v___x_3580_, 1);
v___x_3583_ = l_Lean_IR_FnBody_alphaEqv(v_val_3582_, v_v_3574_, v_v_3578_);
if (v___x_3583_ == 0)
{
lean_dec(v_b_3579_);
lean_dec(v_j_3576_);
lean_dec(v_b_3575_);
lean_dec(v_j_3572_);
lean_dec(v_x_3534_);
return v___x_3583_;
}
else
{
lean_object* v___x_3584_; 
v___x_3584_ = l_Lean_IR_addVarRename(v_x_3534_, v_j_3572_, v_j_3576_);
v_x_3534_ = v___x_3584_;
v_x_3535_ = v_b_3575_;
v_x_3536_ = v_b_3579_;
goto _start;
}
}
}
else
{
uint8_t v___x_3586_; 
lean_dec_ref_known(v_x_3535_, 4);
lean_dec(v_x_3536_);
lean_dec(v_x_3534_);
v___x_3586_ = 0;
return v___x_3586_;
}
}
case 2:
{
if (lean_obj_tag(v_x_3536_) == 2)
{
lean_object* v_x_3587_; lean_object* v_i_3588_; lean_object* v_y_3589_; lean_object* v_b_3590_; lean_object* v_x_3591_; lean_object* v_i_3592_; lean_object* v_y_3593_; lean_object* v_b_3594_; uint8_t v___x_3595_; 
v_x_3587_ = lean_ctor_get(v_x_3535_, 0);
lean_inc(v_x_3587_);
v_i_3588_ = lean_ctor_get(v_x_3535_, 1);
lean_inc(v_i_3588_);
v_y_3589_ = lean_ctor_get(v_x_3535_, 2);
lean_inc(v_y_3589_);
v_b_3590_ = lean_ctor_get(v_x_3535_, 3);
lean_inc(v_b_3590_);
lean_dec_ref_known(v_x_3535_, 4);
v_x_3591_ = lean_ctor_get(v_x_3536_, 0);
lean_inc(v_x_3591_);
v_i_3592_ = lean_ctor_get(v_x_3536_, 1);
lean_inc(v_i_3592_);
v_y_3593_ = lean_ctor_get(v_x_3536_, 2);
lean_inc(v_y_3593_);
v_b_3594_ = lean_ctor_get(v_x_3536_, 3);
lean_inc(v_b_3594_);
lean_dec_ref_known(v_x_3536_, 4);
v___x_3595_ = l_Lean_IR_VarId_alphaEqv(v_x_3534_, v_x_3587_, v_x_3591_);
lean_dec(v_x_3591_);
lean_dec(v_x_3587_);
if (v___x_3595_ == 0)
{
lean_dec(v_b_3594_);
lean_dec(v_y_3593_);
lean_dec(v_i_3592_);
lean_dec(v_b_3590_);
lean_dec(v_y_3589_);
lean_dec(v_i_3588_);
lean_dec(v_x_3534_);
return v___x_3595_;
}
else
{
uint8_t v___x_3596_; 
v___x_3596_ = lean_nat_dec_eq(v_i_3588_, v_i_3592_);
lean_dec(v_i_3592_);
lean_dec(v_i_3588_);
if (v___x_3596_ == 0)
{
lean_dec(v_b_3594_);
lean_dec(v_y_3593_);
lean_dec(v_b_3590_);
lean_dec(v_y_3589_);
lean_dec(v_x_3534_);
return v___x_3596_;
}
else
{
uint8_t v___x_3597_; 
v___x_3597_ = l_Lean_IR_Arg_alphaEqv(v_x_3534_, v_y_3589_, v_y_3593_);
lean_dec(v_y_3593_);
lean_dec(v_y_3589_);
if (v___x_3597_ == 0)
{
lean_dec(v_b_3594_);
lean_dec(v_b_3590_);
lean_dec(v_x_3534_);
return v___x_3597_;
}
else
{
v_x_3535_ = v_b_3590_;
v_x_3536_ = v_b_3594_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_3599_; 
lean_dec_ref_known(v_x_3535_, 4);
lean_dec(v_x_3536_);
lean_dec(v_x_3534_);
v___x_3599_ = 0;
return v___x_3599_;
}
}
case 3:
{
if (lean_obj_tag(v_x_3536_) == 3)
{
lean_object* v_x_3600_; lean_object* v_cidx_3601_; lean_object* v_b_3602_; lean_object* v_x_3603_; lean_object* v_cidx_3604_; lean_object* v_b_3605_; uint8_t v___x_3606_; 
v_x_3600_ = lean_ctor_get(v_x_3535_, 0);
lean_inc(v_x_3600_);
v_cidx_3601_ = lean_ctor_get(v_x_3535_, 1);
lean_inc(v_cidx_3601_);
v_b_3602_ = lean_ctor_get(v_x_3535_, 2);
lean_inc(v_b_3602_);
lean_dec_ref_known(v_x_3535_, 3);
v_x_3603_ = lean_ctor_get(v_x_3536_, 0);
lean_inc(v_x_3603_);
v_cidx_3604_ = lean_ctor_get(v_x_3536_, 1);
lean_inc(v_cidx_3604_);
v_b_3605_ = lean_ctor_get(v_x_3536_, 2);
lean_inc(v_b_3605_);
lean_dec_ref_known(v_x_3536_, 3);
v___x_3606_ = l_Lean_IR_VarId_alphaEqv(v_x_3534_, v_x_3600_, v_x_3603_);
lean_dec(v_x_3603_);
lean_dec(v_x_3600_);
if (v___x_3606_ == 0)
{
lean_dec(v_b_3605_);
lean_dec(v_cidx_3604_);
lean_dec(v_b_3602_);
lean_dec(v_cidx_3601_);
lean_dec(v_x_3534_);
return v___x_3606_;
}
else
{
uint8_t v___x_3607_; 
v___x_3607_ = lean_nat_dec_eq(v_cidx_3601_, v_cidx_3604_);
lean_dec(v_cidx_3604_);
lean_dec(v_cidx_3601_);
if (v___x_3607_ == 0)
{
lean_dec(v_b_3605_);
lean_dec(v_b_3602_);
lean_dec(v_x_3534_);
return v___x_3607_;
}
else
{
v_x_3535_ = v_b_3602_;
v_x_3536_ = v_b_3605_;
goto _start;
}
}
}
else
{
uint8_t v___x_3609_; 
lean_dec_ref_known(v_x_3535_, 3);
lean_dec(v_x_3536_);
lean_dec(v_x_3534_);
v___x_3609_ = 0;
return v___x_3609_;
}
}
case 4:
{
if (lean_obj_tag(v_x_3536_) == 4)
{
lean_object* v_x_3610_; lean_object* v_i_3611_; lean_object* v_y_3612_; lean_object* v_b_3613_; lean_object* v_x_3614_; lean_object* v_i_3615_; lean_object* v_y_3616_; lean_object* v_b_3617_; uint8_t v___x_3618_; 
v_x_3610_ = lean_ctor_get(v_x_3535_, 0);
lean_inc(v_x_3610_);
v_i_3611_ = lean_ctor_get(v_x_3535_, 1);
lean_inc(v_i_3611_);
v_y_3612_ = lean_ctor_get(v_x_3535_, 2);
lean_inc(v_y_3612_);
v_b_3613_ = lean_ctor_get(v_x_3535_, 3);
lean_inc(v_b_3613_);
lean_dec_ref_known(v_x_3535_, 4);
v_x_3614_ = lean_ctor_get(v_x_3536_, 0);
lean_inc(v_x_3614_);
v_i_3615_ = lean_ctor_get(v_x_3536_, 1);
lean_inc(v_i_3615_);
v_y_3616_ = lean_ctor_get(v_x_3536_, 2);
lean_inc(v_y_3616_);
v_b_3617_ = lean_ctor_get(v_x_3536_, 3);
lean_inc(v_b_3617_);
lean_dec_ref_known(v_x_3536_, 4);
v___x_3618_ = l_Lean_IR_VarId_alphaEqv(v_x_3534_, v_x_3610_, v_x_3614_);
lean_dec(v_x_3614_);
lean_dec(v_x_3610_);
if (v___x_3618_ == 0)
{
lean_dec(v_b_3617_);
lean_dec(v_y_3616_);
lean_dec(v_i_3615_);
lean_dec(v_b_3613_);
lean_dec(v_y_3612_);
lean_dec(v_i_3611_);
lean_dec(v_x_3534_);
return v___x_3618_;
}
else
{
uint8_t v___x_3619_; 
v___x_3619_ = lean_nat_dec_eq(v_i_3611_, v_i_3615_);
lean_dec(v_i_3615_);
lean_dec(v_i_3611_);
if (v___x_3619_ == 0)
{
lean_dec(v_b_3617_);
lean_dec(v_y_3616_);
lean_dec(v_b_3613_);
lean_dec(v_y_3612_);
lean_dec(v_x_3534_);
return v___x_3619_;
}
else
{
uint8_t v___x_3620_; 
v___x_3620_ = l_Lean_IR_VarId_alphaEqv(v_x_3534_, v_y_3612_, v_y_3616_);
lean_dec(v_y_3616_);
lean_dec(v_y_3612_);
if (v___x_3620_ == 0)
{
lean_dec(v_b_3617_);
lean_dec(v_b_3613_);
lean_dec(v_x_3534_);
return v___x_3620_;
}
else
{
v_x_3535_ = v_b_3613_;
v_x_3536_ = v_b_3617_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_3622_; 
lean_dec_ref_known(v_x_3535_, 4);
lean_dec(v_x_3536_);
lean_dec(v_x_3534_);
v___x_3622_ = 0;
return v___x_3622_;
}
}
case 5:
{
if (lean_obj_tag(v_x_3536_) == 5)
{
lean_object* v_x_3623_; lean_object* v_i_3624_; lean_object* v_offset_3625_; lean_object* v_y_3626_; lean_object* v_ty_3627_; lean_object* v_b_3628_; lean_object* v_x_3629_; lean_object* v_i_3630_; lean_object* v_offset_3631_; lean_object* v_y_3632_; lean_object* v_ty_3633_; lean_object* v_b_3634_; uint8_t v___x_3635_; 
v_x_3623_ = lean_ctor_get(v_x_3535_, 0);
lean_inc(v_x_3623_);
v_i_3624_ = lean_ctor_get(v_x_3535_, 1);
lean_inc(v_i_3624_);
v_offset_3625_ = lean_ctor_get(v_x_3535_, 2);
lean_inc(v_offset_3625_);
v_y_3626_ = lean_ctor_get(v_x_3535_, 3);
lean_inc(v_y_3626_);
v_ty_3627_ = lean_ctor_get(v_x_3535_, 4);
lean_inc(v_ty_3627_);
v_b_3628_ = lean_ctor_get(v_x_3535_, 5);
lean_inc(v_b_3628_);
lean_dec_ref_known(v_x_3535_, 6);
v_x_3629_ = lean_ctor_get(v_x_3536_, 0);
lean_inc(v_x_3629_);
v_i_3630_ = lean_ctor_get(v_x_3536_, 1);
lean_inc(v_i_3630_);
v_offset_3631_ = lean_ctor_get(v_x_3536_, 2);
lean_inc(v_offset_3631_);
v_y_3632_ = lean_ctor_get(v_x_3536_, 3);
lean_inc(v_y_3632_);
v_ty_3633_ = lean_ctor_get(v_x_3536_, 4);
lean_inc(v_ty_3633_);
v_b_3634_ = lean_ctor_get(v_x_3536_, 5);
lean_inc(v_b_3634_);
lean_dec_ref_known(v_x_3536_, 6);
v___x_3635_ = l_Lean_IR_VarId_alphaEqv(v_x_3534_, v_x_3623_, v_x_3629_);
lean_dec(v_x_3629_);
lean_dec(v_x_3623_);
if (v___x_3635_ == 0)
{
lean_dec(v_b_3634_);
lean_dec(v_ty_3633_);
lean_dec(v_y_3632_);
lean_dec(v_offset_3631_);
lean_dec(v_i_3630_);
lean_dec(v_b_3628_);
lean_dec(v_ty_3627_);
lean_dec(v_y_3626_);
lean_dec(v_offset_3625_);
lean_dec(v_i_3624_);
lean_dec(v_x_3534_);
return v___x_3635_;
}
else
{
uint8_t v___x_3636_; 
v___x_3636_ = lean_nat_dec_eq(v_i_3624_, v_i_3630_);
lean_dec(v_i_3630_);
lean_dec(v_i_3624_);
if (v___x_3636_ == 0)
{
lean_dec(v_b_3634_);
lean_dec(v_ty_3633_);
lean_dec(v_y_3632_);
lean_dec(v_offset_3631_);
lean_dec(v_b_3628_);
lean_dec(v_ty_3627_);
lean_dec(v_y_3626_);
lean_dec(v_offset_3625_);
lean_dec(v_x_3534_);
return v___x_3636_;
}
else
{
uint8_t v___x_3637_; 
v___x_3637_ = lean_nat_dec_eq(v_offset_3625_, v_offset_3631_);
lean_dec(v_offset_3631_);
lean_dec(v_offset_3625_);
if (v___x_3637_ == 0)
{
lean_dec(v_b_3634_);
lean_dec(v_ty_3633_);
lean_dec(v_y_3632_);
lean_dec(v_b_3628_);
lean_dec(v_ty_3627_);
lean_dec(v_y_3626_);
lean_dec(v_x_3534_);
return v___x_3637_;
}
else
{
uint8_t v___x_3638_; 
v___x_3638_ = l_Lean_IR_VarId_alphaEqv(v_x_3534_, v_y_3626_, v_y_3632_);
lean_dec(v_y_3632_);
lean_dec(v_y_3626_);
if (v___x_3638_ == 0)
{
lean_dec(v_b_3634_);
lean_dec(v_ty_3633_);
lean_dec(v_b_3628_);
lean_dec(v_ty_3627_);
lean_dec(v_x_3534_);
return v___x_3638_;
}
else
{
uint8_t v___x_3639_; 
v___x_3639_ = l_Lean_IR_instBEqIRType_beq(v_ty_3627_, v_ty_3633_);
lean_dec(v_ty_3633_);
lean_dec(v_ty_3627_);
if (v___x_3639_ == 0)
{
lean_dec(v_b_3634_);
lean_dec(v_b_3628_);
lean_dec(v_x_3534_);
return v___x_3639_;
}
else
{
v_x_3535_ = v_b_3628_;
v_x_3536_ = v_b_3634_;
goto _start;
}
}
}
}
}
}
else
{
uint8_t v___x_3641_; 
lean_dec_ref_known(v_x_3535_, 6);
lean_dec(v_x_3536_);
lean_dec(v_x_3534_);
v___x_3641_ = 0;
return v___x_3641_;
}
}
case 6:
{
if (lean_obj_tag(v_x_3536_) == 6)
{
lean_object* v_x_3642_; lean_object* v_n_3643_; uint8_t v_c_3644_; uint8_t v_persistent_3645_; lean_object* v_b_3646_; lean_object* v_x_3647_; lean_object* v_n_3648_; uint8_t v_c_3649_; uint8_t v_persistent_3650_; lean_object* v_b_3651_; 
v_x_3642_ = lean_ctor_get(v_x_3535_, 0);
lean_inc(v_x_3642_);
v_n_3643_ = lean_ctor_get(v_x_3535_, 1);
lean_inc(v_n_3643_);
v_c_3644_ = lean_ctor_get_uint8(v_x_3535_, sizeof(void*)*3);
v_persistent_3645_ = lean_ctor_get_uint8(v_x_3535_, sizeof(void*)*3 + 1);
v_b_3646_ = lean_ctor_get(v_x_3535_, 2);
lean_inc(v_b_3646_);
lean_dec_ref_known(v_x_3535_, 3);
v_x_3647_ = lean_ctor_get(v_x_3536_, 0);
lean_inc(v_x_3647_);
v_n_3648_ = lean_ctor_get(v_x_3536_, 1);
lean_inc(v_n_3648_);
v_c_3649_ = lean_ctor_get_uint8(v_x_3536_, sizeof(void*)*3);
v_persistent_3650_ = lean_ctor_get_uint8(v_x_3536_, sizeof(void*)*3 + 1);
v_b_3651_ = lean_ctor_get(v_x_3536_, 2);
lean_inc(v_b_3651_);
lean_dec_ref_known(v_x_3536_, 3);
v_00_u03c1_3546_ = v_x_3534_;
v_x_u2081_3547_ = v_x_3642_;
v_n_u2081_3548_ = v_n_3643_;
v_c_u2081_3549_ = v_c_3644_;
v_p_u2081_3550_ = v_persistent_3645_;
v_b_u2081_3551_ = v_b_3646_;
v_x_u2082_3552_ = v_x_3647_;
v_n_u2082_3553_ = v_n_3648_;
v_c_u2082_3554_ = v_c_3649_;
v_p_u2082_3555_ = v_persistent_3650_;
v_b_u2082_3556_ = v_b_3651_;
goto v___jp_3545_;
}
else
{
uint8_t v___x_3652_; 
lean_dec_ref_known(v_x_3535_, 3);
lean_dec(v_x_3536_);
lean_dec(v_x_3534_);
v___x_3652_ = 0;
return v___x_3652_;
}
}
case 7:
{
if (lean_obj_tag(v_x_3536_) == 7)
{
lean_object* v_x_3653_; lean_object* v_n_3654_; uint8_t v_c_3655_; uint8_t v_persistent_3656_; lean_object* v_b_3657_; lean_object* v_x_3658_; lean_object* v_n_3659_; uint8_t v_c_3660_; uint8_t v_persistent_3661_; lean_object* v_b_3662_; 
v_x_3653_ = lean_ctor_get(v_x_3535_, 0);
lean_inc(v_x_3653_);
v_n_3654_ = lean_ctor_get(v_x_3535_, 1);
lean_inc(v_n_3654_);
v_c_3655_ = lean_ctor_get_uint8(v_x_3535_, sizeof(void*)*3);
v_persistent_3656_ = lean_ctor_get_uint8(v_x_3535_, sizeof(void*)*3 + 1);
v_b_3657_ = lean_ctor_get(v_x_3535_, 2);
lean_inc(v_b_3657_);
lean_dec_ref_known(v_x_3535_, 3);
v_x_3658_ = lean_ctor_get(v_x_3536_, 0);
lean_inc(v_x_3658_);
v_n_3659_ = lean_ctor_get(v_x_3536_, 1);
lean_inc(v_n_3659_);
v_c_3660_ = lean_ctor_get_uint8(v_x_3536_, sizeof(void*)*3);
v_persistent_3661_ = lean_ctor_get_uint8(v_x_3536_, sizeof(void*)*3 + 1);
v_b_3662_ = lean_ctor_get(v_x_3536_, 2);
lean_inc(v_b_3662_);
lean_dec_ref_known(v_x_3536_, 3);
v_00_u03c1_3546_ = v_x_3534_;
v_x_u2081_3547_ = v_x_3653_;
v_n_u2081_3548_ = v_n_3654_;
v_c_u2081_3549_ = v_c_3655_;
v_p_u2081_3550_ = v_persistent_3656_;
v_b_u2081_3551_ = v_b_3657_;
v_x_u2082_3552_ = v_x_3658_;
v_n_u2082_3553_ = v_n_3659_;
v_c_u2082_3554_ = v_c_3660_;
v_p_u2082_3555_ = v_persistent_3661_;
v_b_u2082_3556_ = v_b_3662_;
goto v___jp_3545_;
}
else
{
uint8_t v___x_3663_; 
lean_dec_ref_known(v_x_3535_, 3);
lean_dec(v_x_3536_);
lean_dec(v_x_3534_);
v___x_3663_ = 0;
return v___x_3663_;
}
}
case 8:
{
if (lean_obj_tag(v_x_3536_) == 8)
{
lean_object* v_x_3664_; lean_object* v_b_3665_; lean_object* v_x_3666_; lean_object* v_b_3667_; uint8_t v___x_3668_; 
v_x_3664_ = lean_ctor_get(v_x_3535_, 0);
lean_inc(v_x_3664_);
v_b_3665_ = lean_ctor_get(v_x_3535_, 1);
lean_inc(v_b_3665_);
lean_dec_ref_known(v_x_3535_, 2);
v_x_3666_ = lean_ctor_get(v_x_3536_, 0);
lean_inc(v_x_3666_);
v_b_3667_ = lean_ctor_get(v_x_3536_, 1);
lean_inc(v_b_3667_);
lean_dec_ref_known(v_x_3536_, 2);
v___x_3668_ = l_Lean_IR_VarId_alphaEqv(v_x_3534_, v_x_3664_, v_x_3666_);
lean_dec(v_x_3666_);
lean_dec(v_x_3664_);
if (v___x_3668_ == 0)
{
lean_dec(v_b_3667_);
lean_dec(v_b_3665_);
lean_dec(v_x_3534_);
return v___x_3668_;
}
else
{
v_x_3535_ = v_b_3665_;
v_x_3536_ = v_b_3667_;
goto _start;
}
}
else
{
uint8_t v___x_3670_; 
lean_dec_ref_known(v_x_3535_, 2);
lean_dec(v_x_3536_);
lean_dec(v_x_3534_);
v___x_3670_ = 0;
return v___x_3670_;
}
}
case 9:
{
if (lean_obj_tag(v_x_3536_) == 9)
{
lean_object* v_tid_3671_; lean_object* v_x_3672_; lean_object* v_cs_3673_; lean_object* v_tid_3674_; lean_object* v_x_3675_; lean_object* v_cs_3676_; uint8_t v___x_3677_; 
v_tid_3671_ = lean_ctor_get(v_x_3535_, 0);
lean_inc(v_tid_3671_);
v_x_3672_ = lean_ctor_get(v_x_3535_, 1);
lean_inc(v_x_3672_);
v_cs_3673_ = lean_ctor_get(v_x_3535_, 3);
lean_inc_ref(v_cs_3673_);
lean_dec_ref_known(v_x_3535_, 4);
v_tid_3674_ = lean_ctor_get(v_x_3536_, 0);
lean_inc(v_tid_3674_);
v_x_3675_ = lean_ctor_get(v_x_3536_, 1);
lean_inc(v_x_3675_);
v_cs_3676_ = lean_ctor_get(v_x_3536_, 3);
lean_inc_ref(v_cs_3676_);
lean_dec_ref_known(v_x_3536_, 4);
v___x_3677_ = lean_name_eq(v_tid_3671_, v_tid_3674_);
lean_dec(v_tid_3674_);
lean_dec(v_tid_3671_);
if (v___x_3677_ == 0)
{
lean_dec_ref(v_cs_3676_);
lean_dec(v_x_3675_);
lean_dec_ref(v_cs_3673_);
lean_dec(v_x_3672_);
lean_dec(v_x_3534_);
return v___x_3677_;
}
else
{
uint8_t v___x_3678_; 
v___x_3678_ = l_Lean_IR_VarId_alphaEqv(v_x_3534_, v_x_3672_, v_x_3675_);
lean_dec(v_x_3675_);
lean_dec(v_x_3672_);
if (v___x_3678_ == 0)
{
lean_dec_ref(v_cs_3676_);
lean_dec_ref(v_cs_3673_);
lean_dec(v_x_3534_);
return v___x_3678_;
}
else
{
lean_object* v___x_3679_; lean_object* v___x_3680_; uint8_t v___x_3681_; 
v___x_3679_ = lean_array_get_size(v_cs_3673_);
v___x_3680_ = lean_array_get_size(v_cs_3676_);
v___x_3681_ = lean_nat_dec_eq(v___x_3679_, v___x_3680_);
if (v___x_3681_ == 0)
{
lean_dec_ref(v_cs_3676_);
lean_dec_ref(v_cs_3673_);
lean_dec(v_x_3534_);
return v___x_3681_;
}
else
{
uint8_t v___x_3682_; 
v___x_3682_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(v_x_3534_, v_cs_3673_, v_cs_3676_, v___x_3679_);
lean_dec_ref(v_cs_3676_);
lean_dec_ref(v_cs_3673_);
return v___x_3682_;
}
}
}
}
else
{
uint8_t v___x_3683_; 
lean_dec_ref_known(v_x_3535_, 4);
lean_dec(v_x_3536_);
lean_dec(v_x_3534_);
v___x_3683_ = 0;
return v___x_3683_;
}
}
case 10:
{
if (lean_obj_tag(v_x_3536_) == 10)
{
lean_object* v_x_3684_; lean_object* v_x_3685_; uint8_t v___x_3686_; 
v_x_3684_ = lean_ctor_get(v_x_3535_, 0);
lean_inc(v_x_3684_);
lean_dec_ref_known(v_x_3535_, 1);
v_x_3685_ = lean_ctor_get(v_x_3536_, 0);
lean_inc(v_x_3685_);
lean_dec_ref_known(v_x_3536_, 1);
v___x_3686_ = l_Lean_IR_Arg_alphaEqv(v_x_3534_, v_x_3684_, v_x_3685_);
lean_dec(v_x_3685_);
lean_dec(v_x_3684_);
lean_dec(v_x_3534_);
return v___x_3686_;
}
else
{
uint8_t v___x_3687_; 
lean_dec_ref_known(v_x_3535_, 1);
lean_dec(v_x_3536_);
lean_dec(v_x_3534_);
v___x_3687_ = 0;
return v___x_3687_;
}
}
case 11:
{
if (lean_obj_tag(v_x_3536_) == 11)
{
lean_object* v_j_3688_; lean_object* v_ys_3689_; lean_object* v_j_3690_; lean_object* v_ys_3691_; uint8_t v___x_3692_; 
v_j_3688_ = lean_ctor_get(v_x_3535_, 0);
lean_inc(v_j_3688_);
v_ys_3689_ = lean_ctor_get(v_x_3535_, 1);
lean_inc_ref(v_ys_3689_);
lean_dec_ref_known(v_x_3535_, 2);
v_j_3690_ = lean_ctor_get(v_x_3536_, 0);
lean_inc(v_j_3690_);
v_ys_3691_ = lean_ctor_get(v_x_3536_, 1);
lean_inc_ref(v_ys_3691_);
lean_dec_ref_known(v_x_3536_, 2);
v___x_3692_ = lean_nat_dec_eq(v_j_3688_, v_j_3690_);
lean_dec(v_j_3690_);
lean_dec(v_j_3688_);
if (v___x_3692_ == 0)
{
lean_dec_ref(v_ys_3691_);
lean_dec_ref(v_ys_3689_);
lean_dec(v_x_3534_);
return v___x_3692_;
}
else
{
uint8_t v___x_3693_; 
v___x_3693_ = l_Lean_IR_args_alphaEqv(v_x_3534_, v_ys_3689_, v_ys_3691_);
lean_dec_ref(v_ys_3691_);
lean_dec_ref(v_ys_3689_);
lean_dec(v_x_3534_);
return v___x_3693_;
}
}
else
{
uint8_t v___x_3694_; 
lean_dec_ref_known(v_x_3535_, 2);
lean_dec(v_x_3536_);
lean_dec(v_x_3534_);
v___x_3694_ = 0;
return v___x_3694_;
}
}
default: 
{
lean_dec(v_x_3534_);
if (lean_obj_tag(v_x_3536_) == 12)
{
uint8_t v___x_3695_; 
v___x_3695_ = 1;
return v___x_3695_;
}
else
{
uint8_t v___x_3696_; 
lean_dec(v_x_3536_);
v___x_3696_ = 0;
return v___x_3696_;
}
}
}
v___jp_3537_:
{
if (v___y_3538_ == 0)
{
if (v___y_3542_ == 0)
{
v_x_3534_ = v___y_3539_;
v_x_3535_ = v___y_3540_;
v_x_3536_ = v___y_3541_;
goto _start;
}
else
{
lean_dec(v___y_3541_);
lean_dec(v___y_3540_);
lean_dec(v___y_3539_);
return v___y_3538_;
}
}
else
{
if (v___y_3542_ == 0)
{
lean_dec(v___y_3541_);
lean_dec(v___y_3540_);
lean_dec(v___y_3539_);
return v___y_3542_;
}
else
{
v_x_3534_ = v___y_3539_;
v_x_3535_ = v___y_3540_;
v_x_3536_ = v___y_3541_;
goto _start;
}
}
}
v___jp_3545_:
{
uint8_t v___x_3557_; 
v___x_3557_ = l_Lean_IR_VarId_alphaEqv(v_00_u03c1_3546_, v_x_u2081_3547_, v_x_u2082_3552_);
lean_dec(v_x_u2082_3552_);
lean_dec(v_x_u2081_3547_);
if (v___x_3557_ == 0)
{
lean_dec(v_b_u2082_3556_);
lean_dec(v_n_u2082_3553_);
lean_dec(v_b_u2081_3551_);
lean_dec(v_n_u2081_3548_);
lean_dec(v_00_u03c1_3546_);
return v___x_3557_;
}
else
{
uint8_t v___x_3558_; 
v___x_3558_ = lean_nat_dec_eq(v_n_u2081_3548_, v_n_u2082_3553_);
lean_dec(v_n_u2082_3553_);
lean_dec(v_n_u2081_3548_);
if (v___x_3558_ == 0)
{
lean_dec(v_b_u2082_3556_);
lean_dec(v_b_u2081_3551_);
lean_dec(v_00_u03c1_3546_);
return v___x_3558_;
}
else
{
if (v_c_u2082_3554_ == 0)
{
if (v_c_u2081_3549_ == 0)
{
v___y_3538_ = v_p_u2082_3555_;
v___y_3539_ = v_00_u03c1_3546_;
v___y_3540_ = v_b_u2081_3551_;
v___y_3541_ = v_b_u2082_3556_;
v___y_3542_ = v_p_u2081_3550_;
goto v___jp_3537_;
}
else
{
lean_dec(v_b_u2082_3556_);
lean_dec(v_b_u2081_3551_);
lean_dec(v_00_u03c1_3546_);
return v_c_u2082_3554_;
}
}
else
{
if (v_c_u2081_3549_ == 0)
{
lean_dec(v_b_u2082_3556_);
lean_dec(v_b_u2081_3551_);
lean_dec(v_00_u03c1_3546_);
return v_c_u2081_3549_;
}
else
{
v___y_3538_ = v_p_u2082_3555_;
v___y_3539_ = v_00_u03c1_3546_;
v___y_3540_ = v_b_u2081_3551_;
v___y_3541_ = v_b_u2082_3556_;
v___y_3542_ = v_p_u2081_3550_;
goto v___jp_3537_;
}
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(lean_object* v_x_3697_, lean_object* v_xs_3698_, lean_object* v_ys_3699_, lean_object* v_x_3700_){
_start:
{
lean_object* v_zero_3701_; uint8_t v_isZero_3702_; 
v_zero_3701_ = lean_unsigned_to_nat(0u);
v_isZero_3702_ = lean_nat_dec_eq(v_x_3700_, v_zero_3701_);
if (v_isZero_3702_ == 1)
{
lean_dec(v_x_3700_);
lean_dec(v_x_3697_);
return v_isZero_3702_;
}
else
{
lean_object* v_one_3703_; lean_object* v_n_3704_; uint8_t v___y_3706_; lean_object* v___x_3708_; lean_object* v___x_3709_; 
v_one_3703_ = lean_unsigned_to_nat(1u);
v_n_3704_ = lean_nat_sub(v_x_3700_, v_one_3703_);
lean_dec(v_x_3700_);
v___x_3708_ = lean_array_fget_borrowed(v_xs_3698_, v_n_3704_);
v___x_3709_ = lean_array_fget_borrowed(v_ys_3699_, v_n_3704_);
if (lean_obj_tag(v___x_3708_) == 0)
{
if (lean_obj_tag(v___x_3709_) == 0)
{
lean_object* v_info_3710_; lean_object* v_b_3711_; lean_object* v_info_3712_; lean_object* v_b_3713_; uint8_t v___x_3714_; 
v_info_3710_ = lean_ctor_get(v___x_3708_, 0);
v_b_3711_ = lean_ctor_get(v___x_3708_, 1);
v_info_3712_ = lean_ctor_get(v___x_3709_, 0);
v_b_3713_ = lean_ctor_get(v___x_3709_, 1);
v___x_3714_ = l_Lean_IR_instBEqCtorInfo_beq(v_info_3710_, v_info_3712_);
if (v___x_3714_ == 0)
{
lean_dec(v_n_3704_);
lean_dec(v_x_3697_);
return v___x_3714_;
}
else
{
uint8_t v___x_3715_; 
lean_inc(v_b_3713_);
lean_inc(v_b_3711_);
lean_inc(v_x_3697_);
v___x_3715_ = l_Lean_IR_FnBody_alphaEqv(v_x_3697_, v_b_3711_, v_b_3713_);
v___y_3706_ = v___x_3715_;
goto v___jp_3705_;
}
}
else
{
lean_dec(v_n_3704_);
lean_dec(v_x_3697_);
return v_isZero_3702_;
}
}
else
{
if (lean_obj_tag(v___x_3709_) == 1)
{
lean_object* v_b_3716_; lean_object* v_b_3717_; uint8_t v___x_3718_; 
v_b_3716_ = lean_ctor_get(v___x_3708_, 0);
v_b_3717_ = lean_ctor_get(v___x_3709_, 0);
lean_inc(v_b_3717_);
lean_inc(v_b_3716_);
lean_inc(v_x_3697_);
v___x_3718_ = l_Lean_IR_FnBody_alphaEqv(v_x_3697_, v_b_3716_, v_b_3717_);
v___y_3706_ = v___x_3718_;
goto v___jp_3705_;
}
else
{
lean_dec(v_n_3704_);
lean_dec(v_x_3697_);
return v_isZero_3702_;
}
}
v___jp_3705_:
{
if (v___y_3706_ == 0)
{
lean_dec(v_n_3704_);
lean_dec(v_x_3697_);
return v___y_3706_;
}
else
{
v_x_3700_ = v_n_3704_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg___boxed(lean_object* v_x_3719_, lean_object* v_xs_3720_, lean_object* v_ys_3721_, lean_object* v_x_3722_){
_start:
{
uint8_t v_res_3723_; lean_object* v_r_3724_; 
v_res_3723_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(v_x_3719_, v_xs_3720_, v_ys_3721_, v_x_3722_);
lean_dec_ref(v_ys_3721_);
lean_dec_ref(v_xs_3720_);
v_r_3724_ = lean_box(v_res_3723_);
return v_r_3724_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_alphaEqv___boxed(lean_object* v_x_3725_, lean_object* v_x_3726_, lean_object* v_x_3727_){
_start:
{
uint8_t v_res_3728_; lean_object* v_r_3729_; 
v_res_3728_ = l_Lean_IR_FnBody_alphaEqv(v_x_3725_, v_x_3726_, v_x_3727_);
v_r_3729_ = lean_box(v_res_3728_);
return v_r_3729_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0(lean_object* v_x_3730_, lean_object* v_xs_3731_, lean_object* v_ys_3732_, lean_object* v_hsz_3733_, lean_object* v_x_3734_, lean_object* v_x_3735_){
_start:
{
uint8_t v___x_3736_; 
v___x_3736_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___redArg(v_x_3730_, v_xs_3731_, v_ys_3732_, v_x_3734_);
return v___x_3736_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0___boxed(lean_object* v_x_3737_, lean_object* v_xs_3738_, lean_object* v_ys_3739_, lean_object* v_hsz_3740_, lean_object* v_x_3741_, lean_object* v_x_3742_){
_start:
{
uint8_t v_res_3743_; lean_object* v_r_3744_; 
v_res_3743_ = l_Array_isEqvAux___at___00Lean_IR_FnBody_alphaEqv_spec__0(v_x_3737_, v_xs_3738_, v_ys_3739_, v_hsz_3740_, v_x_3741_, v_x_3742_);
lean_dec_ref(v_ys_3739_);
lean_dec_ref(v_xs_3738_);
v_r_3744_ = lean_box(v_res_3743_);
return v_r_3744_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_FnBody_beq(lean_object* v_b_u2081_3745_, lean_object* v_b_u2082_3746_){
_start:
{
lean_object* v___x_3747_; uint8_t v___x_3748_; 
v___x_3747_ = lean_box(1);
v___x_3748_ = l_Lean_IR_FnBody_alphaEqv(v___x_3747_, v_b_u2081_3745_, v_b_u2082_3746_);
return v___x_3748_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_beq___boxed(lean_object* v_b_u2081_3749_, lean_object* v_b_u2082_3750_){
_start:
{
uint8_t v_res_3751_; lean_object* v_r_3752_; 
v_res_3751_ = l_Lean_IR_FnBody_beq(v_b_u2081_3749_, v_b_u2082_3750_);
v_r_3752_ = lean_box(v_res_3751_);
return v_r_3752_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_mkIf(lean_object* v_x_3773_, lean_object* v_t_3774_, lean_object* v_e_3775_){
_start:
{
lean_object* v___x_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; lean_object* v___x_3779_; lean_object* v___x_3780_; lean_object* v___x_3781_; lean_object* v___x_3782_; lean_object* v___x_3783_; lean_object* v___x_3784_; lean_object* v___x_3785_; lean_object* v___x_3786_; 
v___x_3776_ = ((lean_object*)(l_Lean_IR_mkIf___closed__1));
v___x_3777_ = lean_box(1);
v___x_3778_ = ((lean_object*)(l_Lean_IR_mkIf___closed__4));
v___x_3779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3779_, 0, v___x_3778_);
lean_ctor_set(v___x_3779_, 1, v_e_3775_);
v___x_3780_ = ((lean_object*)(l_Lean_IR_mkIf___closed__7));
v___x_3781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3781_, 0, v___x_3780_);
lean_ctor_set(v___x_3781_, 1, v_t_3774_);
v___x_3782_ = lean_unsigned_to_nat(2u);
v___x_3783_ = lean_mk_empty_array_with_capacity(v___x_3782_);
v___x_3784_ = lean_array_push(v___x_3783_, v___x_3779_);
v___x_3785_ = lean_array_push(v___x_3784_, v___x_3781_);
v___x_3786_ = lean_alloc_ctor(9, 4, 0);
lean_ctor_set(v___x_3786_, 0, v___x_3776_);
lean_ctor_set(v___x_3786_, 1, v_x_3773_);
lean_ctor_set(v___x_3786_, 2, v___x_3777_);
lean_ctor_set(v___x_3786_, 3, v___x_3785_);
return v___x_3786_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getUnboxOpName(lean_object* v_t_3793_){
_start:
{
switch(lean_obj_tag(v_t_3793_))
{
case 5:
{
lean_object* v___x_3794_; 
v___x_3794_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__0));
return v___x_3794_;
}
case 3:
{
lean_object* v___x_3795_; 
v___x_3795_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__1));
return v___x_3795_;
}
case 4:
{
lean_object* v___x_3796_; 
v___x_3796_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__2));
return v___x_3796_;
}
case 0:
{
lean_object* v___x_3797_; 
v___x_3797_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__3));
return v___x_3797_;
}
case 9:
{
lean_object* v___x_3798_; 
v___x_3798_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__4));
return v___x_3798_;
}
default: 
{
lean_object* v___x_3799_; 
v___x_3799_ = ((lean_object*)(l_Lean_IR_getUnboxOpName___closed__5));
return v___x_3799_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getUnboxOpName___boxed(lean_object* v_t_3800_){
_start:
{
lean_object* v_res_3801_; 
v_res_3801_ = l_Lean_IR_getUnboxOpName(v_t_3800_);
lean_dec(v_t_3800_);
return v_res_3801_;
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
