// Lean compiler output
// Module: Lean.Compiler.LCNF.FixedParams
// Imports: public import Lean.Compiler.LCNF.Basic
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_instBEqArg_beq___redArg(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_top_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_top_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_erased_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_erased_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_val_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_val_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_instInhabitedAbsValue_default;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_instInhabitedAbsValue;
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_FixedParams_instBEqAbsValue_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_instBEqAbsValue_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_FixedParams_instBEqAbsValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_FixedParams_instBEqAbsValue_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_FixedParams_instBEqAbsValue___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_FixedParams_instBEqAbsValue___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_FixedParams_instBEqAbsValue = (const lean_object*)&l_Lean_Compiler_LCNF_FixedParams_instBEqAbsValue___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_FixedParams_instHashableAbsValue_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_instHashableAbsValue_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_FixedParams_instHashableAbsValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_FixedParams_instHashableAbsValue_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_FixedParams_instHashableAbsValue___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_FixedParams_instHashableAbsValue___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_FixedParams_instHashableAbsValue = (const lean_object*)&l_Lean_Compiler_LCNF_FixedParams_instHashableAbsValue___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_FixedParams_abort___redArg___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_abort___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_FixedParams_abort___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__0_value;
static const lean_closure_object l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__1_value;
static const lean_closure_object l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__2_value;
static const lean_closure_object l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__3_value;
static const lean_closure_object l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__4_value;
static const lean_closure_object l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__5_value;
static const lean_closure_object l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__6_value;
static const lean_closure_object l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__1_value),((lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__2_value)}};
static const lean_object* l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__8_value),((lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__3_value),((lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__4_value),((lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__5_value),((lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__6_value)}};
static const lean_object* l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__9 = (const lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__9_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__9_value),((lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__7_value)}};
static const lean_object* l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__10 = (const lean_object*)&l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_abort___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_abort(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_abort___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_FixedParams_evalFVar_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_FixedParams_evalFVar_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_evalFVar(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_evalFVar___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_FixedParams_evalFVar_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_FixedParams_evalFVar_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_evalArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_evalArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_FixedParams_inMutualBlock_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_FixedParams_inMutualBlock_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_inMutualBlock(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_inMutualBlock___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_mkAssignment_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_mkAssignment_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_mkAssignment(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_mkAssignment___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__2(lean_object*, size_t, size_t, uint64_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2_spec__4_spec__8_spec__14___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2_spec__4_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__6_spec__9(uint8_t, uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__6(uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__6___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__5___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__5___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__5(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_evalApp(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_evalLetValue(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FixedParams_evalCode_spec__9(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_evalCode(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__5___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_evalLetValue___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FixedParams_evalCode_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_evalApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__3(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2_spec__4_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2_spec__4_spec__8_spec__14(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_mkInitialValues_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_mkInitialValues_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_mkInitialValues(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_mkInitialValues___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_mkInitialValues_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_mkInitialValues_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_mkFixedParamsMap_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_mkFixedParamsMap_spec__0___closed__0;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_mkFixedParamsMap_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_mkFixedParamsMap_spec__0___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_mkFixedParamsMap_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_mkFixedParamsMap_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFixedParamsMap(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_obj_tag(v_t_5_) == 2)
{
lean_object* v_i_7_; lean_object* v___x_8_; 
v_i_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_i_7_);
lean_dec_ref_known(v_t_5_, 1);
v___x_8_ = lean_apply_1(v_k_6_, v_i_7_);
return v___x_8_;
}
else
{
lean_dec(v_t_5_);
return v_k_6_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorElim(lean_object* v_motive_9_, lean_object* v_ctorIdx_10_, lean_object* v_t_11_, lean_object* v_h_12_, lean_object* v_k_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorElim___redArg(v_t_11_, v_k_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_17_, v_h_18_, v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_top_elim___redArg(lean_object* v_t_21_, lean_object* v_top_22_){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorElim___redArg(v_t_21_, v_top_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_top_elim(lean_object* v_motive_24_, lean_object* v_t_25_, lean_object* v_h_26_, lean_object* v_top_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorElim___redArg(v_t_25_, v_top_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_erased_elim___redArg(lean_object* v_t_29_, lean_object* v_erased_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorElim___redArg(v_t_29_, v_erased_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_erased_elim(lean_object* v_motive_32_, lean_object* v_t_33_, lean_object* v_h_34_, lean_object* v_erased_35_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorElim___redArg(v_t_33_, v_erased_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_val_elim___redArg(lean_object* v_t_37_, lean_object* v_val_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorElim___redArg(v_t_37_, v_val_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_AbsValue_val_elim(lean_object* v_motive_40_, lean_object* v_t_41_, lean_object* v_h_42_, lean_object* v_val_43_){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = l_Lean_Compiler_LCNF_FixedParams_AbsValue_ctorElim___redArg(v_t_41_, v_val_43_);
return v___x_44_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_FixedParams_instInhabitedAbsValue_default(void){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = lean_box(0);
return v___x_45_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_FixedParams_instInhabitedAbsValue(void){
_start:
{
lean_object* v___x_46_; 
v___x_46_ = lean_box(0);
return v___x_46_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_FixedParams_instBEqAbsValue_beq(lean_object* v_x_47_, lean_object* v_x_48_){
_start:
{
if (!lean_is_scalar(v_x_47_))
{
if (lean_obj_tag(v_x_48_) == 2)
{
lean_object* v_i_53_; lean_object* v_i_54_; uint8_t v___x_55_; 
v_i_53_ = lean_ctor_get(v_x_47_, 0);
v_i_54_ = lean_ctor_get(v_x_48_, 0);
v___x_55_ = lean_nat_dec_eq(v_i_53_, v_i_54_);
return v___x_55_;
}
else
{
uint8_t v___x_56_; 
v___x_56_ = 0;
return v___x_56_;
}
}
else
switch(lean_unbox(v_x_47_))
{
case 0:
{
if (lean_obj_tag(v_x_48_) == 0)
{
uint8_t v___x_49_; 
v___x_49_ = 1;
return v___x_49_;
}
else
{
uint8_t v___x_50_; 
v___x_50_ = 0;
return v___x_50_;
}
}
case 1:
{
if (lean_obj_tag(v_x_48_) == 1)
{
uint8_t v___x_51_; 
v___x_51_ = 1;
return v___x_51_;
}
else
{
uint8_t v___x_52_; 
v___x_52_ = 0;
return v___x_52_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_instBEqAbsValue_beq___boxed(lean_object* v_x_57_, lean_object* v_x_58_){
_start:
{
uint8_t v_res_59_; lean_object* v_r_60_; 
v_res_59_ = l_Lean_Compiler_LCNF_FixedParams_instBEqAbsValue_beq(v_x_57_, v_x_58_);
lean_dec(v_x_58_);
lean_dec(v_x_57_);
v_r_60_ = lean_box(v_res_59_);
return v_r_60_;
}
}
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_FixedParams_instHashableAbsValue_hash(lean_object* v_t_63_){
_start:
{
if (!lean_is_scalar(v_t_63_))
{
lean_object* v_i_66_; uint64_t v___x_67_; uint64_t v___x_68_; uint64_t v___x_69_; 
v_i_66_ = lean_ctor_get(v_t_63_, 0);
v___x_67_ = 2ULL;
v___x_68_ = lean_uint64_of_nat(v_i_66_);
v___x_69_ = lean_uint64_mix_hash(v___x_67_, v___x_68_);
return v___x_69_;
}
else
switch(lean_unbox(v_t_63_))
{
case 0:
{
uint64_t v___x_64_; 
v___x_64_ = 0ULL;
return v___x_64_;
}
case 1:
{
uint64_t v___x_65_; 
v___x_65_ = 1ULL;
return v___x_65_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_instHashableAbsValue_hash___boxed(lean_object* v_t_70_){
_start:
{
uint64_t v_res_71_; lean_object* v_r_72_; 
v_res_71_ = l_Lean_Compiler_LCNF_FixedParams_instHashableAbsValue_hash(v_t_70_);
lean_dec(v_t_70_);
v_r_72_ = lean_box_uint64(v_res_71_);
return v_r_72_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_FixedParams_abort___redArg___lam__0(uint8_t v_x_75_){
_start:
{
uint8_t v___x_76_; 
v___x_76_ = 0;
return v___x_76_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_abort___redArg___lam__0___boxed(lean_object* v_x_77_){
_start:
{
uint8_t v_x_193__boxed_78_; uint8_t v_res_79_; lean_object* v_r_80_; 
v_x_193__boxed_78_ = lean_unbox(v_x_77_);
v_res_79_ = l_Lean_Compiler_LCNF_FixedParams_abort___redArg___lam__0(v_x_193__boxed_78_);
v_r_80_ = lean_box(v_res_79_);
return v_r_80_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_abort___redArg(lean_object* v_a_101_){
_start:
{
lean_object* v_visited_102_; lean_object* v_fixed_103_; lean_object* v___x_105_; uint8_t v_isShared_106_; uint8_t v_isSharedCheck_117_; 
v_visited_102_ = lean_ctor_get(v_a_101_, 0);
v_fixed_103_ = lean_ctor_get(v_a_101_, 1);
v_isSharedCheck_117_ = !lean_is_exclusive(v_a_101_);
if (v_isSharedCheck_117_ == 0)
{
v___x_105_ = v_a_101_;
v_isShared_106_ = v_isSharedCheck_117_;
goto v_resetjp_104_;
}
else
{
lean_inc(v_fixed_103_);
lean_inc(v_visited_102_);
lean_dec(v_a_101_);
v___x_105_ = lean_box(0);
v_isShared_106_ = v_isSharedCheck_117_;
goto v_resetjp_104_;
}
v_resetjp_104_:
{
lean_object* v___f_107_; lean_object* v___x_108_; size_t v_sz_109_; size_t v___x_110_; lean_object* v___x_111_; lean_object* v___x_113_; 
v___f_107_ = ((lean_object*)(l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__0));
v___x_108_ = ((lean_object*)(l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__10));
v_sz_109_ = lean_array_size(v_fixed_103_);
v___x_110_ = ((size_t)0ULL);
v___x_111_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_108_, v___f_107_, v_sz_109_, v___x_110_, v_fixed_103_);
if (v_isShared_106_ == 0)
{
lean_ctor_set(v___x_105_, 1, v___x_111_);
v___x_113_ = v___x_105_;
goto v_reusejp_112_;
}
else
{
lean_object* v_reuseFailAlloc_116_; 
v_reuseFailAlloc_116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_116_, 0, v_visited_102_);
lean_ctor_set(v_reuseFailAlloc_116_, 1, v___x_111_);
v___x_113_ = v_reuseFailAlloc_116_;
goto v_reusejp_112_;
}
v_reusejp_112_:
{
lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_114_ = lean_box(0);
v___x_115_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_115_, 0, v___x_114_);
lean_ctor_set(v___x_115_, 1, v___x_113_);
return v___x_115_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_abort(lean_object* v_00_u03b1_118_, lean_object* v_a_119_, lean_object* v_a_120_){
_start:
{
lean_object* v_visited_121_; lean_object* v_fixed_122_; lean_object* v___x_124_; uint8_t v_isShared_125_; uint8_t v_isSharedCheck_136_; 
v_visited_121_ = lean_ctor_get(v_a_120_, 0);
v_fixed_122_ = lean_ctor_get(v_a_120_, 1);
v_isSharedCheck_136_ = !lean_is_exclusive(v_a_120_);
if (v_isSharedCheck_136_ == 0)
{
v___x_124_ = v_a_120_;
v_isShared_125_ = v_isSharedCheck_136_;
goto v_resetjp_123_;
}
else
{
lean_inc(v_fixed_122_);
lean_inc(v_visited_121_);
lean_dec(v_a_120_);
v___x_124_ = lean_box(0);
v_isShared_125_ = v_isSharedCheck_136_;
goto v_resetjp_123_;
}
v_resetjp_123_:
{
lean_object* v___f_126_; lean_object* v___x_127_; size_t v_sz_128_; size_t v___x_129_; lean_object* v___x_130_; lean_object* v___x_132_; 
v___f_126_ = ((lean_object*)(l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__0));
v___x_127_ = ((lean_object*)(l_Lean_Compiler_LCNF_FixedParams_abort___redArg___closed__10));
v_sz_128_ = lean_array_size(v_fixed_122_);
v___x_129_ = ((size_t)0ULL);
v___x_130_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_127_, v___f_126_, v_sz_128_, v___x_129_, v_fixed_122_);
if (v_isShared_125_ == 0)
{
lean_ctor_set(v___x_124_, 1, v___x_130_);
v___x_132_ = v___x_124_;
goto v_reusejp_131_;
}
else
{
lean_object* v_reuseFailAlloc_135_; 
v_reuseFailAlloc_135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_135_, 0, v_visited_121_);
lean_ctor_set(v_reuseFailAlloc_135_, 1, v___x_130_);
v___x_132_ = v_reuseFailAlloc_135_;
goto v_reusejp_131_;
}
v_reusejp_131_:
{
lean_object* v___x_133_; lean_object* v___x_134_; 
v___x_133_ = lean_box(0);
v___x_134_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_134_, 0, v___x_133_);
lean_ctor_set(v___x_134_, 1, v___x_132_);
return v___x_134_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_abort___boxed(lean_object* v_00_u03b1_137_, lean_object* v_a_138_, lean_object* v_a_139_){
_start:
{
lean_object* v_res_140_; 
v_res_140_ = l_Lean_Compiler_LCNF_FixedParams_abort(v_00_u03b1_137_, v_a_138_, v_a_139_);
lean_dec_ref(v_a_138_);
return v_res_140_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_FixedParams_evalFVar_spec__0___redArg(lean_object* v_t_141_, lean_object* v_k_142_){
_start:
{
if (!lean_is_scalar(v_t_141_))
{
lean_object* v_k_143_; lean_object* v_v_144_; lean_object* v_l_145_; lean_object* v_r_146_; uint8_t v___x_147_; 
v_k_143_ = lean_ctor_get(v_t_141_, 1);
v_v_144_ = lean_ctor_get(v_t_141_, 2);
v_l_145_ = lean_ctor_get(v_t_141_, 3);
v_r_146_ = lean_ctor_get(v_t_141_, 4);
v___x_147_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_142_, v_k_143_);
switch(v___x_147_)
{
case 0:
{
v_t_141_ = v_l_145_;
goto _start;
}
case 1:
{
lean_object* v___x_149_; 
lean_inc(v_v_144_);
v___x_149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_149_, 0, v_v_144_);
return v___x_149_;
}
case 2:
{
v_t_141_ = v_r_146_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_151_; 
v___x_151_ = lean_box(0);
return v___x_151_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_FixedParams_evalFVar_spec__0___redArg___boxed(lean_object* v_t_152_, lean_object* v_k_153_){
_start:
{
lean_object* v_res_154_; 
v_res_154_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_FixedParams_evalFVar_spec__0___redArg(v_t_152_, v_k_153_);
lean_dec(v_k_153_);
lean_dec(v_t_152_);
return v_res_154_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_evalFVar(lean_object* v_fvarId_155_, lean_object* v_a_156_, lean_object* v_a_157_){
_start:
{
lean_object* v_assignment_158_; lean_object* v___x_159_; 
v_assignment_158_ = lean_ctor_get(v_a_156_, 2);
v___x_159_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_FixedParams_evalFVar_spec__0___redArg(v_assignment_158_, v_fvarId_155_);
if (lean_obj_tag(v___x_159_) == 1)
{
lean_object* v_val_160_; lean_object* v___x_161_; 
v_val_160_ = lean_ctor_get(v___x_159_, 0);
lean_inc(v_val_160_);
lean_dec_ref_known(v___x_159_, 1);
v___x_161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_161_, 0, v_val_160_);
lean_ctor_set(v___x_161_, 1, v_a_157_);
return v___x_161_;
}
else
{
lean_object* v___x_162_; lean_object* v___x_163_; 
lean_dec(v___x_159_);
v___x_162_ = lean_box(0);
v___x_163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_163_, 0, v___x_162_);
lean_ctor_set(v___x_163_, 1, v_a_157_);
return v___x_163_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_evalFVar___boxed(lean_object* v_fvarId_164_, lean_object* v_a_165_, lean_object* v_a_166_){
_start:
{
lean_object* v_res_167_; 
v_res_167_ = l_Lean_Compiler_LCNF_FixedParams_evalFVar(v_fvarId_164_, v_a_165_, v_a_166_);
lean_dec_ref(v_a_165_);
lean_dec(v_fvarId_164_);
return v_res_167_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_FixedParams_evalFVar_spec__0(lean_object* v_00_u03b4_168_, lean_object* v_t_169_, lean_object* v_k_170_){
_start:
{
lean_object* v___x_171_; 
v___x_171_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_FixedParams_evalFVar_spec__0___redArg(v_t_169_, v_k_170_);
return v___x_171_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_FixedParams_evalFVar_spec__0___boxed(lean_object* v_00_u03b4_172_, lean_object* v_t_173_, lean_object* v_k_174_){
_start:
{
lean_object* v_res_175_; 
v_res_175_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_FixedParams_evalFVar_spec__0(v_00_u03b4_172_, v_t_173_, v_k_174_);
lean_dec(v_k_174_);
lean_dec(v_t_173_);
return v_res_175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_evalArg(lean_object* v_arg_176_, lean_object* v_a_177_, lean_object* v_a_178_){
_start:
{
switch(lean_obj_tag(v_arg_176_))
{
case 0:
{
lean_object* v___x_179_; lean_object* v___x_180_; 
v___x_179_ = lean_box(1);
v___x_180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_180_, 0, v___x_179_);
lean_ctor_set(v___x_180_, 1, v_a_178_);
return v___x_180_;
}
case 1:
{
lean_object* v_fvarId_181_; lean_object* v___x_182_; 
v_fvarId_181_ = lean_ctor_get(v_arg_176_, 0);
v___x_182_ = l_Lean_Compiler_LCNF_FixedParams_evalFVar(v_fvarId_181_, v_a_177_, v_a_178_);
return v___x_182_;
}
case 2:
{
lean_object* v_expr_183_; 
v_expr_183_ = lean_ctor_get(v_arg_176_, 0);
if (lean_ptr_tag(v_expr_183_) == 1)
{
lean_object* v_fvarId_184_; lean_object* v___x_185_; 
v_fvarId_184_ = lean_ctor_get(v_expr_183_, 0);
v___x_185_ = l_Lean_Compiler_LCNF_FixedParams_evalFVar(v_fvarId_184_, v_a_177_, v_a_178_);
return v___x_185_;
}
else
{
lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_186_ = lean_box(0);
v___x_187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_187_, 0, v___x_186_);
lean_ctor_set(v___x_187_, 1, v_a_178_);
return v___x_187_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_evalArg___boxed(lean_object* v_arg_188_, lean_object* v_a_189_, lean_object* v_a_190_){
_start:
{
lean_object* v_res_191_; 
v_res_191_ = l_Lean_Compiler_LCNF_FixedParams_evalArg(v_arg_188_, v_a_189_, v_a_190_);
lean_dec_ref(v_a_189_);
lean_dec(v_arg_188_);
return v_res_191_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_FixedParams_inMutualBlock_spec__0(lean_object* v_declName_192_, lean_object* v_as_193_, size_t v_i_194_, size_t v_stop_195_){
_start:
{
uint8_t v___x_196_; 
v___x_196_ = lean_usize_dec_eq(v_i_194_, v_stop_195_);
if (v___x_196_ == 0)
{
lean_object* v___x_197_; lean_object* v_toSignature_198_; lean_object* v_name_199_; uint8_t v___x_200_; 
v___x_197_ = lean_array_uget_borrowed(v_as_193_, v_i_194_);
v_toSignature_198_ = lean_ctor_get(v___x_197_, 0);
v_name_199_ = lean_ctor_get(v_toSignature_198_, 0);
v___x_200_ = lean_name_eq(v_name_199_, v_declName_192_);
if (v___x_200_ == 0)
{
size_t v___x_201_; size_t v___x_202_; 
v___x_201_ = ((size_t)1ULL);
v___x_202_ = lean_usize_add(v_i_194_, v___x_201_);
v_i_194_ = v___x_202_;
goto _start;
}
else
{
return v___x_200_;
}
}
else
{
uint8_t v___x_204_; 
v___x_204_ = 0;
return v___x_204_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_FixedParams_inMutualBlock_spec__0___boxed(lean_object* v_declName_205_, lean_object* v_as_206_, lean_object* v_i_207_, lean_object* v_stop_208_){
_start:
{
size_t v_i_boxed_209_; size_t v_stop_boxed_210_; uint8_t v_res_211_; lean_object* v_r_212_; 
v_i_boxed_209_ = lean_unbox_usize(v_i_207_);
lean_dec(v_i_207_);
v_stop_boxed_210_ = lean_unbox_usize(v_stop_208_);
lean_dec(v_stop_208_);
v_res_211_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_FixedParams_inMutualBlock_spec__0(v_declName_205_, v_as_206_, v_i_boxed_209_, v_stop_boxed_210_);
lean_dec_ref(v_as_206_);
lean_dec(v_declName_205_);
v_r_212_ = lean_box(v_res_211_);
return v_r_212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_inMutualBlock(lean_object* v_declName_213_, lean_object* v_a_214_, lean_object* v_a_215_){
_start:
{
lean_object* v_decls_216_; lean_object* v___x_217_; lean_object* v___x_218_; uint8_t v___x_219_; 
v_decls_216_ = lean_ctor_get(v_a_214_, 0);
v___x_217_ = lean_unsigned_to_nat(0u);
v___x_218_ = lean_array_get_size(v_decls_216_);
v___x_219_ = lean_nat_dec_lt(v___x_217_, v___x_218_);
if (v___x_219_ == 0)
{
lean_object* v___x_220_; lean_object* v___x_221_; 
v___x_220_ = lean_box(v___x_219_);
v___x_221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_221_, 0, v___x_220_);
lean_ctor_set(v___x_221_, 1, v_a_215_);
return v___x_221_;
}
else
{
if (v___x_219_ == 0)
{
lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_222_ = lean_box(v___x_219_);
v___x_223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_223_, 0, v___x_222_);
lean_ctor_set(v___x_223_, 1, v_a_215_);
return v___x_223_;
}
else
{
size_t v___x_224_; size_t v___x_225_; uint8_t v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v___x_224_ = ((size_t)0ULL);
v___x_225_ = lean_usize_of_nat(v___x_218_);
v___x_226_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_FixedParams_inMutualBlock_spec__0(v_declName_213_, v_decls_216_, v___x_224_, v___x_225_);
v___x_227_ = lean_box(v___x_226_);
v___x_228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_228_, 0, v___x_227_);
lean_ctor_set(v___x_228_, 1, v_a_215_);
return v___x_228_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_inMutualBlock___boxed(lean_object* v_declName_229_, lean_object* v_a_230_, lean_object* v_a_231_){
_start:
{
lean_object* v_res_232_; 
v_res_232_ = l_Lean_Compiler_LCNF_FixedParams_inMutualBlock(v_declName_229_, v_a_230_, v_a_231_);
lean_dec_ref(v_a_230_);
lean_dec(v_declName_229_);
return v_res_232_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_mkAssignment_spec__0(lean_object* v_as_233_, size_t v_sz_234_, size_t v_i_235_, lean_object* v_b_236_){
_start:
{
uint8_t v___x_237_; 
v___x_237_ = lean_usize_dec_lt(v_i_235_, v_sz_234_);
if (v___x_237_ == 0)
{
return v_b_236_;
}
else
{
lean_object* v_snd_238_; lean_object* v_fst_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_272_; 
v_snd_238_ = lean_ctor_get(v_b_236_, 1);
v_fst_239_ = lean_ctor_get(v_b_236_, 0);
v_isSharedCheck_272_ = !lean_is_exclusive(v_b_236_);
if (v_isSharedCheck_272_ == 0)
{
v___x_241_ = v_b_236_;
v_isShared_242_ = v_isSharedCheck_272_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_snd_238_);
lean_inc(v_fst_239_);
lean_dec(v_b_236_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_272_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v_array_243_; lean_object* v_start_244_; lean_object* v_stop_245_; uint8_t v___x_246_; 
v_array_243_ = lean_ctor_get(v_snd_238_, 0);
v_start_244_ = lean_ctor_get(v_snd_238_, 1);
v_stop_245_ = lean_ctor_get(v_snd_238_, 2);
v___x_246_ = lean_nat_dec_lt(v_start_244_, v_stop_245_);
if (v___x_246_ == 0)
{
lean_object* v___x_248_; 
if (v_isShared_242_ == 0)
{
v___x_248_ = v___x_241_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v_fst_239_);
lean_ctor_set(v_reuseFailAlloc_249_, 1, v_snd_238_);
v___x_248_ = v_reuseFailAlloc_249_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
return v___x_248_;
}
}
else
{
lean_object* v___x_251_; uint8_t v_isShared_252_; uint8_t v_isSharedCheck_268_; 
lean_inc(v_stop_245_);
lean_inc(v_start_244_);
lean_inc_ref(v_array_243_);
v_isSharedCheck_268_ = !lean_is_exclusive(v_snd_238_);
if (v_isSharedCheck_268_ == 0)
{
lean_object* v_unused_269_; lean_object* v_unused_270_; lean_object* v_unused_271_; 
v_unused_269_ = lean_ctor_get(v_snd_238_, 2);
lean_dec(v_unused_269_);
v_unused_270_ = lean_ctor_get(v_snd_238_, 1);
lean_dec(v_unused_270_);
v_unused_271_ = lean_ctor_get(v_snd_238_, 0);
lean_dec(v_unused_271_);
v___x_251_ = v_snd_238_;
v_isShared_252_ = v_isSharedCheck_268_;
goto v_resetjp_250_;
}
else
{
lean_dec(v_snd_238_);
v___x_251_ = lean_box(0);
v_isShared_252_ = v_isSharedCheck_268_;
goto v_resetjp_250_;
}
v_resetjp_250_:
{
lean_object* v_a_253_; lean_object* v_fvarId_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_259_; 
v_a_253_ = lean_array_uget_borrowed(v_as_233_, v_i_235_);
v_fvarId_254_ = lean_ctor_get(v_a_253_, 0);
v___x_255_ = lean_array_fget(v_array_243_, v_start_244_);
v___x_256_ = lean_unsigned_to_nat(1u);
v___x_257_ = lean_nat_add(v_start_244_, v___x_256_);
lean_dec(v_start_244_);
if (v_isShared_252_ == 0)
{
lean_ctor_set(v___x_251_, 1, v___x_257_);
v___x_259_ = v___x_251_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_267_, 0, v_array_243_);
lean_ctor_set(v_reuseFailAlloc_267_, 1, v___x_257_);
lean_ctor_set(v_reuseFailAlloc_267_, 2, v_stop_245_);
v___x_259_ = v_reuseFailAlloc_267_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
lean_object* v___x_260_; lean_object* v___x_262_; 
lean_inc(v_fvarId_254_);
v___x_260_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_254_, v___x_255_, v_fst_239_);
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 1, v___x_259_);
lean_ctor_set(v___x_241_, 0, v___x_260_);
v___x_262_ = v___x_241_;
goto v_reusejp_261_;
}
else
{
lean_object* v_reuseFailAlloc_266_; 
v_reuseFailAlloc_266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_266_, 0, v___x_260_);
lean_ctor_set(v_reuseFailAlloc_266_, 1, v___x_259_);
v___x_262_ = v_reuseFailAlloc_266_;
goto v_reusejp_261_;
}
v_reusejp_261_:
{
size_t v___x_263_; size_t v___x_264_; 
v___x_263_ = ((size_t)1ULL);
v___x_264_ = lean_usize_add(v_i_235_, v___x_263_);
v_i_235_ = v___x_264_;
v_b_236_ = v___x_262_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_mkAssignment_spec__0___boxed(lean_object* v_as_273_, lean_object* v_sz_274_, lean_object* v_i_275_, lean_object* v_b_276_){
_start:
{
size_t v_sz_boxed_277_; size_t v_i_boxed_278_; lean_object* v_res_279_; 
v_sz_boxed_277_ = lean_unbox_usize(v_sz_274_);
lean_dec(v_sz_274_);
v_i_boxed_278_ = lean_unbox_usize(v_i_275_);
lean_dec(v_i_275_);
v_res_279_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_mkAssignment_spec__0(v_as_273_, v_sz_boxed_277_, v_i_boxed_278_, v_b_276_);
lean_dec_ref(v_as_273_);
return v_res_279_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_mkAssignment(lean_object* v_decl_280_, lean_object* v_values_281_){
_start:
{
lean_object* v_toSignature_282_; lean_object* v_params_283_; lean_object* v___x_284_; lean_object* v_assignment_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; size_t v_sz_289_; size_t v___x_290_; lean_object* v___x_291_; lean_object* v_fst_292_; 
v_toSignature_282_ = lean_ctor_get(v_decl_280_, 0);
v_params_283_ = lean_ctor_get(v_toSignature_282_, 3);
v___x_284_ = lean_array_get_size(v_values_281_);
v_assignment_285_ = lean_box(1);
v___x_286_ = lean_unsigned_to_nat(0u);
v___x_287_ = l_Array_toSubarray___redArg(v_values_281_, v___x_286_, v___x_284_);
v___x_288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_288_, 0, v_assignment_285_);
lean_ctor_set(v___x_288_, 1, v___x_287_);
v_sz_289_ = lean_array_size(v_params_283_);
v___x_290_ = ((size_t)0ULL);
v___x_291_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_mkAssignment_spec__0(v_params_283_, v_sz_289_, v___x_290_, v___x_288_);
v_fst_292_ = lean_ctor_get(v___x_291_, 0);
lean_inc(v_fst_292_);
lean_dec_ref(v___x_291_);
return v_fst_292_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_mkAssignment___boxed(lean_object* v_decl_293_, lean_object* v_values_294_){
_start:
{
lean_object* v_res_295_; 
v_res_295_ = l_Lean_Compiler_LCNF_FixedParams_mkAssignment(v_decl_293_, v_values_294_);
lean_dec_ref(v_decl_293_);
return v_res_295_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg(lean_object* v_params_304_, lean_object* v_args_305_, lean_object* v_range_306_, lean_object* v_b_307_, lean_object* v_i_308_, lean_object* v___y_309_){
_start:
{
lean_object* v_stop_310_; lean_object* v_step_311_; uint8_t v___x_312_; 
v_stop_310_ = lean_ctor_get(v_range_306_, 1);
v_step_311_ = lean_ctor_get(v_range_306_, 2);
v___x_312_ = lean_nat_dec_lt(v_i_308_, v_stop_310_);
if (v___x_312_ == 0)
{
lean_object* v___x_313_; 
lean_dec(v_i_308_);
v___x_313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_313_, 0, v_b_307_);
lean_ctor_set(v___x_313_, 1, v___y_309_);
return v___x_313_;
}
else
{
lean_object* v___x_314_; lean_object* v_fvarId_315_; lean_object* v___x_316_; lean_object* v_a_318_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; uint8_t v___x_324_; 
lean_dec_ref(v_b_307_);
v___x_314_ = lean_array_fget_borrowed(v_params_304_, v_i_308_);
v_fvarId_315_ = lean_ctor_get(v___x_314_, 0);
v___x_316_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg___closed__0));
v___x_321_ = lean_box(0);
v___x_322_ = lean_array_get_borrowed(v___x_321_, v_args_305_, v_i_308_);
lean_inc(v_fvarId_315_);
v___x_323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_323_, 0, v_fvarId_315_);
v___x_324_ = l_Lean_Compiler_LCNF_instBEqArg_beq___redArg(v___x_322_, v___x_323_);
lean_dec_ref_known(v___x_323_, 1);
if (v___x_324_ == 0)
{
uint8_t v___x_325_; 
v___x_325_ = l_Lean_Compiler_LCNF_instBEqArg_beq___redArg(v___x_322_, v___x_321_);
if (v___x_325_ == 0)
{
lean_object* v___x_326_; lean_object* v___x_327_; 
lean_dec(v_i_308_);
v___x_326_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg___closed__2));
v___x_327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_327_, 0, v___x_326_);
lean_ctor_set(v___x_327_, 1, v___y_309_);
return v___x_327_;
}
else
{
v_a_318_ = v___y_309_;
goto v___jp_317_;
}
}
else
{
v_a_318_ = v___y_309_;
goto v___jp_317_;
}
v___jp_317_:
{
lean_object* v___x_319_; 
v___x_319_ = lean_nat_add(v_i_308_, v_step_311_);
lean_dec(v_i_308_);
v_b_307_ = v___x_316_;
v_i_308_ = v___x_319_;
v___y_309_ = v_a_318_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg___boxed(lean_object* v_params_328_, lean_object* v_args_329_, lean_object* v_range_330_, lean_object* v_b_331_, lean_object* v_i_332_, lean_object* v___y_333_){
_start:
{
lean_object* v_res_334_; 
v_res_334_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg(v_params_328_, v_args_329_, v_range_330_, v_b_331_, v_i_332_, v___y_333_);
lean_dec_ref(v_range_330_);
lean_dec_ref(v_args_329_);
lean_dec_ref(v_params_328_);
return v_res_334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f(lean_object* v_decl_335_, lean_object* v_a_336_, lean_object* v_a_337_){
_start:
{
lean_object* v___y_339_; lean_object* v___y_343_; lean_object* v_value_346_; 
v_value_346_ = lean_ctor_get(v_decl_335_, 4);
lean_inc_ref(v_value_346_);
if (lean_ptr_tag(v_value_346_) == 0)
{
lean_object* v_decl_347_; lean_object* v_value_348_; 
v_decl_347_ = lean_ctor_get(v_value_346_, 0);
lean_inc_ref(v_decl_347_);
v_value_348_ = lean_ctor_get(v_decl_347_, 3);
lean_inc(v_value_348_);
if (lean_obj_tag(v_value_348_) == 4)
{
lean_object* v_params_349_; lean_object* v_k_350_; lean_object* v_fvarId_351_; lean_object* v_fvarId_352_; lean_object* v_args_353_; lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_411_; 
v_params_349_ = lean_ctor_get(v_decl_335_, 2);
lean_inc_ref(v_params_349_);
lean_dec_ref(v_decl_335_);
v_k_350_ = lean_ctor_get(v_value_346_, 1);
lean_inc_ref(v_k_350_);
lean_dec_ref_known(v_value_346_, 2);
v_fvarId_351_ = lean_ctor_get(v_decl_347_, 0);
lean_inc(v_fvarId_351_);
lean_dec_ref(v_decl_347_);
v_fvarId_352_ = lean_ctor_get(v_value_348_, 0);
v_args_353_ = lean_ctor_get(v_value_348_, 1);
v_isSharedCheck_411_ = !lean_is_exclusive(v_value_348_);
if (v_isSharedCheck_411_ == 0)
{
v___x_355_ = v_value_348_;
v_isShared_356_ = v_isSharedCheck_411_;
goto v_resetjp_354_;
}
else
{
lean_inc(v_args_353_);
lean_inc(v_fvarId_352_);
lean_dec(v_value_348_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_411_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
lean_object* v___x_357_; lean_object* v___x_358_; uint8_t v___x_359_; 
v___x_357_ = lean_array_get_size(v_args_353_);
v___x_358_ = lean_array_get_size(v_params_349_);
v___x_359_ = lean_nat_dec_eq(v___x_357_, v___x_358_);
if (v___x_359_ == 0)
{
lean_object* v___x_360_; lean_object* v___x_362_; 
lean_dec_ref(v_args_353_);
lean_dec(v_fvarId_352_);
lean_dec(v_fvarId_351_);
lean_dec_ref(v_k_350_);
lean_dec_ref(v_params_349_);
v___x_360_ = lean_box(0);
if (v_isShared_356_ == 0)
{
lean_ctor_set_tag(v___x_355_, 0);
lean_ctor_set(v___x_355_, 1, v_a_337_);
lean_ctor_set(v___x_355_, 0, v___x_360_);
v___x_362_ = v___x_355_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v___x_360_);
lean_ctor_set(v_reuseFailAlloc_363_, 1, v_a_337_);
v___x_362_ = v_reuseFailAlloc_363_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
return v___x_362_;
}
}
else
{
if (lean_ptr_tag(v_k_350_) == 5)
{
lean_object* v_fvarId_364_; uint8_t v___x_365_; 
v_fvarId_364_ = lean_ctor_get(v_k_350_, 0);
lean_inc(v_fvarId_364_);
lean_dec_ref_known(v_k_350_, 1);
v___x_365_ = l_Lean_instBEqFVarId_beq(v_fvarId_364_, v_fvarId_351_);
lean_dec(v_fvarId_351_);
lean_dec(v_fvarId_364_);
if (v___x_365_ == 0)
{
lean_object* v___x_366_; lean_object* v___x_368_; 
lean_dec_ref(v_args_353_);
lean_dec(v_fvarId_352_);
lean_dec_ref(v_params_349_);
v___x_366_ = lean_box(0);
if (v_isShared_356_ == 0)
{
lean_ctor_set_tag(v___x_355_, 0);
lean_ctor_set(v___x_355_, 1, v_a_337_);
lean_ctor_set(v___x_355_, 0, v___x_366_);
v___x_368_ = v___x_355_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_369_; 
v_reuseFailAlloc_369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_369_, 0, v___x_366_);
lean_ctor_set(v_reuseFailAlloc_369_, 1, v_a_337_);
v___x_368_ = v_reuseFailAlloc_369_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
return v___x_368_;
}
}
else
{
lean_object* v_assignment_370_; lean_object* v___x_371_; 
lean_del_object(v___x_355_);
v_assignment_370_ = lean_ctor_get(v_a_336_, 2);
v___x_371_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_FixedParams_evalFVar_spec__0___redArg(v_assignment_370_, v_fvarId_352_);
lean_dec(v_fvarId_352_);
if (lean_obj_tag(v___x_371_) == 1)
{
lean_object* v_val_372_; lean_object* v___x_374_; uint8_t v_isShared_375_; uint8_t v_isSharedCheck_406_; 
v_val_372_ = lean_ctor_get(v___x_371_, 0);
v_isSharedCheck_406_ = !lean_is_exclusive(v___x_371_);
if (v_isSharedCheck_406_ == 0)
{
v___x_374_ = v___x_371_;
v_isShared_375_ = v_isSharedCheck_406_;
goto v_resetjp_373_;
}
else
{
lean_inc(v_val_372_);
lean_dec(v___x_371_);
v___x_374_ = lean_box(0);
v_isShared_375_ = v_isSharedCheck_406_;
goto v_resetjp_373_;
}
v_resetjp_373_:
{
if (lean_obj_tag(v_val_372_) == 2)
{
lean_object* v_i_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v_a_382_; lean_object* v_fst_383_; 
v_i_376_ = lean_ctor_get(v_val_372_, 0);
lean_inc(v_i_376_);
lean_dec_ref_known(v_val_372_, 1);
v___x_377_ = lean_unsigned_to_nat(0u);
v___x_378_ = lean_unsigned_to_nat(1u);
v___x_379_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_379_, 0, v___x_377_);
lean_ctor_set(v___x_379_, 1, v___x_358_);
lean_ctor_set(v___x_379_, 2, v___x_378_);
v___x_380_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg___closed__0));
v___x_381_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg(v_params_349_, v_args_353_, v___x_379_, v___x_380_, v___x_377_, v_a_337_);
lean_dec_ref_known(v___x_379_, 3);
lean_dec_ref(v_args_353_);
lean_dec_ref(v_params_349_);
v_a_382_ = lean_ctor_get(v___x_381_, 0);
v_fst_383_ = lean_ctor_get(v_a_382_, 0);
if (!lean_is_scalar(v_fst_383_))
{
lean_object* v_a_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_404_; 
lean_inc_ref(v_fst_383_);
lean_dec(v_i_376_);
lean_del_object(v___x_374_);
v_a_396_ = lean_ctor_get(v___x_381_, 1);
v_isSharedCheck_404_ = !lean_is_exclusive(v___x_381_);
if (v_isSharedCheck_404_ == 0)
{
lean_object* v_unused_405_; 
v_unused_405_ = lean_ctor_get(v___x_381_, 0);
lean_dec(v_unused_405_);
v___x_398_ = v___x_381_;
v_isShared_399_ = v_isSharedCheck_404_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_a_396_);
lean_dec(v___x_381_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_404_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
lean_object* v_val_400_; lean_object* v___x_402_; 
v_val_400_ = lean_ctor_get(v_fst_383_, 0);
lean_inc(v_val_400_);
lean_dec_ref_known(v_fst_383_, 1);
if (v_isShared_399_ == 0)
{
lean_ctor_set(v___x_398_, 0, v_val_400_);
v___x_402_ = v___x_398_;
goto v_reusejp_401_;
}
else
{
lean_object* v_reuseFailAlloc_403_; 
v_reuseFailAlloc_403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_403_, 0, v_val_400_);
lean_ctor_set(v_reuseFailAlloc_403_, 1, v_a_396_);
v___x_402_ = v_reuseFailAlloc_403_;
goto v_reusejp_401_;
}
v_reusejp_401_:
{
return v___x_402_;
}
}
}
else
{
lean_object* v_a_384_; lean_object* v___x_386_; uint8_t v_isShared_387_; uint8_t v_isSharedCheck_394_; 
v_a_384_ = lean_ctor_get(v___x_381_, 1);
v_isSharedCheck_394_ = !lean_is_exclusive(v___x_381_);
if (v_isSharedCheck_394_ == 0)
{
lean_object* v_unused_395_; 
v_unused_395_ = lean_ctor_get(v___x_381_, 0);
lean_dec(v_unused_395_);
v___x_386_ = v___x_381_;
v_isShared_387_ = v_isSharedCheck_394_;
goto v_resetjp_385_;
}
else
{
lean_inc(v_a_384_);
lean_dec(v___x_381_);
v___x_386_ = lean_box(0);
v_isShared_387_ = v_isSharedCheck_394_;
goto v_resetjp_385_;
}
v_resetjp_385_:
{
lean_object* v___x_389_; 
if (v_isShared_375_ == 0)
{
lean_ctor_set(v___x_374_, 0, v_i_376_);
v___x_389_ = v___x_374_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_393_; 
v_reuseFailAlloc_393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_393_, 0, v_i_376_);
v___x_389_ = v_reuseFailAlloc_393_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
lean_object* v___x_391_; 
if (v_isShared_387_ == 0)
{
lean_ctor_set(v___x_386_, 0, v___x_389_);
v___x_391_ = v___x_386_;
goto v_reusejp_390_;
}
else
{
lean_object* v_reuseFailAlloc_392_; 
v_reuseFailAlloc_392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_392_, 0, v___x_389_);
lean_ctor_set(v_reuseFailAlloc_392_, 1, v_a_384_);
v___x_391_ = v_reuseFailAlloc_392_;
goto v_reusejp_390_;
}
v_reusejp_390_:
{
return v___x_391_;
}
}
}
}
}
else
{
lean_del_object(v___x_374_);
lean_dec(v_val_372_);
lean_dec_ref(v_args_353_);
lean_dec_ref(v_params_349_);
v___y_343_ = v_a_337_;
goto v___jp_342_;
}
}
}
else
{
lean_dec(v___x_371_);
lean_dec_ref(v_args_353_);
lean_dec_ref(v_params_349_);
v___y_343_ = v_a_337_;
goto v___jp_342_;
}
}
}
else
{
lean_object* v___x_407_; lean_object* v___x_409_; 
lean_dec_ref(v_args_353_);
lean_dec(v_fvarId_352_);
lean_dec(v_fvarId_351_);
lean_dec_ref(v_k_350_);
lean_dec_ref(v_params_349_);
v___x_407_ = lean_box(0);
if (v_isShared_356_ == 0)
{
lean_ctor_set_tag(v___x_355_, 0);
lean_ctor_set(v___x_355_, 1, v_a_337_);
lean_ctor_set(v___x_355_, 0, v___x_407_);
v___x_409_ = v___x_355_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_410_; 
v_reuseFailAlloc_410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_410_, 0, v___x_407_);
lean_ctor_set(v_reuseFailAlloc_410_, 1, v_a_337_);
v___x_409_ = v_reuseFailAlloc_410_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
return v___x_409_;
}
}
}
}
}
else
{
lean_dec(v_value_348_);
lean_dec_ref_known(v_value_346_, 2);
lean_dec_ref(v_decl_347_);
lean_dec_ref(v_decl_335_);
v___y_339_ = v_a_337_;
goto v___jp_338_;
}
}
else
{
lean_dec_ref(v_value_346_);
lean_dec_ref(v_decl_335_);
v___y_339_ = v_a_337_;
goto v___jp_338_;
}
v___jp_338_:
{
lean_object* v___x_340_; lean_object* v___x_341_; 
v___x_340_ = lean_box(0);
v___x_341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_341_, 0, v___x_340_);
lean_ctor_set(v___x_341_, 1, v___y_339_);
return v___x_341_;
}
v___jp_342_:
{
lean_object* v___x_344_; lean_object* v___x_345_; 
v___x_344_ = lean_box(0);
v___x_345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_345_, 0, v___x_344_);
lean_ctor_set(v___x_345_, 1, v___y_343_);
return v___x_345_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f___boxed(lean_object* v_decl_412_, lean_object* v_a_413_, lean_object* v_a_414_){
_start:
{
lean_object* v_res_415_; 
v_res_415_ = l_Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f(v_decl_412_, v_a_413_, v_a_414_);
lean_dec_ref(v_a_413_);
return v_res_415_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0(lean_object* v_params_416_, lean_object* v_args_417_, lean_object* v_range_418_, lean_object* v_b_419_, lean_object* v_i_420_, lean_object* v_hs_421_, lean_object* v_hl_422_, lean_object* v___y_423_, lean_object* v___y_424_){
_start:
{
lean_object* v___x_425_; 
v___x_425_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___redArg(v_params_416_, v_args_417_, v_range_418_, v_b_419_, v_i_420_, v___y_424_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0___boxed(lean_object* v_params_426_, lean_object* v_args_427_, lean_object* v_range_428_, lean_object* v_b_429_, lean_object* v_i_430_, lean_object* v_hs_431_, lean_object* v_hl_432_, lean_object* v___y_433_, lean_object* v___y_434_){
_start:
{
lean_object* v_res_435_; 
v_res_435_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f_spec__0(v_params_426_, v_args_427_, v_range_428_, v_b_429_, v_i_430_, v_hs_431_, v_hl_432_, v___y_433_, v___y_434_);
lean_dec_ref(v___y_433_);
lean_dec_ref(v_range_428_);
lean_dec_ref(v_args_427_);
lean_dec_ref(v_params_426_);
return v_res_435_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__7___redArg(lean_object* v_upperBound_436_, lean_object* v_args_437_, lean_object* v_a_438_, lean_object* v_b_439_, lean_object* v___y_440_, lean_object* v___y_441_){
_start:
{
lean_object* v_a_443_; lean_object* v_a_444_; uint8_t v___x_448_; 
v___x_448_ = lean_nat_dec_lt(v_a_438_, v_upperBound_436_);
if (v___x_448_ == 0)
{
lean_object* v___x_449_; 
lean_dec(v_a_438_);
v___x_449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_449_, 0, v_b_439_);
lean_ctor_set(v___x_449_, 1, v___y_441_);
return v___x_449_;
}
else
{
lean_object* v___x_450_; lean_object* v___x_451_; uint8_t v___x_452_; 
v___x_450_ = lean_box(0);
v___x_451_ = lean_array_get_size(v_args_437_);
v___x_452_ = lean_nat_dec_lt(v_a_438_, v___x_451_);
if (v___x_452_ == 0)
{
lean_object* v_visited_453_; lean_object* v_fixed_454_; lean_object* v___x_456_; uint8_t v_isShared_457_; uint8_t v_isSharedCheck_463_; 
v_visited_453_ = lean_ctor_get(v___y_441_, 0);
v_fixed_454_ = lean_ctor_get(v___y_441_, 1);
v_isSharedCheck_463_ = !lean_is_exclusive(v___y_441_);
if (v_isSharedCheck_463_ == 0)
{
v___x_456_ = v___y_441_;
v_isShared_457_ = v_isSharedCheck_463_;
goto v_resetjp_455_;
}
else
{
lean_inc(v_fixed_454_);
lean_inc(v_visited_453_);
lean_dec(v___y_441_);
v___x_456_ = lean_box(0);
v_isShared_457_ = v_isSharedCheck_463_;
goto v_resetjp_455_;
}
v_resetjp_455_:
{
lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_461_; 
v___x_458_ = lean_box(v___x_452_);
v___x_459_ = lean_array_set(v_fixed_454_, v_a_438_, v___x_458_);
if (v_isShared_457_ == 0)
{
lean_ctor_set(v___x_456_, 1, v___x_459_);
v___x_461_ = v___x_456_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v_visited_453_);
lean_ctor_set(v_reuseFailAlloc_462_, 1, v___x_459_);
v___x_461_ = v_reuseFailAlloc_462_;
goto v_reusejp_460_;
}
v_reusejp_460_:
{
v_a_443_ = v___x_450_;
v_a_444_ = v___x_461_;
goto v___jp_442_;
}
}
}
else
{
lean_object* v___x_464_; lean_object* v___x_465_; 
v___x_464_ = lean_array_fget_borrowed(v_args_437_, v_a_438_);
v___x_465_ = l_Lean_Compiler_LCNF_FixedParams_evalArg(v___x_464_, v___y_440_, v___y_441_);
if (lean_ptr_tag(v___x_465_) == 0)
{
lean_object* v_a_466_; lean_object* v_a_467_; lean_object* v___x_468_; uint8_t v___x_469_; 
v_a_466_ = lean_ctor_get(v___x_465_, 0);
lean_inc(v_a_466_);
v_a_467_ = lean_ctor_get(v___x_465_, 1);
lean_inc(v_a_467_);
lean_dec_ref_known(v___x_465_, 2);
lean_inc(v_a_438_);
v___x_468_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_468_, 0, v_a_438_);
v___x_469_ = l_Lean_Compiler_LCNF_FixedParams_instBEqAbsValue_beq(v_a_466_, v___x_468_);
lean_dec_ref_known(v___x_468_, 1);
if (v___x_469_ == 0)
{
lean_object* v___x_470_; uint8_t v___x_471_; 
v___x_470_ = lean_box(1);
v___x_471_ = l_Lean_Compiler_LCNF_FixedParams_instBEqAbsValue_beq(v_a_466_, v___x_470_);
lean_dec(v_a_466_);
if (v___x_471_ == 0)
{
lean_object* v_visited_472_; lean_object* v_fixed_473_; lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_482_; 
v_visited_472_ = lean_ctor_get(v_a_467_, 0);
v_fixed_473_ = lean_ctor_get(v_a_467_, 1);
v_isSharedCheck_482_ = !lean_is_exclusive(v_a_467_);
if (v_isSharedCheck_482_ == 0)
{
v___x_475_ = v_a_467_;
v_isShared_476_ = v_isSharedCheck_482_;
goto v_resetjp_474_;
}
else
{
lean_inc(v_fixed_473_);
lean_inc(v_visited_472_);
lean_dec(v_a_467_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_482_;
goto v_resetjp_474_;
}
v_resetjp_474_:
{
lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_480_; 
v___x_477_ = lean_box(v___x_471_);
v___x_478_ = lean_array_set(v_fixed_473_, v_a_438_, v___x_477_);
if (v_isShared_476_ == 0)
{
lean_ctor_set(v___x_475_, 1, v___x_478_);
v___x_480_ = v___x_475_;
goto v_reusejp_479_;
}
else
{
lean_object* v_reuseFailAlloc_481_; 
v_reuseFailAlloc_481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_481_, 0, v_visited_472_);
lean_ctor_set(v_reuseFailAlloc_481_, 1, v___x_478_);
v___x_480_ = v_reuseFailAlloc_481_;
goto v_reusejp_479_;
}
v_reusejp_479_:
{
v_a_443_ = v___x_450_;
v_a_444_ = v___x_480_;
goto v___jp_442_;
}
}
}
else
{
v_a_443_ = v___x_450_;
v_a_444_ = v_a_467_;
goto v___jp_442_;
}
}
else
{
lean_dec(v_a_466_);
v_a_443_ = v___x_450_;
v_a_444_ = v_a_467_;
goto v___jp_442_;
}
}
else
{
lean_object* v_a_483_; lean_object* v_a_484_; lean_object* v___x_486_; uint8_t v_isShared_487_; uint8_t v_isSharedCheck_491_; 
lean_dec(v_a_438_);
v_a_483_ = lean_ctor_get(v___x_465_, 0);
v_a_484_ = lean_ctor_get(v___x_465_, 1);
v_isSharedCheck_491_ = !lean_is_exclusive(v___x_465_);
if (v_isSharedCheck_491_ == 0)
{
v___x_486_ = v___x_465_;
v_isShared_487_ = v_isSharedCheck_491_;
goto v_resetjp_485_;
}
else
{
lean_inc(v_a_484_);
lean_inc(v_a_483_);
lean_dec(v___x_465_);
v___x_486_ = lean_box(0);
v_isShared_487_ = v_isSharedCheck_491_;
goto v_resetjp_485_;
}
v_resetjp_485_:
{
lean_object* v___x_489_; 
if (v_isShared_487_ == 0)
{
v___x_489_ = v___x_486_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_490_; 
v_reuseFailAlloc_490_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_490_, 0, v_a_483_);
lean_ctor_set(v_reuseFailAlloc_490_, 1, v_a_484_);
v___x_489_ = v_reuseFailAlloc_490_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
return v___x_489_;
}
}
}
}
}
v___jp_442_:
{
lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_445_ = lean_unsigned_to_nat(1u);
v___x_446_ = lean_nat_add(v_a_438_, v___x_445_);
lean_dec(v_a_438_);
v_a_438_ = v___x_446_;
v_b_439_ = v_a_443_;
v___y_441_ = v_a_444_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__7___redArg___boxed(lean_object* v_upperBound_492_, lean_object* v_args_493_, lean_object* v_a_494_, lean_object* v_b_495_, lean_object* v___y_496_, lean_object* v___y_497_){
_start:
{
lean_object* v_res_498_; 
v_res_498_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__7___redArg(v_upperBound_492_, v_args_493_, v_a_494_, v_b_495_, v___y_496_, v___y_497_);
lean_dec_ref(v___y_496_);
lean_dec_ref(v_args_493_);
lean_dec(v_upperBound_492_);
return v_res_498_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1_spec__4___redArg(lean_object* v_xs_499_, lean_object* v_ys_500_, lean_object* v_x_501_){
_start:
{
lean_object* v_zero_502_; uint8_t v_isZero_503_; 
v_zero_502_ = lean_unsigned_to_nat(0u);
v_isZero_503_ = lean_nat_dec_eq(v_x_501_, v_zero_502_);
if (v_isZero_503_ == 1)
{
lean_dec(v_x_501_);
return v_isZero_503_;
}
else
{
lean_object* v_one_504_; lean_object* v_n_505_; lean_object* v___x_506_; lean_object* v___x_507_; uint8_t v___x_508_; 
v_one_504_ = lean_unsigned_to_nat(1u);
v_n_505_ = lean_nat_sub(v_x_501_, v_one_504_);
lean_dec(v_x_501_);
v___x_506_ = lean_array_fget_borrowed(v_xs_499_, v_n_505_);
v___x_507_ = lean_array_fget_borrowed(v_ys_500_, v_n_505_);
v___x_508_ = l_Lean_Compiler_LCNF_FixedParams_instBEqAbsValue_beq(v___x_506_, v___x_507_);
if (v___x_508_ == 0)
{
lean_dec(v_n_505_);
return v___x_508_;
}
else
{
v_x_501_ = v_n_505_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1_spec__4___redArg___boxed(lean_object* v_xs_510_, lean_object* v_ys_511_, lean_object* v_x_512_){
_start:
{
uint8_t v_res_513_; lean_object* v_r_514_; 
v_res_513_ = l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1_spec__4___redArg(v_xs_510_, v_ys_511_, v_x_512_);
lean_dec_ref(v_ys_511_);
lean_dec_ref(v_xs_510_);
v_r_514_ = lean_box(v_res_513_);
return v_r_514_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1___redArg(lean_object* v_a_515_, lean_object* v_x_516_){
_start:
{
if (!lean_is_scalar(v_x_516_))
{
lean_object* v_key_518_; lean_object* v_tail_519_; lean_object* v_fst_520_; lean_object* v_snd_521_; lean_object* v_fst_522_; lean_object* v_snd_523_; uint8_t v___x_524_; 
v_key_518_ = lean_ctor_get(v_x_516_, 0);
v_tail_519_ = lean_ctor_get(v_x_516_, 2);
v_fst_520_ = lean_ctor_get(v_key_518_, 0);
v_snd_521_ = lean_ctor_get(v_key_518_, 1);
v_fst_522_ = lean_ctor_get(v_a_515_, 0);
v_snd_523_ = lean_ctor_get(v_a_515_, 1);
v___x_524_ = lean_name_eq(v_fst_520_, v_fst_522_);
if (v___x_524_ == 0)
{
v_x_516_ = v_tail_519_;
goto _start;
}
else
{
lean_object* v___x_526_; lean_object* v___x_527_; uint8_t v___x_528_; 
v___x_526_ = lean_array_get_size(v_snd_521_);
v___x_527_ = lean_array_get_size(v_snd_523_);
v___x_528_ = lean_nat_dec_eq(v___x_526_, v___x_527_);
if (v___x_528_ == 0)
{
v_x_516_ = v_tail_519_;
goto _start;
}
else
{
uint8_t v___x_530_; 
v___x_530_ = l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1_spec__4___redArg(v_snd_521_, v_snd_523_, v___x_526_);
if (v___x_530_ == 0)
{
v_x_516_ = v_tail_519_;
goto _start;
}
else
{
return v___x_530_;
}
}
}
}
else
{
uint8_t v___x_517_; 
v___x_517_ = 0;
return v___x_517_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1___redArg___boxed(lean_object* v_a_532_, lean_object* v_x_533_){
_start:
{
uint8_t v_res_534_; lean_object* v_r_535_; 
v_res_534_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1___redArg(v_a_532_, v_x_533_);
lean_dec(v_x_533_);
lean_dec_ref(v_a_532_);
v_r_535_ = lean_box(v_res_534_);
return v_r_535_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__2(lean_object* v_as_536_, size_t v_i_537_, size_t v_stop_538_, uint64_t v_b_539_){
_start:
{
uint8_t v___x_540_; 
v___x_540_ = lean_usize_dec_eq(v_i_537_, v_stop_538_);
if (v___x_540_ == 0)
{
lean_object* v___x_541_; uint64_t v___x_542_; uint64_t v___x_543_; size_t v___x_544_; size_t v___x_545_; 
v___x_541_ = lean_array_uget_borrowed(v_as_536_, v_i_537_);
v___x_542_ = l_Lean_Compiler_LCNF_FixedParams_instHashableAbsValue_hash(v___x_541_);
v___x_543_ = lean_uint64_mix_hash(v_b_539_, v___x_542_);
v___x_544_ = ((size_t)1ULL);
v___x_545_ = lean_usize_add(v_i_537_, v___x_544_);
v_i_537_ = v___x_545_;
v_b_539_ = v___x_543_;
goto _start;
}
else
{
return v_b_539_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__2___boxed(lean_object* v_as_547_, lean_object* v_i_548_, lean_object* v_stop_549_, lean_object* v_b_550_){
_start:
{
size_t v_i_boxed_551_; size_t v_stop_boxed_552_; uint64_t v_b_boxed_553_; uint64_t v_res_554_; lean_object* v_r_555_; 
v_i_boxed_551_ = lean_unbox_usize(v_i_548_);
lean_dec(v_i_548_);
v_stop_boxed_552_ = lean_unbox_usize(v_stop_549_);
lean_dec(v_stop_549_);
v_b_boxed_553_ = lean_unbox_uint64(v_b_550_);
lean_dec_ref(v_b_550_);
v_res_554_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__2(v_as_547_, v_i_boxed_551_, v_stop_boxed_552_, v_b_boxed_553_);
lean_dec_ref(v_as_547_);
v_r_555_ = lean_box_uint64(v_res_554_);
return v_r_555_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2_spec__4_spec__8_spec__14___redArg(lean_object* v_x_556_, lean_object* v_x_557_){
_start:
{
if (!lean_is_scalar(v_x_557_))
{
lean_object* v_key_558_; lean_object* v_value_559_; lean_object* v_tail_560_; lean_object* v___x_562_; uint8_t v_isShared_563_; uint8_t v_isSharedCheck_599_; 
v_key_558_ = lean_ctor_get(v_x_557_, 0);
v_value_559_ = lean_ctor_get(v_x_557_, 1);
v_tail_560_ = lean_ctor_get(v_x_557_, 2);
v_isSharedCheck_599_ = !lean_is_exclusive(v_x_557_);
if (v_isSharedCheck_599_ == 0)
{
v___x_562_ = v_x_557_;
v_isShared_563_ = v_isSharedCheck_599_;
goto v_resetjp_561_;
}
else
{
lean_inc(v_tail_560_);
lean_inc(v_value_559_);
lean_inc(v_key_558_);
lean_dec(v_x_557_);
v___x_562_ = lean_box(0);
v_isShared_563_ = v_isSharedCheck_599_;
goto v_resetjp_561_;
}
v_resetjp_561_:
{
lean_object* v_fst_564_; lean_object* v_snd_565_; lean_object* v___x_566_; uint64_t v___y_568_; uint64_t v___y_569_; uint64_t v___y_589_; 
v_fst_564_ = lean_ctor_get(v_key_558_, 0);
v_snd_565_ = lean_ctor_get(v_key_558_, 1);
v___x_566_ = lean_array_get_size(v_x_556_);
if (lean_obj_tag(v_fst_564_) == 0)
{
uint64_t v___x_597_; 
v___x_597_ = 1723ULL;
v___y_589_ = v___x_597_;
goto v___jp_588_;
}
else
{
uint64_t v_hash_598_; 
v_hash_598_ = lean_ctor_get_uint64(v_fst_564_, sizeof(void*)*2);
v___y_589_ = v_hash_598_;
goto v___jp_588_;
}
v___jp_567_:
{
uint64_t v___x_570_; uint64_t v___x_571_; uint64_t v___x_572_; uint64_t v_fold_573_; uint64_t v___x_574_; uint64_t v___x_575_; uint64_t v___x_576_; size_t v___x_577_; size_t v___x_578_; size_t v___x_579_; size_t v___x_580_; size_t v___x_581_; lean_object* v___x_582_; lean_object* v___x_584_; 
v___x_570_ = lean_uint64_mix_hash(v___y_568_, v___y_569_);
v___x_571_ = 32ULL;
v___x_572_ = lean_uint64_shift_right(v___x_570_, v___x_571_);
v_fold_573_ = lean_uint64_xor(v___x_570_, v___x_572_);
v___x_574_ = 16ULL;
v___x_575_ = lean_uint64_shift_right(v_fold_573_, v___x_574_);
v___x_576_ = lean_uint64_xor(v_fold_573_, v___x_575_);
v___x_577_ = lean_uint64_to_usize(v___x_576_);
v___x_578_ = lean_usize_of_nat(v___x_566_);
v___x_579_ = ((size_t)1ULL);
v___x_580_ = lean_usize_sub(v___x_578_, v___x_579_);
v___x_581_ = lean_usize_land(v___x_577_, v___x_580_);
v___x_582_ = lean_array_uget_borrowed(v_x_556_, v___x_581_);
lean_inc(v___x_582_);
if (v_isShared_563_ == 0)
{
lean_ctor_set(v___x_562_, 2, v___x_582_);
v___x_584_ = v___x_562_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_587_; 
v_reuseFailAlloc_587_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_587_, 0, v_key_558_);
lean_ctor_set(v_reuseFailAlloc_587_, 1, v_value_559_);
lean_ctor_set(v_reuseFailAlloc_587_, 2, v___x_582_);
v___x_584_ = v_reuseFailAlloc_587_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
lean_object* v___x_585_; 
v___x_585_ = lean_array_uset(v_x_556_, v___x_581_, v___x_584_);
v_x_556_ = v___x_585_;
v_x_557_ = v_tail_560_;
goto _start;
}
}
v___jp_588_:
{
uint64_t v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; uint8_t v___x_593_; 
v___x_590_ = 7ULL;
v___x_591_ = lean_unsigned_to_nat(0u);
v___x_592_ = lean_array_get_size(v_snd_565_);
v___x_593_ = lean_nat_dec_lt(v___x_591_, v___x_592_);
if (v___x_593_ == 0)
{
v___y_568_ = v___y_589_;
v___y_569_ = v___x_590_;
goto v___jp_567_;
}
else
{
size_t v___x_594_; size_t v___x_595_; uint64_t v___x_596_; 
v___x_594_ = ((size_t)0ULL);
v___x_595_ = lean_usize_of_nat(v___x_592_);
v___x_596_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__2(v_snd_565_, v___x_594_, v___x_595_, v___x_590_);
v___y_568_ = v___y_589_;
v___y_569_ = v___x_596_;
goto v___jp_567_;
}
}
}
}
else
{
return v_x_556_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2_spec__4_spec__8___redArg(lean_object* v_i_600_, lean_object* v_source_601_, lean_object* v_target_602_){
_start:
{
lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_603_ = lean_array_get_size(v_source_601_);
v___x_604_ = lean_nat_dec_lt(v_i_600_, v___x_603_);
if (v___x_604_ == 0)
{
lean_dec_ref(v_source_601_);
lean_dec(v_i_600_);
return v_target_602_;
}
else
{
lean_object* v_xs_605_; lean_object* v_es_606_; lean_object* v___x_607_; lean_object* v_source_608_; lean_object* v_target_609_; lean_object* v___x_610_; lean_object* v___x_611_; 
v_xs_605_ = lean_ensure_exclusive_array(v_source_601_);
v_es_606_ = lean_array_fget_borrowed(v_xs_605_, v_i_600_);
v___x_607_ = lean_box(0);
v_source_608_ = lean_array_fset_exclusive_no_dec(v_xs_605_, v_i_600_, v___x_607_);
v_target_609_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2_spec__4_spec__8_spec__14___redArg(v_target_602_, v_es_606_);
v___x_610_ = lean_unsigned_to_nat(1u);
v___x_611_ = lean_nat_add(v_i_600_, v___x_610_);
lean_dec(v_i_600_);
v_i_600_ = v___x_611_;
v_source_601_ = v_source_608_;
v_target_602_ = v_target_609_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2_spec__4___redArg(lean_object* v_data_613_){
_start:
{
lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v_nbuckets_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; 
v___x_614_ = lean_array_get_size(v_data_613_);
v___x_615_ = lean_unsigned_to_nat(2u);
v_nbuckets_616_ = lean_nat_mul(v___x_614_, v___x_615_);
v___x_617_ = lean_unsigned_to_nat(0u);
v___x_618_ = lean_box(0);
v___x_619_ = lean_mk_array(v_nbuckets_616_, v___x_618_);
v___x_620_ = lean_array_propagate_mark(v_data_613_, v___x_619_);
v___x_621_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2_spec__4_spec__8___redArg(v___x_617_, v_data_613_, v___x_620_);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2___redArg(lean_object* v_m_622_, lean_object* v_a_623_, lean_object* v_b_624_){
_start:
{
lean_object* v_size_625_; lean_object* v_buckets_626_; lean_object* v_fst_627_; lean_object* v_snd_628_; lean_object* v___x_629_; uint64_t v___y_631_; uint64_t v___y_632_; uint64_t v___y_671_; 
v_size_625_ = lean_ctor_get(v_m_622_, 0);
v_buckets_626_ = lean_ctor_get(v_m_622_, 1);
v_fst_627_ = lean_ctor_get(v_a_623_, 0);
v_snd_628_ = lean_ctor_get(v_a_623_, 1);
v___x_629_ = lean_array_get_size(v_buckets_626_);
if (lean_obj_tag(v_fst_627_) == 0)
{
uint64_t v___x_679_; 
v___x_679_ = 1723ULL;
v___y_671_ = v___x_679_;
goto v___jp_670_;
}
else
{
uint64_t v_hash_680_; 
v_hash_680_ = lean_ctor_get_uint64(v_fst_627_, sizeof(void*)*2);
v___y_671_ = v_hash_680_;
goto v___jp_670_;
}
v___jp_630_:
{
uint64_t v___x_633_; uint64_t v___x_634_; uint64_t v___x_635_; uint64_t v_fold_636_; uint64_t v___x_637_; uint64_t v___x_638_; uint64_t v___x_639_; size_t v___x_640_; size_t v___x_641_; size_t v___x_642_; size_t v___x_643_; size_t v___x_644_; lean_object* v_bkt_645_; uint8_t v___x_646_; 
v___x_633_ = lean_uint64_mix_hash(v___y_631_, v___y_632_);
v___x_634_ = 32ULL;
v___x_635_ = lean_uint64_shift_right(v___x_633_, v___x_634_);
v_fold_636_ = lean_uint64_xor(v___x_633_, v___x_635_);
v___x_637_ = 16ULL;
v___x_638_ = lean_uint64_shift_right(v_fold_636_, v___x_637_);
v___x_639_ = lean_uint64_xor(v_fold_636_, v___x_638_);
v___x_640_ = lean_uint64_to_usize(v___x_639_);
v___x_641_ = lean_usize_of_nat(v___x_629_);
v___x_642_ = ((size_t)1ULL);
v___x_643_ = lean_usize_sub(v___x_641_, v___x_642_);
v___x_644_ = lean_usize_land(v___x_640_, v___x_643_);
v_bkt_645_ = lean_array_uget_borrowed(v_buckets_626_, v___x_644_);
v___x_646_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1___redArg(v_a_623_, v_bkt_645_);
if (v___x_646_ == 0)
{
lean_object* v___x_648_; uint8_t v_isShared_649_; uint8_t v_isSharedCheck_667_; 
lean_inc_ref(v_buckets_626_);
lean_inc(v_size_625_);
v_isSharedCheck_667_ = !lean_is_exclusive(v_m_622_);
if (v_isSharedCheck_667_ == 0)
{
lean_object* v_unused_668_; lean_object* v_unused_669_; 
v_unused_668_ = lean_ctor_get(v_m_622_, 1);
lean_dec(v_unused_668_);
v_unused_669_ = lean_ctor_get(v_m_622_, 0);
lean_dec(v_unused_669_);
v___x_648_ = v_m_622_;
v_isShared_649_ = v_isSharedCheck_667_;
goto v_resetjp_647_;
}
else
{
lean_dec(v_m_622_);
v___x_648_ = lean_box(0);
v_isShared_649_ = v_isSharedCheck_667_;
goto v_resetjp_647_;
}
v_resetjp_647_:
{
lean_object* v___x_650_; lean_object* v_size_x27_651_; lean_object* v___x_652_; lean_object* v_buckets_x27_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; uint8_t v___x_659_; 
v___x_650_ = lean_unsigned_to_nat(1u);
v_size_x27_651_ = lean_nat_add(v_size_625_, v___x_650_);
lean_dec(v_size_625_);
lean_inc(v_bkt_645_);
v___x_652_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_652_, 0, v_a_623_);
lean_ctor_set(v___x_652_, 1, v_b_624_);
lean_ctor_set(v___x_652_, 2, v_bkt_645_);
v_buckets_x27_653_ = lean_array_uset(v_buckets_626_, v___x_644_, v___x_652_);
v___x_654_ = lean_unsigned_to_nat(4u);
v___x_655_ = lean_nat_mul(v_size_x27_651_, v___x_654_);
v___x_656_ = lean_unsigned_to_nat(3u);
v___x_657_ = lean_nat_div(v___x_655_, v___x_656_);
lean_dec(v___x_655_);
v___x_658_ = lean_array_get_size(v_buckets_x27_653_);
v___x_659_ = lean_nat_dec_le(v___x_657_, v___x_658_);
lean_dec(v___x_657_);
if (v___x_659_ == 0)
{
lean_object* v_val_660_; lean_object* v___x_662_; 
v_val_660_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2_spec__4___redArg(v_buckets_x27_653_);
if (v_isShared_649_ == 0)
{
lean_ctor_set(v___x_648_, 1, v_val_660_);
lean_ctor_set(v___x_648_, 0, v_size_x27_651_);
v___x_662_ = v___x_648_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v_size_x27_651_);
lean_ctor_set(v_reuseFailAlloc_663_, 1, v_val_660_);
v___x_662_ = v_reuseFailAlloc_663_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
return v___x_662_;
}
}
else
{
lean_object* v___x_665_; 
if (v_isShared_649_ == 0)
{
lean_ctor_set(v___x_648_, 1, v_buckets_x27_653_);
lean_ctor_set(v___x_648_, 0, v_size_x27_651_);
v___x_665_ = v___x_648_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v_size_x27_651_);
lean_ctor_set(v_reuseFailAlloc_666_, 1, v_buckets_x27_653_);
v___x_665_ = v_reuseFailAlloc_666_;
goto v_reusejp_664_;
}
v_reusejp_664_:
{
return v___x_665_;
}
}
}
}
else
{
lean_dec(v_b_624_);
lean_dec_ref(v_a_623_);
return v_m_622_;
}
}
v___jp_670_:
{
uint64_t v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; uint8_t v___x_675_; 
v___x_672_ = 7ULL;
v___x_673_ = lean_unsigned_to_nat(0u);
v___x_674_ = lean_array_get_size(v_snd_628_);
v___x_675_ = lean_nat_dec_lt(v___x_673_, v___x_674_);
if (v___x_675_ == 0)
{
v___y_631_ = v___y_671_;
v___y_632_ = v___x_672_;
goto v___jp_630_;
}
else
{
size_t v___x_676_; size_t v___x_677_; uint64_t v___x_678_; 
v___x_676_ = ((size_t)0ULL);
v___x_677_ = lean_usize_of_nat(v___x_674_);
v___x_678_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__2(v_snd_628_, v___x_676_, v___x_677_, v___x_672_);
v___y_631_ = v___y_671_;
v___y_632_ = v___x_678_;
goto v___jp_630_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__3___redArg(lean_object* v_f_681_, lean_object* v_v_682_, lean_object* v___y_683_, lean_object* v___y_684_){
_start:
{
if (lean_ptr_tag(v_v_682_) == 0)
{
lean_object* v_code_685_; lean_object* v___x_686_; 
v_code_685_ = lean_ctor_get(v_v_682_, 0);
lean_inc_ref(v_code_685_);
lean_dec_ref_known(v_v_682_, 1);
lean_inc_ref(v___y_683_);
v___x_686_ = lean_apply_3(v_f_681_, v_code_685_, v___y_683_, v___y_684_);
return v___x_686_;
}
else
{
lean_object* v___x_687_; lean_object* v___x_688_; 
lean_dec_ref_known(v_v_682_, 1);
lean_dec_ref(v_f_681_);
v___x_687_ = lean_box(0);
v___x_688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_688_, 0, v___x_687_);
lean_ctor_set(v___x_688_, 1, v___y_684_);
return v___x_688_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__3___redArg___boxed(lean_object* v_f_689_, lean_object* v_v_690_, lean_object* v___y_691_, lean_object* v___y_692_){
_start:
{
lean_object* v_res_693_; 
v_res_693_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__3___redArg(v_f_689_, v_v_690_, v___y_691_, v___y_692_);
lean_dec_ref(v___y_691_);
return v_res_693_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1___redArg(lean_object* v_m_694_, lean_object* v_a_695_){
_start:
{
lean_object* v_buckets_696_; lean_object* v_fst_697_; lean_object* v_snd_698_; lean_object* v___x_699_; uint64_t v___y_701_; uint64_t v___y_702_; uint64_t v___y_718_; 
v_buckets_696_ = lean_ctor_get(v_m_694_, 1);
v_fst_697_ = lean_ctor_get(v_a_695_, 0);
v_snd_698_ = lean_ctor_get(v_a_695_, 1);
v___x_699_ = lean_array_get_size(v_buckets_696_);
if (lean_obj_tag(v_fst_697_) == 0)
{
uint64_t v___x_726_; 
v___x_726_ = 1723ULL;
v___y_718_ = v___x_726_;
goto v___jp_717_;
}
else
{
uint64_t v_hash_727_; 
v_hash_727_ = lean_ctor_get_uint64(v_fst_697_, sizeof(void*)*2);
v___y_718_ = v_hash_727_;
goto v___jp_717_;
}
v___jp_700_:
{
uint64_t v___x_703_; uint64_t v___x_704_; uint64_t v___x_705_; uint64_t v_fold_706_; uint64_t v___x_707_; uint64_t v___x_708_; uint64_t v___x_709_; size_t v___x_710_; size_t v___x_711_; size_t v___x_712_; size_t v___x_713_; size_t v___x_714_; lean_object* v___x_715_; uint8_t v___x_716_; 
v___x_703_ = lean_uint64_mix_hash(v___y_701_, v___y_702_);
v___x_704_ = 32ULL;
v___x_705_ = lean_uint64_shift_right(v___x_703_, v___x_704_);
v_fold_706_ = lean_uint64_xor(v___x_703_, v___x_705_);
v___x_707_ = 16ULL;
v___x_708_ = lean_uint64_shift_right(v_fold_706_, v___x_707_);
v___x_709_ = lean_uint64_xor(v_fold_706_, v___x_708_);
v___x_710_ = lean_uint64_to_usize(v___x_709_);
v___x_711_ = lean_usize_of_nat(v___x_699_);
v___x_712_ = ((size_t)1ULL);
v___x_713_ = lean_usize_sub(v___x_711_, v___x_712_);
v___x_714_ = lean_usize_land(v___x_710_, v___x_713_);
v___x_715_ = lean_array_uget_borrowed(v_buckets_696_, v___x_714_);
v___x_716_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1___redArg(v_a_695_, v___x_715_);
return v___x_716_;
}
v___jp_717_:
{
uint64_t v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; uint8_t v___x_722_; 
v___x_719_ = 7ULL;
v___x_720_ = lean_unsigned_to_nat(0u);
v___x_721_ = lean_array_get_size(v_snd_698_);
v___x_722_ = lean_nat_dec_lt(v___x_720_, v___x_721_);
if (v___x_722_ == 0)
{
v___y_701_ = v___y_718_;
v___y_702_ = v___x_719_;
goto v___jp_700_;
}
else
{
size_t v___x_723_; size_t v___x_724_; uint64_t v___x_725_; 
v___x_723_ = ((size_t)0ULL);
v___x_724_ = lean_usize_of_nat(v___x_721_);
v___x_725_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__2(v_snd_698_, v___x_723_, v___x_724_, v___x_719_);
v___y_701_ = v___y_718_;
v___y_702_ = v___x_725_;
goto v___jp_700_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1___redArg___boxed(lean_object* v_m_728_, lean_object* v_a_729_){
_start:
{
uint8_t v_res_730_; lean_object* v_r_731_; 
v_res_730_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1___redArg(v_m_728_, v_a_729_);
lean_dec_ref(v_a_729_);
lean_dec_ref(v_m_728_);
v_r_731_ = lean_box(v_res_730_);
return v_r_731_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__4___redArg(lean_object* v_upperBound_732_, lean_object* v_args_733_, lean_object* v_a_734_, lean_object* v_b_735_, lean_object* v___y_736_, lean_object* v___y_737_){
_start:
{
lean_object* v_a_739_; lean_object* v_a_740_; uint8_t v___x_744_; 
v___x_744_ = lean_nat_dec_lt(v_a_734_, v_upperBound_732_);
if (v___x_744_ == 0)
{
lean_object* v___x_745_; 
lean_dec(v_a_734_);
v___x_745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_745_, 0, v_b_735_);
lean_ctor_set(v___x_745_, 1, v___y_737_);
return v___x_745_;
}
else
{
lean_object* v___x_746_; uint8_t v___x_747_; 
v___x_746_ = lean_array_get_size(v_args_733_);
v___x_747_ = lean_nat_dec_lt(v_a_734_, v___x_746_);
if (v___x_747_ == 0)
{
lean_object* v___x_748_; lean_object* v___x_749_; 
v___x_748_ = lean_box(0);
v___x_749_ = lean_array_push(v_b_735_, v___x_748_);
v_a_739_ = v___x_749_;
v_a_740_ = v___y_737_;
goto v___jp_738_;
}
else
{
lean_object* v___x_750_; lean_object* v___x_751_; 
v___x_750_ = lean_array_fget_borrowed(v_args_733_, v_a_734_);
v___x_751_ = l_Lean_Compiler_LCNF_FixedParams_evalArg(v___x_750_, v___y_736_, v___y_737_);
if (lean_ptr_tag(v___x_751_) == 0)
{
lean_object* v_a_752_; lean_object* v_a_753_; lean_object* v___x_754_; 
v_a_752_ = lean_ctor_get(v___x_751_, 0);
lean_inc(v_a_752_);
v_a_753_ = lean_ctor_get(v___x_751_, 1);
lean_inc(v_a_753_);
lean_dec_ref_known(v___x_751_, 2);
v___x_754_ = lean_array_push(v_b_735_, v_a_752_);
v_a_739_ = v___x_754_;
v_a_740_ = v_a_753_;
goto v___jp_738_;
}
else
{
lean_object* v_a_755_; lean_object* v_a_756_; lean_object* v___x_758_; uint8_t v_isShared_759_; uint8_t v_isSharedCheck_763_; 
lean_dec_ref(v_b_735_);
lean_dec(v_a_734_);
v_a_755_ = lean_ctor_get(v___x_751_, 0);
v_a_756_ = lean_ctor_get(v___x_751_, 1);
v_isSharedCheck_763_ = !lean_is_exclusive(v___x_751_);
if (v_isSharedCheck_763_ == 0)
{
v___x_758_ = v___x_751_;
v_isShared_759_ = v_isSharedCheck_763_;
goto v_resetjp_757_;
}
else
{
lean_inc(v_a_756_);
lean_inc(v_a_755_);
lean_dec(v___x_751_);
v___x_758_ = lean_box(0);
v_isShared_759_ = v_isSharedCheck_763_;
goto v_resetjp_757_;
}
v_resetjp_757_:
{
lean_object* v___x_761_; 
if (v_isShared_759_ == 0)
{
v___x_761_ = v___x_758_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v_a_755_);
lean_ctor_set(v_reuseFailAlloc_762_, 1, v_a_756_);
v___x_761_ = v_reuseFailAlloc_762_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
return v___x_761_;
}
}
}
}
}
v___jp_738_:
{
lean_object* v___x_741_; lean_object* v___x_742_; 
v___x_741_ = lean_unsigned_to_nat(1u);
v___x_742_ = lean_nat_add(v_a_734_, v___x_741_);
lean_dec(v_a_734_);
v_a_734_ = v___x_742_;
v_b_735_ = v_a_739_;
v___y_737_ = v_a_740_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__4___redArg___boxed(lean_object* v_upperBound_764_, lean_object* v_args_765_, lean_object* v_a_766_, lean_object* v_b_767_, lean_object* v___y_768_, lean_object* v___y_769_){
_start:
{
lean_object* v_res_770_; 
v_res_770_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__4___redArg(v_upperBound_764_, v_args_765_, v_a_766_, v_b_767_, v___y_768_, v___y_769_);
lean_dec_ref(v___y_768_);
lean_dec_ref(v_args_765_);
lean_dec(v_upperBound_764_);
return v_res_770_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__6_spec__9(uint8_t v_a_771_, uint8_t v___x_772_, lean_object* v_as_773_, size_t v_i_774_, size_t v_stop_775_){
_start:
{
uint8_t v___x_780_; 
v___x_780_ = lean_usize_dec_eq(v_i_774_, v_stop_775_);
if (v___x_780_ == 0)
{
uint8_t v___x_781_; uint8_t v___y_783_; lean_object* v___x_784_; uint8_t v___x_785_; 
v___x_781_ = 1;
v___x_784_ = lean_array_uget_borrowed(v_as_773_, v_i_774_);
v___x_785_ = lean_unbox(v___x_784_);
if (v___x_785_ == 0)
{
if (v_a_771_ == 0)
{
v___y_783_ = v___x_772_;
goto v___jp_782_;
}
else
{
goto v___jp_776_;
}
}
else
{
v___y_783_ = v_a_771_;
goto v___jp_782_;
}
v___jp_782_:
{
if (v___y_783_ == 0)
{
goto v___jp_776_;
}
else
{
return v___x_781_;
}
}
}
else
{
uint8_t v___x_786_; 
v___x_786_ = 0;
return v___x_786_;
}
v___jp_776_:
{
size_t v___x_777_; size_t v___x_778_; 
v___x_777_ = ((size_t)1ULL);
v___x_778_ = lean_usize_add(v_i_774_, v___x_777_);
v_i_774_ = v___x_778_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__6_spec__9___boxed(lean_object* v_a_787_, lean_object* v___x_788_, lean_object* v_as_789_, lean_object* v_i_790_, lean_object* v_stop_791_){
_start:
{
uint8_t v_a_boxed_792_; uint8_t v___x_8754__boxed_793_; size_t v_i_boxed_794_; size_t v_stop_boxed_795_; uint8_t v_res_796_; lean_object* v_r_797_; 
v_a_boxed_792_ = lean_unbox(v_a_787_);
v___x_8754__boxed_793_ = lean_unbox(v___x_788_);
v_i_boxed_794_ = lean_unbox_usize(v_i_790_);
lean_dec(v_i_790_);
v_stop_boxed_795_ = lean_unbox_usize(v_stop_791_);
lean_dec(v_stop_791_);
v_res_796_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__6_spec__9(v_a_boxed_792_, v___x_8754__boxed_793_, v_as_789_, v_i_boxed_794_, v_stop_boxed_795_);
lean_dec_ref(v_as_789_);
v_r_797_ = lean_box(v_res_796_);
return v_r_797_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__6(uint8_t v___x_798_, lean_object* v_as_799_, uint8_t v_a_800_){
_start:
{
lean_object* v___x_801_; lean_object* v___x_802_; uint8_t v___x_803_; 
v___x_801_ = lean_unsigned_to_nat(0u);
v___x_802_ = lean_array_get_size(v_as_799_);
v___x_803_ = lean_nat_dec_lt(v___x_801_, v___x_802_);
if (v___x_803_ == 0)
{
return v___x_803_;
}
else
{
size_t v___x_804_; size_t v___x_805_; uint8_t v___x_806_; 
v___x_804_ = ((size_t)0ULL);
v___x_805_ = lean_usize_of_nat(v___x_802_);
v___x_806_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__6_spec__9(v_a_800_, v___x_798_, v_as_799_, v___x_804_, v___x_805_);
return v___x_806_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__6___boxed(lean_object* v___x_807_, lean_object* v_as_808_, lean_object* v_a_809_){
_start:
{
uint8_t v___x_8779__boxed_810_; uint8_t v_a_boxed_811_; uint8_t v_res_812_; lean_object* v_r_813_; 
v___x_8779__boxed_810_ = lean_unbox(v___x_807_);
v_a_boxed_811_ = lean_unbox(v_a_809_);
v_res_812_ = l_Array_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__6(v___x_8779__boxed_810_, v_as_808_, v_a_boxed_811_);
lean_dec_ref(v_as_808_);
v_r_813_ = lean_box(v_res_812_);
return v_r_813_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__5___lam__0___boxed(lean_object* v_a_816_, lean_object* v_a_817_, lean_object* v_c_818_, lean_object* v___y_819_, lean_object* v___y_820_){
_start:
{
lean_object* v_res_821_; 
v_res_821_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__5___lam__0(v_a_816_, v_a_817_, v_c_818_, v___y_819_, v___y_820_);
lean_dec_ref(v___y_819_);
lean_dec_ref(v_a_816_);
return v_res_821_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__5(lean_object* v_declName_822_, lean_object* v_args_823_, lean_object* v_as_824_, size_t v_sz_825_, size_t v_i_826_, lean_object* v_b_827_, lean_object* v___y_828_, lean_object* v___y_829_){
_start:
{
lean_object* v_a_831_; lean_object* v_a_832_; uint8_t v___x_836_; 
v___x_836_ = lean_usize_dec_lt(v_i_826_, v_sz_825_);
if (v___x_836_ == 0)
{
lean_object* v___x_837_; 
lean_dec(v_declName_822_);
v___x_837_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_837_, 0, v_b_827_);
lean_ctor_set(v___x_837_, 1, v___y_829_);
return v___x_837_;
}
else
{
lean_object* v_a_838_; lean_object* v_toSignature_839_; lean_object* v_value_840_; lean_object* v_name_841_; lean_object* v_params_842_; lean_object* v___x_843_; uint8_t v___x_844_; 
v_a_838_ = lean_array_uget_borrowed(v_as_824_, v_i_826_);
v_toSignature_839_ = lean_ctor_get(v_a_838_, 0);
v_value_840_ = lean_ctor_get(v_a_838_, 1);
v_name_841_ = lean_ctor_get(v_toSignature_839_, 0);
v_params_842_ = lean_ctor_get(v_toSignature_839_, 3);
v___x_843_ = lean_box(0);
v___x_844_ = lean_name_eq(v_declName_822_, v_name_841_);
if (v___x_844_ == 0)
{
v_a_831_ = v___x_843_;
v_a_832_ = v___y_829_;
goto v___jp_830_;
}
else
{
lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; 
v___x_845_ = lean_array_get_size(v_params_842_);
v___x_846_ = lean_unsigned_to_nat(0u);
v___x_847_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__5___closed__0));
v___x_848_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__4___redArg(v___x_845_, v_args_823_, v___x_846_, v___x_847_, v___y_828_, v___y_829_);
if (lean_ptr_tag(v___x_848_) == 0)
{
lean_object* v_a_849_; lean_object* v_a_850_; lean_object* v_visited_851_; lean_object* v_fixed_852_; lean_object* v___x_853_; uint8_t v___x_854_; 
v_a_849_ = lean_ctor_get(v___x_848_, 1);
lean_inc(v_a_849_);
v_a_850_ = lean_ctor_get(v___x_848_, 0);
lean_inc_n(v_a_850_, 2);
lean_dec_ref_known(v___x_848_, 2);
v_visited_851_ = lean_ctor_get(v_a_849_, 0);
v_fixed_852_ = lean_ctor_get(v_a_849_, 1);
lean_inc(v_declName_822_);
v___x_853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_853_, 0, v_declName_822_);
lean_ctor_set(v___x_853_, 1, v_a_850_);
v___x_854_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1___redArg(v_visited_851_, v___x_853_);
if (v___x_854_ == 0)
{
lean_object* v___x_856_; uint8_t v_isShared_857_; uint8_t v_isSharedCheck_865_; 
lean_inc_ref(v_fixed_852_);
lean_inc_ref(v_visited_851_);
v_isSharedCheck_865_ = !lean_is_exclusive(v_a_849_);
if (v_isSharedCheck_865_ == 0)
{
lean_object* v_unused_866_; lean_object* v_unused_867_; 
v_unused_866_ = lean_ctor_get(v_a_849_, 1);
lean_dec(v_unused_866_);
v_unused_867_ = lean_ctor_get(v_a_849_, 0);
lean_dec(v_unused_867_);
v___x_856_ = v_a_849_;
v_isShared_857_ = v_isSharedCheck_865_;
goto v_resetjp_855_;
}
else
{
lean_dec(v_a_849_);
v___x_856_ = lean_box(0);
v_isShared_857_ = v_isSharedCheck_865_;
goto v_resetjp_855_;
}
v_resetjp_855_:
{
lean_object* v___f_858_; lean_object* v___x_859_; lean_object* v___x_861_; 
lean_inc(v_a_838_);
v___f_858_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__5___lam__0___boxed), 5, 2);
lean_closure_set(v___f_858_, 0, v_a_838_);
lean_closure_set(v___f_858_, 1, v_a_850_);
v___x_859_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2___redArg(v_visited_851_, v___x_853_, v___x_843_);
if (v_isShared_857_ == 0)
{
lean_ctor_set(v___x_856_, 0, v___x_859_);
v___x_861_ = v___x_856_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v___x_859_);
lean_ctor_set(v_reuseFailAlloc_864_, 1, v_fixed_852_);
v___x_861_ = v_reuseFailAlloc_864_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
lean_object* v___x_862_; 
lean_inc_ref(v_value_840_);
v___x_862_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__3___redArg(v___f_858_, v_value_840_, v___y_828_, v___x_861_);
if (lean_ptr_tag(v___x_862_) == 0)
{
lean_object* v_a_863_; 
v_a_863_ = lean_ctor_get(v___x_862_, 1);
lean_inc(v_a_863_);
lean_dec_ref_known(v___x_862_, 2);
v_a_831_ = v___x_843_;
v_a_832_ = v_a_863_;
goto v___jp_830_;
}
else
{
lean_dec(v_declName_822_);
return v___x_862_;
}
}
}
}
else
{
lean_dec_ref_known(v___x_853_, 2);
lean_dec(v_a_850_);
v_a_831_ = v___x_843_;
v_a_832_ = v_a_849_;
goto v___jp_830_;
}
}
else
{
lean_object* v_a_868_; lean_object* v_a_869_; lean_object* v___x_871_; uint8_t v_isShared_872_; uint8_t v_isSharedCheck_876_; 
lean_dec(v_declName_822_);
v_a_868_ = lean_ctor_get(v___x_848_, 0);
v_a_869_ = lean_ctor_get(v___x_848_, 1);
v_isSharedCheck_876_ = !lean_is_exclusive(v___x_848_);
if (v_isSharedCheck_876_ == 0)
{
v___x_871_ = v___x_848_;
v_isShared_872_ = v_isSharedCheck_876_;
goto v_resetjp_870_;
}
else
{
lean_inc(v_a_869_);
lean_inc(v_a_868_);
lean_dec(v___x_848_);
v___x_871_ = lean_box(0);
v_isShared_872_ = v_isSharedCheck_876_;
goto v_resetjp_870_;
}
v_resetjp_870_:
{
lean_object* v___x_874_; 
if (v_isShared_872_ == 0)
{
v___x_874_ = v___x_871_;
goto v_reusejp_873_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v_a_868_);
lean_ctor_set(v_reuseFailAlloc_875_, 1, v_a_869_);
v___x_874_ = v_reuseFailAlloc_875_;
goto v_reusejp_873_;
}
v_reusejp_873_:
{
return v___x_874_;
}
}
}
}
}
v___jp_830_:
{
size_t v___x_833_; size_t v___x_834_; 
v___x_833_ = ((size_t)1ULL);
v___x_834_ = lean_usize_add(v_i_826_, v___x_833_);
v_i_826_ = v___x_834_;
v_b_827_ = v_a_831_;
v___y_829_ = v_a_832_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_evalApp(lean_object* v_declName_877_, lean_object* v_args_878_, lean_object* v_a_879_, lean_object* v_a_880_){
_start:
{
lean_object* v___y_882_; lean_object* v_decls_883_; lean_object* v___y_884_; lean_object* v_main_898_; lean_object* v_toSignature_899_; lean_object* v_decls_900_; lean_object* v_name_901_; lean_object* v_params_902_; uint8_t v___x_903_; 
v_main_898_ = lean_ctor_get(v_a_879_, 1);
v_toSignature_899_ = lean_ctor_get(v_main_898_, 0);
v_decls_900_ = lean_ctor_get(v_a_879_, 0);
v_name_901_ = lean_ctor_get(v_toSignature_899_, 0);
v_params_902_ = lean_ctor_get(v_toSignature_899_, 3);
v___x_903_ = lean_name_eq(v_declName_877_, v_name_901_);
if (v___x_903_ == 0)
{
v___y_882_ = v_a_879_;
v_decls_883_ = v_decls_900_;
v___y_884_ = v_a_880_;
goto v___jp_881_;
}
else
{
lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; 
v___x_904_ = lean_array_get_size(v_params_902_);
v___x_905_ = lean_unsigned_to_nat(0u);
v___x_906_ = lean_box(0);
v___x_907_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__7___redArg(v___x_904_, v_args_878_, v___x_905_, v___x_906_, v_a_879_, v_a_880_);
if (lean_ptr_tag(v___x_907_) == 0)
{
lean_object* v_a_908_; lean_object* v___x_910_; uint8_t v_isShared_911_; uint8_t v_isSharedCheck_917_; 
v_a_908_ = lean_ctor_get(v___x_907_, 1);
v_isSharedCheck_917_ = !lean_is_exclusive(v___x_907_);
if (v_isSharedCheck_917_ == 0)
{
lean_object* v_unused_918_; 
v_unused_918_ = lean_ctor_get(v___x_907_, 0);
lean_dec(v_unused_918_);
v___x_910_ = v___x_907_;
v_isShared_911_ = v_isSharedCheck_917_;
goto v_resetjp_909_;
}
else
{
lean_inc(v_a_908_);
lean_dec(v___x_907_);
v___x_910_ = lean_box(0);
v_isShared_911_ = v_isSharedCheck_917_;
goto v_resetjp_909_;
}
v_resetjp_909_:
{
lean_object* v_fixed_912_; uint8_t v___x_913_; 
v_fixed_912_ = lean_ctor_get(v_a_908_, 1);
v___x_913_ = l_Array_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__6(v___x_903_, v_fixed_912_, v___x_903_);
if (v___x_913_ == 0)
{
lean_object* v___x_915_; 
lean_dec(v_declName_877_);
if (v_isShared_911_ == 0)
{
lean_ctor_set_tag(v___x_910_, 1);
lean_ctor_set(v___x_910_, 0, v___x_906_);
v___x_915_ = v___x_910_;
goto v_reusejp_914_;
}
else
{
lean_object* v_reuseFailAlloc_916_; 
v_reuseFailAlloc_916_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_916_, 0, v___x_906_);
lean_ctor_set(v_reuseFailAlloc_916_, 1, v_a_908_);
v___x_915_ = v_reuseFailAlloc_916_;
goto v_reusejp_914_;
}
v_reusejp_914_:
{
return v___x_915_;
}
}
else
{
lean_del_object(v___x_910_);
v___y_882_ = v_a_879_;
v_decls_883_ = v_decls_900_;
v___y_884_ = v_a_908_;
goto v___jp_881_;
}
}
}
else
{
lean_dec(v_declName_877_);
return v___x_907_;
}
}
v___jp_881_:
{
lean_object* v___x_885_; size_t v_sz_886_; size_t v___x_887_; lean_object* v___x_888_; 
v___x_885_ = lean_box(0);
v_sz_886_ = lean_array_size(v_decls_883_);
v___x_887_ = ((size_t)0ULL);
v___x_888_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__5(v_declName_877_, v_args_878_, v_decls_883_, v_sz_886_, v___x_887_, v___x_885_, v___y_882_, v___y_884_);
if (lean_ptr_tag(v___x_888_) == 0)
{
lean_object* v_a_889_; lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_896_; 
v_a_889_ = lean_ctor_get(v___x_888_, 1);
v_isSharedCheck_896_ = !lean_is_exclusive(v___x_888_);
if (v_isSharedCheck_896_ == 0)
{
lean_object* v_unused_897_; 
v_unused_897_ = lean_ctor_get(v___x_888_, 0);
lean_dec(v_unused_897_);
v___x_891_ = v___x_888_;
v_isShared_892_ = v_isSharedCheck_896_;
goto v_resetjp_890_;
}
else
{
lean_inc(v_a_889_);
lean_dec(v___x_888_);
v___x_891_ = lean_box(0);
v_isShared_892_ = v_isSharedCheck_896_;
goto v_resetjp_890_;
}
v_resetjp_890_:
{
lean_object* v___x_894_; 
if (v_isShared_892_ == 0)
{
lean_ctor_set(v___x_891_, 0, v___x_885_);
v___x_894_ = v___x_891_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v___x_885_);
lean_ctor_set(v_reuseFailAlloc_895_, 1, v_a_889_);
v___x_894_ = v_reuseFailAlloc_895_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
return v___x_894_;
}
}
}
else
{
return v___x_888_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_evalLetValue(lean_object* v_e_919_, lean_object* v_a_920_, lean_object* v_a_921_){
_start:
{
if (lean_obj_tag(v_e_919_) == 3)
{
lean_object* v_declName_922_; lean_object* v_args_923_; lean_object* v___x_924_; 
v_declName_922_ = lean_ctor_get(v_e_919_, 0);
lean_inc(v_declName_922_);
v_args_923_ = lean_ctor_get(v_e_919_, 2);
lean_inc_ref(v_args_923_);
lean_dec_ref_known(v_e_919_, 3);
v___x_924_ = l_Lean_Compiler_LCNF_FixedParams_evalApp(v_declName_922_, v_args_923_, v_a_920_, v_a_921_);
lean_dec_ref(v_args_923_);
return v___x_924_;
}
else
{
lean_object* v___x_925_; lean_object* v___x_926_; 
lean_dec(v_e_919_);
v___x_925_ = lean_box(0);
v___x_926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_926_, 0, v___x_925_);
lean_ctor_set(v___x_926_, 1, v_a_921_);
return v___x_926_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FixedParams_evalCode_spec__9(lean_object* v_as_927_, size_t v_i_928_, size_t v_stop_929_, lean_object* v_b_930_, lean_object* v___y_931_, lean_object* v___y_932_){
_start:
{
lean_object* v___y_934_; uint8_t v___x_941_; 
v___x_941_ = lean_usize_dec_eq(v_i_928_, v_stop_929_);
if (v___x_941_ == 0)
{
lean_object* v___x_942_; 
v___x_942_ = lean_array_uget_borrowed(v_as_927_, v_i_928_);
switch(lean_obj_tag(v___x_942_))
{
case 0:
{
lean_object* v_code_943_; 
v_code_943_ = lean_ctor_get(v___x_942_, 2);
lean_inc_ref(v_code_943_);
v___y_934_ = v_code_943_;
goto v___jp_933_;
}
case 1:
{
lean_object* v_code_944_; 
v_code_944_ = lean_ctor_get(v___x_942_, 1);
lean_inc_ref(v_code_944_);
v___y_934_ = v_code_944_;
goto v___jp_933_;
}
case 2:
{
lean_object* v_code_945_; 
v_code_945_ = lean_ctor_get(v___x_942_, 0);
lean_inc_ref(v_code_945_);
v___y_934_ = v_code_945_;
goto v___jp_933_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_946_; 
v___x_946_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_946_, 0, v_b_930_);
lean_ctor_set(v___x_946_, 1, v___y_932_);
return v___x_946_;
}
v___jp_933_:
{
lean_object* v___x_935_; 
lean_inc_ref(v___y_931_);
v___x_935_ = l_Lean_Compiler_LCNF_FixedParams_evalCode(v___y_934_, v___y_931_, v___y_932_);
if (lean_ptr_tag(v___x_935_) == 0)
{
lean_object* v_a_936_; lean_object* v_a_937_; size_t v___x_938_; size_t v___x_939_; 
v_a_936_ = lean_ctor_get(v___x_935_, 0);
lean_inc(v_a_936_);
v_a_937_ = lean_ctor_get(v___x_935_, 1);
lean_inc(v_a_937_);
lean_dec_ref_known(v___x_935_, 2);
v___x_938_ = ((size_t)1ULL);
v___x_939_ = lean_usize_add(v_i_928_, v___x_938_);
v_i_928_ = v___x_939_;
v_b_930_ = v_a_936_;
v___y_932_ = v_a_937_;
goto _start;
}
else
{
return v___x_935_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_evalCode(lean_object* v_code_947_, lean_object* v_a_948_, lean_object* v_a_949_){
_start:
{
switch(lean_ptr_tag(v_code_947_))
{
case 0:
{
lean_object* v_decl_950_; lean_object* v_k_951_; lean_object* v_value_952_; lean_object* v___x_953_; 
v_decl_950_ = lean_ctor_get(v_code_947_, 0);
lean_inc_ref(v_decl_950_);
v_k_951_ = lean_ctor_get(v_code_947_, 1);
lean_inc_ref(v_k_951_);
lean_dec_ref_known(v_code_947_, 2);
v_value_952_ = lean_ctor_get(v_decl_950_, 3);
lean_inc(v_value_952_);
lean_dec_ref(v_decl_950_);
v___x_953_ = l_Lean_Compiler_LCNF_FixedParams_evalLetValue(v_value_952_, v_a_948_, v_a_949_);
if (lean_ptr_tag(v___x_953_) == 0)
{
lean_object* v_a_954_; 
v_a_954_ = lean_ctor_get(v___x_953_, 1);
lean_inc(v_a_954_);
lean_dec_ref_known(v___x_953_, 2);
v_code_947_ = v_k_951_;
v_a_949_ = v_a_954_;
goto _start;
}
else
{
lean_dec_ref(v_k_951_);
lean_dec_ref(v_a_948_);
return v___x_953_;
}
}
case 1:
{
lean_object* v_decl_956_; lean_object* v_k_957_; lean_object* v___x_958_; 
v_decl_956_ = lean_ctor_get(v_code_947_, 0);
lean_inc_ref_n(v_decl_956_, 2);
v_k_957_ = lean_ctor_get(v_code_947_, 1);
lean_inc_ref(v_k_957_);
lean_dec_ref_known(v_code_947_, 2);
v___x_958_ = l_Lean_Compiler_LCNF_FixedParams_isEquivalentFunDecl_x3f(v_decl_956_, v_a_948_, v_a_949_);
if (lean_ptr_tag(v___x_958_) == 0)
{
lean_object* v_a_959_; 
v_a_959_ = lean_ctor_get(v___x_958_, 0);
lean_inc(v_a_959_);
if (lean_obj_tag(v_a_959_) == 1)
{
lean_object* v_a_960_; lean_object* v_val_961_; lean_object* v___x_963_; uint8_t v_isShared_964_; uint8_t v_isSharedCheck_975_; 
v_a_960_ = lean_ctor_get(v___x_958_, 1);
lean_inc(v_a_960_);
lean_dec_ref_known(v___x_958_, 2);
v_val_961_ = lean_ctor_get(v_a_959_, 0);
v_isSharedCheck_975_ = !lean_is_exclusive(v_a_959_);
if (v_isSharedCheck_975_ == 0)
{
v___x_963_ = v_a_959_;
v_isShared_964_ = v_isSharedCheck_975_;
goto v_resetjp_962_;
}
else
{
lean_inc(v_val_961_);
lean_dec(v_a_959_);
v___x_963_ = lean_box(0);
v_isShared_964_ = v_isSharedCheck_975_;
goto v_resetjp_962_;
}
v_resetjp_962_:
{
lean_object* v_fvarId_965_; lean_object* v_decls_966_; lean_object* v_main_967_; lean_object* v_assignment_968_; lean_object* v___x_970_; 
v_fvarId_965_ = lean_ctor_get(v_decl_956_, 0);
lean_inc(v_fvarId_965_);
lean_dec_ref(v_decl_956_);
v_decls_966_ = lean_ctor_get(v_a_948_, 0);
lean_inc_ref(v_decls_966_);
v_main_967_ = lean_ctor_get(v_a_948_, 1);
lean_inc_ref(v_main_967_);
v_assignment_968_ = lean_ctor_get(v_a_948_, 2);
lean_inc(v_assignment_968_);
lean_dec_ref(v_a_948_);
if (v_isShared_964_ == 0)
{
lean_ctor_set_tag(v___x_963_, 2);
v___x_970_ = v___x_963_;
goto v_reusejp_969_;
}
else
{
lean_object* v_reuseFailAlloc_974_; 
v_reuseFailAlloc_974_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_974_, 0, v_val_961_);
v___x_970_ = v_reuseFailAlloc_974_;
goto v_reusejp_969_;
}
v_reusejp_969_:
{
lean_object* v___x_971_; lean_object* v___x_972_; 
v___x_971_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_965_, v___x_970_, v_assignment_968_);
v___x_972_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_972_, 0, v_decls_966_);
lean_ctor_set(v___x_972_, 1, v_main_967_);
lean_ctor_set(v___x_972_, 2, v___x_971_);
v_code_947_ = v_k_957_;
v_a_948_ = v___x_972_;
v_a_949_ = v_a_960_;
goto _start;
}
}
}
else
{
lean_object* v_a_976_; lean_object* v_value_977_; lean_object* v___x_978_; 
lean_dec(v_a_959_);
v_a_976_ = lean_ctor_get(v___x_958_, 1);
lean_inc(v_a_976_);
lean_dec_ref_known(v___x_958_, 2);
v_value_977_ = lean_ctor_get(v_decl_956_, 4);
lean_inc_ref(v_value_977_);
lean_dec_ref(v_decl_956_);
lean_inc_ref(v_a_948_);
v___x_978_ = l_Lean_Compiler_LCNF_FixedParams_evalCode(v_value_977_, v_a_948_, v_a_976_);
if (lean_ptr_tag(v___x_978_) == 0)
{
lean_object* v_a_979_; 
v_a_979_ = lean_ctor_get(v___x_978_, 1);
lean_inc(v_a_979_);
lean_dec_ref_known(v___x_978_, 2);
v_code_947_ = v_k_957_;
v_a_949_ = v_a_979_;
goto _start;
}
else
{
lean_dec_ref(v_k_957_);
lean_dec_ref(v_a_948_);
return v___x_978_;
}
}
}
else
{
lean_object* v_a_981_; lean_object* v_a_982_; lean_object* v___x_984_; uint8_t v_isShared_985_; uint8_t v_isSharedCheck_989_; 
lean_dec_ref(v_k_957_);
lean_dec_ref(v_decl_956_);
lean_dec_ref(v_a_948_);
v_a_981_ = lean_ctor_get(v___x_958_, 0);
v_a_982_ = lean_ctor_get(v___x_958_, 1);
v_isSharedCheck_989_ = !lean_is_exclusive(v___x_958_);
if (v_isSharedCheck_989_ == 0)
{
v___x_984_ = v___x_958_;
v_isShared_985_ = v_isSharedCheck_989_;
goto v_resetjp_983_;
}
else
{
lean_inc(v_a_982_);
lean_inc(v_a_981_);
lean_dec(v___x_958_);
v___x_984_ = lean_box(0);
v_isShared_985_ = v_isSharedCheck_989_;
goto v_resetjp_983_;
}
v_resetjp_983_:
{
lean_object* v___x_987_; 
if (v_isShared_985_ == 0)
{
v___x_987_ = v___x_984_;
goto v_reusejp_986_;
}
else
{
lean_object* v_reuseFailAlloc_988_; 
v_reuseFailAlloc_988_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_988_, 0, v_a_981_);
lean_ctor_set(v_reuseFailAlloc_988_, 1, v_a_982_);
v___x_987_ = v_reuseFailAlloc_988_;
goto v_reusejp_986_;
}
v_reusejp_986_:
{
return v___x_987_;
}
}
}
}
case 2:
{
lean_object* v_decl_990_; lean_object* v_k_991_; lean_object* v_value_992_; lean_object* v___x_993_; 
v_decl_990_ = lean_ctor_get(v_code_947_, 0);
lean_inc_ref(v_decl_990_);
v_k_991_ = lean_ctor_get(v_code_947_, 1);
lean_inc_ref(v_k_991_);
lean_dec_ref_known(v_code_947_, 2);
v_value_992_ = lean_ctor_get(v_decl_990_, 4);
lean_inc_ref(v_value_992_);
lean_dec_ref(v_decl_990_);
lean_inc_ref(v_a_948_);
v___x_993_ = l_Lean_Compiler_LCNF_FixedParams_evalCode(v_value_992_, v_a_948_, v_a_949_);
if (lean_ptr_tag(v___x_993_) == 0)
{
lean_object* v_a_994_; 
v_a_994_ = lean_ctor_get(v___x_993_, 1);
lean_inc(v_a_994_);
lean_dec_ref_known(v___x_993_, 2);
v_code_947_ = v_k_991_;
v_a_949_ = v_a_994_;
goto _start;
}
else
{
lean_dec_ref(v_k_991_);
lean_dec_ref(v_a_948_);
return v___x_993_;
}
}
case 3:
{
lean_object* v___x_997_; uint8_t v_isShared_998_; uint8_t v_isSharedCheck_1003_; 
lean_dec_ref(v_a_948_);
v_isSharedCheck_1003_ = !lean_is_exclusive(v_code_947_);
if (v_isSharedCheck_1003_ == 0)
{
lean_object* v_unused_1004_; lean_object* v_unused_1005_; 
v_unused_1004_ = lean_ctor_get(v_code_947_, 1);
lean_dec(v_unused_1004_);
v_unused_1005_ = lean_ctor_get(v_code_947_, 0);
lean_dec(v_unused_1005_);
v___x_997_ = v_code_947_;
v_isShared_998_ = v_isSharedCheck_1003_;
goto v_resetjp_996_;
}
else
{
lean_dec(v_code_947_);
v___x_997_ = lean_box(0);
v_isShared_998_ = v_isSharedCheck_1003_;
goto v_resetjp_996_;
}
v_resetjp_996_:
{
lean_object* v___x_999_; lean_object* v___x_1001_; 
v___x_999_ = lean_box(0);
if (v_isShared_998_ == 0)
{
lean_ctor_set_tag(v___x_997_, 0);
lean_ctor_set(v___x_997_, 1, v_a_949_);
lean_ctor_set(v___x_997_, 0, v___x_999_);
v___x_1001_ = v___x_997_;
goto v_reusejp_1000_;
}
else
{
lean_object* v_reuseFailAlloc_1002_; 
v_reuseFailAlloc_1002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1002_, 0, v___x_999_);
lean_ctor_set(v_reuseFailAlloc_1002_, 1, v_a_949_);
v___x_1001_ = v_reuseFailAlloc_1002_;
goto v_reusejp_1000_;
}
v_reusejp_1000_:
{
return v___x_1001_;
}
}
}
case 4:
{
lean_object* v_cases_1006_; lean_object* v_alts_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; uint8_t v___x_1011_; 
v_cases_1006_ = lean_ctor_get(v_code_947_, 0);
lean_inc_ref(v_cases_1006_);
lean_dec_ref_known(v_code_947_, 1);
v_alts_1007_ = lean_ctor_get(v_cases_1006_, 3);
lean_inc_ref(v_alts_1007_);
lean_dec_ref(v_cases_1006_);
v___x_1008_ = lean_unsigned_to_nat(0u);
v___x_1009_ = lean_array_get_size(v_alts_1007_);
v___x_1010_ = lean_box(0);
v___x_1011_ = lean_nat_dec_lt(v___x_1008_, v___x_1009_);
if (v___x_1011_ == 0)
{
lean_object* v___x_1012_; 
lean_dec_ref(v_alts_1007_);
lean_dec_ref(v_a_948_);
v___x_1012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1012_, 0, v___x_1010_);
lean_ctor_set(v___x_1012_, 1, v_a_949_);
return v___x_1012_;
}
else
{
size_t v___x_1013_; size_t v___x_1014_; lean_object* v___x_1015_; 
v___x_1013_ = ((size_t)0ULL);
v___x_1014_ = lean_usize_of_nat(v___x_1009_);
v___x_1015_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FixedParams_evalCode_spec__9(v_alts_1007_, v___x_1013_, v___x_1014_, v___x_1010_, v_a_948_, v_a_949_);
lean_dec_ref(v_a_948_);
lean_dec_ref(v_alts_1007_);
return v___x_1015_;
}
}
default: 
{
lean_object* v___x_1016_; lean_object* v___x_1017_; 
lean_dec_ref(v_a_948_);
lean_dec_ref(v_code_947_);
v___x_1016_ = lean_box(0);
v___x_1017_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1017_, 0, v___x_1016_);
lean_ctor_set(v___x_1017_, 1, v_a_949_);
return v___x_1017_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__5___lam__0(lean_object* v_a_1018_, lean_object* v_a_1019_, lean_object* v_c_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_){
_start:
{
lean_object* v_decls_1023_; lean_object* v_main_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
v_decls_1023_ = lean_ctor_get(v___y_1021_, 0);
v_main_1024_ = lean_ctor_get(v___y_1021_, 1);
v___x_1025_ = l_Lean_Compiler_LCNF_FixedParams_mkAssignment(v_a_1018_, v_a_1019_);
lean_inc_ref(v_main_1024_);
lean_inc_ref(v_decls_1023_);
v___x_1026_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1026_, 0, v_decls_1023_);
lean_ctor_set(v___x_1026_, 1, v_main_1024_);
lean_ctor_set(v___x_1026_, 2, v___x_1025_);
v___x_1027_ = l_Lean_Compiler_LCNF_FixedParams_evalCode(v_c_1020_, v___x_1026_, v___y_1022_);
return v___x_1027_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_evalLetValue___boxed(lean_object* v_e_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_){
_start:
{
lean_object* v_res_1031_; 
v_res_1031_ = l_Lean_Compiler_LCNF_FixedParams_evalLetValue(v_e_1028_, v_a_1029_, v_a_1030_);
lean_dec_ref(v_a_1029_);
return v_res_1031_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FixedParams_evalCode_spec__9___boxed(lean_object* v_as_1032_, lean_object* v_i_1033_, lean_object* v_stop_1034_, lean_object* v_b_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_){
_start:
{
size_t v_i_boxed_1038_; size_t v_stop_boxed_1039_; lean_object* v_res_1040_; 
v_i_boxed_1038_ = lean_unbox_usize(v_i_1033_);
lean_dec(v_i_1033_);
v_stop_boxed_1039_ = lean_unbox_usize(v_stop_1034_);
lean_dec(v_stop_1034_);
v_res_1040_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FixedParams_evalCode_spec__9(v_as_1032_, v_i_boxed_1038_, v_stop_boxed_1039_, v_b_1035_, v___y_1036_, v___y_1037_);
lean_dec_ref(v___y_1036_);
lean_dec_ref(v_as_1032_);
return v_res_1040_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_evalApp___boxed(lean_object* v_declName_1041_, lean_object* v_args_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_){
_start:
{
lean_object* v_res_1045_; 
v_res_1045_ = l_Lean_Compiler_LCNF_FixedParams_evalApp(v_declName_1041_, v_args_1042_, v_a_1043_, v_a_1044_);
lean_dec_ref(v_a_1043_);
lean_dec_ref(v_args_1042_);
return v_res_1045_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__5___boxed(lean_object* v_declName_1046_, lean_object* v_args_1047_, lean_object* v_as_1048_, lean_object* v_sz_1049_, lean_object* v_i_1050_, lean_object* v_b_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_){
_start:
{
size_t v_sz_boxed_1054_; size_t v_i_boxed_1055_; lean_object* v_res_1056_; 
v_sz_boxed_1054_ = lean_unbox_usize(v_sz_1049_);
lean_dec(v_sz_1049_);
v_i_boxed_1055_ = lean_unbox_usize(v_i_1050_);
lean_dec(v_i_1050_);
v_res_1056_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__5(v_declName_1046_, v_args_1047_, v_as_1048_, v_sz_boxed_1054_, v_i_boxed_1055_, v_b_1051_, v___y_1052_, v___y_1053_);
lean_dec_ref(v___y_1052_);
lean_dec_ref(v_as_1048_);
lean_dec_ref(v_args_1047_);
return v_res_1056_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__3(uint8_t v_pu_1057_, lean_object* v_f_1058_, lean_object* v_v_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_){
_start:
{
lean_object* v___x_1062_; 
v___x_1062_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__3___redArg(v_f_1058_, v_v_1059_, v___y_1060_, v___y_1061_);
return v___x_1062_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__3___boxed(lean_object* v_pu_1063_, lean_object* v_f_1064_, lean_object* v_v_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_){
_start:
{
uint8_t v_pu_boxed_1068_; lean_object* v_res_1069_; 
v_pu_boxed_1068_ = lean_unbox(v_pu_1063_);
v_res_1069_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__3(v_pu_boxed_1068_, v_f_1064_, v_v_1065_, v___y_1066_, v___y_1067_);
lean_dec_ref(v___y_1066_);
return v_res_1069_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1(lean_object* v_00_u03b2_1070_, lean_object* v_m_1071_, lean_object* v_a_1072_){
_start:
{
uint8_t v___x_1073_; 
v___x_1073_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1___redArg(v_m_1071_, v_a_1072_);
return v___x_1073_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1___boxed(lean_object* v_00_u03b2_1074_, lean_object* v_m_1075_, lean_object* v_a_1076_){
_start:
{
uint8_t v_res_1077_; lean_object* v_r_1078_; 
v_res_1077_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1(v_00_u03b2_1074_, v_m_1075_, v_a_1076_);
lean_dec_ref(v_a_1076_);
lean_dec_ref(v_m_1075_);
v_r_1078_ = lean_box(v_res_1077_);
return v_r_1078_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2(lean_object* v_00_u03b2_1079_, lean_object* v_m_1080_, lean_object* v_a_1081_, lean_object* v_b_1082_){
_start:
{
lean_object* v___x_1083_; 
v___x_1083_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2___redArg(v_m_1080_, v_a_1081_, v_b_1082_);
return v___x_1083_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__4(lean_object* v_upperBound_1084_, lean_object* v_args_1085_, lean_object* v_inst_1086_, lean_object* v_R_1087_, lean_object* v_a_1088_, lean_object* v_b_1089_, lean_object* v_c_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_){
_start:
{
lean_object* v___x_1093_; 
v___x_1093_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__4___redArg(v_upperBound_1084_, v_args_1085_, v_a_1088_, v_b_1089_, v___y_1091_, v___y_1092_);
return v___x_1093_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__4___boxed(lean_object* v_upperBound_1094_, lean_object* v_args_1095_, lean_object* v_inst_1096_, lean_object* v_R_1097_, lean_object* v_a_1098_, lean_object* v_b_1099_, lean_object* v_c_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_){
_start:
{
lean_object* v_res_1103_; 
v_res_1103_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__4(v_upperBound_1094_, v_args_1095_, v_inst_1096_, v_R_1097_, v_a_1098_, v_b_1099_, v_c_1100_, v___y_1101_, v___y_1102_);
lean_dec_ref(v___y_1101_);
lean_dec_ref(v_args_1095_);
lean_dec(v_upperBound_1094_);
return v_res_1103_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__7(lean_object* v_upperBound_1104_, lean_object* v_args_1105_, lean_object* v_inst_1106_, lean_object* v_R_1107_, lean_object* v_a_1108_, lean_object* v_b_1109_, lean_object* v_c_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_){
_start:
{
lean_object* v___x_1113_; 
v___x_1113_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__7___redArg(v_upperBound_1104_, v_args_1105_, v_a_1108_, v_b_1109_, v___y_1111_, v___y_1112_);
return v___x_1113_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__7___boxed(lean_object* v_upperBound_1114_, lean_object* v_args_1115_, lean_object* v_inst_1116_, lean_object* v_R_1117_, lean_object* v_a_1118_, lean_object* v_b_1119_, lean_object* v_c_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_){
_start:
{
lean_object* v_res_1123_; 
v_res_1123_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__7(v_upperBound_1114_, v_args_1115_, v_inst_1116_, v_R_1117_, v_a_1118_, v_b_1119_, v_c_1120_, v___y_1121_, v___y_1122_);
lean_dec_ref(v___y_1121_);
lean_dec_ref(v_args_1115_);
lean_dec(v_upperBound_1114_);
return v_res_1123_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1(lean_object* v_00_u03b2_1124_, lean_object* v_a_1125_, lean_object* v_x_1126_){
_start:
{
uint8_t v___x_1127_; 
v___x_1127_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1___redArg(v_a_1125_, v_x_1126_);
return v___x_1127_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1___boxed(lean_object* v_00_u03b2_1128_, lean_object* v_a_1129_, lean_object* v_x_1130_){
_start:
{
uint8_t v_res_1131_; lean_object* v_r_1132_; 
v_res_1131_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1(v_00_u03b2_1128_, v_a_1129_, v_x_1130_);
lean_dec(v_x_1130_);
lean_dec_ref(v_a_1129_);
v_r_1132_ = lean_box(v_res_1131_);
return v_r_1132_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2_spec__4(lean_object* v_00_u03b2_1133_, lean_object* v_data_1134_){
_start:
{
lean_object* v___x_1135_; 
v___x_1135_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2_spec__4___redArg(v_data_1134_);
return v___x_1135_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1_spec__4(lean_object* v_xs_1136_, lean_object* v_ys_1137_, lean_object* v_hsz_1138_, lean_object* v_x_1139_, lean_object* v_x_1140_){
_start:
{
uint8_t v___x_1141_; 
v___x_1141_ = l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1_spec__4___redArg(v_xs_1136_, v_ys_1137_, v_x_1139_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1_spec__4___boxed(lean_object* v_xs_1142_, lean_object* v_ys_1143_, lean_object* v_hsz_1144_, lean_object* v_x_1145_, lean_object* v_x_1146_){
_start:
{
uint8_t v_res_1147_; lean_object* v_r_1148_; 
v_res_1147_ = l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__1_spec__1_spec__4(v_xs_1142_, v_ys_1143_, v_hsz_1144_, v_x_1145_, v_x_1146_);
lean_dec_ref(v_ys_1143_);
lean_dec_ref(v_xs_1142_);
v_r_1148_ = lean_box(v_res_1147_);
return v_r_1148_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2_spec__4_spec__8(lean_object* v_00_u03b2_1149_, lean_object* v_i_1150_, lean_object* v_source_1151_, lean_object* v_target_1152_){
_start:
{
lean_object* v___x_1153_; 
v___x_1153_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2_spec__4_spec__8___redArg(v_i_1150_, v_source_1151_, v_target_1152_);
return v___x_1153_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2_spec__4_spec__8_spec__14(lean_object* v_00_u03b2_1154_, lean_object* v_x_1155_, lean_object* v_x_1156_){
_start:
{
lean_object* v___x_1157_; 
v___x_1157_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__2_spec__4_spec__8_spec__14___redArg(v_x_1155_, v_x_1156_);
return v___x_1157_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_mkInitialValues_spec__0___redArg(lean_object* v_upperBound_1158_, lean_object* v_a_1159_, lean_object* v_b_1160_){
_start:
{
uint8_t v___x_1161_; 
v___x_1161_ = lean_nat_dec_lt(v_a_1159_, v_upperBound_1158_);
if (v___x_1161_ == 0)
{
lean_dec(v_a_1159_);
return v_b_1160_;
}
else
{
lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; 
lean_inc(v_a_1159_);
v___x_1162_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1162_, 0, v_a_1159_);
v___x_1163_ = lean_array_push(v_b_1160_, v___x_1162_);
v___x_1164_ = lean_unsigned_to_nat(1u);
v___x_1165_ = lean_nat_add(v_a_1159_, v___x_1164_);
lean_dec(v_a_1159_);
v_a_1159_ = v___x_1165_;
v_b_1160_ = v___x_1163_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_mkInitialValues_spec__0___redArg___boxed(lean_object* v_upperBound_1167_, lean_object* v_a_1168_, lean_object* v_b_1169_){
_start:
{
lean_object* v_res_1170_; 
v_res_1170_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_mkInitialValues_spec__0___redArg(v_upperBound_1167_, v_a_1168_, v_b_1169_);
lean_dec(v_upperBound_1167_);
return v_res_1170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_mkInitialValues(lean_object* v_numParams_1171_){
_start:
{
lean_object* v___x_1172_; lean_object* v_values_1173_; lean_object* v___x_1174_; 
v___x_1172_ = lean_unsigned_to_nat(0u);
v_values_1173_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FixedParams_evalApp_spec__5___closed__0));
v___x_1174_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_mkInitialValues_spec__0___redArg(v_numParams_1171_, v___x_1172_, v_values_1173_);
return v___x_1174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FixedParams_mkInitialValues___boxed(lean_object* v_numParams_1175_){
_start:
{
lean_object* v_res_1176_; 
v_res_1176_ = l_Lean_Compiler_LCNF_FixedParams_mkInitialValues(v_numParams_1175_);
lean_dec(v_numParams_1175_);
return v_res_1176_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_mkInitialValues_spec__0(lean_object* v_upperBound_1177_, lean_object* v_inst_1178_, lean_object* v_R_1179_, lean_object* v_a_1180_, lean_object* v_b_1181_, lean_object* v_c_1182_){
_start:
{
lean_object* v___x_1183_; 
v___x_1183_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_mkInitialValues_spec__0___redArg(v_upperBound_1177_, v_a_1180_, v_b_1181_);
return v___x_1183_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_mkInitialValues_spec__0___boxed(lean_object* v_upperBound_1184_, lean_object* v_inst_1185_, lean_object* v_R_1186_, lean_object* v_a_1187_, lean_object* v_b_1188_, lean_object* v_c_1189_){
_start:
{
lean_object* v_res_1190_; 
v_res_1190_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FixedParams_mkInitialValues_spec__0(v_upperBound_1184_, v_inst_1185_, v_R_1186_, v_a_1187_, v_b_1188_, v_c_1189_);
lean_dec(v_upperBound_1184_);
return v_res_1190_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_mkFixedParamsMap_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; 
v___x_1191_ = lean_box(0);
v___x_1192_ = lean_unsigned_to_nat(16u);
v___x_1193_ = lean_mk_array(v___x_1192_, v___x_1191_);
return v___x_1193_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_mkFixedParamsMap_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; 
v___x_1194_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_mkFixedParamsMap_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_mkFixedParamsMap_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_mkFixedParamsMap_spec__0___closed__0);
v___x_1195_ = lean_unsigned_to_nat(0u);
v___x_1196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1196_, 0, v___x_1195_);
lean_ctor_set(v___x_1196_, 1, v___x_1194_);
return v___x_1196_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_mkFixedParamsMap_spec__0(lean_object* v_decls_1197_, lean_object* v_as_1198_, size_t v_sz_1199_, size_t v_i_1200_, lean_object* v_b_1201_){
_start:
{
lean_object* v_a_1203_; uint8_t v___x_1207_; 
v___x_1207_ = lean_usize_dec_lt(v_i_1200_, v_sz_1199_);
if (v___x_1207_ == 0)
{
lean_dec_ref(v_decls_1197_);
return v_b_1201_;
}
else
{
lean_object* v_a_1208_; lean_object* v_toSignature_1209_; lean_object* v_value_1210_; lean_object* v_name_1211_; lean_object* v_params_1212_; lean_object* v_s_1214_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; 
v_a_1208_ = lean_array_uget_borrowed(v_as_1198_, v_i_1200_);
v_toSignature_1209_ = lean_ctor_get(v_a_1208_, 0);
v_value_1210_ = lean_ctor_get(v_a_1208_, 1);
v_name_1211_ = lean_ctor_get(v_toSignature_1209_, 0);
v_params_1212_ = lean_ctor_get(v_toSignature_1209_, 3);
v___x_1217_ = lean_array_get_size(v_params_1212_);
v___x_1218_ = l_Lean_Compiler_LCNF_FixedParams_mkInitialValues(v___x_1217_);
v___x_1219_ = lean_box(v___x_1207_);
v___x_1220_ = lean_mk_array(v___x_1217_, v___x_1219_);
if (lean_ptr_tag(v_value_1210_) == 0)
{
lean_object* v_code_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v_a_1227_; 
v_code_1221_ = lean_ctor_get(v_value_1210_, 0);
v___x_1222_ = l_Lean_Compiler_LCNF_FixedParams_mkAssignment(v_a_1208_, v___x_1218_);
lean_inc(v_a_1208_);
lean_inc_ref(v_decls_1197_);
v___x_1223_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1223_, 0, v_decls_1197_);
lean_ctor_set(v___x_1223_, 1, v_a_1208_);
lean_ctor_set(v___x_1223_, 2, v___x_1222_);
v___x_1224_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_mkFixedParamsMap_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_mkFixedParamsMap_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_mkFixedParamsMap_spec__0___closed__1);
v___x_1225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1225_, 0, v___x_1224_);
lean_ctor_set(v___x_1225_, 1, v___x_1220_);
lean_inc_ref(v_code_1221_);
v___x_1226_ = l_Lean_Compiler_LCNF_FixedParams_evalCode(v_code_1221_, v___x_1223_, v___x_1225_);
v_a_1227_ = lean_ctor_get(v___x_1226_, 1);
lean_inc(v_a_1227_);
lean_dec_ref(v___x_1226_);
v_s_1214_ = v_a_1227_;
goto v___jp_1213_;
}
else
{
lean_object* v___x_1228_; 
lean_dec_ref(v___x_1218_);
lean_inc(v_name_1211_);
v___x_1228_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_1211_, v___x_1220_, v_b_1201_);
v_a_1203_ = v___x_1228_;
goto v___jp_1202_;
}
v___jp_1213_:
{
lean_object* v_fixed_1215_; lean_object* v___x_1216_; 
v_fixed_1215_ = lean_ctor_get(v_s_1214_, 1);
lean_inc_ref(v_fixed_1215_);
lean_dec_ref(v_s_1214_);
lean_inc(v_name_1211_);
v___x_1216_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_1211_, v_fixed_1215_, v_b_1201_);
v_a_1203_ = v___x_1216_;
goto v___jp_1202_;
}
}
v___jp_1202_:
{
size_t v___x_1204_; size_t v___x_1205_; 
v___x_1204_ = ((size_t)1ULL);
v___x_1205_ = lean_usize_add(v_i_1200_, v___x_1204_);
v_i_1200_ = v___x_1205_;
v_b_1201_ = v_a_1203_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_mkFixedParamsMap_spec__0___boxed(lean_object* v_decls_1229_, lean_object* v_as_1230_, lean_object* v_sz_1231_, lean_object* v_i_1232_, lean_object* v_b_1233_){
_start:
{
size_t v_sz_boxed_1234_; size_t v_i_boxed_1235_; lean_object* v_res_1236_; 
v_sz_boxed_1234_ = lean_unbox_usize(v_sz_1231_);
lean_dec(v_sz_1231_);
v_i_boxed_1235_ = lean_unbox_usize(v_i_1232_);
lean_dec(v_i_1232_);
v_res_1236_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_mkFixedParamsMap_spec__0(v_decls_1229_, v_as_1230_, v_sz_boxed_1234_, v_i_boxed_1235_, v_b_1233_);
lean_dec_ref(v_as_1230_);
return v_res_1236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFixedParamsMap(lean_object* v_decls_1237_){
_start:
{
lean_object* v_result_1238_; size_t v_sz_1239_; size_t v___x_1240_; lean_object* v___x_1241_; 
v_result_1238_ = lean_box(1);
v_sz_1239_ = lean_array_size(v_decls_1237_);
v___x_1240_ = ((size_t)0ULL);
lean_inc_ref(v_decls_1237_);
v___x_1241_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_mkFixedParamsMap_spec__0(v_decls_1237_, v_decls_1237_, v_sz_1239_, v___x_1240_, v_result_1238_);
lean_dec_ref(v_decls_1237_);
return v___x_1241_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_FixedParams(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Compiler_LCNF_FixedParams_instInhabitedAbsValue_default = _init_l_Lean_Compiler_LCNF_FixedParams_instInhabitedAbsValue_default();
lean_mark_persistent(l_Lean_Compiler_LCNF_FixedParams_instInhabitedAbsValue_default);
l_Lean_Compiler_LCNF_FixedParams_instInhabitedAbsValue = _init_l_Lean_Compiler_LCNF_FixedParams_instInhabitedAbsValue();
lean_mark_persistent(l_Lean_Compiler_LCNF_FixedParams_instInhabitedAbsValue);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_FixedParams(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_FixedParams(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_FixedParams(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_FixedParams(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_FixedParams(builtin);
}
#ifdef __cplusplus
}
#endif
