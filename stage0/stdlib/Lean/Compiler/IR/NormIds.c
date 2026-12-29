// Lean compiler output
// Module: Lean.Compiler.IR.NormIds
// Imports: public import Lean.Compiler.IR.Basic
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
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_IR_Alt_body(lean_object*);
uint8_t l_Lean_IR_FnBody_isTerminal(lean_object*);
lean_object* l_Lean_IR_FnBody_body(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t l_Lean_IR_instBEqVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_IR_Decl_updateBody_x21(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_UniqueIds_checkId_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_UniqueIds_checkId_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_UniqueIds_checkId_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_UniqueIds_checkId(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_UniqueIds_checkId_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_UniqueIds_checkId_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_UniqueIds_checkId_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkParams_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkParams_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_UniqueIds_checkParams(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_UniqueIds_checkParams___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_UniqueIds_checkFnBody(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkFnBody_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkFnBody_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_UniqueIds_checkDecl(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_Decl_uniqueIds(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Decl_uniqueIds___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normIndex(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normIndex___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normVar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normVar___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normJP(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normJP___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normArgs_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normArgs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normArgs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normExpr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normExpr___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_IR_NormalizeIds_withVar___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withVar___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_NormalizeIds_withVar___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_NormalizeIds_withVar___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_NormalizeIds_withVar___redArg___closed__0 = (const lean_object*)&l_Lean_IR_NormalizeIds_withVar___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withVar___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withVar___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withJP___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withJP___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withJP(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withJP___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__0 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__0_value;
static const lean_closure_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__1 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__1_value;
static const lean_closure_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__2 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__2_value;
static const lean_closure_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__3 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__3_value;
static const lean_closure_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__4 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__4_value;
static const lean_closure_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__5 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__5_value;
static const lean_closure_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__6 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__6_value;
static const lean_ctor_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__0_value),((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__1_value)}};
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__7 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__7_value;
static const lean_ctor_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__7_value),((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__2_value),((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__3_value),((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__4_value),((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__5_value)}};
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__8 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__8_value;
static const lean_ctor_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__8_value),((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__6_value)}};
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__9 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__9_value;
static const lean_closure_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__1, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__9_value)} };
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__10 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__10_value;
static const lean_closure_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__4, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__9_value)} };
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__11 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__11_value;
static const lean_closure_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__7, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__9_value)} };
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__12 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__12_value;
static const lean_closure_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__9, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__9_value)} };
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__13 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__13_value;
static const lean_closure_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_map, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__9_value)} };
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__14 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__14_value;
static const lean_ctor_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__14_value),((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__10_value)}};
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__15 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__15_value;
static const lean_closure_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_pure, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__9_value)} };
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__16 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__16_value;
static const lean_ctor_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__15_value),((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__16_value),((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__11_value),((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__12_value),((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__13_value)}};
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__17 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__17_value;
static const lean_closure_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_bind, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__9_value)} };
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__18 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__18_value;
static const lean_ctor_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__17_value),((lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__18_value)}};
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__19 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__19_value;
static const lean_closure_object l_Lean_IR_NormalizeIds_withParams___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_NormalizeIds_withParams___redArg___lam__2, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_IR_NormalizeIds_withVar___redArg___closed__0_value)} };
static const lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___closed__20 = (const lean_object*)&l_Lean_IR_NormalizeIds_withParams___redArg___closed__20_value;
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_instMonadLiftMN___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_IR_NormalizeIds_instMonadLiftMN___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_NormalizeIds_instMonadLiftMN___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_NormalizeIds_instMonadLiftMN___closed__0 = (const lean_object*)&l_Lean_IR_NormalizeIds_instMonadLiftMN___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_NormalizeIds_instMonadLiftMN = (const lean_object*)&l_Lean_IR_NormalizeIds_instMonadLiftMN___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_NormalizeIds_normFnBody_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_NormalizeIds_normFnBody_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normFnBody(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__2(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normFnBody___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normDecl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Decl_normalizeIds(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_MapVars_mapArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapArgs_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_MapVars_mapArgs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_MapVars_mapExpr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_MapVars_mapFnBody(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapFnBody_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapFnBody_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_mapVars(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_replaceVar___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_replaceVar___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_replaceVar(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_UniqueIds_checkId_spec__0___redArg(lean_object* v_k_1_, lean_object* v_t_2_){
_start:
{
if (!lean_is_scalar(v_t_2_))
{
lean_object* v_k_3_; lean_object* v_l_4_; lean_object* v_r_5_; uint8_t v___x_6_; 
v_k_3_ = lean_ctor_get(v_t_2_, 1);
v_l_4_ = lean_ctor_get(v_t_2_, 3);
v_r_5_ = lean_ctor_get(v_t_2_, 4);
v___x_6_ = lean_nat_dec_lt(v_k_1_, v_k_3_);
if (v___x_6_ == 0)
{
uint8_t v___x_7_; 
v___x_7_ = lean_nat_dec_eq(v_k_1_, v_k_3_);
if (v___x_7_ == 0)
{
v_t_2_ = v_r_5_;
goto _start;
}
else
{
return v___x_7_;
}
}
else
{
v_t_2_ = v_l_4_;
goto _start;
}
}
else
{
uint8_t v___x_10_; 
v___x_10_ = 0;
return v___x_10_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_UniqueIds_checkId_spec__0___redArg___boxed(lean_object* v_k_11_, lean_object* v_t_12_){
_start:
{
uint8_t v_res_13_; lean_object* v_r_14_; 
v_res_13_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_UniqueIds_checkId_spec__0___redArg(v_k_11_, v_t_12_);
lean_dec(v_t_12_);
lean_dec(v_k_11_);
v_r_14_ = lean_box(v_res_13_);
return v_r_14_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_UniqueIds_checkId_spec__1___redArg(lean_object* v_k_15_, lean_object* v_v_16_, lean_object* v_t_17_){
_start:
{
if (!lean_is_scalar(v_t_17_))
{
lean_object* v_size_18_; lean_object* v_k_19_; lean_object* v_v_20_; lean_object* v_l_21_; lean_object* v_r_22_; lean_object* v___x_24_; uint8_t v_isShared_25_; uint8_t v_isSharedCheck_303_; 
v_size_18_ = lean_ctor_get(v_t_17_, 0);
v_k_19_ = lean_ctor_get(v_t_17_, 1);
v_v_20_ = lean_ctor_get(v_t_17_, 2);
v_l_21_ = lean_ctor_get(v_t_17_, 3);
v_r_22_ = lean_ctor_get(v_t_17_, 4);
v_isSharedCheck_303_ = !lean_is_exclusive(v_t_17_);
if (v_isSharedCheck_303_ == 0)
{
v___x_24_ = v_t_17_;
v_isShared_25_ = v_isSharedCheck_303_;
goto v_resetjp_23_;
}
else
{
lean_inc(v_r_22_);
lean_inc(v_l_21_);
lean_inc(v_v_20_);
lean_inc(v_k_19_);
lean_inc(v_size_18_);
lean_dec(v_t_17_);
v___x_24_ = lean_box(0);
v_isShared_25_ = v_isSharedCheck_303_;
goto v_resetjp_23_;
}
v_resetjp_23_:
{
uint8_t v___x_26_; 
v___x_26_ = lean_nat_dec_lt(v_k_15_, v_k_19_);
if (v___x_26_ == 0)
{
uint8_t v___x_27_; 
v___x_27_ = lean_nat_dec_eq(v_k_15_, v_k_19_);
if (v___x_27_ == 0)
{
lean_object* v_impl_28_; lean_object* v___x_29_; 
lean_dec(v_size_18_);
v_impl_28_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_UniqueIds_checkId_spec__1___redArg(v_k_15_, v_v_16_, v_r_22_);
v___x_29_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_21_))
{
lean_object* v_size_30_; lean_object* v_size_31_; lean_object* v_k_32_; lean_object* v_v_33_; lean_object* v_l_34_; lean_object* v_r_35_; lean_object* v___x_36_; lean_object* v___x_37_; uint8_t v___x_38_; 
v_size_30_ = lean_ctor_get(v_l_21_, 0);
v_size_31_ = lean_ctor_get(v_impl_28_, 0);
v_k_32_ = lean_ctor_get(v_impl_28_, 1);
v_v_33_ = lean_ctor_get(v_impl_28_, 2);
v_l_34_ = lean_ctor_get(v_impl_28_, 3);
lean_inc(v_l_34_);
v_r_35_ = lean_ctor_get(v_impl_28_, 4);
v___x_36_ = lean_unsigned_to_nat(3u);
v___x_37_ = lean_nat_mul(v___x_36_, v_size_30_);
v___x_38_ = lean_nat_dec_lt(v___x_37_, v_size_31_);
lean_dec(v___x_37_);
if (v___x_38_ == 0)
{
lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_42_; 
lean_dec(v_l_34_);
v___x_39_ = lean_nat_add(v___x_29_, v_size_30_);
v___x_40_ = lean_nat_add(v___x_39_, v_size_31_);
lean_dec(v___x_39_);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 4, v_impl_28_);
lean_ctor_set(v___x_24_, 0, v___x_40_);
v___x_42_ = v___x_24_;
goto v_reusejp_41_;
}
else
{
lean_object* v_reuseFailAlloc_43_; 
v_reuseFailAlloc_43_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_43_, 0, v___x_40_);
lean_ctor_set(v_reuseFailAlloc_43_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_43_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_43_, 3, v_l_21_);
lean_ctor_set(v_reuseFailAlloc_43_, 4, v_impl_28_);
v___x_42_ = v_reuseFailAlloc_43_;
goto v_reusejp_41_;
}
v_reusejp_41_:
{
return v___x_42_;
}
}
else
{
lean_object* v___x_45_; uint8_t v_isShared_46_; uint8_t v_isSharedCheck_107_; 
lean_inc(v_r_35_);
lean_inc(v_v_33_);
lean_inc(v_k_32_);
lean_inc(v_size_31_);
v_isSharedCheck_107_ = !lean_is_exclusive(v_impl_28_);
if (v_isSharedCheck_107_ == 0)
{
lean_object* v_unused_108_; lean_object* v_unused_109_; lean_object* v_unused_110_; lean_object* v_unused_111_; lean_object* v_unused_112_; 
v_unused_108_ = lean_ctor_get(v_impl_28_, 4);
lean_dec(v_unused_108_);
v_unused_109_ = lean_ctor_get(v_impl_28_, 3);
lean_dec(v_unused_109_);
v_unused_110_ = lean_ctor_get(v_impl_28_, 2);
lean_dec(v_unused_110_);
v_unused_111_ = lean_ctor_get(v_impl_28_, 1);
lean_dec(v_unused_111_);
v_unused_112_ = lean_ctor_get(v_impl_28_, 0);
lean_dec(v_unused_112_);
v___x_45_ = v_impl_28_;
v_isShared_46_ = v_isSharedCheck_107_;
goto v_resetjp_44_;
}
else
{
lean_dec(v_impl_28_);
v___x_45_ = lean_box(0);
v_isShared_46_ = v_isSharedCheck_107_;
goto v_resetjp_44_;
}
v_resetjp_44_:
{
lean_object* v_size_47_; lean_object* v_k_48_; lean_object* v_v_49_; lean_object* v_l_50_; lean_object* v_r_51_; lean_object* v_size_52_; lean_object* v___x_53_; lean_object* v___x_54_; uint8_t v___x_55_; 
v_size_47_ = lean_ctor_get(v_l_34_, 0);
v_k_48_ = lean_ctor_get(v_l_34_, 1);
v_v_49_ = lean_ctor_get(v_l_34_, 2);
v_l_50_ = lean_ctor_get(v_l_34_, 3);
v_r_51_ = lean_ctor_get(v_l_34_, 4);
v_size_52_ = lean_ctor_get(v_r_35_, 0);
v___x_53_ = lean_unsigned_to_nat(2u);
v___x_54_ = lean_nat_mul(v___x_53_, v_size_52_);
v___x_55_ = lean_nat_dec_lt(v_size_47_, v___x_54_);
lean_dec(v___x_54_);
if (v___x_55_ == 0)
{
lean_object* v___x_57_; uint8_t v_isShared_58_; uint8_t v_isSharedCheck_83_; 
lean_inc(v_r_51_);
lean_inc(v_l_50_);
lean_inc(v_v_49_);
lean_inc(v_k_48_);
v_isSharedCheck_83_ = !lean_is_exclusive(v_l_34_);
if (v_isSharedCheck_83_ == 0)
{
lean_object* v_unused_84_; lean_object* v_unused_85_; lean_object* v_unused_86_; lean_object* v_unused_87_; lean_object* v_unused_88_; 
v_unused_84_ = lean_ctor_get(v_l_34_, 4);
lean_dec(v_unused_84_);
v_unused_85_ = lean_ctor_get(v_l_34_, 3);
lean_dec(v_unused_85_);
v_unused_86_ = lean_ctor_get(v_l_34_, 2);
lean_dec(v_unused_86_);
v_unused_87_ = lean_ctor_get(v_l_34_, 1);
lean_dec(v_unused_87_);
v_unused_88_ = lean_ctor_get(v_l_34_, 0);
lean_dec(v_unused_88_);
v___x_57_ = v_l_34_;
v_isShared_58_ = v_isSharedCheck_83_;
goto v_resetjp_56_;
}
else
{
lean_dec(v_l_34_);
v___x_57_ = lean_box(0);
v_isShared_58_ = v_isSharedCheck_83_;
goto v_resetjp_56_;
}
v_resetjp_56_:
{
lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___y_62_; lean_object* v___y_63_; lean_object* v___y_64_; lean_object* v___y_73_; 
v___x_59_ = lean_nat_add(v___x_29_, v_size_30_);
v___x_60_ = lean_nat_add(v___x_59_, v_size_31_);
lean_dec(v_size_31_);
if (!lean_is_scalar(v_l_50_))
{
lean_object* v_size_81_; 
v_size_81_ = lean_ctor_get(v_l_50_, 0);
lean_inc(v_size_81_);
v___y_73_ = v_size_81_;
goto v___jp_72_;
}
else
{
lean_object* v___x_82_; 
v___x_82_ = lean_unsigned_to_nat(0u);
v___y_73_ = v___x_82_;
goto v___jp_72_;
}
v___jp_61_:
{
lean_object* v___x_65_; lean_object* v___x_67_; 
v___x_65_ = lean_nat_add(v___y_62_, v___y_64_);
lean_dec(v___y_64_);
lean_dec(v___y_62_);
if (v_isShared_58_ == 0)
{
lean_ctor_set(v___x_57_, 4, v_r_35_);
lean_ctor_set(v___x_57_, 3, v_r_51_);
lean_ctor_set(v___x_57_, 2, v_v_33_);
lean_ctor_set(v___x_57_, 1, v_k_32_);
lean_ctor_set(v___x_57_, 0, v___x_65_);
v___x_67_ = v___x_57_;
goto v_reusejp_66_;
}
else
{
lean_object* v_reuseFailAlloc_71_; 
v_reuseFailAlloc_71_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_71_, 0, v___x_65_);
lean_ctor_set(v_reuseFailAlloc_71_, 1, v_k_32_);
lean_ctor_set(v_reuseFailAlloc_71_, 2, v_v_33_);
lean_ctor_set(v_reuseFailAlloc_71_, 3, v_r_51_);
lean_ctor_set(v_reuseFailAlloc_71_, 4, v_r_35_);
v___x_67_ = v_reuseFailAlloc_71_;
goto v_reusejp_66_;
}
v_reusejp_66_:
{
lean_object* v___x_69_; 
if (v_isShared_46_ == 0)
{
lean_ctor_set(v___x_45_, 4, v___x_67_);
lean_ctor_set(v___x_45_, 3, v___y_63_);
lean_ctor_set(v___x_45_, 2, v_v_49_);
lean_ctor_set(v___x_45_, 1, v_k_48_);
lean_ctor_set(v___x_45_, 0, v___x_60_);
v___x_69_ = v___x_45_;
goto v_reusejp_68_;
}
else
{
lean_object* v_reuseFailAlloc_70_; 
v_reuseFailAlloc_70_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_70_, 0, v___x_60_);
lean_ctor_set(v_reuseFailAlloc_70_, 1, v_k_48_);
lean_ctor_set(v_reuseFailAlloc_70_, 2, v_v_49_);
lean_ctor_set(v_reuseFailAlloc_70_, 3, v___y_63_);
lean_ctor_set(v_reuseFailAlloc_70_, 4, v___x_67_);
v___x_69_ = v_reuseFailAlloc_70_;
goto v_reusejp_68_;
}
v_reusejp_68_:
{
return v___x_69_;
}
}
}
v___jp_72_:
{
lean_object* v___x_74_; lean_object* v___x_76_; 
v___x_74_ = lean_nat_add(v___x_59_, v___y_73_);
lean_dec(v___y_73_);
lean_dec(v___x_59_);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 4, v_l_50_);
lean_ctor_set(v___x_24_, 0, v___x_74_);
v___x_76_ = v___x_24_;
goto v_reusejp_75_;
}
else
{
lean_object* v_reuseFailAlloc_80_; 
v_reuseFailAlloc_80_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_80_, 0, v___x_74_);
lean_ctor_set(v_reuseFailAlloc_80_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_80_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_80_, 3, v_l_21_);
lean_ctor_set(v_reuseFailAlloc_80_, 4, v_l_50_);
v___x_76_ = v_reuseFailAlloc_80_;
goto v_reusejp_75_;
}
v_reusejp_75_:
{
lean_object* v___x_77_; 
v___x_77_ = lean_nat_add(v___x_29_, v_size_52_);
if (!lean_is_scalar(v_r_51_))
{
lean_object* v_size_78_; 
v_size_78_ = lean_ctor_get(v_r_51_, 0);
lean_inc(v_size_78_);
v___y_62_ = v___x_77_;
v___y_63_ = v___x_76_;
v___y_64_ = v_size_78_;
goto v___jp_61_;
}
else
{
lean_object* v___x_79_; 
v___x_79_ = lean_unsigned_to_nat(0u);
v___y_62_ = v___x_77_;
v___y_63_ = v___x_76_;
v___y_64_ = v___x_79_;
goto v___jp_61_;
}
}
}
}
}
else
{
lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_93_; 
lean_del_object(v___x_24_);
v___x_89_ = lean_nat_add(v___x_29_, v_size_30_);
v___x_90_ = lean_nat_add(v___x_89_, v_size_31_);
lean_dec(v_size_31_);
v___x_91_ = lean_nat_add(v___x_89_, v_size_47_);
lean_dec(v___x_89_);
lean_inc_ref(v_l_21_);
if (v_isShared_46_ == 0)
{
lean_ctor_set(v___x_45_, 4, v_l_34_);
lean_ctor_set(v___x_45_, 3, v_l_21_);
lean_ctor_set(v___x_45_, 2, v_v_20_);
lean_ctor_set(v___x_45_, 1, v_k_19_);
lean_ctor_set(v___x_45_, 0, v___x_91_);
v___x_93_ = v___x_45_;
goto v_reusejp_92_;
}
else
{
lean_object* v_reuseFailAlloc_106_; 
v_reuseFailAlloc_106_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_106_, 0, v___x_91_);
lean_ctor_set(v_reuseFailAlloc_106_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_106_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_106_, 3, v_l_21_);
lean_ctor_set(v_reuseFailAlloc_106_, 4, v_l_34_);
v___x_93_ = v_reuseFailAlloc_106_;
goto v_reusejp_92_;
}
v_reusejp_92_:
{
lean_object* v___x_95_; uint8_t v_isShared_96_; uint8_t v_isSharedCheck_100_; 
v_isSharedCheck_100_ = !lean_is_exclusive(v_l_21_);
if (v_isSharedCheck_100_ == 0)
{
lean_object* v_unused_101_; lean_object* v_unused_102_; lean_object* v_unused_103_; lean_object* v_unused_104_; lean_object* v_unused_105_; 
v_unused_101_ = lean_ctor_get(v_l_21_, 4);
lean_dec(v_unused_101_);
v_unused_102_ = lean_ctor_get(v_l_21_, 3);
lean_dec(v_unused_102_);
v_unused_103_ = lean_ctor_get(v_l_21_, 2);
lean_dec(v_unused_103_);
v_unused_104_ = lean_ctor_get(v_l_21_, 1);
lean_dec(v_unused_104_);
v_unused_105_ = lean_ctor_get(v_l_21_, 0);
lean_dec(v_unused_105_);
v___x_95_ = v_l_21_;
v_isShared_96_ = v_isSharedCheck_100_;
goto v_resetjp_94_;
}
else
{
lean_dec(v_l_21_);
v___x_95_ = lean_box(0);
v_isShared_96_ = v_isSharedCheck_100_;
goto v_resetjp_94_;
}
v_resetjp_94_:
{
lean_object* v___x_98_; 
if (v_isShared_96_ == 0)
{
lean_ctor_set(v___x_95_, 4, v_r_35_);
lean_ctor_set(v___x_95_, 3, v___x_93_);
lean_ctor_set(v___x_95_, 2, v_v_33_);
lean_ctor_set(v___x_95_, 1, v_k_32_);
lean_ctor_set(v___x_95_, 0, v___x_90_);
v___x_98_ = v___x_95_;
goto v_reusejp_97_;
}
else
{
lean_object* v_reuseFailAlloc_99_; 
v_reuseFailAlloc_99_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_99_, 0, v___x_90_);
lean_ctor_set(v_reuseFailAlloc_99_, 1, v_k_32_);
lean_ctor_set(v_reuseFailAlloc_99_, 2, v_v_33_);
lean_ctor_set(v_reuseFailAlloc_99_, 3, v___x_93_);
lean_ctor_set(v_reuseFailAlloc_99_, 4, v_r_35_);
v___x_98_ = v_reuseFailAlloc_99_;
goto v_reusejp_97_;
}
v_reusejp_97_:
{
return v___x_98_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_113_; 
v_l_113_ = lean_ctor_get(v_impl_28_, 3);
lean_inc(v_l_113_);
if (!lean_is_scalar(v_l_113_))
{
lean_object* v_r_114_; lean_object* v_k_115_; lean_object* v_v_116_; lean_object* v___x_118_; uint8_t v_isShared_119_; uint8_t v_isSharedCheck_139_; 
v_r_114_ = lean_ctor_get(v_impl_28_, 4);
v_k_115_ = lean_ctor_get(v_impl_28_, 1);
v_v_116_ = lean_ctor_get(v_impl_28_, 2);
v_isSharedCheck_139_ = !lean_is_exclusive(v_impl_28_);
if (v_isSharedCheck_139_ == 0)
{
lean_object* v_unused_140_; lean_object* v_unused_141_; 
v_unused_140_ = lean_ctor_get(v_impl_28_, 3);
lean_dec(v_unused_140_);
v_unused_141_ = lean_ctor_get(v_impl_28_, 0);
lean_dec(v_unused_141_);
v___x_118_ = v_impl_28_;
v_isShared_119_ = v_isSharedCheck_139_;
goto v_resetjp_117_;
}
else
{
lean_inc(v_r_114_);
lean_inc(v_v_116_);
lean_inc(v_k_115_);
lean_dec(v_impl_28_);
v___x_118_ = lean_box(0);
v_isShared_119_ = v_isSharedCheck_139_;
goto v_resetjp_117_;
}
v_resetjp_117_:
{
lean_object* v_k_120_; lean_object* v_v_121_; lean_object* v___x_123_; uint8_t v_isShared_124_; uint8_t v_isSharedCheck_135_; 
v_k_120_ = lean_ctor_get(v_l_113_, 1);
v_v_121_ = lean_ctor_get(v_l_113_, 2);
v_isSharedCheck_135_ = !lean_is_exclusive(v_l_113_);
if (v_isSharedCheck_135_ == 0)
{
lean_object* v_unused_136_; lean_object* v_unused_137_; lean_object* v_unused_138_; 
v_unused_136_ = lean_ctor_get(v_l_113_, 4);
lean_dec(v_unused_136_);
v_unused_137_ = lean_ctor_get(v_l_113_, 3);
lean_dec(v_unused_137_);
v_unused_138_ = lean_ctor_get(v_l_113_, 0);
lean_dec(v_unused_138_);
v___x_123_ = v_l_113_;
v_isShared_124_ = v_isSharedCheck_135_;
goto v_resetjp_122_;
}
else
{
lean_inc(v_v_121_);
lean_inc(v_k_120_);
lean_dec(v_l_113_);
v___x_123_ = lean_box(0);
v_isShared_124_ = v_isSharedCheck_135_;
goto v_resetjp_122_;
}
v_resetjp_122_:
{
lean_object* v___x_125_; lean_object* v___x_127_; 
v___x_125_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_114_, 2);
if (v_isShared_124_ == 0)
{
lean_ctor_set(v___x_123_, 4, v_r_114_);
lean_ctor_set(v___x_123_, 3, v_r_114_);
lean_ctor_set(v___x_123_, 2, v_v_20_);
lean_ctor_set(v___x_123_, 1, v_k_19_);
lean_ctor_set(v___x_123_, 0, v___x_29_);
v___x_127_ = v___x_123_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v___x_29_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_134_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_134_, 3, v_r_114_);
lean_ctor_set(v_reuseFailAlloc_134_, 4, v_r_114_);
v___x_127_ = v_reuseFailAlloc_134_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
lean_object* v___x_129_; 
lean_inc(v_r_114_);
if (v_isShared_119_ == 0)
{
lean_ctor_set(v___x_118_, 3, v_r_114_);
lean_ctor_set(v___x_118_, 0, v___x_29_);
v___x_129_ = v___x_118_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_133_; 
v_reuseFailAlloc_133_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_133_, 0, v___x_29_);
lean_ctor_set(v_reuseFailAlloc_133_, 1, v_k_115_);
lean_ctor_set(v_reuseFailAlloc_133_, 2, v_v_116_);
lean_ctor_set(v_reuseFailAlloc_133_, 3, v_r_114_);
lean_ctor_set(v_reuseFailAlloc_133_, 4, v_r_114_);
v___x_129_ = v_reuseFailAlloc_133_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
lean_object* v___x_131_; 
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 4, v___x_129_);
lean_ctor_set(v___x_24_, 3, v___x_127_);
lean_ctor_set(v___x_24_, 2, v_v_121_);
lean_ctor_set(v___x_24_, 1, v_k_120_);
lean_ctor_set(v___x_24_, 0, v___x_125_);
v___x_131_ = v___x_24_;
goto v_reusejp_130_;
}
else
{
lean_object* v_reuseFailAlloc_132_; 
v_reuseFailAlloc_132_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_132_, 0, v___x_125_);
lean_ctor_set(v_reuseFailAlloc_132_, 1, v_k_120_);
lean_ctor_set(v_reuseFailAlloc_132_, 2, v_v_121_);
lean_ctor_set(v_reuseFailAlloc_132_, 3, v___x_127_);
lean_ctor_set(v_reuseFailAlloc_132_, 4, v___x_129_);
v___x_131_ = v_reuseFailAlloc_132_;
goto v_reusejp_130_;
}
v_reusejp_130_:
{
return v___x_131_;
}
}
}
}
}
}
else
{
lean_object* v_r_142_; 
v_r_142_ = lean_ctor_get(v_impl_28_, 4);
lean_inc(v_r_142_);
if (!lean_is_scalar(v_r_142_))
{
lean_object* v_k_143_; lean_object* v_v_144_; lean_object* v___x_146_; uint8_t v_isShared_147_; uint8_t v_isSharedCheck_155_; 
v_k_143_ = lean_ctor_get(v_impl_28_, 1);
v_v_144_ = lean_ctor_get(v_impl_28_, 2);
v_isSharedCheck_155_ = !lean_is_exclusive(v_impl_28_);
if (v_isSharedCheck_155_ == 0)
{
lean_object* v_unused_156_; lean_object* v_unused_157_; lean_object* v_unused_158_; 
v_unused_156_ = lean_ctor_get(v_impl_28_, 4);
lean_dec(v_unused_156_);
v_unused_157_ = lean_ctor_get(v_impl_28_, 3);
lean_dec(v_unused_157_);
v_unused_158_ = lean_ctor_get(v_impl_28_, 0);
lean_dec(v_unused_158_);
v___x_146_ = v_impl_28_;
v_isShared_147_ = v_isSharedCheck_155_;
goto v_resetjp_145_;
}
else
{
lean_inc(v_v_144_);
lean_inc(v_k_143_);
lean_dec(v_impl_28_);
v___x_146_ = lean_box(0);
v_isShared_147_ = v_isSharedCheck_155_;
goto v_resetjp_145_;
}
v_resetjp_145_:
{
lean_object* v___x_148_; lean_object* v___x_150_; 
v___x_148_ = lean_unsigned_to_nat(3u);
if (v_isShared_147_ == 0)
{
lean_ctor_set(v___x_146_, 4, v_l_113_);
lean_ctor_set(v___x_146_, 2, v_v_20_);
lean_ctor_set(v___x_146_, 1, v_k_19_);
lean_ctor_set(v___x_146_, 0, v___x_29_);
v___x_150_ = v___x_146_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v___x_29_);
lean_ctor_set(v_reuseFailAlloc_154_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_154_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_154_, 3, v_l_113_);
lean_ctor_set(v_reuseFailAlloc_154_, 4, v_l_113_);
v___x_150_ = v_reuseFailAlloc_154_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
lean_object* v___x_152_; 
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 4, v_r_142_);
lean_ctor_set(v___x_24_, 3, v___x_150_);
lean_ctor_set(v___x_24_, 2, v_v_144_);
lean_ctor_set(v___x_24_, 1, v_k_143_);
lean_ctor_set(v___x_24_, 0, v___x_148_);
v___x_152_ = v___x_24_;
goto v_reusejp_151_;
}
else
{
lean_object* v_reuseFailAlloc_153_; 
v_reuseFailAlloc_153_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_153_, 0, v___x_148_);
lean_ctor_set(v_reuseFailAlloc_153_, 1, v_k_143_);
lean_ctor_set(v_reuseFailAlloc_153_, 2, v_v_144_);
lean_ctor_set(v_reuseFailAlloc_153_, 3, v___x_150_);
lean_ctor_set(v_reuseFailAlloc_153_, 4, v_r_142_);
v___x_152_ = v_reuseFailAlloc_153_;
goto v_reusejp_151_;
}
v_reusejp_151_:
{
return v___x_152_;
}
}
}
}
else
{
lean_object* v___x_159_; lean_object* v___x_161_; 
v___x_159_ = lean_unsigned_to_nat(2u);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 4, v_impl_28_);
lean_ctor_set(v___x_24_, 3, v_r_142_);
lean_ctor_set(v___x_24_, 0, v___x_159_);
v___x_161_ = v___x_24_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v___x_159_);
lean_ctor_set(v_reuseFailAlloc_162_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_162_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_162_, 3, v_r_142_);
lean_ctor_set(v_reuseFailAlloc_162_, 4, v_impl_28_);
v___x_161_ = v_reuseFailAlloc_162_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
return v___x_161_;
}
}
}
}
}
else
{
lean_object* v___x_164_; 
lean_dec(v_v_20_);
lean_dec(v_k_19_);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 2, v_v_16_);
lean_ctor_set(v___x_24_, 1, v_k_15_);
v___x_164_ = v___x_24_;
goto v_reusejp_163_;
}
else
{
lean_object* v_reuseFailAlloc_165_; 
v_reuseFailAlloc_165_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_165_, 0, v_size_18_);
lean_ctor_set(v_reuseFailAlloc_165_, 1, v_k_15_);
lean_ctor_set(v_reuseFailAlloc_165_, 2, v_v_16_);
lean_ctor_set(v_reuseFailAlloc_165_, 3, v_l_21_);
lean_ctor_set(v_reuseFailAlloc_165_, 4, v_r_22_);
v___x_164_ = v_reuseFailAlloc_165_;
goto v_reusejp_163_;
}
v_reusejp_163_:
{
return v___x_164_;
}
}
}
else
{
lean_object* v_impl_166_; lean_object* v___x_167_; 
lean_dec(v_size_18_);
v_impl_166_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_UniqueIds_checkId_spec__1___redArg(v_k_15_, v_v_16_, v_l_21_);
v___x_167_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_22_))
{
lean_object* v_size_168_; lean_object* v_size_169_; lean_object* v_k_170_; lean_object* v_v_171_; lean_object* v_l_172_; lean_object* v_r_173_; lean_object* v___x_174_; lean_object* v___x_175_; uint8_t v___x_176_; 
v_size_168_ = lean_ctor_get(v_r_22_, 0);
v_size_169_ = lean_ctor_get(v_impl_166_, 0);
v_k_170_ = lean_ctor_get(v_impl_166_, 1);
v_v_171_ = lean_ctor_get(v_impl_166_, 2);
v_l_172_ = lean_ctor_get(v_impl_166_, 3);
v_r_173_ = lean_ctor_get(v_impl_166_, 4);
lean_inc(v_r_173_);
v___x_174_ = lean_unsigned_to_nat(3u);
v___x_175_ = lean_nat_mul(v___x_174_, v_size_168_);
v___x_176_ = lean_nat_dec_lt(v___x_175_, v_size_169_);
lean_dec(v___x_175_);
if (v___x_176_ == 0)
{
lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_180_; 
lean_dec(v_r_173_);
v___x_177_ = lean_nat_add(v___x_167_, v_size_169_);
v___x_178_ = lean_nat_add(v___x_177_, v_size_168_);
lean_dec(v___x_177_);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 3, v_impl_166_);
lean_ctor_set(v___x_24_, 0, v___x_178_);
v___x_180_ = v___x_24_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_181_, 0, v___x_178_);
lean_ctor_set(v_reuseFailAlloc_181_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_181_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_181_, 3, v_impl_166_);
lean_ctor_set(v_reuseFailAlloc_181_, 4, v_r_22_);
v___x_180_ = v_reuseFailAlloc_181_;
goto v_reusejp_179_;
}
v_reusejp_179_:
{
return v___x_180_;
}
}
else
{
lean_object* v___x_183_; uint8_t v_isShared_184_; uint8_t v_isSharedCheck_247_; 
lean_inc(v_l_172_);
lean_inc(v_v_171_);
lean_inc(v_k_170_);
lean_inc(v_size_169_);
v_isSharedCheck_247_ = !lean_is_exclusive(v_impl_166_);
if (v_isSharedCheck_247_ == 0)
{
lean_object* v_unused_248_; lean_object* v_unused_249_; lean_object* v_unused_250_; lean_object* v_unused_251_; lean_object* v_unused_252_; 
v_unused_248_ = lean_ctor_get(v_impl_166_, 4);
lean_dec(v_unused_248_);
v_unused_249_ = lean_ctor_get(v_impl_166_, 3);
lean_dec(v_unused_249_);
v_unused_250_ = lean_ctor_get(v_impl_166_, 2);
lean_dec(v_unused_250_);
v_unused_251_ = lean_ctor_get(v_impl_166_, 1);
lean_dec(v_unused_251_);
v_unused_252_ = lean_ctor_get(v_impl_166_, 0);
lean_dec(v_unused_252_);
v___x_183_ = v_impl_166_;
v_isShared_184_ = v_isSharedCheck_247_;
goto v_resetjp_182_;
}
else
{
lean_dec(v_impl_166_);
v___x_183_ = lean_box(0);
v_isShared_184_ = v_isSharedCheck_247_;
goto v_resetjp_182_;
}
v_resetjp_182_:
{
lean_object* v_size_185_; lean_object* v_size_186_; lean_object* v_k_187_; lean_object* v_v_188_; lean_object* v_l_189_; lean_object* v_r_190_; lean_object* v___x_191_; lean_object* v___x_192_; uint8_t v___x_193_; 
v_size_185_ = lean_ctor_get(v_l_172_, 0);
v_size_186_ = lean_ctor_get(v_r_173_, 0);
v_k_187_ = lean_ctor_get(v_r_173_, 1);
v_v_188_ = lean_ctor_get(v_r_173_, 2);
v_l_189_ = lean_ctor_get(v_r_173_, 3);
v_r_190_ = lean_ctor_get(v_r_173_, 4);
v___x_191_ = lean_unsigned_to_nat(2u);
v___x_192_ = lean_nat_mul(v___x_191_, v_size_185_);
v___x_193_ = lean_nat_dec_lt(v_size_186_, v___x_192_);
lean_dec(v___x_192_);
if (v___x_193_ == 0)
{
lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_222_; 
lean_inc(v_r_190_);
lean_inc(v_l_189_);
lean_inc(v_v_188_);
lean_inc(v_k_187_);
v_isSharedCheck_222_ = !lean_is_exclusive(v_r_173_);
if (v_isSharedCheck_222_ == 0)
{
lean_object* v_unused_223_; lean_object* v_unused_224_; lean_object* v_unused_225_; lean_object* v_unused_226_; lean_object* v_unused_227_; 
v_unused_223_ = lean_ctor_get(v_r_173_, 4);
lean_dec(v_unused_223_);
v_unused_224_ = lean_ctor_get(v_r_173_, 3);
lean_dec(v_unused_224_);
v_unused_225_ = lean_ctor_get(v_r_173_, 2);
lean_dec(v_unused_225_);
v_unused_226_ = lean_ctor_get(v_r_173_, 1);
lean_dec(v_unused_226_);
v_unused_227_ = lean_ctor_get(v_r_173_, 0);
lean_dec(v_unused_227_);
v___x_195_ = v_r_173_;
v_isShared_196_ = v_isSharedCheck_222_;
goto v_resetjp_194_;
}
else
{
lean_dec(v_r_173_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_222_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___y_200_; lean_object* v___y_201_; lean_object* v___y_202_; lean_object* v___x_210_; lean_object* v___y_212_; 
v___x_197_ = lean_nat_add(v___x_167_, v_size_169_);
lean_dec(v_size_169_);
v___x_198_ = lean_nat_add(v___x_197_, v_size_168_);
lean_dec(v___x_197_);
v___x_210_ = lean_nat_add(v___x_167_, v_size_185_);
if (!lean_is_scalar(v_l_189_))
{
lean_object* v_size_220_; 
v_size_220_ = lean_ctor_get(v_l_189_, 0);
lean_inc(v_size_220_);
v___y_212_ = v_size_220_;
goto v___jp_211_;
}
else
{
lean_object* v___x_221_; 
v___x_221_ = lean_unsigned_to_nat(0u);
v___y_212_ = v___x_221_;
goto v___jp_211_;
}
v___jp_199_:
{
lean_object* v___x_203_; lean_object* v___x_205_; 
v___x_203_ = lean_nat_add(v___y_201_, v___y_202_);
lean_dec(v___y_202_);
lean_dec(v___y_201_);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 4, v_r_22_);
lean_ctor_set(v___x_195_, 3, v_r_190_);
lean_ctor_set(v___x_195_, 2, v_v_20_);
lean_ctor_set(v___x_195_, 1, v_k_19_);
lean_ctor_set(v___x_195_, 0, v___x_203_);
v___x_205_ = v___x_195_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v___x_203_);
lean_ctor_set(v_reuseFailAlloc_209_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_209_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_209_, 3, v_r_190_);
lean_ctor_set(v_reuseFailAlloc_209_, 4, v_r_22_);
v___x_205_ = v_reuseFailAlloc_209_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
lean_object* v___x_207_; 
if (v_isShared_184_ == 0)
{
lean_ctor_set(v___x_183_, 4, v___x_205_);
lean_ctor_set(v___x_183_, 3, v___y_200_);
lean_ctor_set(v___x_183_, 2, v_v_188_);
lean_ctor_set(v___x_183_, 1, v_k_187_);
lean_ctor_set(v___x_183_, 0, v___x_198_);
v___x_207_ = v___x_183_;
goto v_reusejp_206_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v___x_198_);
lean_ctor_set(v_reuseFailAlloc_208_, 1, v_k_187_);
lean_ctor_set(v_reuseFailAlloc_208_, 2, v_v_188_);
lean_ctor_set(v_reuseFailAlloc_208_, 3, v___y_200_);
lean_ctor_set(v_reuseFailAlloc_208_, 4, v___x_205_);
v___x_207_ = v_reuseFailAlloc_208_;
goto v_reusejp_206_;
}
v_reusejp_206_:
{
return v___x_207_;
}
}
}
v___jp_211_:
{
lean_object* v___x_213_; lean_object* v___x_215_; 
v___x_213_ = lean_nat_add(v___x_210_, v___y_212_);
lean_dec(v___y_212_);
lean_dec(v___x_210_);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 4, v_l_189_);
lean_ctor_set(v___x_24_, 3, v_l_172_);
lean_ctor_set(v___x_24_, 2, v_v_171_);
lean_ctor_set(v___x_24_, 1, v_k_170_);
lean_ctor_set(v___x_24_, 0, v___x_213_);
v___x_215_ = v___x_24_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_219_; 
v_reuseFailAlloc_219_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_219_, 0, v___x_213_);
lean_ctor_set(v_reuseFailAlloc_219_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_219_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_219_, 3, v_l_172_);
lean_ctor_set(v_reuseFailAlloc_219_, 4, v_l_189_);
v___x_215_ = v_reuseFailAlloc_219_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
lean_object* v___x_216_; 
v___x_216_ = lean_nat_add(v___x_167_, v_size_168_);
if (!lean_is_scalar(v_r_190_))
{
lean_object* v_size_217_; 
v_size_217_ = lean_ctor_get(v_r_190_, 0);
lean_inc(v_size_217_);
v___y_200_ = v___x_215_;
v___y_201_ = v___x_216_;
v___y_202_ = v_size_217_;
goto v___jp_199_;
}
else
{
lean_object* v___x_218_; 
v___x_218_ = lean_unsigned_to_nat(0u);
v___y_200_ = v___x_215_;
v___y_201_ = v___x_216_;
v___y_202_ = v___x_218_;
goto v___jp_199_;
}
}
}
}
}
else
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_233_; 
lean_del_object(v___x_24_);
v___x_228_ = lean_nat_add(v___x_167_, v_size_169_);
lean_dec(v_size_169_);
v___x_229_ = lean_nat_add(v___x_228_, v_size_168_);
lean_dec(v___x_228_);
v___x_230_ = lean_nat_add(v___x_167_, v_size_168_);
v___x_231_ = lean_nat_add(v___x_230_, v_size_186_);
lean_dec(v___x_230_);
lean_inc_ref(v_r_22_);
if (v_isShared_184_ == 0)
{
lean_ctor_set(v___x_183_, 4, v_r_22_);
lean_ctor_set(v___x_183_, 3, v_r_173_);
lean_ctor_set(v___x_183_, 2, v_v_20_);
lean_ctor_set(v___x_183_, 1, v_k_19_);
lean_ctor_set(v___x_183_, 0, v___x_231_);
v___x_233_ = v___x_183_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_231_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_246_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_246_, 3, v_r_173_);
lean_ctor_set(v_reuseFailAlloc_246_, 4, v_r_22_);
v___x_233_ = v_reuseFailAlloc_246_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
lean_object* v___x_235_; uint8_t v_isShared_236_; uint8_t v_isSharedCheck_240_; 
v_isSharedCheck_240_ = !lean_is_exclusive(v_r_22_);
if (v_isSharedCheck_240_ == 0)
{
lean_object* v_unused_241_; lean_object* v_unused_242_; lean_object* v_unused_243_; lean_object* v_unused_244_; lean_object* v_unused_245_; 
v_unused_241_ = lean_ctor_get(v_r_22_, 4);
lean_dec(v_unused_241_);
v_unused_242_ = lean_ctor_get(v_r_22_, 3);
lean_dec(v_unused_242_);
v_unused_243_ = lean_ctor_get(v_r_22_, 2);
lean_dec(v_unused_243_);
v_unused_244_ = lean_ctor_get(v_r_22_, 1);
lean_dec(v_unused_244_);
v_unused_245_ = lean_ctor_get(v_r_22_, 0);
lean_dec(v_unused_245_);
v___x_235_ = v_r_22_;
v_isShared_236_ = v_isSharedCheck_240_;
goto v_resetjp_234_;
}
else
{
lean_dec(v_r_22_);
v___x_235_ = lean_box(0);
v_isShared_236_ = v_isSharedCheck_240_;
goto v_resetjp_234_;
}
v_resetjp_234_:
{
lean_object* v___x_238_; 
if (v_isShared_236_ == 0)
{
lean_ctor_set(v___x_235_, 4, v___x_233_);
lean_ctor_set(v___x_235_, 3, v_l_172_);
lean_ctor_set(v___x_235_, 2, v_v_171_);
lean_ctor_set(v___x_235_, 1, v_k_170_);
lean_ctor_set(v___x_235_, 0, v___x_229_);
v___x_238_ = v___x_235_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v___x_229_);
lean_ctor_set(v_reuseFailAlloc_239_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_239_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_239_, 3, v_l_172_);
lean_ctor_set(v_reuseFailAlloc_239_, 4, v___x_233_);
v___x_238_ = v_reuseFailAlloc_239_;
goto v_reusejp_237_;
}
v_reusejp_237_:
{
return v___x_238_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_253_; 
v_l_253_ = lean_ctor_get(v_impl_166_, 3);
if (!lean_is_scalar(v_l_253_))
{
lean_object* v_r_254_; lean_object* v_k_255_; lean_object* v_v_256_; lean_object* v___x_258_; uint8_t v_isShared_259_; uint8_t v_isSharedCheck_267_; 
lean_inc_ref(v_l_253_);
v_r_254_ = lean_ctor_get(v_impl_166_, 4);
v_k_255_ = lean_ctor_get(v_impl_166_, 1);
v_v_256_ = lean_ctor_get(v_impl_166_, 2);
v_isSharedCheck_267_ = !lean_is_exclusive(v_impl_166_);
if (v_isSharedCheck_267_ == 0)
{
lean_object* v_unused_268_; lean_object* v_unused_269_; 
v_unused_268_ = lean_ctor_get(v_impl_166_, 3);
lean_dec(v_unused_268_);
v_unused_269_ = lean_ctor_get(v_impl_166_, 0);
lean_dec(v_unused_269_);
v___x_258_ = v_impl_166_;
v_isShared_259_ = v_isSharedCheck_267_;
goto v_resetjp_257_;
}
else
{
lean_inc(v_r_254_);
lean_inc(v_v_256_);
lean_inc(v_k_255_);
lean_dec(v_impl_166_);
v___x_258_ = lean_box(0);
v_isShared_259_ = v_isSharedCheck_267_;
goto v_resetjp_257_;
}
v_resetjp_257_:
{
lean_object* v___x_260_; lean_object* v___x_262_; 
v___x_260_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_254_);
if (v_isShared_259_ == 0)
{
lean_ctor_set(v___x_258_, 3, v_r_254_);
lean_ctor_set(v___x_258_, 2, v_v_20_);
lean_ctor_set(v___x_258_, 1, v_k_19_);
lean_ctor_set(v___x_258_, 0, v___x_167_);
v___x_262_ = v___x_258_;
goto v_reusejp_261_;
}
else
{
lean_object* v_reuseFailAlloc_266_; 
v_reuseFailAlloc_266_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_266_, 0, v___x_167_);
lean_ctor_set(v_reuseFailAlloc_266_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_266_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_266_, 3, v_r_254_);
lean_ctor_set(v_reuseFailAlloc_266_, 4, v_r_254_);
v___x_262_ = v_reuseFailAlloc_266_;
goto v_reusejp_261_;
}
v_reusejp_261_:
{
lean_object* v___x_264_; 
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 4, v___x_262_);
lean_ctor_set(v___x_24_, 3, v_l_253_);
lean_ctor_set(v___x_24_, 2, v_v_256_);
lean_ctor_set(v___x_24_, 1, v_k_255_);
lean_ctor_set(v___x_24_, 0, v___x_260_);
v___x_264_ = v___x_24_;
goto v_reusejp_263_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v___x_260_);
lean_ctor_set(v_reuseFailAlloc_265_, 1, v_k_255_);
lean_ctor_set(v_reuseFailAlloc_265_, 2, v_v_256_);
lean_ctor_set(v_reuseFailAlloc_265_, 3, v_l_253_);
lean_ctor_set(v_reuseFailAlloc_265_, 4, v___x_262_);
v___x_264_ = v_reuseFailAlloc_265_;
goto v_reusejp_263_;
}
v_reusejp_263_:
{
return v___x_264_;
}
}
}
}
else
{
lean_object* v_r_270_; 
v_r_270_ = lean_ctor_get(v_impl_166_, 4);
lean_inc(v_r_270_);
if (!lean_is_scalar(v_r_270_))
{
lean_object* v_k_271_; lean_object* v_v_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_295_; 
lean_inc(v_l_253_);
v_k_271_ = lean_ctor_get(v_impl_166_, 1);
v_v_272_ = lean_ctor_get(v_impl_166_, 2);
v_isSharedCheck_295_ = !lean_is_exclusive(v_impl_166_);
if (v_isSharedCheck_295_ == 0)
{
lean_object* v_unused_296_; lean_object* v_unused_297_; lean_object* v_unused_298_; 
v_unused_296_ = lean_ctor_get(v_impl_166_, 4);
lean_dec(v_unused_296_);
v_unused_297_ = lean_ctor_get(v_impl_166_, 3);
lean_dec(v_unused_297_);
v_unused_298_ = lean_ctor_get(v_impl_166_, 0);
lean_dec(v_unused_298_);
v___x_274_ = v_impl_166_;
v_isShared_275_ = v_isSharedCheck_295_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_v_272_);
lean_inc(v_k_271_);
lean_dec(v_impl_166_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_295_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v_k_276_; lean_object* v_v_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_291_; 
v_k_276_ = lean_ctor_get(v_r_270_, 1);
v_v_277_ = lean_ctor_get(v_r_270_, 2);
v_isSharedCheck_291_ = !lean_is_exclusive(v_r_270_);
if (v_isSharedCheck_291_ == 0)
{
lean_object* v_unused_292_; lean_object* v_unused_293_; lean_object* v_unused_294_; 
v_unused_292_ = lean_ctor_get(v_r_270_, 4);
lean_dec(v_unused_292_);
v_unused_293_ = lean_ctor_get(v_r_270_, 3);
lean_dec(v_unused_293_);
v_unused_294_ = lean_ctor_get(v_r_270_, 0);
lean_dec(v_unused_294_);
v___x_279_ = v_r_270_;
v_isShared_280_ = v_isSharedCheck_291_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_v_277_);
lean_inc(v_k_276_);
lean_dec(v_r_270_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_291_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___x_281_; lean_object* v___x_283_; 
v___x_281_ = lean_unsigned_to_nat(3u);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 4, v_l_253_);
lean_ctor_set(v___x_279_, 3, v_l_253_);
lean_ctor_set(v___x_279_, 2, v_v_272_);
lean_ctor_set(v___x_279_, 1, v_k_271_);
lean_ctor_set(v___x_279_, 0, v___x_167_);
v___x_283_ = v___x_279_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_290_; 
v_reuseFailAlloc_290_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_290_, 0, v___x_167_);
lean_ctor_set(v_reuseFailAlloc_290_, 1, v_k_271_);
lean_ctor_set(v_reuseFailAlloc_290_, 2, v_v_272_);
lean_ctor_set(v_reuseFailAlloc_290_, 3, v_l_253_);
lean_ctor_set(v_reuseFailAlloc_290_, 4, v_l_253_);
v___x_283_ = v_reuseFailAlloc_290_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
lean_object* v___x_285_; 
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 4, v_l_253_);
lean_ctor_set(v___x_274_, 2, v_v_20_);
lean_ctor_set(v___x_274_, 1, v_k_19_);
lean_ctor_set(v___x_274_, 0, v___x_167_);
v___x_285_ = v___x_274_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_289_; 
v_reuseFailAlloc_289_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_289_, 0, v___x_167_);
lean_ctor_set(v_reuseFailAlloc_289_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_289_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_289_, 3, v_l_253_);
lean_ctor_set(v_reuseFailAlloc_289_, 4, v_l_253_);
v___x_285_ = v_reuseFailAlloc_289_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
lean_object* v___x_287_; 
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 4, v___x_285_);
lean_ctor_set(v___x_24_, 3, v___x_283_);
lean_ctor_set(v___x_24_, 2, v_v_277_);
lean_ctor_set(v___x_24_, 1, v_k_276_);
lean_ctor_set(v___x_24_, 0, v___x_281_);
v___x_287_ = v___x_24_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_288_; 
v_reuseFailAlloc_288_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_288_, 0, v___x_281_);
lean_ctor_set(v_reuseFailAlloc_288_, 1, v_k_276_);
lean_ctor_set(v_reuseFailAlloc_288_, 2, v_v_277_);
lean_ctor_set(v_reuseFailAlloc_288_, 3, v___x_283_);
lean_ctor_set(v_reuseFailAlloc_288_, 4, v___x_285_);
v___x_287_ = v_reuseFailAlloc_288_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
return v___x_287_;
}
}
}
}
}
}
else
{
lean_object* v___x_299_; lean_object* v___x_301_; 
v___x_299_ = lean_unsigned_to_nat(2u);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 4, v_r_270_);
lean_ctor_set(v___x_24_, 3, v_impl_166_);
lean_ctor_set(v___x_24_, 0, v___x_299_);
v___x_301_ = v___x_24_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v___x_299_);
lean_ctor_set(v_reuseFailAlloc_302_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_302_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_302_, 3, v_impl_166_);
lean_ctor_set(v_reuseFailAlloc_302_, 4, v_r_270_);
v___x_301_ = v_reuseFailAlloc_302_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
return v___x_301_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_304_; lean_object* v___x_305_; 
v___x_304_ = lean_unsigned_to_nat(1u);
v___x_305_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_305_, 0, v___x_304_);
lean_ctor_set(v___x_305_, 1, v_k_15_);
lean_ctor_set(v___x_305_, 2, v_v_16_);
lean_ctor_set(v___x_305_, 3, v_t_17_);
lean_ctor_set(v___x_305_, 4, v_t_17_);
return v___x_305_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_UniqueIds_checkId(lean_object* v_id_306_, lean_object* v_a_307_){
_start:
{
uint8_t v___x_308_; 
v___x_308_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_UniqueIds_checkId_spec__0___redArg(v_id_306_, v_a_307_);
if (v___x_308_ == 0)
{
uint8_t v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; 
v___x_309_ = 1;
v___x_310_ = lean_box(0);
v___x_311_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_UniqueIds_checkId_spec__1___redArg(v_id_306_, v___x_310_, v_a_307_);
v___x_312_ = lean_box(v___x_309_);
v___x_313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_313_, 0, v___x_312_);
lean_ctor_set(v___x_313_, 1, v___x_311_);
return v___x_313_;
}
else
{
uint8_t v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; 
lean_dec(v_id_306_);
v___x_314_ = 0;
v___x_315_ = lean_box(v___x_314_);
v___x_316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_316_, 0, v___x_315_);
lean_ctor_set(v___x_316_, 1, v_a_307_);
return v___x_316_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_UniqueIds_checkId_spec__0(lean_object* v_00_u03b2_317_, lean_object* v_k_318_, lean_object* v_t_319_){
_start:
{
uint8_t v___x_320_; 
v___x_320_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_UniqueIds_checkId_spec__0___redArg(v_k_318_, v_t_319_);
return v___x_320_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_UniqueIds_checkId_spec__0___boxed(lean_object* v_00_u03b2_321_, lean_object* v_k_322_, lean_object* v_t_323_){
_start:
{
uint8_t v_res_324_; lean_object* v_r_325_; 
v_res_324_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_UniqueIds_checkId_spec__0(v_00_u03b2_321_, v_k_322_, v_t_323_);
lean_dec(v_t_323_);
lean_dec(v_k_322_);
v_r_325_ = lean_box(v_res_324_);
return v_r_325_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_UniqueIds_checkId_spec__1(lean_object* v_00_u03b2_326_, lean_object* v_k_327_, lean_object* v_v_328_, lean_object* v_t_329_, lean_object* v_hl_330_){
_start:
{
lean_object* v___x_331_; 
v___x_331_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_UniqueIds_checkId_spec__1___redArg(v_k_327_, v_v_328_, v_t_329_);
return v___x_331_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkParams_spec__0(lean_object* v_as_332_, size_t v_i_333_, size_t v_stop_334_, lean_object* v___y_335_){
_start:
{
uint8_t v___x_336_; 
v___x_336_ = lean_usize_dec_eq(v_i_333_, v_stop_334_);
if (v___x_336_ == 0)
{
lean_object* v___x_337_; lean_object* v_x_338_; lean_object* v___x_339_; lean_object* v_fst_340_; uint8_t v___x_341_; 
v___x_337_ = lean_array_uget_borrowed(v_as_332_, v_i_333_);
v_x_338_ = lean_ctor_get(v___x_337_, 0);
lean_inc(v_x_338_);
v___x_339_ = l_Lean_IR_UniqueIds_checkId(v_x_338_, v___y_335_);
v_fst_340_ = lean_ctor_get(v___x_339_, 0);
v___x_341_ = lean_unbox(v_fst_340_);
if (v___x_341_ == 0)
{
lean_object* v_snd_342_; lean_object* v___x_344_; uint8_t v_isShared_345_; uint8_t v_isSharedCheck_351_; 
v_snd_342_ = lean_ctor_get(v___x_339_, 1);
v_isSharedCheck_351_ = !lean_is_exclusive(v___x_339_);
if (v_isSharedCheck_351_ == 0)
{
lean_object* v_unused_352_; 
v_unused_352_ = lean_ctor_get(v___x_339_, 0);
lean_dec(v_unused_352_);
v___x_344_ = v___x_339_;
v_isShared_345_ = v_isSharedCheck_351_;
goto v_resetjp_343_;
}
else
{
lean_inc(v_snd_342_);
lean_dec(v___x_339_);
v___x_344_ = lean_box(0);
v_isShared_345_ = v_isSharedCheck_351_;
goto v_resetjp_343_;
}
v_resetjp_343_:
{
uint8_t v___x_346_; lean_object* v___x_347_; lean_object* v___x_349_; 
v___x_346_ = 1;
v___x_347_ = lean_box(v___x_346_);
if (v_isShared_345_ == 0)
{
lean_ctor_set(v___x_344_, 0, v___x_347_);
v___x_349_ = v___x_344_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v___x_347_);
lean_ctor_set(v_reuseFailAlloc_350_, 1, v_snd_342_);
v___x_349_ = v_reuseFailAlloc_350_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
return v___x_349_;
}
}
}
else
{
lean_object* v_snd_353_; size_t v___x_354_; size_t v___x_355_; 
v_snd_353_ = lean_ctor_get(v___x_339_, 1);
lean_inc(v_snd_353_);
lean_dec_ref(v___x_339_);
v___x_354_ = ((size_t)1ULL);
v___x_355_ = lean_usize_add(v_i_333_, v___x_354_);
v_i_333_ = v___x_355_;
v___y_335_ = v_snd_353_;
goto _start;
}
}
else
{
uint8_t v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; 
v___x_357_ = 0;
v___x_358_ = lean_box(v___x_357_);
v___x_359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_359_, 0, v___x_358_);
lean_ctor_set(v___x_359_, 1, v___y_335_);
return v___x_359_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkParams_spec__0___boxed(lean_object* v_as_360_, lean_object* v_i_361_, lean_object* v_stop_362_, lean_object* v___y_363_){
_start:
{
size_t v_i_boxed_364_; size_t v_stop_boxed_365_; lean_object* v_res_366_; 
v_i_boxed_364_ = lean_unbox_usize(v_i_361_);
lean_dec(v_i_361_);
v_stop_boxed_365_ = lean_unbox_usize(v_stop_362_);
lean_dec(v_stop_362_);
v_res_366_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkParams_spec__0(v_as_360_, v_i_boxed_364_, v_stop_boxed_365_, v___y_363_);
lean_dec_ref(v_as_360_);
return v_res_366_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_UniqueIds_checkParams(lean_object* v_ps_367_, lean_object* v_a_368_){
_start:
{
lean_object* v___y_370_; lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v___x_376_; 
v___x_374_ = lean_unsigned_to_nat(0u);
v___x_375_ = lean_array_get_size(v_ps_367_);
v___x_376_ = lean_nat_dec_lt(v___x_374_, v___x_375_);
if (v___x_376_ == 0)
{
v___y_370_ = v_a_368_;
goto v___jp_369_;
}
else
{
if (v___x_376_ == 0)
{
v___y_370_ = v_a_368_;
goto v___jp_369_;
}
else
{
size_t v___x_377_; size_t v___x_378_; lean_object* v___x_379_; lean_object* v_fst_380_; uint8_t v___x_381_; 
v___x_377_ = ((size_t)0ULL);
v___x_378_ = lean_usize_of_nat(v___x_375_);
v___x_379_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkParams_spec__0(v_ps_367_, v___x_377_, v___x_378_, v_a_368_);
v_fst_380_ = lean_ctor_get(v___x_379_, 0);
v___x_381_ = lean_unbox(v_fst_380_);
if (v___x_381_ == 0)
{
lean_object* v_snd_382_; 
v_snd_382_ = lean_ctor_get(v___x_379_, 1);
lean_inc(v_snd_382_);
lean_dec_ref(v___x_379_);
v___y_370_ = v_snd_382_;
goto v___jp_369_;
}
else
{
lean_object* v_snd_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_392_; 
v_snd_383_ = lean_ctor_get(v___x_379_, 1);
v_isSharedCheck_392_ = !lean_is_exclusive(v___x_379_);
if (v_isSharedCheck_392_ == 0)
{
lean_object* v_unused_393_; 
v_unused_393_ = lean_ctor_get(v___x_379_, 0);
lean_dec(v_unused_393_);
v___x_385_ = v___x_379_;
v_isShared_386_ = v_isSharedCheck_392_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_snd_383_);
lean_dec(v___x_379_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_392_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
uint8_t v___x_387_; lean_object* v___x_388_; lean_object* v___x_390_; 
v___x_387_ = 0;
v___x_388_ = lean_box(v___x_387_);
if (v_isShared_386_ == 0)
{
lean_ctor_set(v___x_385_, 0, v___x_388_);
v___x_390_ = v___x_385_;
goto v_reusejp_389_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v___x_388_);
lean_ctor_set(v_reuseFailAlloc_391_, 1, v_snd_383_);
v___x_390_ = v_reuseFailAlloc_391_;
goto v_reusejp_389_;
}
v_reusejp_389_:
{
return v___x_390_;
}
}
}
}
}
v___jp_369_:
{
uint8_t v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; 
v___x_371_ = 1;
v___x_372_ = lean_box(v___x_371_);
v___x_373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_373_, 0, v___x_372_);
lean_ctor_set(v___x_373_, 1, v___y_370_);
return v___x_373_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_UniqueIds_checkParams___boxed(lean_object* v_ps_394_, lean_object* v_a_395_){
_start:
{
lean_object* v_res_396_; 
v_res_396_ = l_Lean_IR_UniqueIds_checkParams(v_ps_394_, v_a_395_);
lean_dec_ref(v_ps_394_);
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_UniqueIds_checkFnBody(lean_object* v_x_397_, lean_object* v_a_398_){
_start:
{
lean_object* v___y_400_; 
switch(lean_obj_tag(v_x_397_))
{
case 0:
{
lean_object* v_x_404_; lean_object* v_b_405_; lean_object* v___x_406_; lean_object* v_fst_407_; uint8_t v___x_408_; 
v_x_404_ = lean_ctor_get(v_x_397_, 0);
lean_inc(v_x_404_);
v_b_405_ = lean_ctor_get(v_x_397_, 3);
lean_inc(v_b_405_);
lean_dec_ref_known(v_x_397_, 4);
v___x_406_ = l_Lean_IR_UniqueIds_checkId(v_x_404_, v_a_398_);
v_fst_407_ = lean_ctor_get(v___x_406_, 0);
v___x_408_ = lean_unbox(v_fst_407_);
if (v___x_408_ == 0)
{
lean_dec(v_b_405_);
return v___x_406_;
}
else
{
lean_object* v_snd_409_; 
v_snd_409_ = lean_ctor_get(v___x_406_, 1);
lean_inc(v_snd_409_);
lean_dec_ref(v___x_406_);
v_x_397_ = v_b_405_;
v_a_398_ = v_snd_409_;
goto _start;
}
}
case 1:
{
lean_object* v_j_411_; lean_object* v_xs_412_; lean_object* v_b_413_; lean_object* v___x_414_; lean_object* v_fst_415_; uint8_t v___x_416_; 
v_j_411_ = lean_ctor_get(v_x_397_, 0);
lean_inc(v_j_411_);
v_xs_412_ = lean_ctor_get(v_x_397_, 1);
lean_inc_ref(v_xs_412_);
v_b_413_ = lean_ctor_get(v_x_397_, 3);
lean_inc(v_b_413_);
lean_dec_ref_known(v_x_397_, 4);
v___x_414_ = l_Lean_IR_UniqueIds_checkId(v_j_411_, v_a_398_);
v_fst_415_ = lean_ctor_get(v___x_414_, 0);
v___x_416_ = lean_unbox(v_fst_415_);
if (v___x_416_ == 0)
{
lean_dec(v_b_413_);
lean_dec_ref(v_xs_412_);
return v___x_414_;
}
else
{
lean_object* v_snd_417_; lean_object* v___x_418_; lean_object* v_fst_419_; uint8_t v___x_420_; 
v_snd_417_ = lean_ctor_get(v___x_414_, 1);
lean_inc(v_snd_417_);
lean_dec_ref(v___x_414_);
v___x_418_ = l_Lean_IR_UniqueIds_checkParams(v_xs_412_, v_snd_417_);
lean_dec_ref(v_xs_412_);
v_fst_419_ = lean_ctor_get(v___x_418_, 0);
v___x_420_ = lean_unbox(v_fst_419_);
if (v___x_420_ == 0)
{
lean_dec(v_b_413_);
return v___x_418_;
}
else
{
lean_object* v_snd_421_; 
v_snd_421_ = lean_ctor_get(v___x_418_, 1);
lean_inc(v_snd_421_);
lean_dec_ref(v___x_418_);
v_x_397_ = v_b_413_;
v_a_398_ = v_snd_421_;
goto _start;
}
}
}
case 9:
{
lean_object* v_cs_423_; lean_object* v___x_424_; lean_object* v___x_425_; uint8_t v___x_426_; 
v_cs_423_ = lean_ctor_get(v_x_397_, 3);
lean_inc_ref(v_cs_423_);
lean_dec_ref_known(v_x_397_, 4);
v___x_424_ = lean_unsigned_to_nat(0u);
v___x_425_ = lean_array_get_size(v_cs_423_);
v___x_426_ = lean_nat_dec_lt(v___x_424_, v___x_425_);
if (v___x_426_ == 0)
{
lean_dec_ref(v_cs_423_);
v___y_400_ = v_a_398_;
goto v___jp_399_;
}
else
{
if (v___x_426_ == 0)
{
lean_dec_ref(v_cs_423_);
v___y_400_ = v_a_398_;
goto v___jp_399_;
}
else
{
size_t v___x_427_; size_t v___x_428_; lean_object* v___x_429_; lean_object* v_fst_430_; uint8_t v___x_431_; 
v___x_427_ = ((size_t)0ULL);
v___x_428_ = lean_usize_of_nat(v___x_425_);
v___x_429_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkFnBody_spec__0(v_cs_423_, v___x_427_, v___x_428_, v_a_398_);
lean_dec_ref(v_cs_423_);
v_fst_430_ = lean_ctor_get(v___x_429_, 0);
v___x_431_ = lean_unbox(v_fst_430_);
if (v___x_431_ == 0)
{
lean_object* v_snd_432_; 
v_snd_432_ = lean_ctor_get(v___x_429_, 1);
lean_inc(v_snd_432_);
lean_dec_ref(v___x_429_);
v___y_400_ = v_snd_432_;
goto v___jp_399_;
}
else
{
lean_object* v_snd_433_; lean_object* v___x_435_; uint8_t v_isShared_436_; uint8_t v_isSharedCheck_442_; 
v_snd_433_ = lean_ctor_get(v___x_429_, 1);
v_isSharedCheck_442_ = !lean_is_exclusive(v___x_429_);
if (v_isSharedCheck_442_ == 0)
{
lean_object* v_unused_443_; 
v_unused_443_ = lean_ctor_get(v___x_429_, 0);
lean_dec(v_unused_443_);
v___x_435_ = v___x_429_;
v_isShared_436_ = v_isSharedCheck_442_;
goto v_resetjp_434_;
}
else
{
lean_inc(v_snd_433_);
lean_dec(v___x_429_);
v___x_435_ = lean_box(0);
v_isShared_436_ = v_isSharedCheck_442_;
goto v_resetjp_434_;
}
v_resetjp_434_:
{
uint8_t v___x_437_; lean_object* v___x_438_; lean_object* v___x_440_; 
v___x_437_ = 0;
v___x_438_ = lean_box(v___x_437_);
if (v_isShared_436_ == 0)
{
lean_ctor_set(v___x_435_, 0, v___x_438_);
v___x_440_ = v___x_435_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_441_; 
v_reuseFailAlloc_441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_441_, 0, v___x_438_);
lean_ctor_set(v_reuseFailAlloc_441_, 1, v_snd_433_);
v___x_440_ = v_reuseFailAlloc_441_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
return v___x_440_;
}
}
}
}
}
}
default: 
{
uint8_t v___x_444_; 
v___x_444_ = l_Lean_IR_FnBody_isTerminal(v_x_397_);
if (v___x_444_ == 0)
{
lean_object* v___x_445_; 
v___x_445_ = l_Lean_IR_FnBody_body(v_x_397_);
lean_dec(v_x_397_);
v_x_397_ = v___x_445_;
goto _start;
}
else
{
lean_object* v___x_447_; lean_object* v___x_448_; 
lean_dec(v_x_397_);
v___x_447_ = lean_box(v___x_444_);
v___x_448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_448_, 0, v___x_447_);
lean_ctor_set(v___x_448_, 1, v_a_398_);
return v___x_448_;
}
}
}
v___jp_399_:
{
uint8_t v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; 
v___x_401_ = 1;
v___x_402_ = lean_box(v___x_401_);
v___x_403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_403_, 0, v___x_402_);
lean_ctor_set(v___x_403_, 1, v___y_400_);
return v___x_403_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkFnBody_spec__0(lean_object* v_as_449_, size_t v_i_450_, size_t v_stop_451_, lean_object* v___y_452_){
_start:
{
uint8_t v___x_453_; 
v___x_453_ = lean_usize_dec_eq(v_i_450_, v_stop_451_);
if (v___x_453_ == 0)
{
lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v_fst_457_; uint8_t v___x_458_; 
v___x_454_ = lean_array_uget_borrowed(v_as_449_, v_i_450_);
v___x_455_ = l_Lean_IR_Alt_body(v___x_454_);
v___x_456_ = l_Lean_IR_UniqueIds_checkFnBody(v___x_455_, v___y_452_);
v_fst_457_ = lean_ctor_get(v___x_456_, 0);
v___x_458_ = lean_unbox(v_fst_457_);
if (v___x_458_ == 0)
{
lean_object* v_snd_459_; lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_468_; 
v_snd_459_ = lean_ctor_get(v___x_456_, 1);
v_isSharedCheck_468_ = !lean_is_exclusive(v___x_456_);
if (v_isSharedCheck_468_ == 0)
{
lean_object* v_unused_469_; 
v_unused_469_ = lean_ctor_get(v___x_456_, 0);
lean_dec(v_unused_469_);
v___x_461_ = v___x_456_;
v_isShared_462_ = v_isSharedCheck_468_;
goto v_resetjp_460_;
}
else
{
lean_inc(v_snd_459_);
lean_dec(v___x_456_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_468_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
uint8_t v___x_463_; lean_object* v___x_464_; lean_object* v___x_466_; 
v___x_463_ = 1;
v___x_464_ = lean_box(v___x_463_);
if (v_isShared_462_ == 0)
{
lean_ctor_set(v___x_461_, 0, v___x_464_);
v___x_466_ = v___x_461_;
goto v_reusejp_465_;
}
else
{
lean_object* v_reuseFailAlloc_467_; 
v_reuseFailAlloc_467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_467_, 0, v___x_464_);
lean_ctor_set(v_reuseFailAlloc_467_, 1, v_snd_459_);
v___x_466_ = v_reuseFailAlloc_467_;
goto v_reusejp_465_;
}
v_reusejp_465_:
{
return v___x_466_;
}
}
}
else
{
lean_object* v_snd_470_; size_t v___x_471_; size_t v___x_472_; 
v_snd_470_ = lean_ctor_get(v___x_456_, 1);
lean_inc(v_snd_470_);
lean_dec_ref(v___x_456_);
v___x_471_ = ((size_t)1ULL);
v___x_472_ = lean_usize_add(v_i_450_, v___x_471_);
v_i_450_ = v___x_472_;
v___y_452_ = v_snd_470_;
goto _start;
}
}
else
{
uint8_t v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; 
v___x_474_ = 0;
v___x_475_ = lean_box(v___x_474_);
v___x_476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_476_, 0, v___x_475_);
lean_ctor_set(v___x_476_, 1, v___y_452_);
return v___x_476_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkFnBody_spec__0___boxed(lean_object* v_as_477_, lean_object* v_i_478_, lean_object* v_stop_479_, lean_object* v___y_480_){
_start:
{
size_t v_i_boxed_481_; size_t v_stop_boxed_482_; lean_object* v_res_483_; 
v_i_boxed_481_ = lean_unbox_usize(v_i_478_);
lean_dec(v_i_478_);
v_stop_boxed_482_ = lean_unbox_usize(v_stop_479_);
lean_dec(v_stop_479_);
v_res_483_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkFnBody_spec__0(v_as_477_, v_i_boxed_481_, v_stop_boxed_482_, v___y_480_);
lean_dec_ref(v_as_477_);
return v_res_483_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_UniqueIds_checkDecl(lean_object* v_x_484_, lean_object* v_a_485_){
_start:
{
if (lean_ptr_tag(v_x_484_) == 0)
{
lean_object* v_xs_486_; lean_object* v_body_487_; lean_object* v___x_488_; lean_object* v_fst_489_; uint8_t v___x_490_; 
v_xs_486_ = lean_ctor_get(v_x_484_, 1);
lean_inc_ref(v_xs_486_);
v_body_487_ = lean_ctor_get(v_x_484_, 3);
lean_inc(v_body_487_);
lean_dec_ref_known(v_x_484_, 5);
v___x_488_ = l_Lean_IR_UniqueIds_checkParams(v_xs_486_, v_a_485_);
lean_dec_ref(v_xs_486_);
v_fst_489_ = lean_ctor_get(v___x_488_, 0);
v___x_490_ = lean_unbox(v_fst_489_);
if (v___x_490_ == 0)
{
lean_dec(v_body_487_);
return v___x_488_;
}
else
{
lean_object* v_snd_491_; lean_object* v___x_492_; 
v_snd_491_ = lean_ctor_get(v___x_488_, 1);
lean_inc(v_snd_491_);
lean_dec_ref(v___x_488_);
v___x_492_ = l_Lean_IR_UniqueIds_checkFnBody(v_body_487_, v_snd_491_);
return v___x_492_;
}
}
else
{
lean_object* v_xs_493_; lean_object* v___x_494_; 
v_xs_493_ = lean_ctor_get(v_x_484_, 1);
lean_inc_ref(v_xs_493_);
lean_dec_ref_known(v_x_484_, 4);
v___x_494_ = l_Lean_IR_UniqueIds_checkParams(v_xs_493_, v_a_485_);
lean_dec_ref(v_xs_493_);
return v___x_494_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Decl_uniqueIds(lean_object* v_d_495_){
_start:
{
lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v_fst_498_; uint8_t v___x_499_; 
v___x_496_ = lean_box(1);
v___x_497_ = l_Lean_IR_UniqueIds_checkDecl(v_d_495_, v___x_496_);
v_fst_498_ = lean_ctor_get(v___x_497_, 0);
lean_inc(v_fst_498_);
lean_dec_ref(v___x_497_);
v___x_499_ = lean_unbox(v_fst_498_);
lean_dec(v_fst_498_);
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_uniqueIds___boxed(lean_object* v_d_500_){
_start:
{
uint8_t v_res_501_; lean_object* v_r_502_; 
v_res_501_ = l_Lean_IR_Decl_uniqueIds(v_d_500_);
v_r_502_ = lean_box(v_res_501_);
return v_r_502_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0___redArg(lean_object* v_t_503_, lean_object* v_k_504_){
_start:
{
if (!lean_is_scalar(v_t_503_))
{
lean_object* v_k_505_; lean_object* v_v_506_; lean_object* v_l_507_; lean_object* v_r_508_; uint8_t v___x_509_; 
v_k_505_ = lean_ctor_get(v_t_503_, 1);
v_v_506_ = lean_ctor_get(v_t_503_, 2);
v_l_507_ = lean_ctor_get(v_t_503_, 3);
v_r_508_ = lean_ctor_get(v_t_503_, 4);
v___x_509_ = lean_nat_dec_lt(v_k_504_, v_k_505_);
if (v___x_509_ == 0)
{
uint8_t v___x_510_; 
v___x_510_ = lean_nat_dec_eq(v_k_504_, v_k_505_);
if (v___x_510_ == 0)
{
v_t_503_ = v_r_508_;
goto _start;
}
else
{
lean_object* v___x_512_; 
lean_inc(v_v_506_);
v___x_512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_512_, 0, v_v_506_);
return v___x_512_;
}
}
else
{
v_t_503_ = v_l_507_;
goto _start;
}
}
else
{
lean_object* v___x_514_; 
v___x_514_ = lean_box(0);
return v___x_514_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0___redArg___boxed(lean_object* v_t_515_, lean_object* v_k_516_){
_start:
{
lean_object* v_res_517_; 
v_res_517_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0___redArg(v_t_515_, v_k_516_);
lean_dec(v_k_516_);
lean_dec(v_t_515_);
return v_res_517_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normIndex(lean_object* v_x_518_, lean_object* v_m_519_){
_start:
{
lean_object* v___x_520_; 
v___x_520_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0___redArg(v_m_519_, v_x_518_);
if (!lean_is_scalar(v___x_520_))
{
lean_object* v_val_521_; 
v_val_521_ = lean_ctor_get(v___x_520_, 0);
lean_inc(v_val_521_);
lean_dec_ref_known(v___x_520_, 1);
return v_val_521_;
}
else
{
lean_inc(v_x_518_);
return v_x_518_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normIndex___boxed(lean_object* v_x_522_, lean_object* v_m_523_){
_start:
{
lean_object* v_res_524_; 
v_res_524_ = l_Lean_IR_NormalizeIds_normIndex(v_x_522_, v_m_523_);
lean_dec(v_m_523_);
lean_dec(v_x_522_);
return v_res_524_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0(lean_object* v_00_u03b4_525_, lean_object* v_t_526_, lean_object* v_k_527_){
_start:
{
lean_object* v___x_528_; 
v___x_528_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0___redArg(v_t_526_, v_k_527_);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0___boxed(lean_object* v_00_u03b4_529_, lean_object* v_t_530_, lean_object* v_k_531_){
_start:
{
lean_object* v_res_532_; 
v_res_532_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0(v_00_u03b4_529_, v_t_530_, v_k_531_);
lean_dec(v_k_531_);
lean_dec(v_t_530_);
return v_res_532_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normVar(lean_object* v_x_533_, lean_object* v_a_534_){
_start:
{
lean_object* v___x_535_; 
v___x_535_ = l_Lean_IR_NormalizeIds_normIndex(v_x_533_, v_a_534_);
return v___x_535_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normVar___boxed(lean_object* v_x_536_, lean_object* v_a_537_){
_start:
{
lean_object* v_res_538_; 
v_res_538_ = l_Lean_IR_NormalizeIds_normVar(v_x_536_, v_a_537_);
lean_dec(v_a_537_);
lean_dec(v_x_536_);
return v_res_538_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normJP(lean_object* v_x_539_, lean_object* v_a_540_){
_start:
{
lean_object* v___x_541_; 
v___x_541_ = l_Lean_IR_NormalizeIds_normIndex(v_x_539_, v_a_540_);
return v___x_541_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normJP___boxed(lean_object* v_x_542_, lean_object* v_a_543_){
_start:
{
lean_object* v_res_544_; 
v_res_544_ = l_Lean_IR_NormalizeIds_normJP(v_x_542_, v_a_543_);
lean_dec(v_a_543_);
lean_dec(v_x_542_);
return v_res_544_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normArg(lean_object* v_x_545_, lean_object* v_a_546_){
_start:
{
if (!lean_is_scalar(v_x_545_))
{
lean_object* v_id_547_; lean_object* v___x_549_; uint8_t v_isShared_550_; uint8_t v_isSharedCheck_555_; 
v_id_547_ = lean_ctor_get(v_x_545_, 0);
v_isSharedCheck_555_ = !lean_is_exclusive(v_x_545_);
if (v_isSharedCheck_555_ == 0)
{
v___x_549_ = v_x_545_;
v_isShared_550_ = v_isSharedCheck_555_;
goto v_resetjp_548_;
}
else
{
lean_inc(v_id_547_);
lean_dec(v_x_545_);
v___x_549_ = lean_box(0);
v_isShared_550_ = v_isSharedCheck_555_;
goto v_resetjp_548_;
}
v_resetjp_548_:
{
lean_object* v___x_551_; lean_object* v___x_553_; 
v___x_551_ = l_Lean_IR_NormalizeIds_normIndex(v_id_547_, v_a_546_);
lean_dec(v_id_547_);
if (v_isShared_550_ == 0)
{
lean_ctor_set(v___x_549_, 0, v___x_551_);
v___x_553_ = v___x_549_;
goto v_reusejp_552_;
}
else
{
lean_object* v_reuseFailAlloc_554_; 
v_reuseFailAlloc_554_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_554_, 0, v___x_551_);
v___x_553_ = v_reuseFailAlloc_554_;
goto v_reusejp_552_;
}
v_reusejp_552_:
{
return v___x_553_;
}
}
}
else
{
return v_x_545_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normArg___boxed(lean_object* v_x_556_, lean_object* v_a_557_){
_start:
{
lean_object* v_res_558_; 
v_res_558_ = l_Lean_IR_NormalizeIds_normArg(v_x_556_, v_a_557_);
lean_dec(v_a_557_);
return v_res_558_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normArgs_spec__0(lean_object* v_m_559_, size_t v_sz_560_, size_t v_i_561_, lean_object* v_bs_562_){
_start:
{
uint8_t v___x_563_; 
v___x_563_ = lean_usize_dec_lt(v_i_561_, v_sz_560_);
if (v___x_563_ == 0)
{
return v_bs_562_;
}
else
{
lean_object* v_v_564_; lean_object* v___x_565_; lean_object* v_bs_x27_566_; lean_object* v___x_567_; size_t v___x_568_; size_t v___x_569_; lean_object* v___x_570_; 
v_v_564_ = lean_array_uget(v_bs_562_, v_i_561_);
v___x_565_ = lean_unsigned_to_nat(0u);
v_bs_x27_566_ = lean_array_uset(v_bs_562_, v_i_561_, v___x_565_);
v___x_567_ = l_Lean_IR_NormalizeIds_normArg(v_v_564_, v_m_559_);
v___x_568_ = ((size_t)1ULL);
v___x_569_ = lean_usize_add(v_i_561_, v___x_568_);
v___x_570_ = lean_array_uset(v_bs_x27_566_, v_i_561_, v___x_567_);
v_i_561_ = v___x_569_;
v_bs_562_ = v___x_570_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normArgs_spec__0___boxed(lean_object* v_m_572_, lean_object* v_sz_573_, lean_object* v_i_574_, lean_object* v_bs_575_){
_start:
{
size_t v_sz_boxed_576_; size_t v_i_boxed_577_; lean_object* v_res_578_; 
v_sz_boxed_576_ = lean_unbox_usize(v_sz_573_);
lean_dec(v_sz_573_);
v_i_boxed_577_ = lean_unbox_usize(v_i_574_);
lean_dec(v_i_574_);
v_res_578_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normArgs_spec__0(v_m_572_, v_sz_boxed_576_, v_i_boxed_577_, v_bs_575_);
lean_dec(v_m_572_);
return v_res_578_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normArgs(lean_object* v_as_579_, lean_object* v_m_580_){
_start:
{
size_t v_sz_581_; size_t v___x_582_; lean_object* v___x_583_; 
v_sz_581_ = lean_array_size(v_as_579_);
v___x_582_ = ((size_t)0ULL);
v___x_583_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normArgs_spec__0(v_m_580_, v_sz_581_, v___x_582_, v_as_579_);
return v___x_583_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normArgs___boxed(lean_object* v_as_584_, lean_object* v_m_585_){
_start:
{
lean_object* v_res_586_; 
v_res_586_ = l_Lean_IR_NormalizeIds_normArgs(v_as_584_, v_m_585_);
lean_dec(v_m_585_);
return v_res_586_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normExpr(lean_object* v_x_587_, lean_object* v_x_588_){
_start:
{
switch(lean_ptr_tag(v_x_587_))
{
case 0:
{
lean_object* v_i_589_; lean_object* v_ys_590_; lean_object* v___x_592_; uint8_t v_isShared_593_; uint8_t v_isSharedCheck_598_; 
v_i_589_ = lean_ctor_get(v_x_587_, 0);
v_ys_590_ = lean_ctor_get(v_x_587_, 1);
v_isSharedCheck_598_ = !lean_is_exclusive(v_x_587_);
if (v_isSharedCheck_598_ == 0)
{
v___x_592_ = v_x_587_;
v_isShared_593_ = v_isSharedCheck_598_;
goto v_resetjp_591_;
}
else
{
lean_inc(v_ys_590_);
lean_inc(v_i_589_);
lean_dec(v_x_587_);
v___x_592_ = lean_box(0);
v_isShared_593_ = v_isSharedCheck_598_;
goto v_resetjp_591_;
}
v_resetjp_591_:
{
lean_object* v___x_594_; lean_object* v___x_596_; 
v___x_594_ = l_Lean_IR_NormalizeIds_normArgs(v_ys_590_, v_x_588_);
if (v_isShared_593_ == 0)
{
lean_ctor_set(v___x_592_, 1, v___x_594_);
v___x_596_ = v___x_592_;
goto v_reusejp_595_;
}
else
{
lean_object* v_reuseFailAlloc_597_; 
v_reuseFailAlloc_597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_597_, 0, v_i_589_);
lean_ctor_set(v_reuseFailAlloc_597_, 1, v___x_594_);
v___x_596_ = v_reuseFailAlloc_597_;
goto v_reusejp_595_;
}
v_reusejp_595_:
{
return v___x_596_;
}
}
}
case 1:
{
lean_object* v_n_599_; lean_object* v_x_600_; lean_object* v___x_602_; uint8_t v_isShared_603_; uint8_t v_isSharedCheck_608_; 
v_n_599_ = lean_ctor_get(v_x_587_, 0);
v_x_600_ = lean_ctor_get(v_x_587_, 1);
v_isSharedCheck_608_ = !lean_is_exclusive(v_x_587_);
if (v_isSharedCheck_608_ == 0)
{
v___x_602_ = v_x_587_;
v_isShared_603_ = v_isSharedCheck_608_;
goto v_resetjp_601_;
}
else
{
lean_inc(v_x_600_);
lean_inc(v_n_599_);
lean_dec(v_x_587_);
v___x_602_ = lean_box(0);
v_isShared_603_ = v_isSharedCheck_608_;
goto v_resetjp_601_;
}
v_resetjp_601_:
{
lean_object* v___x_604_; lean_object* v___x_606_; 
v___x_604_ = l_Lean_IR_NormalizeIds_normIndex(v_x_600_, v_x_588_);
lean_dec(v_x_600_);
if (v_isShared_603_ == 0)
{
lean_ctor_set(v___x_602_, 1, v___x_604_);
v___x_606_ = v___x_602_;
goto v_reusejp_605_;
}
else
{
lean_object* v_reuseFailAlloc_607_; 
v_reuseFailAlloc_607_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_607_, 0, v_n_599_);
lean_ctor_set(v_reuseFailAlloc_607_, 1, v___x_604_);
v___x_606_ = v_reuseFailAlloc_607_;
goto v_reusejp_605_;
}
v_reusejp_605_:
{
return v___x_606_;
}
}
}
case 2:
{
lean_object* v_x_609_; lean_object* v_i_610_; uint8_t v_updtHeader_611_; lean_object* v_ys_612_; lean_object* v___x_614_; uint8_t v_isShared_615_; uint8_t v_isSharedCheck_621_; 
v_x_609_ = lean_ctor_get(v_x_587_, 0);
v_i_610_ = lean_ctor_get(v_x_587_, 1);
v_updtHeader_611_ = lean_ctor_get_uint8(v_x_587_, sizeof(void*)*3);
v_ys_612_ = lean_ctor_get(v_x_587_, 2);
v_isSharedCheck_621_ = !lean_is_exclusive(v_x_587_);
if (v_isSharedCheck_621_ == 0)
{
v___x_614_ = v_x_587_;
v_isShared_615_ = v_isSharedCheck_621_;
goto v_resetjp_613_;
}
else
{
lean_inc(v_ys_612_);
lean_inc(v_i_610_);
lean_inc(v_x_609_);
lean_dec(v_x_587_);
v___x_614_ = lean_box(0);
v_isShared_615_ = v_isSharedCheck_621_;
goto v_resetjp_613_;
}
v_resetjp_613_:
{
lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_619_; 
v___x_616_ = l_Lean_IR_NormalizeIds_normIndex(v_x_609_, v_x_588_);
lean_dec(v_x_609_);
v___x_617_ = l_Lean_IR_NormalizeIds_normArgs(v_ys_612_, v_x_588_);
if (v_isShared_615_ == 0)
{
lean_ctor_set(v___x_614_, 2, v___x_617_);
lean_ctor_set(v___x_614_, 0, v___x_616_);
v___x_619_ = v___x_614_;
goto v_reusejp_618_;
}
else
{
lean_object* v_reuseFailAlloc_620_; 
v_reuseFailAlloc_620_ = lean_alloc_ctor(2, 3, 1);
lean_ctor_set(v_reuseFailAlloc_620_, 0, v___x_616_);
lean_ctor_set(v_reuseFailAlloc_620_, 1, v_i_610_);
lean_ctor_set(v_reuseFailAlloc_620_, 2, v___x_617_);
lean_ctor_set_uint8(v_reuseFailAlloc_620_, sizeof(void*)*3, v_updtHeader_611_);
v___x_619_ = v_reuseFailAlloc_620_;
goto v_reusejp_618_;
}
v_reusejp_618_:
{
return v___x_619_;
}
}
}
case 3:
{
lean_object* v_i_622_; lean_object* v_x_623_; lean_object* v___x_625_; uint8_t v_isShared_626_; uint8_t v_isSharedCheck_631_; 
v_i_622_ = lean_ctor_get(v_x_587_, 0);
v_x_623_ = lean_ctor_get(v_x_587_, 1);
v_isSharedCheck_631_ = !lean_is_exclusive(v_x_587_);
if (v_isSharedCheck_631_ == 0)
{
v___x_625_ = v_x_587_;
v_isShared_626_ = v_isSharedCheck_631_;
goto v_resetjp_624_;
}
else
{
lean_inc(v_x_623_);
lean_inc(v_i_622_);
lean_dec(v_x_587_);
v___x_625_ = lean_box(0);
v_isShared_626_ = v_isSharedCheck_631_;
goto v_resetjp_624_;
}
v_resetjp_624_:
{
lean_object* v___x_627_; lean_object* v___x_629_; 
v___x_627_ = l_Lean_IR_NormalizeIds_normIndex(v_x_623_, v_x_588_);
lean_dec(v_x_623_);
if (v_isShared_626_ == 0)
{
lean_ctor_set(v___x_625_, 1, v___x_627_);
v___x_629_ = v___x_625_;
goto v_reusejp_628_;
}
else
{
lean_object* v_reuseFailAlloc_630_; 
v_reuseFailAlloc_630_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_630_, 0, v_i_622_);
lean_ctor_set(v_reuseFailAlloc_630_, 1, v___x_627_);
v___x_629_ = v_reuseFailAlloc_630_;
goto v_reusejp_628_;
}
v_reusejp_628_:
{
return v___x_629_;
}
}
}
case 4:
{
lean_object* v_i_632_; lean_object* v_x_633_; lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_641_; 
v_i_632_ = lean_ctor_get(v_x_587_, 0);
v_x_633_ = lean_ctor_get(v_x_587_, 1);
v_isSharedCheck_641_ = !lean_is_exclusive(v_x_587_);
if (v_isSharedCheck_641_ == 0)
{
v___x_635_ = v_x_587_;
v_isShared_636_ = v_isSharedCheck_641_;
goto v_resetjp_634_;
}
else
{
lean_inc(v_x_633_);
lean_inc(v_i_632_);
lean_dec(v_x_587_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_641_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
lean_object* v___x_637_; lean_object* v___x_639_; 
v___x_637_ = l_Lean_IR_NormalizeIds_normIndex(v_x_633_, v_x_588_);
lean_dec(v_x_633_);
if (v_isShared_636_ == 0)
{
lean_ctor_set(v___x_635_, 1, v___x_637_);
v___x_639_ = v___x_635_;
goto v_reusejp_638_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v_i_632_);
lean_ctor_set(v_reuseFailAlloc_640_, 1, v___x_637_);
v___x_639_ = v_reuseFailAlloc_640_;
goto v_reusejp_638_;
}
v_reusejp_638_:
{
return v___x_639_;
}
}
}
case 5:
{
lean_object* v_n_642_; lean_object* v_offset_643_; lean_object* v_x_644_; lean_object* v___x_646_; uint8_t v_isShared_647_; uint8_t v_isSharedCheck_652_; 
v_n_642_ = lean_ctor_get(v_x_587_, 0);
v_offset_643_ = lean_ctor_get(v_x_587_, 1);
v_x_644_ = lean_ctor_get(v_x_587_, 2);
v_isSharedCheck_652_ = !lean_is_exclusive(v_x_587_);
if (v_isSharedCheck_652_ == 0)
{
v___x_646_ = v_x_587_;
v_isShared_647_ = v_isSharedCheck_652_;
goto v_resetjp_645_;
}
else
{
lean_inc(v_x_644_);
lean_inc(v_offset_643_);
lean_inc(v_n_642_);
lean_dec(v_x_587_);
v___x_646_ = lean_box(0);
v_isShared_647_ = v_isSharedCheck_652_;
goto v_resetjp_645_;
}
v_resetjp_645_:
{
lean_object* v___x_648_; lean_object* v___x_650_; 
v___x_648_ = l_Lean_IR_NormalizeIds_normIndex(v_x_644_, v_x_588_);
lean_dec(v_x_644_);
if (v_isShared_647_ == 0)
{
lean_ctor_set(v___x_646_, 2, v___x_648_);
v___x_650_ = v___x_646_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v_n_642_);
lean_ctor_set(v_reuseFailAlloc_651_, 1, v_offset_643_);
lean_ctor_set(v_reuseFailAlloc_651_, 2, v___x_648_);
v___x_650_ = v_reuseFailAlloc_651_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
return v___x_650_;
}
}
}
case 6:
{
lean_object* v_c_653_; lean_object* v_ys_654_; lean_object* v_mod_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_663_; 
v_c_653_ = lean_ctor_get(v_x_587_, 0);
v_ys_654_ = lean_ctor_get(v_x_587_, 1);
v_mod_655_ = lean_ctor_get(v_x_587_, 2);
v_isSharedCheck_663_ = !lean_is_exclusive(v_x_587_);
if (v_isSharedCheck_663_ == 0)
{
v___x_657_ = v_x_587_;
v_isShared_658_ = v_isSharedCheck_663_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_mod_655_);
lean_inc(v_ys_654_);
lean_inc(v_c_653_);
lean_dec(v_x_587_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_663_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v___x_659_; lean_object* v___x_661_; 
v___x_659_ = l_Lean_IR_NormalizeIds_normArgs(v_ys_654_, v_x_588_);
if (v_isShared_658_ == 0)
{
lean_ctor_set(v___x_657_, 1, v___x_659_);
v___x_661_ = v___x_657_;
goto v_reusejp_660_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v_c_653_);
lean_ctor_set(v_reuseFailAlloc_662_, 1, v___x_659_);
lean_ctor_set(v_reuseFailAlloc_662_, 2, v_mod_655_);
v___x_661_ = v_reuseFailAlloc_662_;
goto v_reusejp_660_;
}
v_reusejp_660_:
{
return v___x_661_;
}
}
}
case 7:
{
lean_object* v_c_664_; lean_object* v_ys_665_; lean_object* v_mod_666_; lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_674_; 
v_c_664_ = lean_ctor_get(v_x_587_, 0);
v_ys_665_ = lean_ctor_get(v_x_587_, 1);
v_mod_666_ = lean_ctor_get(v_x_587_, 2);
v_isSharedCheck_674_ = !lean_is_exclusive(v_x_587_);
if (v_isSharedCheck_674_ == 0)
{
v___x_668_ = v_x_587_;
v_isShared_669_ = v_isSharedCheck_674_;
goto v_resetjp_667_;
}
else
{
lean_inc(v_mod_666_);
lean_inc(v_ys_665_);
lean_inc(v_c_664_);
lean_dec(v_x_587_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_674_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v___x_670_; lean_object* v___x_672_; 
v___x_670_ = l_Lean_IR_NormalizeIds_normArgs(v_ys_665_, v_x_588_);
if (v_isShared_669_ == 0)
{
lean_ctor_set(v___x_668_, 1, v___x_670_);
v___x_672_ = v___x_668_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(7, 3, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v_c_664_);
lean_ctor_set(v_reuseFailAlloc_673_, 1, v___x_670_);
lean_ctor_set(v_reuseFailAlloc_673_, 2, v_mod_666_);
v___x_672_ = v_reuseFailAlloc_673_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
return v___x_672_;
}
}
}
case 8:
{
lean_object* v_x_675_; lean_object* v_ys_676_; lean_object* v___x_678_; uint8_t v_isShared_679_; uint8_t v_isSharedCheck_685_; 
v_x_675_ = lean_ctor_get(v_x_587_, 0);
v_ys_676_ = lean_ctor_get(v_x_587_, 1);
v_isSharedCheck_685_ = !lean_is_exclusive(v_x_587_);
if (v_isSharedCheck_685_ == 0)
{
v___x_678_ = v_x_587_;
v_isShared_679_ = v_isSharedCheck_685_;
goto v_resetjp_677_;
}
else
{
lean_inc(v_ys_676_);
lean_inc(v_x_675_);
lean_dec(v_x_587_);
v___x_678_ = lean_box(0);
v_isShared_679_ = v_isSharedCheck_685_;
goto v_resetjp_677_;
}
v_resetjp_677_:
{
lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_683_; 
v___x_680_ = l_Lean_IR_NormalizeIds_normIndex(v_x_675_, v_x_588_);
lean_dec(v_x_675_);
v___x_681_ = l_Lean_IR_NormalizeIds_normArgs(v_ys_676_, v_x_588_);
if (v_isShared_679_ == 0)
{
lean_ctor_set(v___x_678_, 1, v___x_681_);
lean_ctor_set(v___x_678_, 0, v___x_680_);
v___x_683_ = v___x_678_;
goto v_reusejp_682_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v___x_680_);
lean_ctor_set(v_reuseFailAlloc_684_, 1, v___x_681_);
v___x_683_ = v_reuseFailAlloc_684_;
goto v_reusejp_682_;
}
v_reusejp_682_:
{
return v___x_683_;
}
}
}
case 9:
{
lean_object* v_ty_686_; lean_object* v_x_687_; lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_695_; 
v_ty_686_ = lean_ctor_get(v_x_587_, 0);
v_x_687_ = lean_ctor_get(v_x_587_, 1);
v_isSharedCheck_695_ = !lean_is_exclusive(v_x_587_);
if (v_isSharedCheck_695_ == 0)
{
v___x_689_ = v_x_587_;
v_isShared_690_ = v_isSharedCheck_695_;
goto v_resetjp_688_;
}
else
{
lean_inc(v_x_687_);
lean_inc(v_ty_686_);
lean_dec(v_x_587_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_695_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
lean_object* v___x_691_; lean_object* v___x_693_; 
v___x_691_ = l_Lean_IR_NormalizeIds_normIndex(v_x_687_, v_x_588_);
lean_dec(v_x_687_);
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 1, v___x_691_);
v___x_693_ = v___x_689_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v_ty_686_);
lean_ctor_set(v_reuseFailAlloc_694_, 1, v___x_691_);
v___x_693_ = v_reuseFailAlloc_694_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
return v___x_693_;
}
}
}
case 10:
{
lean_object* v_x_696_; lean_object* v___x_698_; uint8_t v_isShared_699_; uint8_t v_isSharedCheck_704_; 
v_x_696_ = lean_ctor_get(v_x_587_, 0);
v_isSharedCheck_704_ = !lean_is_exclusive(v_x_587_);
if (v_isSharedCheck_704_ == 0)
{
v___x_698_ = v_x_587_;
v_isShared_699_ = v_isSharedCheck_704_;
goto v_resetjp_697_;
}
else
{
lean_inc(v_x_696_);
lean_dec(v_x_587_);
v___x_698_ = lean_box(0);
v_isShared_699_ = v_isSharedCheck_704_;
goto v_resetjp_697_;
}
v_resetjp_697_:
{
lean_object* v___x_700_; lean_object* v___x_702_; 
v___x_700_ = l_Lean_IR_NormalizeIds_normIndex(v_x_696_, v_x_588_);
lean_dec(v_x_696_);
if (v_isShared_699_ == 0)
{
lean_ctor_set(v___x_698_, 0, v___x_700_);
v___x_702_ = v___x_698_;
goto v_reusejp_701_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v___x_700_);
v___x_702_ = v_reuseFailAlloc_703_;
goto v_reusejp_701_;
}
v_reusejp_701_:
{
return v___x_702_;
}
}
}
case 11:
{
return v_x_587_;
}
case 12:
{
lean_object* v_x_705_; lean_object* v___x_707_; uint8_t v_isShared_708_; uint8_t v_isSharedCheck_713_; 
v_x_705_ = lean_ctor_get(v_x_587_, 0);
v_isSharedCheck_713_ = !lean_is_exclusive(v_x_587_);
if (v_isSharedCheck_713_ == 0)
{
v___x_707_ = v_x_587_;
v_isShared_708_ = v_isSharedCheck_713_;
goto v_resetjp_706_;
}
else
{
lean_inc(v_x_705_);
lean_dec(v_x_587_);
v___x_707_ = lean_box(0);
v_isShared_708_ = v_isSharedCheck_713_;
goto v_resetjp_706_;
}
v_resetjp_706_:
{
lean_object* v___x_709_; lean_object* v___x_711_; 
v___x_709_ = l_Lean_IR_NormalizeIds_normIndex(v_x_705_, v_x_588_);
lean_dec(v_x_705_);
if (v_isShared_708_ == 0)
{
lean_ctor_set(v___x_707_, 0, v___x_709_);
v___x_711_ = v___x_707_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_712_; 
v_reuseFailAlloc_712_ = lean_alloc_ctor(12, 1, 0);
lean_ctor_set(v_reuseFailAlloc_712_, 0, v___x_709_);
v___x_711_ = v_reuseFailAlloc_712_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
return v___x_711_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normExpr___boxed(lean_object* v_x_714_, lean_object* v_x_715_){
_start:
{
lean_object* v_res_716_; 
v_res_716_ = l_Lean_IR_NormalizeIds_normExpr(v_x_714_, v_x_715_);
lean_dec(v_x_715_);
return v_res_716_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_NormalizeIds_withVar___redArg___lam__0(lean_object* v_x_717_, lean_object* v_y_718_){
_start:
{
uint8_t v___x_719_; 
v___x_719_ = lean_nat_dec_lt(v_x_717_, v_y_718_);
if (v___x_719_ == 0)
{
uint8_t v___x_720_; 
v___x_720_ = lean_nat_dec_eq(v_x_717_, v_y_718_);
if (v___x_720_ == 0)
{
uint8_t v___x_721_; 
v___x_721_ = 2;
return v___x_721_;
}
else
{
uint8_t v___x_722_; 
v___x_722_ = 1;
return v___x_722_;
}
}
else
{
uint8_t v___x_723_; 
v___x_723_ = 0;
return v___x_723_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withVar___redArg___lam__0___boxed(lean_object* v_x_724_, lean_object* v_y_725_){
_start:
{
uint8_t v_res_726_; lean_object* v_r_727_; 
v_res_726_ = l_Lean_IR_NormalizeIds_withVar___redArg___lam__0(v_x_724_, v_y_725_);
lean_dec(v_y_725_);
lean_dec(v_x_724_);
v_r_727_ = lean_box(v_res_726_);
return v_r_727_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withVar___redArg(lean_object* v_x_729_, lean_object* v_k_730_, lean_object* v_m_731_, lean_object* v_a_732_){
_start:
{
lean_object* v___f_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; 
v___f_733_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withVar___redArg___closed__0));
v___x_734_ = lean_unsigned_to_nat(1u);
v___x_735_ = lean_nat_add(v_a_732_, v___x_734_);
lean_inc(v_m_731_);
lean_inc(v_a_732_);
v___x_736_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___f_733_, v_x_729_, v_a_732_, v_m_731_);
v___x_737_ = lean_apply_3(v_k_730_, v_a_732_, v___x_736_, v___x_735_);
return v___x_737_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withVar___redArg___boxed(lean_object* v_x_738_, lean_object* v_k_739_, lean_object* v_m_740_, lean_object* v_a_741_){
_start:
{
lean_object* v_res_742_; 
v_res_742_ = l_Lean_IR_NormalizeIds_withVar___redArg(v_x_738_, v_k_739_, v_m_740_, v_a_741_);
lean_dec(v_m_740_);
return v_res_742_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withVar(lean_object* v_00_u03b1_743_, lean_object* v_x_744_, lean_object* v_k_745_, lean_object* v_m_746_, lean_object* v_a_747_){
_start:
{
lean_object* v___f_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; 
v___f_748_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withVar___redArg___closed__0));
v___x_749_ = lean_unsigned_to_nat(1u);
v___x_750_ = lean_nat_add(v_a_747_, v___x_749_);
lean_inc(v_m_746_);
lean_inc(v_a_747_);
v___x_751_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___f_748_, v_x_744_, v_a_747_, v_m_746_);
v___x_752_ = lean_apply_3(v_k_745_, v_a_747_, v___x_751_, v___x_750_);
return v___x_752_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withVar___boxed(lean_object* v_00_u03b1_753_, lean_object* v_x_754_, lean_object* v_k_755_, lean_object* v_m_756_, lean_object* v_a_757_){
_start:
{
lean_object* v_res_758_; 
v_res_758_ = l_Lean_IR_NormalizeIds_withVar(v_00_u03b1_753_, v_x_754_, v_k_755_, v_m_756_, v_a_757_);
lean_dec(v_m_756_);
return v_res_758_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withJP___redArg(lean_object* v_x_759_, lean_object* v_k_760_, lean_object* v_m_761_, lean_object* v_a_762_){
_start:
{
lean_object* v___f_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; 
v___f_763_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withVar___redArg___closed__0));
v___x_764_ = lean_unsigned_to_nat(1u);
v___x_765_ = lean_nat_add(v_a_762_, v___x_764_);
lean_inc(v_m_761_);
lean_inc(v_a_762_);
v___x_766_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___f_763_, v_x_759_, v_a_762_, v_m_761_);
v___x_767_ = lean_apply_3(v_k_760_, v_a_762_, v___x_766_, v___x_765_);
return v___x_767_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withJP___redArg___boxed(lean_object* v_x_768_, lean_object* v_k_769_, lean_object* v_m_770_, lean_object* v_a_771_){
_start:
{
lean_object* v_res_772_; 
v_res_772_ = l_Lean_IR_NormalizeIds_withJP___redArg(v_x_768_, v_k_769_, v_m_770_, v_a_771_);
lean_dec(v_m_770_);
return v_res_772_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withJP(lean_object* v_00_u03b1_773_, lean_object* v_x_774_, lean_object* v_k_775_, lean_object* v_m_776_, lean_object* v_a_777_){
_start:
{
lean_object* v___f_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; 
v___f_778_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withVar___redArg___closed__0));
v___x_779_ = lean_unsigned_to_nat(1u);
v___x_780_ = lean_nat_add(v_a_777_, v___x_779_);
lean_inc(v_m_776_);
lean_inc(v_a_777_);
v___x_781_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___f_778_, v_x_774_, v_a_777_, v_m_776_);
v___x_782_ = lean_apply_3(v_k_775_, v_a_777_, v___x_781_, v___x_780_);
return v___x_782_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withJP___boxed(lean_object* v_00_u03b1_783_, lean_object* v_x_784_, lean_object* v_k_785_, lean_object* v_m_786_, lean_object* v_a_787_){
_start:
{
lean_object* v_res_788_; 
v_res_788_ = l_Lean_IR_NormalizeIds_withJP(v_00_u03b1_783_, v_x_784_, v_k_785_, v_m_786_, v_a_787_);
lean_dec(v_m_786_);
return v_res_788_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___lam__0(lean_object* v_fst_789_, lean_object* v_x_790_){
_start:
{
lean_object* v_x_791_; uint8_t v_borrow_792_; lean_object* v_ty_793_; lean_object* v___x_795_; uint8_t v_isShared_796_; uint8_t v_isSharedCheck_801_; 
v_x_791_ = lean_ctor_get(v_x_790_, 0);
v_borrow_792_ = lean_ctor_get_uint8(v_x_790_, sizeof(void*)*2);
v_ty_793_ = lean_ctor_get(v_x_790_, 1);
v_isSharedCheck_801_ = !lean_is_exclusive(v_x_790_);
if (v_isSharedCheck_801_ == 0)
{
v___x_795_ = v_x_790_;
v_isShared_796_ = v_isSharedCheck_801_;
goto v_resetjp_794_;
}
else
{
lean_inc(v_ty_793_);
lean_inc(v_x_791_);
lean_dec(v_x_790_);
v___x_795_ = lean_box(0);
v_isShared_796_ = v_isSharedCheck_801_;
goto v_resetjp_794_;
}
v_resetjp_794_:
{
lean_object* v___x_797_; lean_object* v___x_799_; 
v___x_797_ = l_Lean_IR_NormalizeIds_normIndex(v_x_791_, v_fst_789_);
lean_dec(v_x_791_);
if (v_isShared_796_ == 0)
{
lean_ctor_set(v___x_795_, 0, v___x_797_);
v___x_799_ = v___x_795_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_800_; 
v_reuseFailAlloc_800_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_800_, 0, v___x_797_);
lean_ctor_set(v_reuseFailAlloc_800_, 1, v_ty_793_);
lean_ctor_set_uint8(v_reuseFailAlloc_800_, sizeof(void*)*2, v_borrow_792_);
v___x_799_ = v_reuseFailAlloc_800_;
goto v_reusejp_798_;
}
v_reusejp_798_:
{
return v___x_799_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___lam__0___boxed(lean_object* v_fst_802_, lean_object* v_x_803_){
_start:
{
lean_object* v_res_804_; 
v_res_804_ = l_Lean_IR_NormalizeIds_withParams___redArg___lam__0(v_fst_802_, v_x_803_);
lean_dec(v_fst_802_);
return v_res_804_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___lam__2(lean_object* v___f_805_, lean_object* v_m_806_, lean_object* v_p_807_, lean_object* v___y_808_){
_start:
{
lean_object* v_x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; 
v_x_809_ = lean_ctor_get(v_p_807_, 0);
lean_inc(v_x_809_);
lean_dec_ref(v_p_807_);
v___x_810_ = lean_unsigned_to_nat(1u);
v___x_811_ = lean_nat_add(v___y_808_, v___x_810_);
v___x_812_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___f_805_, v_x_809_, v___y_808_, v_m_806_);
v___x_813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_813_, 0, v___x_812_);
lean_ctor_set(v___x_813_, 1, v___x_811_);
return v___x_813_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams___redArg(lean_object* v_ps_861_, lean_object* v_k_862_, lean_object* v_m_863_, lean_object* v_a_864_){
_start:
{
lean_object* v___x_865_; lean_object* v_fst_867_; lean_object* v_snd_868_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; uint8_t v___x_877_; 
v___x_865_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withParams___redArg___closed__9));
v___x_874_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withParams___redArg___closed__19));
v___x_875_ = lean_unsigned_to_nat(0u);
v___x_876_ = lean_array_get_size(v_ps_861_);
v___x_877_ = lean_nat_dec_lt(v___x_875_, v___x_876_);
if (v___x_877_ == 0)
{
lean_inc(v_m_863_);
v_fst_867_ = v_m_863_;
v_snd_868_ = v_a_864_;
goto v___jp_866_;
}
else
{
lean_object* v___f_878_; size_t v___x_879_; size_t v___x_880_; lean_object* v___x_284__overap_881_; lean_object* v___x_882_; lean_object* v_fst_883_; lean_object* v_snd_884_; 
v___f_878_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withParams___redArg___closed__20));
v___x_879_ = ((size_t)0ULL);
v___x_880_ = lean_usize_of_nat(v___x_876_);
lean_inc(v_m_863_);
lean_inc_ref(v_ps_861_);
v___x_284__overap_881_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_874_, v___f_878_, v_ps_861_, v___x_879_, v___x_880_, v_m_863_);
v___x_882_ = lean_apply_1(v___x_284__overap_881_, v_a_864_);
v_fst_883_ = lean_ctor_get(v___x_882_, 0);
lean_inc(v_fst_883_);
v_snd_884_ = lean_ctor_get(v___x_882_, 1);
lean_inc(v_snd_884_);
lean_dec_ref(v___x_882_);
v_fst_867_ = v_fst_883_;
v_snd_868_ = v_snd_884_;
goto v___jp_866_;
}
v___jp_866_:
{
lean_object* v___f_869_; size_t v_sz_870_; size_t v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; 
lean_inc(v_fst_867_);
v___f_869_ = lean_alloc_closure((void*)(l_Lean_IR_NormalizeIds_withParams___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_869_, 0, v_fst_867_);
v_sz_870_ = lean_array_size(v_ps_861_);
v___x_871_ = ((size_t)0ULL);
v___x_872_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_865_, v___f_869_, v_sz_870_, v___x_871_, v_ps_861_);
v___x_873_ = lean_apply_3(v_k_862_, v___x_872_, v_fst_867_, v_snd_868_);
return v___x_873_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___boxed(lean_object* v_ps_885_, lean_object* v_k_886_, lean_object* v_m_887_, lean_object* v_a_888_){
_start:
{
lean_object* v_res_889_; 
v_res_889_ = l_Lean_IR_NormalizeIds_withParams___redArg(v_ps_885_, v_k_886_, v_m_887_, v_a_888_);
lean_dec(v_m_887_);
return v_res_889_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams(lean_object* v_00_u03b1_890_, lean_object* v_ps_891_, lean_object* v_k_892_, lean_object* v_m_893_, lean_object* v_a_894_){
_start:
{
lean_object* v___x_895_; lean_object* v_fst_897_; lean_object* v_snd_898_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; uint8_t v___x_907_; 
v___x_895_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withParams___redArg___closed__9));
v___x_904_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withParams___redArg___closed__19));
v___x_905_ = lean_unsigned_to_nat(0u);
v___x_906_ = lean_array_get_size(v_ps_891_);
v___x_907_ = lean_nat_dec_lt(v___x_905_, v___x_906_);
if (v___x_907_ == 0)
{
lean_inc(v_m_893_);
v_fst_897_ = v_m_893_;
v_snd_898_ = v_a_894_;
goto v___jp_896_;
}
else
{
lean_object* v___f_908_; size_t v___x_909_; size_t v___x_910_; lean_object* v___x_402__overap_911_; lean_object* v___x_912_; lean_object* v_fst_913_; lean_object* v_snd_914_; 
v___f_908_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withParams___redArg___closed__20));
v___x_909_ = ((size_t)0ULL);
v___x_910_ = lean_usize_of_nat(v___x_906_);
lean_inc(v_m_893_);
lean_inc_ref(v_ps_891_);
v___x_402__overap_911_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_904_, v___f_908_, v_ps_891_, v___x_909_, v___x_910_, v_m_893_);
v___x_912_ = lean_apply_1(v___x_402__overap_911_, v_a_894_);
v_fst_913_ = lean_ctor_get(v___x_912_, 0);
lean_inc(v_fst_913_);
v_snd_914_ = lean_ctor_get(v___x_912_, 1);
lean_inc(v_snd_914_);
lean_dec_ref(v___x_912_);
v_fst_897_ = v_fst_913_;
v_snd_898_ = v_snd_914_;
goto v___jp_896_;
}
v___jp_896_:
{
lean_object* v___f_899_; size_t v_sz_900_; size_t v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; 
lean_inc(v_fst_897_);
v___f_899_ = lean_alloc_closure((void*)(l_Lean_IR_NormalizeIds_withParams___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_899_, 0, v_fst_897_);
v_sz_900_ = lean_array_size(v_ps_891_);
v___x_901_ = ((size_t)0ULL);
v___x_902_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_895_, v___f_899_, v_sz_900_, v___x_901_, v_ps_891_);
v___x_903_ = lean_apply_3(v_k_892_, v___x_902_, v_fst_897_, v_snd_898_);
return v___x_903_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams___boxed(lean_object* v_00_u03b1_915_, lean_object* v_ps_916_, lean_object* v_k_917_, lean_object* v_m_918_, lean_object* v_a_919_){
_start:
{
lean_object* v_res_920_; 
v_res_920_ = l_Lean_IR_NormalizeIds_withParams(v_00_u03b1_915_, v_ps_916_, v_k_917_, v_m_918_, v_a_919_);
lean_dec(v_m_918_);
return v_res_920_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_instMonadLiftMN___lam__0(lean_object* v_00_u03b1_921_, lean_object* v_x_922_, lean_object* v_m_923_, lean_object* v___y_924_){
_start:
{
lean_object* v___x_925_; lean_object* v___x_926_; 
v___x_925_ = lean_apply_1(v_x_922_, v_m_923_);
v___x_926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_926_, 0, v___x_925_);
lean_ctor_set(v___x_926_, 1, v___y_924_);
return v___x_926_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__0(lean_object* v_fst_929_, size_t v_sz_930_, size_t v_i_931_, lean_object* v_bs_932_){
_start:
{
uint8_t v___x_933_; 
v___x_933_ = lean_usize_dec_lt(v_i_931_, v_sz_930_);
if (v___x_933_ == 0)
{
return v_bs_932_;
}
else
{
lean_object* v_v_934_; lean_object* v_x_935_; uint8_t v_borrow_936_; lean_object* v_ty_937_; lean_object* v___x_939_; uint8_t v_isShared_940_; uint8_t v_isSharedCheck_951_; 
v_v_934_ = lean_array_uget(v_bs_932_, v_i_931_);
v_x_935_ = lean_ctor_get(v_v_934_, 0);
v_borrow_936_ = lean_ctor_get_uint8(v_v_934_, sizeof(void*)*2);
v_ty_937_ = lean_ctor_get(v_v_934_, 1);
v_isSharedCheck_951_ = !lean_is_exclusive(v_v_934_);
if (v_isSharedCheck_951_ == 0)
{
v___x_939_ = v_v_934_;
v_isShared_940_ = v_isSharedCheck_951_;
goto v_resetjp_938_;
}
else
{
lean_inc(v_ty_937_);
lean_inc(v_x_935_);
lean_dec(v_v_934_);
v___x_939_ = lean_box(0);
v_isShared_940_ = v_isSharedCheck_951_;
goto v_resetjp_938_;
}
v_resetjp_938_:
{
lean_object* v___x_941_; lean_object* v_bs_x27_942_; lean_object* v___x_943_; lean_object* v___x_945_; 
v___x_941_ = lean_unsigned_to_nat(0u);
v_bs_x27_942_ = lean_array_uset(v_bs_932_, v_i_931_, v___x_941_);
v___x_943_ = l_Lean_IR_NormalizeIds_normIndex(v_x_935_, v_fst_929_);
lean_dec(v_x_935_);
if (v_isShared_940_ == 0)
{
lean_ctor_set(v___x_939_, 0, v___x_943_);
v___x_945_ = v___x_939_;
goto v_reusejp_944_;
}
else
{
lean_object* v_reuseFailAlloc_950_; 
v_reuseFailAlloc_950_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_950_, 0, v___x_943_);
lean_ctor_set(v_reuseFailAlloc_950_, 1, v_ty_937_);
lean_ctor_set_uint8(v_reuseFailAlloc_950_, sizeof(void*)*2, v_borrow_936_);
v___x_945_ = v_reuseFailAlloc_950_;
goto v_reusejp_944_;
}
v_reusejp_944_:
{
size_t v___x_946_; size_t v___x_947_; lean_object* v___x_948_; 
v___x_946_ = ((size_t)1ULL);
v___x_947_ = lean_usize_add(v_i_931_, v___x_946_);
v___x_948_ = lean_array_uset(v_bs_x27_942_, v_i_931_, v___x_945_);
v_i_931_ = v___x_947_;
v_bs_932_ = v___x_948_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__0___boxed(lean_object* v_fst_952_, lean_object* v_sz_953_, lean_object* v_i_954_, lean_object* v_bs_955_){
_start:
{
size_t v_sz_boxed_956_; size_t v_i_boxed_957_; lean_object* v_res_958_; 
v_sz_boxed_956_ = lean_unbox_usize(v_sz_953_);
lean_dec(v_sz_953_);
v_i_boxed_957_ = lean_unbox_usize(v_i_954_);
lean_dec(v_i_954_);
v_res_958_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__0(v_fst_952_, v_sz_boxed_956_, v_i_boxed_957_, v_bs_955_);
lean_dec(v_fst_952_);
return v_res_958_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_NormalizeIds_normFnBody_spec__1(lean_object* v_as_959_, size_t v_i_960_, size_t v_stop_961_, lean_object* v_b_962_, lean_object* v___y_963_){
_start:
{
uint8_t v___x_964_; 
v___x_964_ = lean_usize_dec_eq(v_i_960_, v_stop_961_);
if (v___x_964_ == 0)
{
lean_object* v___x_965_; lean_object* v_x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; size_t v___x_970_; size_t v___x_971_; 
v___x_965_ = lean_array_uget_borrowed(v_as_959_, v_i_960_);
v_x_966_ = lean_ctor_get(v___x_965_, 0);
v___x_967_ = lean_unsigned_to_nat(1u);
v___x_968_ = lean_nat_add(v___y_963_, v___x_967_);
lean_inc(v_x_966_);
v___x_969_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_UniqueIds_checkId_spec__1___redArg(v_x_966_, v___y_963_, v_b_962_);
v___x_970_ = ((size_t)1ULL);
v___x_971_ = lean_usize_add(v_i_960_, v___x_970_);
v_i_960_ = v___x_971_;
v_b_962_ = v___x_969_;
v___y_963_ = v___x_968_;
goto _start;
}
else
{
lean_object* v___x_973_; 
v___x_973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_973_, 0, v_b_962_);
lean_ctor_set(v___x_973_, 1, v___y_963_);
return v___x_973_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_NormalizeIds_normFnBody_spec__1___boxed(lean_object* v_as_974_, lean_object* v_i_975_, lean_object* v_stop_976_, lean_object* v_b_977_, lean_object* v___y_978_){
_start:
{
size_t v_i_boxed_979_; size_t v_stop_boxed_980_; lean_object* v_res_981_; 
v_i_boxed_979_ = lean_unbox_usize(v_i_975_);
lean_dec(v_i_975_);
v_stop_boxed_980_ = lean_unbox_usize(v_stop_976_);
lean_dec(v_stop_976_);
v_res_981_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_NormalizeIds_normFnBody_spec__1(v_as_974_, v_i_boxed_979_, v_stop_boxed_980_, v_b_977_, v___y_978_);
lean_dec_ref(v_as_974_);
return v_res_981_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normFnBody(lean_object* v_x_982_, lean_object* v_a_983_, lean_object* v_a_984_){
_start:
{
switch(lean_obj_tag(v_x_982_))
{
case 0:
{
lean_object* v_x_985_; lean_object* v_ty_986_; lean_object* v_e_987_; lean_object* v_b_988_; lean_object* v___x_990_; uint8_t v_isShared_991_; uint8_t v_isSharedCheck_1009_; 
v_x_985_ = lean_ctor_get(v_x_982_, 0);
v_ty_986_ = lean_ctor_get(v_x_982_, 1);
v_e_987_ = lean_ctor_get(v_x_982_, 2);
v_b_988_ = lean_ctor_get(v_x_982_, 3);
v_isSharedCheck_1009_ = !lean_is_exclusive(v_x_982_);
if (v_isSharedCheck_1009_ == 0)
{
v___x_990_ = v_x_982_;
v_isShared_991_ = v_isSharedCheck_1009_;
goto v_resetjp_989_;
}
else
{
lean_inc(v_b_988_);
lean_inc(v_e_987_);
lean_inc(v_ty_986_);
lean_inc(v_x_985_);
lean_dec(v_x_982_);
v___x_990_ = lean_box(0);
v_isShared_991_ = v_isSharedCheck_1009_;
goto v_resetjp_989_;
}
v_resetjp_989_:
{
lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v_fst_996_; lean_object* v_snd_997_; lean_object* v___x_999_; uint8_t v_isShared_1000_; uint8_t v_isSharedCheck_1008_; 
v___x_992_ = lean_unsigned_to_nat(1u);
v___x_993_ = lean_nat_add(v_a_984_, v___x_992_);
lean_inc(v_a_983_);
lean_inc(v_a_984_);
v___x_994_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_UniqueIds_checkId_spec__1___redArg(v_x_985_, v_a_984_, v_a_983_);
v___x_995_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_988_, v___x_994_, v___x_993_);
lean_dec(v___x_994_);
v_fst_996_ = lean_ctor_get(v___x_995_, 0);
v_snd_997_ = lean_ctor_get(v___x_995_, 1);
v_isSharedCheck_1008_ = !lean_is_exclusive(v___x_995_);
if (v_isSharedCheck_1008_ == 0)
{
v___x_999_ = v___x_995_;
v_isShared_1000_ = v_isSharedCheck_1008_;
goto v_resetjp_998_;
}
else
{
lean_inc(v_snd_997_);
lean_inc(v_fst_996_);
lean_dec(v___x_995_);
v___x_999_ = lean_box(0);
v_isShared_1000_ = v_isSharedCheck_1008_;
goto v_resetjp_998_;
}
v_resetjp_998_:
{
lean_object* v___x_1001_; lean_object* v___x_1003_; 
v___x_1001_ = l_Lean_IR_NormalizeIds_normExpr(v_e_987_, v_a_983_);
if (v_isShared_991_ == 0)
{
lean_ctor_set(v___x_990_, 3, v_fst_996_);
lean_ctor_set(v___x_990_, 2, v___x_1001_);
lean_ctor_set(v___x_990_, 0, v_a_984_);
v___x_1003_ = v___x_990_;
goto v_reusejp_1002_;
}
else
{
lean_object* v_reuseFailAlloc_1007_; 
v_reuseFailAlloc_1007_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1007_, 0, v_a_984_);
lean_ctor_set(v_reuseFailAlloc_1007_, 1, v_ty_986_);
lean_ctor_set(v_reuseFailAlloc_1007_, 2, v___x_1001_);
lean_ctor_set(v_reuseFailAlloc_1007_, 3, v_fst_996_);
v___x_1003_ = v_reuseFailAlloc_1007_;
goto v_reusejp_1002_;
}
v_reusejp_1002_:
{
lean_object* v___x_1005_; 
if (v_isShared_1000_ == 0)
{
lean_ctor_set(v___x_999_, 0, v___x_1003_);
v___x_1005_ = v___x_999_;
goto v_reusejp_1004_;
}
else
{
lean_object* v_reuseFailAlloc_1006_; 
v_reuseFailAlloc_1006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1006_, 0, v___x_1003_);
lean_ctor_set(v_reuseFailAlloc_1006_, 1, v_snd_997_);
v___x_1005_ = v_reuseFailAlloc_1006_;
goto v_reusejp_1004_;
}
v_reusejp_1004_:
{
return v___x_1005_;
}
}
}
}
}
case 1:
{
lean_object* v_j_1010_; lean_object* v_xs_1011_; lean_object* v_v_1012_; lean_object* v_b_1013_; lean_object* v___x_1015_; uint8_t v_isShared_1016_; uint8_t v_isSharedCheck_1050_; 
v_j_1010_ = lean_ctor_get(v_x_982_, 0);
v_xs_1011_ = lean_ctor_get(v_x_982_, 1);
v_v_1012_ = lean_ctor_get(v_x_982_, 2);
v_b_1013_ = lean_ctor_get(v_x_982_, 3);
v_isSharedCheck_1050_ = !lean_is_exclusive(v_x_982_);
if (v_isSharedCheck_1050_ == 0)
{
v___x_1015_ = v_x_982_;
v_isShared_1016_ = v_isSharedCheck_1050_;
goto v_resetjp_1014_;
}
else
{
lean_inc(v_b_1013_);
lean_inc(v_v_1012_);
lean_inc(v_xs_1011_);
lean_inc(v_j_1010_);
lean_dec(v_x_982_);
v___x_1015_ = lean_box(0);
v_isShared_1016_ = v_isSharedCheck_1050_;
goto v_resetjp_1014_;
}
v_resetjp_1014_:
{
lean_object* v_fst_1018_; lean_object* v_snd_1019_; lean_object* v___x_1042_; lean_object* v___x_1043_; uint8_t v___x_1044_; 
v___x_1042_ = lean_unsigned_to_nat(0u);
v___x_1043_ = lean_array_get_size(v_xs_1011_);
v___x_1044_ = lean_nat_dec_lt(v___x_1042_, v___x_1043_);
if (v___x_1044_ == 0)
{
lean_inc(v_a_983_);
v_fst_1018_ = v_a_983_;
v_snd_1019_ = v_a_984_;
goto v___jp_1017_;
}
else
{
size_t v___x_1045_; size_t v___x_1046_; lean_object* v___x_1047_; lean_object* v_fst_1048_; lean_object* v_snd_1049_; 
v___x_1045_ = ((size_t)0ULL);
v___x_1046_ = lean_usize_of_nat(v___x_1043_);
lean_inc(v_a_983_);
v___x_1047_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_NormalizeIds_normFnBody_spec__1(v_xs_1011_, v___x_1045_, v___x_1046_, v_a_983_, v_a_984_);
v_fst_1048_ = lean_ctor_get(v___x_1047_, 0);
lean_inc(v_fst_1048_);
v_snd_1049_ = lean_ctor_get(v___x_1047_, 1);
lean_inc(v_snd_1049_);
lean_dec_ref(v___x_1047_);
v_fst_1018_ = v_fst_1048_;
v_snd_1019_ = v_snd_1049_;
goto v___jp_1017_;
}
v___jp_1017_:
{
lean_object* v___x_1020_; lean_object* v_fst_1021_; lean_object* v_snd_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v_fst_1027_; lean_object* v_snd_1028_; lean_object* v___x_1030_; uint8_t v_isShared_1031_; uint8_t v_isSharedCheck_1041_; 
v___x_1020_ = l_Lean_IR_NormalizeIds_normFnBody(v_v_1012_, v_fst_1018_, v_snd_1019_);
v_fst_1021_ = lean_ctor_get(v___x_1020_, 0);
lean_inc(v_fst_1021_);
v_snd_1022_ = lean_ctor_get(v___x_1020_, 1);
lean_inc_n(v_snd_1022_, 2);
lean_dec_ref(v___x_1020_);
v___x_1023_ = lean_unsigned_to_nat(1u);
v___x_1024_ = lean_nat_add(v_snd_1022_, v___x_1023_);
lean_inc(v_a_983_);
v___x_1025_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_UniqueIds_checkId_spec__1___redArg(v_j_1010_, v_snd_1022_, v_a_983_);
v___x_1026_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1013_, v___x_1025_, v___x_1024_);
lean_dec(v___x_1025_);
v_fst_1027_ = lean_ctor_get(v___x_1026_, 0);
v_snd_1028_ = lean_ctor_get(v___x_1026_, 1);
v_isSharedCheck_1041_ = !lean_is_exclusive(v___x_1026_);
if (v_isSharedCheck_1041_ == 0)
{
v___x_1030_ = v___x_1026_;
v_isShared_1031_ = v_isSharedCheck_1041_;
goto v_resetjp_1029_;
}
else
{
lean_inc(v_snd_1028_);
lean_inc(v_fst_1027_);
lean_dec(v___x_1026_);
v___x_1030_ = lean_box(0);
v_isShared_1031_ = v_isSharedCheck_1041_;
goto v_resetjp_1029_;
}
v_resetjp_1029_:
{
size_t v_sz_1032_; size_t v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1036_; 
v_sz_1032_ = lean_array_size(v_xs_1011_);
v___x_1033_ = ((size_t)0ULL);
v___x_1034_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__0(v_fst_1018_, v_sz_1032_, v___x_1033_, v_xs_1011_);
lean_dec(v_fst_1018_);
if (v_isShared_1016_ == 0)
{
lean_ctor_set(v___x_1015_, 3, v_fst_1027_);
lean_ctor_set(v___x_1015_, 2, v_fst_1021_);
lean_ctor_set(v___x_1015_, 1, v___x_1034_);
lean_ctor_set(v___x_1015_, 0, v_snd_1022_);
v___x_1036_ = v___x_1015_;
goto v_reusejp_1035_;
}
else
{
lean_object* v_reuseFailAlloc_1040_; 
v_reuseFailAlloc_1040_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1040_, 0, v_snd_1022_);
lean_ctor_set(v_reuseFailAlloc_1040_, 1, v___x_1034_);
lean_ctor_set(v_reuseFailAlloc_1040_, 2, v_fst_1021_);
lean_ctor_set(v_reuseFailAlloc_1040_, 3, v_fst_1027_);
v___x_1036_ = v_reuseFailAlloc_1040_;
goto v_reusejp_1035_;
}
v_reusejp_1035_:
{
lean_object* v___x_1038_; 
if (v_isShared_1031_ == 0)
{
lean_ctor_set(v___x_1030_, 0, v___x_1036_);
v___x_1038_ = v___x_1030_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v___x_1036_);
lean_ctor_set(v_reuseFailAlloc_1039_, 1, v_snd_1028_);
v___x_1038_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
return v___x_1038_;
}
}
}
}
}
}
case 2:
{
lean_object* v_x_1051_; lean_object* v_i_1052_; lean_object* v_y_1053_; lean_object* v_b_1054_; lean_object* v___x_1056_; uint8_t v_isShared_1057_; uint8_t v_isSharedCheck_1073_; 
v_x_1051_ = lean_ctor_get(v_x_982_, 0);
v_i_1052_ = lean_ctor_get(v_x_982_, 1);
v_y_1053_ = lean_ctor_get(v_x_982_, 2);
v_b_1054_ = lean_ctor_get(v_x_982_, 3);
v_isSharedCheck_1073_ = !lean_is_exclusive(v_x_982_);
if (v_isSharedCheck_1073_ == 0)
{
v___x_1056_ = v_x_982_;
v_isShared_1057_ = v_isSharedCheck_1073_;
goto v_resetjp_1055_;
}
else
{
lean_inc(v_b_1054_);
lean_inc(v_y_1053_);
lean_inc(v_i_1052_);
lean_inc(v_x_1051_);
lean_dec(v_x_982_);
v___x_1056_ = lean_box(0);
v_isShared_1057_ = v_isSharedCheck_1073_;
goto v_resetjp_1055_;
}
v_resetjp_1055_:
{
lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v_fst_1061_; lean_object* v_snd_1062_; lean_object* v___x_1064_; uint8_t v_isShared_1065_; uint8_t v_isSharedCheck_1072_; 
v___x_1058_ = l_Lean_IR_NormalizeIds_normIndex(v_x_1051_, v_a_983_);
lean_dec(v_x_1051_);
v___x_1059_ = l_Lean_IR_NormalizeIds_normArg(v_y_1053_, v_a_983_);
v___x_1060_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1054_, v_a_983_, v_a_984_);
v_fst_1061_ = lean_ctor_get(v___x_1060_, 0);
v_snd_1062_ = lean_ctor_get(v___x_1060_, 1);
v_isSharedCheck_1072_ = !lean_is_exclusive(v___x_1060_);
if (v_isSharedCheck_1072_ == 0)
{
v___x_1064_ = v___x_1060_;
v_isShared_1065_ = v_isSharedCheck_1072_;
goto v_resetjp_1063_;
}
else
{
lean_inc(v_snd_1062_);
lean_inc(v_fst_1061_);
lean_dec(v___x_1060_);
v___x_1064_ = lean_box(0);
v_isShared_1065_ = v_isSharedCheck_1072_;
goto v_resetjp_1063_;
}
v_resetjp_1063_:
{
lean_object* v___x_1067_; 
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 3, v_fst_1061_);
lean_ctor_set(v___x_1056_, 2, v___x_1059_);
lean_ctor_set(v___x_1056_, 0, v___x_1058_);
v___x_1067_ = v___x_1056_;
goto v_reusejp_1066_;
}
else
{
lean_object* v_reuseFailAlloc_1071_; 
v_reuseFailAlloc_1071_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1071_, 0, v___x_1058_);
lean_ctor_set(v_reuseFailAlloc_1071_, 1, v_i_1052_);
lean_ctor_set(v_reuseFailAlloc_1071_, 2, v___x_1059_);
lean_ctor_set(v_reuseFailAlloc_1071_, 3, v_fst_1061_);
v___x_1067_ = v_reuseFailAlloc_1071_;
goto v_reusejp_1066_;
}
v_reusejp_1066_:
{
lean_object* v___x_1069_; 
if (v_isShared_1065_ == 0)
{
lean_ctor_set(v___x_1064_, 0, v___x_1067_);
v___x_1069_ = v___x_1064_;
goto v_reusejp_1068_;
}
else
{
lean_object* v_reuseFailAlloc_1070_; 
v_reuseFailAlloc_1070_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1070_, 0, v___x_1067_);
lean_ctor_set(v_reuseFailAlloc_1070_, 1, v_snd_1062_);
v___x_1069_ = v_reuseFailAlloc_1070_;
goto v_reusejp_1068_;
}
v_reusejp_1068_:
{
return v___x_1069_;
}
}
}
}
}
case 3:
{
lean_object* v_x_1074_; lean_object* v_cidx_1075_; lean_object* v_b_1076_; lean_object* v___x_1078_; uint8_t v_isShared_1079_; uint8_t v_isSharedCheck_1094_; 
v_x_1074_ = lean_ctor_get(v_x_982_, 0);
v_cidx_1075_ = lean_ctor_get(v_x_982_, 1);
v_b_1076_ = lean_ctor_get(v_x_982_, 2);
v_isSharedCheck_1094_ = !lean_is_exclusive(v_x_982_);
if (v_isSharedCheck_1094_ == 0)
{
v___x_1078_ = v_x_982_;
v_isShared_1079_ = v_isSharedCheck_1094_;
goto v_resetjp_1077_;
}
else
{
lean_inc(v_b_1076_);
lean_inc(v_cidx_1075_);
lean_inc(v_x_1074_);
lean_dec(v_x_982_);
v___x_1078_ = lean_box(0);
v_isShared_1079_ = v_isSharedCheck_1094_;
goto v_resetjp_1077_;
}
v_resetjp_1077_:
{
lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v_fst_1082_; lean_object* v_snd_1083_; lean_object* v___x_1085_; uint8_t v_isShared_1086_; uint8_t v_isSharedCheck_1093_; 
v___x_1080_ = l_Lean_IR_NormalizeIds_normIndex(v_x_1074_, v_a_983_);
lean_dec(v_x_1074_);
v___x_1081_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1076_, v_a_983_, v_a_984_);
v_fst_1082_ = lean_ctor_get(v___x_1081_, 0);
v_snd_1083_ = lean_ctor_get(v___x_1081_, 1);
v_isSharedCheck_1093_ = !lean_is_exclusive(v___x_1081_);
if (v_isSharedCheck_1093_ == 0)
{
v___x_1085_ = v___x_1081_;
v_isShared_1086_ = v_isSharedCheck_1093_;
goto v_resetjp_1084_;
}
else
{
lean_inc(v_snd_1083_);
lean_inc(v_fst_1082_);
lean_dec(v___x_1081_);
v___x_1085_ = lean_box(0);
v_isShared_1086_ = v_isSharedCheck_1093_;
goto v_resetjp_1084_;
}
v_resetjp_1084_:
{
lean_object* v___x_1088_; 
if (v_isShared_1079_ == 0)
{
lean_ctor_set(v___x_1078_, 2, v_fst_1082_);
lean_ctor_set(v___x_1078_, 0, v___x_1080_);
v___x_1088_ = v___x_1078_;
goto v_reusejp_1087_;
}
else
{
lean_object* v_reuseFailAlloc_1092_; 
v_reuseFailAlloc_1092_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1092_, 0, v___x_1080_);
lean_ctor_set(v_reuseFailAlloc_1092_, 1, v_cidx_1075_);
lean_ctor_set(v_reuseFailAlloc_1092_, 2, v_fst_1082_);
v___x_1088_ = v_reuseFailAlloc_1092_;
goto v_reusejp_1087_;
}
v_reusejp_1087_:
{
lean_object* v___x_1090_; 
if (v_isShared_1086_ == 0)
{
lean_ctor_set(v___x_1085_, 0, v___x_1088_);
v___x_1090_ = v___x_1085_;
goto v_reusejp_1089_;
}
else
{
lean_object* v_reuseFailAlloc_1091_; 
v_reuseFailAlloc_1091_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1091_, 0, v___x_1088_);
lean_ctor_set(v_reuseFailAlloc_1091_, 1, v_snd_1083_);
v___x_1090_ = v_reuseFailAlloc_1091_;
goto v_reusejp_1089_;
}
v_reusejp_1089_:
{
return v___x_1090_;
}
}
}
}
}
case 4:
{
lean_object* v_x_1095_; lean_object* v_i_1096_; lean_object* v_y_1097_; lean_object* v_b_1098_; lean_object* v___x_1100_; uint8_t v_isShared_1101_; uint8_t v_isSharedCheck_1117_; 
v_x_1095_ = lean_ctor_get(v_x_982_, 0);
v_i_1096_ = lean_ctor_get(v_x_982_, 1);
v_y_1097_ = lean_ctor_get(v_x_982_, 2);
v_b_1098_ = lean_ctor_get(v_x_982_, 3);
v_isSharedCheck_1117_ = !lean_is_exclusive(v_x_982_);
if (v_isSharedCheck_1117_ == 0)
{
v___x_1100_ = v_x_982_;
v_isShared_1101_ = v_isSharedCheck_1117_;
goto v_resetjp_1099_;
}
else
{
lean_inc(v_b_1098_);
lean_inc(v_y_1097_);
lean_inc(v_i_1096_);
lean_inc(v_x_1095_);
lean_dec(v_x_982_);
v___x_1100_ = lean_box(0);
v_isShared_1101_ = v_isSharedCheck_1117_;
goto v_resetjp_1099_;
}
v_resetjp_1099_:
{
lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v_fst_1105_; lean_object* v_snd_1106_; lean_object* v___x_1108_; uint8_t v_isShared_1109_; uint8_t v_isSharedCheck_1116_; 
v___x_1102_ = l_Lean_IR_NormalizeIds_normIndex(v_x_1095_, v_a_983_);
lean_dec(v_x_1095_);
v___x_1103_ = l_Lean_IR_NormalizeIds_normIndex(v_y_1097_, v_a_983_);
lean_dec(v_y_1097_);
v___x_1104_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1098_, v_a_983_, v_a_984_);
v_fst_1105_ = lean_ctor_get(v___x_1104_, 0);
v_snd_1106_ = lean_ctor_get(v___x_1104_, 1);
v_isSharedCheck_1116_ = !lean_is_exclusive(v___x_1104_);
if (v_isSharedCheck_1116_ == 0)
{
v___x_1108_ = v___x_1104_;
v_isShared_1109_ = v_isSharedCheck_1116_;
goto v_resetjp_1107_;
}
else
{
lean_inc(v_snd_1106_);
lean_inc(v_fst_1105_);
lean_dec(v___x_1104_);
v___x_1108_ = lean_box(0);
v_isShared_1109_ = v_isSharedCheck_1116_;
goto v_resetjp_1107_;
}
v_resetjp_1107_:
{
lean_object* v___x_1111_; 
if (v_isShared_1101_ == 0)
{
lean_ctor_set(v___x_1100_, 3, v_fst_1105_);
lean_ctor_set(v___x_1100_, 2, v___x_1103_);
lean_ctor_set(v___x_1100_, 0, v___x_1102_);
v___x_1111_ = v___x_1100_;
goto v_reusejp_1110_;
}
else
{
lean_object* v_reuseFailAlloc_1115_; 
v_reuseFailAlloc_1115_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1115_, 0, v___x_1102_);
lean_ctor_set(v_reuseFailAlloc_1115_, 1, v_i_1096_);
lean_ctor_set(v_reuseFailAlloc_1115_, 2, v___x_1103_);
lean_ctor_set(v_reuseFailAlloc_1115_, 3, v_fst_1105_);
v___x_1111_ = v_reuseFailAlloc_1115_;
goto v_reusejp_1110_;
}
v_reusejp_1110_:
{
lean_object* v___x_1113_; 
if (v_isShared_1109_ == 0)
{
lean_ctor_set(v___x_1108_, 0, v___x_1111_);
v___x_1113_ = v___x_1108_;
goto v_reusejp_1112_;
}
else
{
lean_object* v_reuseFailAlloc_1114_; 
v_reuseFailAlloc_1114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1114_, 0, v___x_1111_);
lean_ctor_set(v_reuseFailAlloc_1114_, 1, v_snd_1106_);
v___x_1113_ = v_reuseFailAlloc_1114_;
goto v_reusejp_1112_;
}
v_reusejp_1112_:
{
return v___x_1113_;
}
}
}
}
}
case 5:
{
lean_object* v_x_1118_; lean_object* v_i_1119_; lean_object* v_offset_1120_; lean_object* v_y_1121_; lean_object* v_ty_1122_; lean_object* v_b_1123_; lean_object* v___x_1125_; uint8_t v_isShared_1126_; uint8_t v_isSharedCheck_1142_; 
v_x_1118_ = lean_ctor_get(v_x_982_, 0);
v_i_1119_ = lean_ctor_get(v_x_982_, 1);
v_offset_1120_ = lean_ctor_get(v_x_982_, 2);
v_y_1121_ = lean_ctor_get(v_x_982_, 3);
v_ty_1122_ = lean_ctor_get(v_x_982_, 4);
v_b_1123_ = lean_ctor_get(v_x_982_, 5);
v_isSharedCheck_1142_ = !lean_is_exclusive(v_x_982_);
if (v_isSharedCheck_1142_ == 0)
{
v___x_1125_ = v_x_982_;
v_isShared_1126_ = v_isSharedCheck_1142_;
goto v_resetjp_1124_;
}
else
{
lean_inc(v_b_1123_);
lean_inc(v_ty_1122_);
lean_inc(v_y_1121_);
lean_inc(v_offset_1120_);
lean_inc(v_i_1119_);
lean_inc(v_x_1118_);
lean_dec(v_x_982_);
v___x_1125_ = lean_box(0);
v_isShared_1126_ = v_isSharedCheck_1142_;
goto v_resetjp_1124_;
}
v_resetjp_1124_:
{
lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v_fst_1130_; lean_object* v_snd_1131_; lean_object* v___x_1133_; uint8_t v_isShared_1134_; uint8_t v_isSharedCheck_1141_; 
v___x_1127_ = l_Lean_IR_NormalizeIds_normIndex(v_x_1118_, v_a_983_);
lean_dec(v_x_1118_);
v___x_1128_ = l_Lean_IR_NormalizeIds_normIndex(v_y_1121_, v_a_983_);
lean_dec(v_y_1121_);
v___x_1129_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1123_, v_a_983_, v_a_984_);
v_fst_1130_ = lean_ctor_get(v___x_1129_, 0);
v_snd_1131_ = lean_ctor_get(v___x_1129_, 1);
v_isSharedCheck_1141_ = !lean_is_exclusive(v___x_1129_);
if (v_isSharedCheck_1141_ == 0)
{
v___x_1133_ = v___x_1129_;
v_isShared_1134_ = v_isSharedCheck_1141_;
goto v_resetjp_1132_;
}
else
{
lean_inc(v_snd_1131_);
lean_inc(v_fst_1130_);
lean_dec(v___x_1129_);
v___x_1133_ = lean_box(0);
v_isShared_1134_ = v_isSharedCheck_1141_;
goto v_resetjp_1132_;
}
v_resetjp_1132_:
{
lean_object* v___x_1136_; 
if (v_isShared_1126_ == 0)
{
lean_ctor_set(v___x_1125_, 5, v_fst_1130_);
lean_ctor_set(v___x_1125_, 3, v___x_1128_);
lean_ctor_set(v___x_1125_, 0, v___x_1127_);
v___x_1136_ = v___x_1125_;
goto v_reusejp_1135_;
}
else
{
lean_object* v_reuseFailAlloc_1140_; 
v_reuseFailAlloc_1140_ = lean_alloc_ctor(5, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1140_, 0, v___x_1127_);
lean_ctor_set(v_reuseFailAlloc_1140_, 1, v_i_1119_);
lean_ctor_set(v_reuseFailAlloc_1140_, 2, v_offset_1120_);
lean_ctor_set(v_reuseFailAlloc_1140_, 3, v___x_1128_);
lean_ctor_set(v_reuseFailAlloc_1140_, 4, v_ty_1122_);
lean_ctor_set(v_reuseFailAlloc_1140_, 5, v_fst_1130_);
v___x_1136_ = v_reuseFailAlloc_1140_;
goto v_reusejp_1135_;
}
v_reusejp_1135_:
{
lean_object* v___x_1138_; 
if (v_isShared_1134_ == 0)
{
lean_ctor_set(v___x_1133_, 0, v___x_1136_);
v___x_1138_ = v___x_1133_;
goto v_reusejp_1137_;
}
else
{
lean_object* v_reuseFailAlloc_1139_; 
v_reuseFailAlloc_1139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1139_, 0, v___x_1136_);
lean_ctor_set(v_reuseFailAlloc_1139_, 1, v_snd_1131_);
v___x_1138_ = v_reuseFailAlloc_1139_;
goto v_reusejp_1137_;
}
v_reusejp_1137_:
{
return v___x_1138_;
}
}
}
}
}
case 6:
{
lean_object* v_x_1143_; lean_object* v_n_1144_; uint8_t v_c_1145_; uint8_t v_persistent_1146_; lean_object* v_b_1147_; lean_object* v___x_1149_; uint8_t v_isShared_1150_; uint8_t v_isSharedCheck_1165_; 
v_x_1143_ = lean_ctor_get(v_x_982_, 0);
v_n_1144_ = lean_ctor_get(v_x_982_, 1);
v_c_1145_ = lean_ctor_get_uint8(v_x_982_, sizeof(void*)*3);
v_persistent_1146_ = lean_ctor_get_uint8(v_x_982_, sizeof(void*)*3 + 1);
v_b_1147_ = lean_ctor_get(v_x_982_, 2);
v_isSharedCheck_1165_ = !lean_is_exclusive(v_x_982_);
if (v_isSharedCheck_1165_ == 0)
{
v___x_1149_ = v_x_982_;
v_isShared_1150_ = v_isSharedCheck_1165_;
goto v_resetjp_1148_;
}
else
{
lean_inc(v_b_1147_);
lean_inc(v_n_1144_);
lean_inc(v_x_1143_);
lean_dec(v_x_982_);
v___x_1149_ = lean_box(0);
v_isShared_1150_ = v_isSharedCheck_1165_;
goto v_resetjp_1148_;
}
v_resetjp_1148_:
{
lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v_fst_1153_; lean_object* v_snd_1154_; lean_object* v___x_1156_; uint8_t v_isShared_1157_; uint8_t v_isSharedCheck_1164_; 
v___x_1151_ = l_Lean_IR_NormalizeIds_normIndex(v_x_1143_, v_a_983_);
lean_dec(v_x_1143_);
v___x_1152_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1147_, v_a_983_, v_a_984_);
v_fst_1153_ = lean_ctor_get(v___x_1152_, 0);
v_snd_1154_ = lean_ctor_get(v___x_1152_, 1);
v_isSharedCheck_1164_ = !lean_is_exclusive(v___x_1152_);
if (v_isSharedCheck_1164_ == 0)
{
v___x_1156_ = v___x_1152_;
v_isShared_1157_ = v_isSharedCheck_1164_;
goto v_resetjp_1155_;
}
else
{
lean_inc(v_snd_1154_);
lean_inc(v_fst_1153_);
lean_dec(v___x_1152_);
v___x_1156_ = lean_box(0);
v_isShared_1157_ = v_isSharedCheck_1164_;
goto v_resetjp_1155_;
}
v_resetjp_1155_:
{
lean_object* v___x_1159_; 
if (v_isShared_1150_ == 0)
{
lean_ctor_set(v___x_1149_, 2, v_fst_1153_);
lean_ctor_set(v___x_1149_, 0, v___x_1151_);
v___x_1159_ = v___x_1149_;
goto v_reusejp_1158_;
}
else
{
lean_object* v_reuseFailAlloc_1163_; 
v_reuseFailAlloc_1163_ = lean_alloc_ctor(6, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1163_, 0, v___x_1151_);
lean_ctor_set(v_reuseFailAlloc_1163_, 1, v_n_1144_);
lean_ctor_set(v_reuseFailAlloc_1163_, 2, v_fst_1153_);
lean_ctor_set_uint8(v_reuseFailAlloc_1163_, sizeof(void*)*3, v_c_1145_);
lean_ctor_set_uint8(v_reuseFailAlloc_1163_, sizeof(void*)*3 + 1, v_persistent_1146_);
v___x_1159_ = v_reuseFailAlloc_1163_;
goto v_reusejp_1158_;
}
v_reusejp_1158_:
{
lean_object* v___x_1161_; 
if (v_isShared_1157_ == 0)
{
lean_ctor_set(v___x_1156_, 0, v___x_1159_);
v___x_1161_ = v___x_1156_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1162_; 
v_reuseFailAlloc_1162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1162_, 0, v___x_1159_);
lean_ctor_set(v_reuseFailAlloc_1162_, 1, v_snd_1154_);
v___x_1161_ = v_reuseFailAlloc_1162_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
return v___x_1161_;
}
}
}
}
}
case 7:
{
lean_object* v_x_1166_; lean_object* v_n_1167_; uint8_t v_c_1168_; uint8_t v_persistent_1169_; lean_object* v_b_1170_; lean_object* v___x_1172_; uint8_t v_isShared_1173_; uint8_t v_isSharedCheck_1188_; 
v_x_1166_ = lean_ctor_get(v_x_982_, 0);
v_n_1167_ = lean_ctor_get(v_x_982_, 1);
v_c_1168_ = lean_ctor_get_uint8(v_x_982_, sizeof(void*)*3);
v_persistent_1169_ = lean_ctor_get_uint8(v_x_982_, sizeof(void*)*3 + 1);
v_b_1170_ = lean_ctor_get(v_x_982_, 2);
v_isSharedCheck_1188_ = !lean_is_exclusive(v_x_982_);
if (v_isSharedCheck_1188_ == 0)
{
v___x_1172_ = v_x_982_;
v_isShared_1173_ = v_isSharedCheck_1188_;
goto v_resetjp_1171_;
}
else
{
lean_inc(v_b_1170_);
lean_inc(v_n_1167_);
lean_inc(v_x_1166_);
lean_dec(v_x_982_);
v___x_1172_ = lean_box(0);
v_isShared_1173_ = v_isSharedCheck_1188_;
goto v_resetjp_1171_;
}
v_resetjp_1171_:
{
lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v_fst_1176_; lean_object* v_snd_1177_; lean_object* v___x_1179_; uint8_t v_isShared_1180_; uint8_t v_isSharedCheck_1187_; 
v___x_1174_ = l_Lean_IR_NormalizeIds_normIndex(v_x_1166_, v_a_983_);
lean_dec(v_x_1166_);
v___x_1175_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1170_, v_a_983_, v_a_984_);
v_fst_1176_ = lean_ctor_get(v___x_1175_, 0);
v_snd_1177_ = lean_ctor_get(v___x_1175_, 1);
v_isSharedCheck_1187_ = !lean_is_exclusive(v___x_1175_);
if (v_isSharedCheck_1187_ == 0)
{
v___x_1179_ = v___x_1175_;
v_isShared_1180_ = v_isSharedCheck_1187_;
goto v_resetjp_1178_;
}
else
{
lean_inc(v_snd_1177_);
lean_inc(v_fst_1176_);
lean_dec(v___x_1175_);
v___x_1179_ = lean_box(0);
v_isShared_1180_ = v_isSharedCheck_1187_;
goto v_resetjp_1178_;
}
v_resetjp_1178_:
{
lean_object* v___x_1182_; 
if (v_isShared_1173_ == 0)
{
lean_ctor_set(v___x_1172_, 2, v_fst_1176_);
lean_ctor_set(v___x_1172_, 0, v___x_1174_);
v___x_1182_ = v___x_1172_;
goto v_reusejp_1181_;
}
else
{
lean_object* v_reuseFailAlloc_1186_; 
v_reuseFailAlloc_1186_ = lean_alloc_ctor(7, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1186_, 0, v___x_1174_);
lean_ctor_set(v_reuseFailAlloc_1186_, 1, v_n_1167_);
lean_ctor_set(v_reuseFailAlloc_1186_, 2, v_fst_1176_);
lean_ctor_set_uint8(v_reuseFailAlloc_1186_, sizeof(void*)*3, v_c_1168_);
lean_ctor_set_uint8(v_reuseFailAlloc_1186_, sizeof(void*)*3 + 1, v_persistent_1169_);
v___x_1182_ = v_reuseFailAlloc_1186_;
goto v_reusejp_1181_;
}
v_reusejp_1181_:
{
lean_object* v___x_1184_; 
if (v_isShared_1180_ == 0)
{
lean_ctor_set(v___x_1179_, 0, v___x_1182_);
v___x_1184_ = v___x_1179_;
goto v_reusejp_1183_;
}
else
{
lean_object* v_reuseFailAlloc_1185_; 
v_reuseFailAlloc_1185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1185_, 0, v___x_1182_);
lean_ctor_set(v_reuseFailAlloc_1185_, 1, v_snd_1177_);
v___x_1184_ = v_reuseFailAlloc_1185_;
goto v_reusejp_1183_;
}
v_reusejp_1183_:
{
return v___x_1184_;
}
}
}
}
}
case 8:
{
lean_object* v_x_1189_; lean_object* v_b_1190_; lean_object* v___x_1192_; uint8_t v_isShared_1193_; uint8_t v_isSharedCheck_1208_; 
v_x_1189_ = lean_ctor_get(v_x_982_, 0);
v_b_1190_ = lean_ctor_get(v_x_982_, 1);
v_isSharedCheck_1208_ = !lean_is_exclusive(v_x_982_);
if (v_isSharedCheck_1208_ == 0)
{
v___x_1192_ = v_x_982_;
v_isShared_1193_ = v_isSharedCheck_1208_;
goto v_resetjp_1191_;
}
else
{
lean_inc(v_b_1190_);
lean_inc(v_x_1189_);
lean_dec(v_x_982_);
v___x_1192_ = lean_box(0);
v_isShared_1193_ = v_isSharedCheck_1208_;
goto v_resetjp_1191_;
}
v_resetjp_1191_:
{
lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v_fst_1196_; lean_object* v_snd_1197_; lean_object* v___x_1199_; uint8_t v_isShared_1200_; uint8_t v_isSharedCheck_1207_; 
v___x_1194_ = l_Lean_IR_NormalizeIds_normIndex(v_x_1189_, v_a_983_);
lean_dec(v_x_1189_);
v___x_1195_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1190_, v_a_983_, v_a_984_);
v_fst_1196_ = lean_ctor_get(v___x_1195_, 0);
v_snd_1197_ = lean_ctor_get(v___x_1195_, 1);
v_isSharedCheck_1207_ = !lean_is_exclusive(v___x_1195_);
if (v_isSharedCheck_1207_ == 0)
{
v___x_1199_ = v___x_1195_;
v_isShared_1200_ = v_isSharedCheck_1207_;
goto v_resetjp_1198_;
}
else
{
lean_inc(v_snd_1197_);
lean_inc(v_fst_1196_);
lean_dec(v___x_1195_);
v___x_1199_ = lean_box(0);
v_isShared_1200_ = v_isSharedCheck_1207_;
goto v_resetjp_1198_;
}
v_resetjp_1198_:
{
lean_object* v___x_1202_; 
if (v_isShared_1193_ == 0)
{
lean_ctor_set(v___x_1192_, 1, v_fst_1196_);
lean_ctor_set(v___x_1192_, 0, v___x_1194_);
v___x_1202_ = v___x_1192_;
goto v_reusejp_1201_;
}
else
{
lean_object* v_reuseFailAlloc_1206_; 
v_reuseFailAlloc_1206_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1206_, 0, v___x_1194_);
lean_ctor_set(v_reuseFailAlloc_1206_, 1, v_fst_1196_);
v___x_1202_ = v_reuseFailAlloc_1206_;
goto v_reusejp_1201_;
}
v_reusejp_1201_:
{
lean_object* v___x_1204_; 
if (v_isShared_1200_ == 0)
{
lean_ctor_set(v___x_1199_, 0, v___x_1202_);
v___x_1204_ = v___x_1199_;
goto v_reusejp_1203_;
}
else
{
lean_object* v_reuseFailAlloc_1205_; 
v_reuseFailAlloc_1205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1205_, 0, v___x_1202_);
lean_ctor_set(v_reuseFailAlloc_1205_, 1, v_snd_1197_);
v___x_1204_ = v_reuseFailAlloc_1205_;
goto v_reusejp_1203_;
}
v_reusejp_1203_:
{
return v___x_1204_;
}
}
}
}
}
case 9:
{
lean_object* v_tid_1209_; lean_object* v_x_1210_; lean_object* v_xType_1211_; lean_object* v_cs_1212_; lean_object* v___x_1214_; uint8_t v_isShared_1215_; uint8_t v_isSharedCheck_1232_; 
v_tid_1209_ = lean_ctor_get(v_x_982_, 0);
v_x_1210_ = lean_ctor_get(v_x_982_, 1);
v_xType_1211_ = lean_ctor_get(v_x_982_, 2);
v_cs_1212_ = lean_ctor_get(v_x_982_, 3);
v_isSharedCheck_1232_ = !lean_is_exclusive(v_x_982_);
if (v_isSharedCheck_1232_ == 0)
{
v___x_1214_ = v_x_982_;
v_isShared_1215_ = v_isSharedCheck_1232_;
goto v_resetjp_1213_;
}
else
{
lean_inc(v_cs_1212_);
lean_inc(v_xType_1211_);
lean_inc(v_x_1210_);
lean_inc(v_tid_1209_);
lean_dec(v_x_982_);
v___x_1214_ = lean_box(0);
v_isShared_1215_ = v_isSharedCheck_1232_;
goto v_resetjp_1213_;
}
v_resetjp_1213_:
{
lean_object* v___x_1216_; size_t v_sz_1217_; size_t v___x_1218_; lean_object* v___x_1219_; lean_object* v_fst_1220_; lean_object* v_snd_1221_; lean_object* v___x_1223_; uint8_t v_isShared_1224_; uint8_t v_isSharedCheck_1231_; 
v___x_1216_ = l_Lean_IR_NormalizeIds_normIndex(v_x_1210_, v_a_983_);
lean_dec(v_x_1210_);
v_sz_1217_ = lean_array_size(v_cs_1212_);
v___x_1218_ = ((size_t)0ULL);
v___x_1219_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__2(v_sz_1217_, v___x_1218_, v_cs_1212_, v_a_983_, v_a_984_);
v_fst_1220_ = lean_ctor_get(v___x_1219_, 0);
v_snd_1221_ = lean_ctor_get(v___x_1219_, 1);
v_isSharedCheck_1231_ = !lean_is_exclusive(v___x_1219_);
if (v_isSharedCheck_1231_ == 0)
{
v___x_1223_ = v___x_1219_;
v_isShared_1224_ = v_isSharedCheck_1231_;
goto v_resetjp_1222_;
}
else
{
lean_inc(v_snd_1221_);
lean_inc(v_fst_1220_);
lean_dec(v___x_1219_);
v___x_1223_ = lean_box(0);
v_isShared_1224_ = v_isSharedCheck_1231_;
goto v_resetjp_1222_;
}
v_resetjp_1222_:
{
lean_object* v___x_1226_; 
if (v_isShared_1215_ == 0)
{
lean_ctor_set(v___x_1214_, 3, v_fst_1220_);
lean_ctor_set(v___x_1214_, 1, v___x_1216_);
v___x_1226_ = v___x_1214_;
goto v_reusejp_1225_;
}
else
{
lean_object* v_reuseFailAlloc_1230_; 
v_reuseFailAlloc_1230_ = lean_alloc_ctor(9, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1230_, 0, v_tid_1209_);
lean_ctor_set(v_reuseFailAlloc_1230_, 1, v___x_1216_);
lean_ctor_set(v_reuseFailAlloc_1230_, 2, v_xType_1211_);
lean_ctor_set(v_reuseFailAlloc_1230_, 3, v_fst_1220_);
v___x_1226_ = v_reuseFailAlloc_1230_;
goto v_reusejp_1225_;
}
v_reusejp_1225_:
{
lean_object* v___x_1228_; 
if (v_isShared_1224_ == 0)
{
lean_ctor_set(v___x_1223_, 0, v___x_1226_);
v___x_1228_ = v___x_1223_;
goto v_reusejp_1227_;
}
else
{
lean_object* v_reuseFailAlloc_1229_; 
v_reuseFailAlloc_1229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1229_, 0, v___x_1226_);
lean_ctor_set(v_reuseFailAlloc_1229_, 1, v_snd_1221_);
v___x_1228_ = v_reuseFailAlloc_1229_;
goto v_reusejp_1227_;
}
v_reusejp_1227_:
{
return v___x_1228_;
}
}
}
}
}
case 10:
{
lean_object* v_x_1233_; lean_object* v___x_1235_; uint8_t v_isShared_1236_; uint8_t v_isSharedCheck_1242_; 
v_x_1233_ = lean_ctor_get(v_x_982_, 0);
v_isSharedCheck_1242_ = !lean_is_exclusive(v_x_982_);
if (v_isSharedCheck_1242_ == 0)
{
v___x_1235_ = v_x_982_;
v_isShared_1236_ = v_isSharedCheck_1242_;
goto v_resetjp_1234_;
}
else
{
lean_inc(v_x_1233_);
lean_dec(v_x_982_);
v___x_1235_ = lean_box(0);
v_isShared_1236_ = v_isSharedCheck_1242_;
goto v_resetjp_1234_;
}
v_resetjp_1234_:
{
lean_object* v___x_1237_; lean_object* v___x_1239_; 
v___x_1237_ = l_Lean_IR_NormalizeIds_normArg(v_x_1233_, v_a_983_);
if (v_isShared_1236_ == 0)
{
lean_ctor_set(v___x_1235_, 0, v___x_1237_);
v___x_1239_ = v___x_1235_;
goto v_reusejp_1238_;
}
else
{
lean_object* v_reuseFailAlloc_1241_; 
v_reuseFailAlloc_1241_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1241_, 0, v___x_1237_);
v___x_1239_ = v_reuseFailAlloc_1241_;
goto v_reusejp_1238_;
}
v_reusejp_1238_:
{
lean_object* v___x_1240_; 
v___x_1240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1240_, 0, v___x_1239_);
lean_ctor_set(v___x_1240_, 1, v_a_984_);
return v___x_1240_;
}
}
}
case 11:
{
lean_object* v_j_1243_; lean_object* v_ys_1244_; lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1254_; 
v_j_1243_ = lean_ctor_get(v_x_982_, 0);
v_ys_1244_ = lean_ctor_get(v_x_982_, 1);
v_isSharedCheck_1254_ = !lean_is_exclusive(v_x_982_);
if (v_isSharedCheck_1254_ == 0)
{
v___x_1246_ = v_x_982_;
v_isShared_1247_ = v_isSharedCheck_1254_;
goto v_resetjp_1245_;
}
else
{
lean_inc(v_ys_1244_);
lean_inc(v_j_1243_);
lean_dec(v_x_982_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1254_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1251_; 
v___x_1248_ = l_Lean_IR_NormalizeIds_normIndex(v_j_1243_, v_a_983_);
lean_dec(v_j_1243_);
v___x_1249_ = l_Lean_IR_NormalizeIds_normArgs(v_ys_1244_, v_a_983_);
if (v_isShared_1247_ == 0)
{
lean_ctor_set(v___x_1246_, 1, v___x_1249_);
lean_ctor_set(v___x_1246_, 0, v___x_1248_);
v___x_1251_ = v___x_1246_;
goto v_reusejp_1250_;
}
else
{
lean_object* v_reuseFailAlloc_1253_; 
v_reuseFailAlloc_1253_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1253_, 0, v___x_1248_);
lean_ctor_set(v_reuseFailAlloc_1253_, 1, v___x_1249_);
v___x_1251_ = v_reuseFailAlloc_1253_;
goto v_reusejp_1250_;
}
v_reusejp_1250_:
{
lean_object* v___x_1252_; 
v___x_1252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1252_, 0, v___x_1251_);
lean_ctor_set(v___x_1252_, 1, v_a_984_);
return v___x_1252_;
}
}
}
case 12:
{
lean_object* v___x_1255_; 
v___x_1255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1255_, 0, v_x_982_);
lean_ctor_set(v___x_1255_, 1, v_a_984_);
return v___x_1255_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__2(size_t v_sz_1256_, size_t v_i_1257_, lean_object* v_bs_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_){
_start:
{
uint8_t v___x_1261_; 
v___x_1261_ = lean_usize_dec_lt(v_i_1257_, v_sz_1256_);
if (v___x_1261_ == 0)
{
lean_object* v___x_1262_; 
v___x_1262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1262_, 0, v_bs_1258_);
lean_ctor_set(v___x_1262_, 1, v___y_1260_);
return v___x_1262_;
}
else
{
lean_object* v_v_1263_; lean_object* v___x_1264_; lean_object* v_bs_x27_1265_; lean_object* v_fst_1267_; lean_object* v_snd_1268_; 
v_v_1263_ = lean_array_uget(v_bs_1258_, v_i_1257_);
v___x_1264_ = lean_unsigned_to_nat(0u);
v_bs_x27_1265_ = lean_array_uset(v_bs_1258_, v_i_1257_, v___x_1264_);
if (lean_obj_tag(v_v_1263_) == 0)
{
lean_object* v_info_1273_; lean_object* v_b_1274_; lean_object* v___x_1276_; uint8_t v_isShared_1277_; uint8_t v_isSharedCheck_1284_; 
v_info_1273_ = lean_ctor_get(v_v_1263_, 0);
v_b_1274_ = lean_ctor_get(v_v_1263_, 1);
v_isSharedCheck_1284_ = !lean_is_exclusive(v_v_1263_);
if (v_isSharedCheck_1284_ == 0)
{
v___x_1276_ = v_v_1263_;
v_isShared_1277_ = v_isSharedCheck_1284_;
goto v_resetjp_1275_;
}
else
{
lean_inc(v_b_1274_);
lean_inc(v_info_1273_);
lean_dec(v_v_1263_);
v___x_1276_ = lean_box(0);
v_isShared_1277_ = v_isSharedCheck_1284_;
goto v_resetjp_1275_;
}
v_resetjp_1275_:
{
lean_object* v___x_1278_; lean_object* v_fst_1279_; lean_object* v_snd_1280_; lean_object* v___x_1282_; 
v___x_1278_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1274_, v___y_1259_, v___y_1260_);
v_fst_1279_ = lean_ctor_get(v___x_1278_, 0);
lean_inc(v_fst_1279_);
v_snd_1280_ = lean_ctor_get(v___x_1278_, 1);
lean_inc(v_snd_1280_);
lean_dec_ref(v___x_1278_);
if (v_isShared_1277_ == 0)
{
lean_ctor_set(v___x_1276_, 1, v_fst_1279_);
v___x_1282_ = v___x_1276_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1283_; 
v_reuseFailAlloc_1283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1283_, 0, v_info_1273_);
lean_ctor_set(v_reuseFailAlloc_1283_, 1, v_fst_1279_);
v___x_1282_ = v_reuseFailAlloc_1283_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
v_fst_1267_ = v___x_1282_;
v_snd_1268_ = v_snd_1280_;
goto v___jp_1266_;
}
}
}
else
{
lean_object* v_b_1285_; lean_object* v___x_1287_; uint8_t v_isShared_1288_; uint8_t v_isSharedCheck_1295_; 
v_b_1285_ = lean_ctor_get(v_v_1263_, 0);
v_isSharedCheck_1295_ = !lean_is_exclusive(v_v_1263_);
if (v_isSharedCheck_1295_ == 0)
{
v___x_1287_ = v_v_1263_;
v_isShared_1288_ = v_isSharedCheck_1295_;
goto v_resetjp_1286_;
}
else
{
lean_inc(v_b_1285_);
lean_dec(v_v_1263_);
v___x_1287_ = lean_box(0);
v_isShared_1288_ = v_isSharedCheck_1295_;
goto v_resetjp_1286_;
}
v_resetjp_1286_:
{
lean_object* v___x_1289_; lean_object* v_fst_1290_; lean_object* v_snd_1291_; lean_object* v___x_1293_; 
v___x_1289_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1285_, v___y_1259_, v___y_1260_);
v_fst_1290_ = lean_ctor_get(v___x_1289_, 0);
lean_inc(v_fst_1290_);
v_snd_1291_ = lean_ctor_get(v___x_1289_, 1);
lean_inc(v_snd_1291_);
lean_dec_ref(v___x_1289_);
if (v_isShared_1288_ == 0)
{
lean_ctor_set(v___x_1287_, 0, v_fst_1290_);
v___x_1293_ = v___x_1287_;
goto v_reusejp_1292_;
}
else
{
lean_object* v_reuseFailAlloc_1294_; 
v_reuseFailAlloc_1294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1294_, 0, v_fst_1290_);
v___x_1293_ = v_reuseFailAlloc_1294_;
goto v_reusejp_1292_;
}
v_reusejp_1292_:
{
v_fst_1267_ = v___x_1293_;
v_snd_1268_ = v_snd_1291_;
goto v___jp_1266_;
}
}
}
v___jp_1266_:
{
size_t v___x_1269_; size_t v___x_1270_; lean_object* v___x_1271_; 
v___x_1269_ = ((size_t)1ULL);
v___x_1270_ = lean_usize_add(v_i_1257_, v___x_1269_);
v___x_1271_ = lean_array_uset(v_bs_x27_1265_, v_i_1257_, v_fst_1267_);
v_i_1257_ = v___x_1270_;
v_bs_1258_ = v___x_1271_;
v___y_1260_ = v_snd_1268_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__2___boxed(lean_object* v_sz_1296_, lean_object* v_i_1297_, lean_object* v_bs_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_){
_start:
{
size_t v_sz_boxed_1301_; size_t v_i_boxed_1302_; lean_object* v_res_1303_; 
v_sz_boxed_1301_ = lean_unbox_usize(v_sz_1296_);
lean_dec(v_sz_1296_);
v_i_boxed_1302_ = lean_unbox_usize(v_i_1297_);
lean_dec(v_i_1297_);
v_res_1303_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__2(v_sz_boxed_1301_, v_i_boxed_1302_, v_bs_1298_, v___y_1299_, v___y_1300_);
lean_dec(v___y_1299_);
return v_res_1303_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normFnBody___boxed(lean_object* v_x_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_){
_start:
{
lean_object* v_res_1307_; 
v_res_1307_ = l_Lean_IR_NormalizeIds_normFnBody(v_x_1304_, v_a_1305_, v_a_1306_);
lean_dec(v_a_1305_);
return v_res_1307_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normDecl(lean_object* v_d_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_){
_start:
{
if (lean_ptr_tag(v_d_1308_) == 0)
{
lean_object* v_xs_1311_; lean_object* v_body_1312_; lean_object* v_fst_1314_; lean_object* v_snd_1315_; lean_object* v___x_1327_; lean_object* v___x_1328_; uint8_t v___x_1329_; 
v_xs_1311_ = lean_ctor_get(v_d_1308_, 1);
v_body_1312_ = lean_ctor_get(v_d_1308_, 3);
v___x_1327_ = lean_unsigned_to_nat(0u);
v___x_1328_ = lean_array_get_size(v_xs_1311_);
v___x_1329_ = lean_nat_dec_lt(v___x_1327_, v___x_1328_);
if (v___x_1329_ == 0)
{
lean_inc(v_a_1309_);
v_fst_1314_ = v_a_1309_;
v_snd_1315_ = v_a_1310_;
goto v___jp_1313_;
}
else
{
size_t v___x_1330_; size_t v___x_1331_; lean_object* v___x_1332_; lean_object* v_fst_1333_; lean_object* v_snd_1334_; 
v___x_1330_ = ((size_t)0ULL);
v___x_1331_ = lean_usize_of_nat(v___x_1328_);
lean_inc(v_a_1309_);
v___x_1332_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_NormalizeIds_normFnBody_spec__1(v_xs_1311_, v___x_1330_, v___x_1331_, v_a_1309_, v_a_1310_);
v_fst_1333_ = lean_ctor_get(v___x_1332_, 0);
lean_inc(v_fst_1333_);
v_snd_1334_ = lean_ctor_get(v___x_1332_, 1);
lean_inc(v_snd_1334_);
lean_dec_ref(v___x_1332_);
v_fst_1314_ = v_fst_1333_;
v_snd_1315_ = v_snd_1334_;
goto v___jp_1313_;
}
v___jp_1313_:
{
lean_object* v___x_1316_; lean_object* v_fst_1317_; lean_object* v_snd_1318_; lean_object* v___x_1320_; uint8_t v_isShared_1321_; uint8_t v_isSharedCheck_1326_; 
lean_inc(v_body_1312_);
v___x_1316_ = l_Lean_IR_NormalizeIds_normFnBody(v_body_1312_, v_fst_1314_, v_snd_1315_);
lean_dec(v_fst_1314_);
v_fst_1317_ = lean_ctor_get(v___x_1316_, 0);
v_snd_1318_ = lean_ctor_get(v___x_1316_, 1);
v_isSharedCheck_1326_ = !lean_is_exclusive(v___x_1316_);
if (v_isSharedCheck_1326_ == 0)
{
v___x_1320_ = v___x_1316_;
v_isShared_1321_ = v_isSharedCheck_1326_;
goto v_resetjp_1319_;
}
else
{
lean_inc(v_snd_1318_);
lean_inc(v_fst_1317_);
lean_dec(v___x_1316_);
v___x_1320_ = lean_box(0);
v_isShared_1321_ = v_isSharedCheck_1326_;
goto v_resetjp_1319_;
}
v_resetjp_1319_:
{
lean_object* v___x_1322_; lean_object* v___x_1324_; 
v___x_1322_ = l_Lean_IR_Decl_updateBody_x21(v_d_1308_, v_fst_1317_);
if (v_isShared_1321_ == 0)
{
lean_ctor_set(v___x_1320_, 0, v___x_1322_);
v___x_1324_ = v___x_1320_;
goto v_reusejp_1323_;
}
else
{
lean_object* v_reuseFailAlloc_1325_; 
v_reuseFailAlloc_1325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1325_, 0, v___x_1322_);
lean_ctor_set(v_reuseFailAlloc_1325_, 1, v_snd_1318_);
v___x_1324_ = v_reuseFailAlloc_1325_;
goto v_reusejp_1323_;
}
v_reusejp_1323_:
{
return v___x_1324_;
}
}
}
}
else
{
lean_object* v___x_1335_; 
v___x_1335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1335_, 0, v_d_1308_);
lean_ctor_set(v___x_1335_, 1, v_a_1310_);
return v___x_1335_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normDecl___boxed(lean_object* v_d_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_){
_start:
{
lean_object* v_res_1339_; 
v_res_1339_ = l_Lean_IR_NormalizeIds_normDecl(v_d_1336_, v_a_1337_, v_a_1338_);
lean_dec(v_a_1337_);
return v_res_1339_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_normalizeIds(lean_object* v_d_1340_){
_start:
{
lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v_fst_1344_; 
v___x_1341_ = lean_box(1);
v___x_1342_ = lean_unsigned_to_nat(1u);
v___x_1343_ = l_Lean_IR_NormalizeIds_normDecl(v_d_1340_, v___x_1341_, v___x_1342_);
v_fst_1344_ = lean_ctor_get(v___x_1343_, 0);
lean_inc(v_fst_1344_);
lean_dec_ref(v___x_1343_);
return v_fst_1344_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_MapVars_mapArg(lean_object* v_f_1345_, lean_object* v_x_1346_){
_start:
{
if (!lean_is_scalar(v_x_1346_))
{
lean_object* v_id_1347_; lean_object* v___x_1349_; uint8_t v_isShared_1350_; uint8_t v_isSharedCheck_1355_; 
v_id_1347_ = lean_ctor_get(v_x_1346_, 0);
v_isSharedCheck_1355_ = !lean_is_exclusive(v_x_1346_);
if (v_isSharedCheck_1355_ == 0)
{
v___x_1349_ = v_x_1346_;
v_isShared_1350_ = v_isSharedCheck_1355_;
goto v_resetjp_1348_;
}
else
{
lean_inc(v_id_1347_);
lean_dec(v_x_1346_);
v___x_1349_ = lean_box(0);
v_isShared_1350_ = v_isSharedCheck_1355_;
goto v_resetjp_1348_;
}
v_resetjp_1348_:
{
lean_object* v___x_1351_; lean_object* v___x_1353_; 
v___x_1351_ = lean_apply_1(v_f_1345_, v_id_1347_);
if (v_isShared_1350_ == 0)
{
lean_ctor_set(v___x_1349_, 0, v___x_1351_);
v___x_1353_ = v___x_1349_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v___x_1351_);
v___x_1353_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
return v___x_1353_;
}
}
}
else
{
lean_dec_ref(v_f_1345_);
return v_x_1346_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapArgs_spec__0(lean_object* v_f_1356_, size_t v_sz_1357_, size_t v_i_1358_, lean_object* v_bs_1359_){
_start:
{
uint8_t v___x_1360_; 
v___x_1360_ = lean_usize_dec_lt(v_i_1358_, v_sz_1357_);
if (v___x_1360_ == 0)
{
lean_dec_ref(v_f_1356_);
return v_bs_1359_;
}
else
{
lean_object* v_v_1361_; lean_object* v___x_1362_; lean_object* v_bs_x27_1363_; lean_object* v___y_1365_; 
v_v_1361_ = lean_array_uget(v_bs_1359_, v_i_1358_);
v___x_1362_ = lean_unsigned_to_nat(0u);
v_bs_x27_1363_ = lean_array_uset(v_bs_1359_, v_i_1358_, v___x_1362_);
if (!lean_is_scalar(v_v_1361_))
{
lean_object* v_id_1370_; lean_object* v___x_1372_; uint8_t v_isShared_1373_; uint8_t v_isSharedCheck_1378_; 
v_id_1370_ = lean_ctor_get(v_v_1361_, 0);
v_isSharedCheck_1378_ = !lean_is_exclusive(v_v_1361_);
if (v_isSharedCheck_1378_ == 0)
{
v___x_1372_ = v_v_1361_;
v_isShared_1373_ = v_isSharedCheck_1378_;
goto v_resetjp_1371_;
}
else
{
lean_inc(v_id_1370_);
lean_dec(v_v_1361_);
v___x_1372_ = lean_box(0);
v_isShared_1373_ = v_isSharedCheck_1378_;
goto v_resetjp_1371_;
}
v_resetjp_1371_:
{
lean_object* v___x_1374_; lean_object* v___x_1376_; 
lean_inc_ref(v_f_1356_);
v___x_1374_ = lean_apply_1(v_f_1356_, v_id_1370_);
if (v_isShared_1373_ == 0)
{
lean_ctor_set(v___x_1372_, 0, v___x_1374_);
v___x_1376_ = v___x_1372_;
goto v_reusejp_1375_;
}
else
{
lean_object* v_reuseFailAlloc_1377_; 
v_reuseFailAlloc_1377_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1377_, 0, v___x_1374_);
v___x_1376_ = v_reuseFailAlloc_1377_;
goto v_reusejp_1375_;
}
v_reusejp_1375_:
{
v___y_1365_ = v___x_1376_;
goto v___jp_1364_;
}
}
}
else
{
v___y_1365_ = v_v_1361_;
goto v___jp_1364_;
}
v___jp_1364_:
{
size_t v___x_1366_; size_t v___x_1367_; lean_object* v___x_1368_; 
v___x_1366_ = ((size_t)1ULL);
v___x_1367_ = lean_usize_add(v_i_1358_, v___x_1366_);
v___x_1368_ = lean_array_uset(v_bs_x27_1363_, v_i_1358_, v___y_1365_);
v_i_1358_ = v___x_1367_;
v_bs_1359_ = v___x_1368_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapArgs_spec__0___boxed(lean_object* v_f_1379_, lean_object* v_sz_1380_, lean_object* v_i_1381_, lean_object* v_bs_1382_){
_start:
{
size_t v_sz_boxed_1383_; size_t v_i_boxed_1384_; lean_object* v_res_1385_; 
v_sz_boxed_1383_ = lean_unbox_usize(v_sz_1380_);
lean_dec(v_sz_1380_);
v_i_boxed_1384_ = lean_unbox_usize(v_i_1381_);
lean_dec(v_i_1381_);
v_res_1385_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapArgs_spec__0(v_f_1379_, v_sz_boxed_1383_, v_i_boxed_1384_, v_bs_1382_);
return v_res_1385_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_MapVars_mapArgs(lean_object* v_f_1386_, lean_object* v_as_1387_){
_start:
{
size_t v_sz_1388_; size_t v___x_1389_; lean_object* v___x_1390_; 
v_sz_1388_ = lean_array_size(v_as_1387_);
v___x_1389_ = ((size_t)0ULL);
v___x_1390_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapArgs_spec__0(v_f_1386_, v_sz_1388_, v___x_1389_, v_as_1387_);
return v___x_1390_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_MapVars_mapExpr(lean_object* v_f_1391_, lean_object* v_x_1392_){
_start:
{
switch(lean_ptr_tag(v_x_1392_))
{
case 0:
{
lean_object* v_i_1393_; lean_object* v_ys_1394_; lean_object* v___x_1396_; uint8_t v_isShared_1397_; uint8_t v_isSharedCheck_1402_; 
v_i_1393_ = lean_ctor_get(v_x_1392_, 0);
v_ys_1394_ = lean_ctor_get(v_x_1392_, 1);
v_isSharedCheck_1402_ = !lean_is_exclusive(v_x_1392_);
if (v_isSharedCheck_1402_ == 0)
{
v___x_1396_ = v_x_1392_;
v_isShared_1397_ = v_isSharedCheck_1402_;
goto v_resetjp_1395_;
}
else
{
lean_inc(v_ys_1394_);
lean_inc(v_i_1393_);
lean_dec(v_x_1392_);
v___x_1396_ = lean_box(0);
v_isShared_1397_ = v_isSharedCheck_1402_;
goto v_resetjp_1395_;
}
v_resetjp_1395_:
{
lean_object* v___x_1398_; lean_object* v___x_1400_; 
v___x_1398_ = l_Lean_IR_MapVars_mapArgs(v_f_1391_, v_ys_1394_);
if (v_isShared_1397_ == 0)
{
lean_ctor_set(v___x_1396_, 1, v___x_1398_);
v___x_1400_ = v___x_1396_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1401_; 
v_reuseFailAlloc_1401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1401_, 0, v_i_1393_);
lean_ctor_set(v_reuseFailAlloc_1401_, 1, v___x_1398_);
v___x_1400_ = v_reuseFailAlloc_1401_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
return v___x_1400_;
}
}
}
case 1:
{
lean_object* v_n_1403_; lean_object* v_x_1404_; lean_object* v___x_1406_; uint8_t v_isShared_1407_; uint8_t v_isSharedCheck_1412_; 
v_n_1403_ = lean_ctor_get(v_x_1392_, 0);
v_x_1404_ = lean_ctor_get(v_x_1392_, 1);
v_isSharedCheck_1412_ = !lean_is_exclusive(v_x_1392_);
if (v_isSharedCheck_1412_ == 0)
{
v___x_1406_ = v_x_1392_;
v_isShared_1407_ = v_isSharedCheck_1412_;
goto v_resetjp_1405_;
}
else
{
lean_inc(v_x_1404_);
lean_inc(v_n_1403_);
lean_dec(v_x_1392_);
v___x_1406_ = lean_box(0);
v_isShared_1407_ = v_isSharedCheck_1412_;
goto v_resetjp_1405_;
}
v_resetjp_1405_:
{
lean_object* v___x_1408_; lean_object* v___x_1410_; 
v___x_1408_ = lean_apply_1(v_f_1391_, v_x_1404_);
if (v_isShared_1407_ == 0)
{
lean_ctor_set(v___x_1406_, 1, v___x_1408_);
v___x_1410_ = v___x_1406_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1411_; 
v_reuseFailAlloc_1411_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1411_, 0, v_n_1403_);
lean_ctor_set(v_reuseFailAlloc_1411_, 1, v___x_1408_);
v___x_1410_ = v_reuseFailAlloc_1411_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
return v___x_1410_;
}
}
}
case 2:
{
lean_object* v_x_1413_; lean_object* v_i_1414_; uint8_t v_updtHeader_1415_; lean_object* v_ys_1416_; lean_object* v___x_1418_; uint8_t v_isShared_1419_; uint8_t v_isSharedCheck_1425_; 
v_x_1413_ = lean_ctor_get(v_x_1392_, 0);
v_i_1414_ = lean_ctor_get(v_x_1392_, 1);
v_updtHeader_1415_ = lean_ctor_get_uint8(v_x_1392_, sizeof(void*)*3);
v_ys_1416_ = lean_ctor_get(v_x_1392_, 2);
v_isSharedCheck_1425_ = !lean_is_exclusive(v_x_1392_);
if (v_isSharedCheck_1425_ == 0)
{
v___x_1418_ = v_x_1392_;
v_isShared_1419_ = v_isSharedCheck_1425_;
goto v_resetjp_1417_;
}
else
{
lean_inc(v_ys_1416_);
lean_inc(v_i_1414_);
lean_inc(v_x_1413_);
lean_dec(v_x_1392_);
v___x_1418_ = lean_box(0);
v_isShared_1419_ = v_isSharedCheck_1425_;
goto v_resetjp_1417_;
}
v_resetjp_1417_:
{
lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1423_; 
lean_inc_ref(v_f_1391_);
v___x_1420_ = lean_apply_1(v_f_1391_, v_x_1413_);
v___x_1421_ = l_Lean_IR_MapVars_mapArgs(v_f_1391_, v_ys_1416_);
if (v_isShared_1419_ == 0)
{
lean_ctor_set(v___x_1418_, 2, v___x_1421_);
lean_ctor_set(v___x_1418_, 0, v___x_1420_);
v___x_1423_ = v___x_1418_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(2, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v___x_1420_);
lean_ctor_set(v_reuseFailAlloc_1424_, 1, v_i_1414_);
lean_ctor_set(v_reuseFailAlloc_1424_, 2, v___x_1421_);
lean_ctor_set_uint8(v_reuseFailAlloc_1424_, sizeof(void*)*3, v_updtHeader_1415_);
v___x_1423_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1422_;
}
v_reusejp_1422_:
{
return v___x_1423_;
}
}
}
case 3:
{
lean_object* v_i_1426_; lean_object* v_x_1427_; lean_object* v___x_1429_; uint8_t v_isShared_1430_; uint8_t v_isSharedCheck_1435_; 
v_i_1426_ = lean_ctor_get(v_x_1392_, 0);
v_x_1427_ = lean_ctor_get(v_x_1392_, 1);
v_isSharedCheck_1435_ = !lean_is_exclusive(v_x_1392_);
if (v_isSharedCheck_1435_ == 0)
{
v___x_1429_ = v_x_1392_;
v_isShared_1430_ = v_isSharedCheck_1435_;
goto v_resetjp_1428_;
}
else
{
lean_inc(v_x_1427_);
lean_inc(v_i_1426_);
lean_dec(v_x_1392_);
v___x_1429_ = lean_box(0);
v_isShared_1430_ = v_isSharedCheck_1435_;
goto v_resetjp_1428_;
}
v_resetjp_1428_:
{
lean_object* v___x_1431_; lean_object* v___x_1433_; 
v___x_1431_ = lean_apply_1(v_f_1391_, v_x_1427_);
if (v_isShared_1430_ == 0)
{
lean_ctor_set(v___x_1429_, 1, v___x_1431_);
v___x_1433_ = v___x_1429_;
goto v_reusejp_1432_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v_i_1426_);
lean_ctor_set(v_reuseFailAlloc_1434_, 1, v___x_1431_);
v___x_1433_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1432_;
}
v_reusejp_1432_:
{
return v___x_1433_;
}
}
}
case 4:
{
lean_object* v_i_1436_; lean_object* v_x_1437_; lean_object* v___x_1439_; uint8_t v_isShared_1440_; uint8_t v_isSharedCheck_1445_; 
v_i_1436_ = lean_ctor_get(v_x_1392_, 0);
v_x_1437_ = lean_ctor_get(v_x_1392_, 1);
v_isSharedCheck_1445_ = !lean_is_exclusive(v_x_1392_);
if (v_isSharedCheck_1445_ == 0)
{
v___x_1439_ = v_x_1392_;
v_isShared_1440_ = v_isSharedCheck_1445_;
goto v_resetjp_1438_;
}
else
{
lean_inc(v_x_1437_);
lean_inc(v_i_1436_);
lean_dec(v_x_1392_);
v___x_1439_ = lean_box(0);
v_isShared_1440_ = v_isSharedCheck_1445_;
goto v_resetjp_1438_;
}
v_resetjp_1438_:
{
lean_object* v___x_1441_; lean_object* v___x_1443_; 
v___x_1441_ = lean_apply_1(v_f_1391_, v_x_1437_);
if (v_isShared_1440_ == 0)
{
lean_ctor_set(v___x_1439_, 1, v___x_1441_);
v___x_1443_ = v___x_1439_;
goto v_reusejp_1442_;
}
else
{
lean_object* v_reuseFailAlloc_1444_; 
v_reuseFailAlloc_1444_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1444_, 0, v_i_1436_);
lean_ctor_set(v_reuseFailAlloc_1444_, 1, v___x_1441_);
v___x_1443_ = v_reuseFailAlloc_1444_;
goto v_reusejp_1442_;
}
v_reusejp_1442_:
{
return v___x_1443_;
}
}
}
case 5:
{
lean_object* v_n_1446_; lean_object* v_offset_1447_; lean_object* v_x_1448_; lean_object* v___x_1450_; uint8_t v_isShared_1451_; uint8_t v_isSharedCheck_1456_; 
v_n_1446_ = lean_ctor_get(v_x_1392_, 0);
v_offset_1447_ = lean_ctor_get(v_x_1392_, 1);
v_x_1448_ = lean_ctor_get(v_x_1392_, 2);
v_isSharedCheck_1456_ = !lean_is_exclusive(v_x_1392_);
if (v_isSharedCheck_1456_ == 0)
{
v___x_1450_ = v_x_1392_;
v_isShared_1451_ = v_isSharedCheck_1456_;
goto v_resetjp_1449_;
}
else
{
lean_inc(v_x_1448_);
lean_inc(v_offset_1447_);
lean_inc(v_n_1446_);
lean_dec(v_x_1392_);
v___x_1450_ = lean_box(0);
v_isShared_1451_ = v_isSharedCheck_1456_;
goto v_resetjp_1449_;
}
v_resetjp_1449_:
{
lean_object* v___x_1452_; lean_object* v___x_1454_; 
v___x_1452_ = lean_apply_1(v_f_1391_, v_x_1448_);
if (v_isShared_1451_ == 0)
{
lean_ctor_set(v___x_1450_, 2, v___x_1452_);
v___x_1454_ = v___x_1450_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1455_; 
v_reuseFailAlloc_1455_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1455_, 0, v_n_1446_);
lean_ctor_set(v_reuseFailAlloc_1455_, 1, v_offset_1447_);
lean_ctor_set(v_reuseFailAlloc_1455_, 2, v___x_1452_);
v___x_1454_ = v_reuseFailAlloc_1455_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
return v___x_1454_;
}
}
}
case 6:
{
lean_object* v_c_1457_; lean_object* v_ys_1458_; lean_object* v_mod_1459_; lean_object* v___x_1461_; uint8_t v_isShared_1462_; uint8_t v_isSharedCheck_1467_; 
v_c_1457_ = lean_ctor_get(v_x_1392_, 0);
v_ys_1458_ = lean_ctor_get(v_x_1392_, 1);
v_mod_1459_ = lean_ctor_get(v_x_1392_, 2);
v_isSharedCheck_1467_ = !lean_is_exclusive(v_x_1392_);
if (v_isSharedCheck_1467_ == 0)
{
v___x_1461_ = v_x_1392_;
v_isShared_1462_ = v_isSharedCheck_1467_;
goto v_resetjp_1460_;
}
else
{
lean_inc(v_mod_1459_);
lean_inc(v_ys_1458_);
lean_inc(v_c_1457_);
lean_dec(v_x_1392_);
v___x_1461_ = lean_box(0);
v_isShared_1462_ = v_isSharedCheck_1467_;
goto v_resetjp_1460_;
}
v_resetjp_1460_:
{
lean_object* v___x_1463_; lean_object* v___x_1465_; 
v___x_1463_ = l_Lean_IR_MapVars_mapArgs(v_f_1391_, v_ys_1458_);
if (v_isShared_1462_ == 0)
{
lean_ctor_set(v___x_1461_, 1, v___x_1463_);
v___x_1465_ = v___x_1461_;
goto v_reusejp_1464_;
}
else
{
lean_object* v_reuseFailAlloc_1466_; 
v_reuseFailAlloc_1466_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1466_, 0, v_c_1457_);
lean_ctor_set(v_reuseFailAlloc_1466_, 1, v___x_1463_);
lean_ctor_set(v_reuseFailAlloc_1466_, 2, v_mod_1459_);
v___x_1465_ = v_reuseFailAlloc_1466_;
goto v_reusejp_1464_;
}
v_reusejp_1464_:
{
return v___x_1465_;
}
}
}
case 7:
{
lean_object* v_c_1468_; lean_object* v_ys_1469_; lean_object* v_mod_1470_; lean_object* v___x_1472_; uint8_t v_isShared_1473_; uint8_t v_isSharedCheck_1478_; 
v_c_1468_ = lean_ctor_get(v_x_1392_, 0);
v_ys_1469_ = lean_ctor_get(v_x_1392_, 1);
v_mod_1470_ = lean_ctor_get(v_x_1392_, 2);
v_isSharedCheck_1478_ = !lean_is_exclusive(v_x_1392_);
if (v_isSharedCheck_1478_ == 0)
{
v___x_1472_ = v_x_1392_;
v_isShared_1473_ = v_isSharedCheck_1478_;
goto v_resetjp_1471_;
}
else
{
lean_inc(v_mod_1470_);
lean_inc(v_ys_1469_);
lean_inc(v_c_1468_);
lean_dec(v_x_1392_);
v___x_1472_ = lean_box(0);
v_isShared_1473_ = v_isSharedCheck_1478_;
goto v_resetjp_1471_;
}
v_resetjp_1471_:
{
lean_object* v___x_1474_; lean_object* v___x_1476_; 
v___x_1474_ = l_Lean_IR_MapVars_mapArgs(v_f_1391_, v_ys_1469_);
if (v_isShared_1473_ == 0)
{
lean_ctor_set(v___x_1472_, 1, v___x_1474_);
v___x_1476_ = v___x_1472_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(7, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v_c_1468_);
lean_ctor_set(v_reuseFailAlloc_1477_, 1, v___x_1474_);
lean_ctor_set(v_reuseFailAlloc_1477_, 2, v_mod_1470_);
v___x_1476_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1475_;
}
v_reusejp_1475_:
{
return v___x_1476_;
}
}
}
case 8:
{
lean_object* v_x_1479_; lean_object* v_ys_1480_; lean_object* v___x_1482_; uint8_t v_isShared_1483_; uint8_t v_isSharedCheck_1489_; 
v_x_1479_ = lean_ctor_get(v_x_1392_, 0);
v_ys_1480_ = lean_ctor_get(v_x_1392_, 1);
v_isSharedCheck_1489_ = !lean_is_exclusive(v_x_1392_);
if (v_isSharedCheck_1489_ == 0)
{
v___x_1482_ = v_x_1392_;
v_isShared_1483_ = v_isSharedCheck_1489_;
goto v_resetjp_1481_;
}
else
{
lean_inc(v_ys_1480_);
lean_inc(v_x_1479_);
lean_dec(v_x_1392_);
v___x_1482_ = lean_box(0);
v_isShared_1483_ = v_isSharedCheck_1489_;
goto v_resetjp_1481_;
}
v_resetjp_1481_:
{
lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1487_; 
lean_inc_ref(v_f_1391_);
v___x_1484_ = lean_apply_1(v_f_1391_, v_x_1479_);
v___x_1485_ = l_Lean_IR_MapVars_mapArgs(v_f_1391_, v_ys_1480_);
if (v_isShared_1483_ == 0)
{
lean_ctor_set(v___x_1482_, 1, v___x_1485_);
lean_ctor_set(v___x_1482_, 0, v___x_1484_);
v___x_1487_ = v___x_1482_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v___x_1484_);
lean_ctor_set(v_reuseFailAlloc_1488_, 1, v___x_1485_);
v___x_1487_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
return v___x_1487_;
}
}
}
case 9:
{
lean_object* v_ty_1490_; lean_object* v_x_1491_; lean_object* v___x_1493_; uint8_t v_isShared_1494_; uint8_t v_isSharedCheck_1499_; 
v_ty_1490_ = lean_ctor_get(v_x_1392_, 0);
v_x_1491_ = lean_ctor_get(v_x_1392_, 1);
v_isSharedCheck_1499_ = !lean_is_exclusive(v_x_1392_);
if (v_isSharedCheck_1499_ == 0)
{
v___x_1493_ = v_x_1392_;
v_isShared_1494_ = v_isSharedCheck_1499_;
goto v_resetjp_1492_;
}
else
{
lean_inc(v_x_1491_);
lean_inc(v_ty_1490_);
lean_dec(v_x_1392_);
v___x_1493_ = lean_box(0);
v_isShared_1494_ = v_isSharedCheck_1499_;
goto v_resetjp_1492_;
}
v_resetjp_1492_:
{
lean_object* v___x_1495_; lean_object* v___x_1497_; 
v___x_1495_ = lean_apply_1(v_f_1391_, v_x_1491_);
if (v_isShared_1494_ == 0)
{
lean_ctor_set(v___x_1493_, 1, v___x_1495_);
v___x_1497_ = v___x_1493_;
goto v_reusejp_1496_;
}
else
{
lean_object* v_reuseFailAlloc_1498_; 
v_reuseFailAlloc_1498_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1498_, 0, v_ty_1490_);
lean_ctor_set(v_reuseFailAlloc_1498_, 1, v___x_1495_);
v___x_1497_ = v_reuseFailAlloc_1498_;
goto v_reusejp_1496_;
}
v_reusejp_1496_:
{
return v___x_1497_;
}
}
}
case 10:
{
lean_object* v_x_1500_; lean_object* v___x_1502_; uint8_t v_isShared_1503_; uint8_t v_isSharedCheck_1508_; 
v_x_1500_ = lean_ctor_get(v_x_1392_, 0);
v_isSharedCheck_1508_ = !lean_is_exclusive(v_x_1392_);
if (v_isSharedCheck_1508_ == 0)
{
v___x_1502_ = v_x_1392_;
v_isShared_1503_ = v_isSharedCheck_1508_;
goto v_resetjp_1501_;
}
else
{
lean_inc(v_x_1500_);
lean_dec(v_x_1392_);
v___x_1502_ = lean_box(0);
v_isShared_1503_ = v_isSharedCheck_1508_;
goto v_resetjp_1501_;
}
v_resetjp_1501_:
{
lean_object* v___x_1504_; lean_object* v___x_1506_; 
v___x_1504_ = lean_apply_1(v_f_1391_, v_x_1500_);
if (v_isShared_1503_ == 0)
{
lean_ctor_set(v___x_1502_, 0, v___x_1504_);
v___x_1506_ = v___x_1502_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1507_; 
v_reuseFailAlloc_1507_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1507_, 0, v___x_1504_);
v___x_1506_ = v_reuseFailAlloc_1507_;
goto v_reusejp_1505_;
}
v_reusejp_1505_:
{
return v___x_1506_;
}
}
}
case 11:
{
lean_dec_ref(v_f_1391_);
return v_x_1392_;
}
case 12:
{
lean_object* v_x_1509_; lean_object* v___x_1511_; uint8_t v_isShared_1512_; uint8_t v_isSharedCheck_1517_; 
v_x_1509_ = lean_ctor_get(v_x_1392_, 0);
v_isSharedCheck_1517_ = !lean_is_exclusive(v_x_1392_);
if (v_isSharedCheck_1517_ == 0)
{
v___x_1511_ = v_x_1392_;
v_isShared_1512_ = v_isSharedCheck_1517_;
goto v_resetjp_1510_;
}
else
{
lean_inc(v_x_1509_);
lean_dec(v_x_1392_);
v___x_1511_ = lean_box(0);
v_isShared_1512_ = v_isSharedCheck_1517_;
goto v_resetjp_1510_;
}
v_resetjp_1510_:
{
lean_object* v___x_1513_; lean_object* v___x_1515_; 
v___x_1513_ = lean_apply_1(v_f_1391_, v_x_1509_);
if (v_isShared_1512_ == 0)
{
lean_ctor_set(v___x_1511_, 0, v___x_1513_);
v___x_1515_ = v___x_1511_;
goto v_reusejp_1514_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(12, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v___x_1513_);
v___x_1515_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1514_;
}
v_reusejp_1514_:
{
return v___x_1515_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_MapVars_mapFnBody(lean_object* v_f_1518_, lean_object* v_x_1519_){
_start:
{
switch(lean_obj_tag(v_x_1519_))
{
case 0:
{
lean_object* v_x_1520_; lean_object* v_ty_1521_; lean_object* v_e_1522_; lean_object* v_b_1523_; lean_object* v___x_1525_; uint8_t v_isShared_1526_; uint8_t v_isSharedCheck_1532_; 
v_x_1520_ = lean_ctor_get(v_x_1519_, 0);
v_ty_1521_ = lean_ctor_get(v_x_1519_, 1);
v_e_1522_ = lean_ctor_get(v_x_1519_, 2);
v_b_1523_ = lean_ctor_get(v_x_1519_, 3);
v_isSharedCheck_1532_ = !lean_is_exclusive(v_x_1519_);
if (v_isSharedCheck_1532_ == 0)
{
v___x_1525_ = v_x_1519_;
v_isShared_1526_ = v_isSharedCheck_1532_;
goto v_resetjp_1524_;
}
else
{
lean_inc(v_b_1523_);
lean_inc(v_e_1522_);
lean_inc(v_ty_1521_);
lean_inc(v_x_1520_);
lean_dec(v_x_1519_);
v___x_1525_ = lean_box(0);
v_isShared_1526_ = v_isSharedCheck_1532_;
goto v_resetjp_1524_;
}
v_resetjp_1524_:
{
lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1530_; 
lean_inc_ref(v_f_1518_);
v___x_1527_ = l_Lean_IR_MapVars_mapExpr(v_f_1518_, v_e_1522_);
v___x_1528_ = l_Lean_IR_MapVars_mapFnBody(v_f_1518_, v_b_1523_);
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 3, v___x_1528_);
lean_ctor_set(v___x_1525_, 2, v___x_1527_);
v___x_1530_ = v___x_1525_;
goto v_reusejp_1529_;
}
else
{
lean_object* v_reuseFailAlloc_1531_; 
v_reuseFailAlloc_1531_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1531_, 0, v_x_1520_);
lean_ctor_set(v_reuseFailAlloc_1531_, 1, v_ty_1521_);
lean_ctor_set(v_reuseFailAlloc_1531_, 2, v___x_1527_);
lean_ctor_set(v_reuseFailAlloc_1531_, 3, v___x_1528_);
v___x_1530_ = v_reuseFailAlloc_1531_;
goto v_reusejp_1529_;
}
v_reusejp_1529_:
{
return v___x_1530_;
}
}
}
case 1:
{
lean_object* v_j_1533_; lean_object* v_xs_1534_; lean_object* v_v_1535_; lean_object* v_b_1536_; lean_object* v___x_1538_; uint8_t v_isShared_1539_; uint8_t v_isSharedCheck_1545_; 
v_j_1533_ = lean_ctor_get(v_x_1519_, 0);
v_xs_1534_ = lean_ctor_get(v_x_1519_, 1);
v_v_1535_ = lean_ctor_get(v_x_1519_, 2);
v_b_1536_ = lean_ctor_get(v_x_1519_, 3);
v_isSharedCheck_1545_ = !lean_is_exclusive(v_x_1519_);
if (v_isSharedCheck_1545_ == 0)
{
v___x_1538_ = v_x_1519_;
v_isShared_1539_ = v_isSharedCheck_1545_;
goto v_resetjp_1537_;
}
else
{
lean_inc(v_b_1536_);
lean_inc(v_v_1535_);
lean_inc(v_xs_1534_);
lean_inc(v_j_1533_);
lean_dec(v_x_1519_);
v___x_1538_ = lean_box(0);
v_isShared_1539_ = v_isSharedCheck_1545_;
goto v_resetjp_1537_;
}
v_resetjp_1537_:
{
lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1543_; 
lean_inc_ref(v_f_1518_);
v___x_1540_ = l_Lean_IR_MapVars_mapFnBody(v_f_1518_, v_v_1535_);
v___x_1541_ = l_Lean_IR_MapVars_mapFnBody(v_f_1518_, v_b_1536_);
if (v_isShared_1539_ == 0)
{
lean_ctor_set(v___x_1538_, 3, v___x_1541_);
lean_ctor_set(v___x_1538_, 2, v___x_1540_);
v___x_1543_ = v___x_1538_;
goto v_reusejp_1542_;
}
else
{
lean_object* v_reuseFailAlloc_1544_; 
v_reuseFailAlloc_1544_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1544_, 0, v_j_1533_);
lean_ctor_set(v_reuseFailAlloc_1544_, 1, v_xs_1534_);
lean_ctor_set(v_reuseFailAlloc_1544_, 2, v___x_1540_);
lean_ctor_set(v_reuseFailAlloc_1544_, 3, v___x_1541_);
v___x_1543_ = v_reuseFailAlloc_1544_;
goto v_reusejp_1542_;
}
v_reusejp_1542_:
{
return v___x_1543_;
}
}
}
case 2:
{
lean_object* v_x_1546_; lean_object* v_i_1547_; lean_object* v_y_1548_; lean_object* v_b_1549_; lean_object* v___x_1551_; uint8_t v_isShared_1552_; uint8_t v_isSharedCheck_1569_; 
v_x_1546_ = lean_ctor_get(v_x_1519_, 0);
v_i_1547_ = lean_ctor_get(v_x_1519_, 1);
v_y_1548_ = lean_ctor_get(v_x_1519_, 2);
v_b_1549_ = lean_ctor_get(v_x_1519_, 3);
v_isSharedCheck_1569_ = !lean_is_exclusive(v_x_1519_);
if (v_isSharedCheck_1569_ == 0)
{
v___x_1551_ = v_x_1519_;
v_isShared_1552_ = v_isSharedCheck_1569_;
goto v_resetjp_1550_;
}
else
{
lean_inc(v_b_1549_);
lean_inc(v_y_1548_);
lean_inc(v_i_1547_);
lean_inc(v_x_1546_);
lean_dec(v_x_1519_);
v___x_1551_ = lean_box(0);
v_isShared_1552_ = v_isSharedCheck_1569_;
goto v_resetjp_1550_;
}
v_resetjp_1550_:
{
lean_object* v___x_1553_; lean_object* v___y_1555_; 
lean_inc_ref(v_f_1518_);
v___x_1553_ = lean_apply_1(v_f_1518_, v_x_1546_);
if (!lean_is_scalar(v_y_1548_))
{
lean_object* v_id_1560_; lean_object* v___x_1562_; uint8_t v_isShared_1563_; uint8_t v_isSharedCheck_1568_; 
v_id_1560_ = lean_ctor_get(v_y_1548_, 0);
v_isSharedCheck_1568_ = !lean_is_exclusive(v_y_1548_);
if (v_isSharedCheck_1568_ == 0)
{
v___x_1562_ = v_y_1548_;
v_isShared_1563_ = v_isSharedCheck_1568_;
goto v_resetjp_1561_;
}
else
{
lean_inc(v_id_1560_);
lean_dec(v_y_1548_);
v___x_1562_ = lean_box(0);
v_isShared_1563_ = v_isSharedCheck_1568_;
goto v_resetjp_1561_;
}
v_resetjp_1561_:
{
lean_object* v___x_1564_; lean_object* v___x_1566_; 
lean_inc_ref(v_f_1518_);
v___x_1564_ = lean_apply_1(v_f_1518_, v_id_1560_);
if (v_isShared_1563_ == 0)
{
lean_ctor_set(v___x_1562_, 0, v___x_1564_);
v___x_1566_ = v___x_1562_;
goto v_reusejp_1565_;
}
else
{
lean_object* v_reuseFailAlloc_1567_; 
v_reuseFailAlloc_1567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1567_, 0, v___x_1564_);
v___x_1566_ = v_reuseFailAlloc_1567_;
goto v_reusejp_1565_;
}
v_reusejp_1565_:
{
v___y_1555_ = v___x_1566_;
goto v___jp_1554_;
}
}
}
else
{
v___y_1555_ = v_y_1548_;
goto v___jp_1554_;
}
v___jp_1554_:
{
lean_object* v___x_1556_; lean_object* v___x_1558_; 
v___x_1556_ = l_Lean_IR_MapVars_mapFnBody(v_f_1518_, v_b_1549_);
if (v_isShared_1552_ == 0)
{
lean_ctor_set(v___x_1551_, 3, v___x_1556_);
lean_ctor_set(v___x_1551_, 2, v___y_1555_);
lean_ctor_set(v___x_1551_, 0, v___x_1553_);
v___x_1558_ = v___x_1551_;
goto v_reusejp_1557_;
}
else
{
lean_object* v_reuseFailAlloc_1559_; 
v_reuseFailAlloc_1559_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1559_, 0, v___x_1553_);
lean_ctor_set(v_reuseFailAlloc_1559_, 1, v_i_1547_);
lean_ctor_set(v_reuseFailAlloc_1559_, 2, v___y_1555_);
lean_ctor_set(v_reuseFailAlloc_1559_, 3, v___x_1556_);
v___x_1558_ = v_reuseFailAlloc_1559_;
goto v_reusejp_1557_;
}
v_reusejp_1557_:
{
return v___x_1558_;
}
}
}
}
case 3:
{
lean_object* v_x_1570_; lean_object* v_cidx_1571_; lean_object* v_b_1572_; lean_object* v___x_1574_; uint8_t v_isShared_1575_; uint8_t v_isSharedCheck_1581_; 
v_x_1570_ = lean_ctor_get(v_x_1519_, 0);
v_cidx_1571_ = lean_ctor_get(v_x_1519_, 1);
v_b_1572_ = lean_ctor_get(v_x_1519_, 2);
v_isSharedCheck_1581_ = !lean_is_exclusive(v_x_1519_);
if (v_isSharedCheck_1581_ == 0)
{
v___x_1574_ = v_x_1519_;
v_isShared_1575_ = v_isSharedCheck_1581_;
goto v_resetjp_1573_;
}
else
{
lean_inc(v_b_1572_);
lean_inc(v_cidx_1571_);
lean_inc(v_x_1570_);
lean_dec(v_x_1519_);
v___x_1574_ = lean_box(0);
v_isShared_1575_ = v_isSharedCheck_1581_;
goto v_resetjp_1573_;
}
v_resetjp_1573_:
{
lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1579_; 
lean_inc_ref(v_f_1518_);
v___x_1576_ = lean_apply_1(v_f_1518_, v_x_1570_);
v___x_1577_ = l_Lean_IR_MapVars_mapFnBody(v_f_1518_, v_b_1572_);
if (v_isShared_1575_ == 0)
{
lean_ctor_set(v___x_1574_, 2, v___x_1577_);
lean_ctor_set(v___x_1574_, 0, v___x_1576_);
v___x_1579_ = v___x_1574_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1580_; 
v_reuseFailAlloc_1580_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1580_, 0, v___x_1576_);
lean_ctor_set(v_reuseFailAlloc_1580_, 1, v_cidx_1571_);
lean_ctor_set(v_reuseFailAlloc_1580_, 2, v___x_1577_);
v___x_1579_ = v_reuseFailAlloc_1580_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
return v___x_1579_;
}
}
}
case 4:
{
lean_object* v_x_1582_; lean_object* v_i_1583_; lean_object* v_y_1584_; lean_object* v_b_1585_; lean_object* v___x_1587_; uint8_t v_isShared_1588_; uint8_t v_isSharedCheck_1595_; 
v_x_1582_ = lean_ctor_get(v_x_1519_, 0);
v_i_1583_ = lean_ctor_get(v_x_1519_, 1);
v_y_1584_ = lean_ctor_get(v_x_1519_, 2);
v_b_1585_ = lean_ctor_get(v_x_1519_, 3);
v_isSharedCheck_1595_ = !lean_is_exclusive(v_x_1519_);
if (v_isSharedCheck_1595_ == 0)
{
v___x_1587_ = v_x_1519_;
v_isShared_1588_ = v_isSharedCheck_1595_;
goto v_resetjp_1586_;
}
else
{
lean_inc(v_b_1585_);
lean_inc(v_y_1584_);
lean_inc(v_i_1583_);
lean_inc(v_x_1582_);
lean_dec(v_x_1519_);
v___x_1587_ = lean_box(0);
v_isShared_1588_ = v_isSharedCheck_1595_;
goto v_resetjp_1586_;
}
v_resetjp_1586_:
{
lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1593_; 
lean_inc_ref_n(v_f_1518_, 2);
v___x_1589_ = lean_apply_1(v_f_1518_, v_x_1582_);
v___x_1590_ = lean_apply_1(v_f_1518_, v_y_1584_);
v___x_1591_ = l_Lean_IR_MapVars_mapFnBody(v_f_1518_, v_b_1585_);
if (v_isShared_1588_ == 0)
{
lean_ctor_set(v___x_1587_, 3, v___x_1591_);
lean_ctor_set(v___x_1587_, 2, v___x_1590_);
lean_ctor_set(v___x_1587_, 0, v___x_1589_);
v___x_1593_ = v___x_1587_;
goto v_reusejp_1592_;
}
else
{
lean_object* v_reuseFailAlloc_1594_; 
v_reuseFailAlloc_1594_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1594_, 0, v___x_1589_);
lean_ctor_set(v_reuseFailAlloc_1594_, 1, v_i_1583_);
lean_ctor_set(v_reuseFailAlloc_1594_, 2, v___x_1590_);
lean_ctor_set(v_reuseFailAlloc_1594_, 3, v___x_1591_);
v___x_1593_ = v_reuseFailAlloc_1594_;
goto v_reusejp_1592_;
}
v_reusejp_1592_:
{
return v___x_1593_;
}
}
}
case 5:
{
lean_object* v_x_1596_; lean_object* v_i_1597_; lean_object* v_offset_1598_; lean_object* v_y_1599_; lean_object* v_ty_1600_; lean_object* v_b_1601_; lean_object* v___x_1603_; uint8_t v_isShared_1604_; uint8_t v_isSharedCheck_1611_; 
v_x_1596_ = lean_ctor_get(v_x_1519_, 0);
v_i_1597_ = lean_ctor_get(v_x_1519_, 1);
v_offset_1598_ = lean_ctor_get(v_x_1519_, 2);
v_y_1599_ = lean_ctor_get(v_x_1519_, 3);
v_ty_1600_ = lean_ctor_get(v_x_1519_, 4);
v_b_1601_ = lean_ctor_get(v_x_1519_, 5);
v_isSharedCheck_1611_ = !lean_is_exclusive(v_x_1519_);
if (v_isSharedCheck_1611_ == 0)
{
v___x_1603_ = v_x_1519_;
v_isShared_1604_ = v_isSharedCheck_1611_;
goto v_resetjp_1602_;
}
else
{
lean_inc(v_b_1601_);
lean_inc(v_ty_1600_);
lean_inc(v_y_1599_);
lean_inc(v_offset_1598_);
lean_inc(v_i_1597_);
lean_inc(v_x_1596_);
lean_dec(v_x_1519_);
v___x_1603_ = lean_box(0);
v_isShared_1604_ = v_isSharedCheck_1611_;
goto v_resetjp_1602_;
}
v_resetjp_1602_:
{
lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1609_; 
lean_inc_ref_n(v_f_1518_, 2);
v___x_1605_ = lean_apply_1(v_f_1518_, v_x_1596_);
v___x_1606_ = lean_apply_1(v_f_1518_, v_y_1599_);
v___x_1607_ = l_Lean_IR_MapVars_mapFnBody(v_f_1518_, v_b_1601_);
if (v_isShared_1604_ == 0)
{
lean_ctor_set(v___x_1603_, 5, v___x_1607_);
lean_ctor_set(v___x_1603_, 3, v___x_1606_);
lean_ctor_set(v___x_1603_, 0, v___x_1605_);
v___x_1609_ = v___x_1603_;
goto v_reusejp_1608_;
}
else
{
lean_object* v_reuseFailAlloc_1610_; 
v_reuseFailAlloc_1610_ = lean_alloc_ctor(5, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1610_, 0, v___x_1605_);
lean_ctor_set(v_reuseFailAlloc_1610_, 1, v_i_1597_);
lean_ctor_set(v_reuseFailAlloc_1610_, 2, v_offset_1598_);
lean_ctor_set(v_reuseFailAlloc_1610_, 3, v___x_1606_);
lean_ctor_set(v_reuseFailAlloc_1610_, 4, v_ty_1600_);
lean_ctor_set(v_reuseFailAlloc_1610_, 5, v___x_1607_);
v___x_1609_ = v_reuseFailAlloc_1610_;
goto v_reusejp_1608_;
}
v_reusejp_1608_:
{
return v___x_1609_;
}
}
}
case 6:
{
lean_object* v_x_1612_; lean_object* v_n_1613_; uint8_t v_c_1614_; uint8_t v_persistent_1615_; lean_object* v_b_1616_; lean_object* v___x_1618_; uint8_t v_isShared_1619_; uint8_t v_isSharedCheck_1625_; 
v_x_1612_ = lean_ctor_get(v_x_1519_, 0);
v_n_1613_ = lean_ctor_get(v_x_1519_, 1);
v_c_1614_ = lean_ctor_get_uint8(v_x_1519_, sizeof(void*)*3);
v_persistent_1615_ = lean_ctor_get_uint8(v_x_1519_, sizeof(void*)*3 + 1);
v_b_1616_ = lean_ctor_get(v_x_1519_, 2);
v_isSharedCheck_1625_ = !lean_is_exclusive(v_x_1519_);
if (v_isSharedCheck_1625_ == 0)
{
v___x_1618_ = v_x_1519_;
v_isShared_1619_ = v_isSharedCheck_1625_;
goto v_resetjp_1617_;
}
else
{
lean_inc(v_b_1616_);
lean_inc(v_n_1613_);
lean_inc(v_x_1612_);
lean_dec(v_x_1519_);
v___x_1618_ = lean_box(0);
v_isShared_1619_ = v_isSharedCheck_1625_;
goto v_resetjp_1617_;
}
v_resetjp_1617_:
{
lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1623_; 
lean_inc_ref(v_f_1518_);
v___x_1620_ = lean_apply_1(v_f_1518_, v_x_1612_);
v___x_1621_ = l_Lean_IR_MapVars_mapFnBody(v_f_1518_, v_b_1616_);
if (v_isShared_1619_ == 0)
{
lean_ctor_set(v___x_1618_, 2, v___x_1621_);
lean_ctor_set(v___x_1618_, 0, v___x_1620_);
v___x_1623_ = v___x_1618_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1624_; 
v_reuseFailAlloc_1624_ = lean_alloc_ctor(6, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1624_, 0, v___x_1620_);
lean_ctor_set(v_reuseFailAlloc_1624_, 1, v_n_1613_);
lean_ctor_set(v_reuseFailAlloc_1624_, 2, v___x_1621_);
lean_ctor_set_uint8(v_reuseFailAlloc_1624_, sizeof(void*)*3, v_c_1614_);
lean_ctor_set_uint8(v_reuseFailAlloc_1624_, sizeof(void*)*3 + 1, v_persistent_1615_);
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
lean_object* v_x_1626_; lean_object* v_n_1627_; uint8_t v_c_1628_; uint8_t v_persistent_1629_; lean_object* v_b_1630_; lean_object* v___x_1632_; uint8_t v_isShared_1633_; uint8_t v_isSharedCheck_1639_; 
v_x_1626_ = lean_ctor_get(v_x_1519_, 0);
v_n_1627_ = lean_ctor_get(v_x_1519_, 1);
v_c_1628_ = lean_ctor_get_uint8(v_x_1519_, sizeof(void*)*3);
v_persistent_1629_ = lean_ctor_get_uint8(v_x_1519_, sizeof(void*)*3 + 1);
v_b_1630_ = lean_ctor_get(v_x_1519_, 2);
v_isSharedCheck_1639_ = !lean_is_exclusive(v_x_1519_);
if (v_isSharedCheck_1639_ == 0)
{
v___x_1632_ = v_x_1519_;
v_isShared_1633_ = v_isSharedCheck_1639_;
goto v_resetjp_1631_;
}
else
{
lean_inc(v_b_1630_);
lean_inc(v_n_1627_);
lean_inc(v_x_1626_);
lean_dec(v_x_1519_);
v___x_1632_ = lean_box(0);
v_isShared_1633_ = v_isSharedCheck_1639_;
goto v_resetjp_1631_;
}
v_resetjp_1631_:
{
lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1637_; 
lean_inc_ref(v_f_1518_);
v___x_1634_ = lean_apply_1(v_f_1518_, v_x_1626_);
v___x_1635_ = l_Lean_IR_MapVars_mapFnBody(v_f_1518_, v_b_1630_);
if (v_isShared_1633_ == 0)
{
lean_ctor_set(v___x_1632_, 2, v___x_1635_);
lean_ctor_set(v___x_1632_, 0, v___x_1634_);
v___x_1637_ = v___x_1632_;
goto v_reusejp_1636_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(7, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v___x_1634_);
lean_ctor_set(v_reuseFailAlloc_1638_, 1, v_n_1627_);
lean_ctor_set(v_reuseFailAlloc_1638_, 2, v___x_1635_);
lean_ctor_set_uint8(v_reuseFailAlloc_1638_, sizeof(void*)*3, v_c_1628_);
lean_ctor_set_uint8(v_reuseFailAlloc_1638_, sizeof(void*)*3 + 1, v_persistent_1629_);
v___x_1637_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1636_;
}
v_reusejp_1636_:
{
return v___x_1637_;
}
}
}
case 8:
{
lean_object* v_x_1640_; lean_object* v_b_1641_; lean_object* v___x_1643_; uint8_t v_isShared_1644_; uint8_t v_isSharedCheck_1650_; 
v_x_1640_ = lean_ctor_get(v_x_1519_, 0);
v_b_1641_ = lean_ctor_get(v_x_1519_, 1);
v_isSharedCheck_1650_ = !lean_is_exclusive(v_x_1519_);
if (v_isSharedCheck_1650_ == 0)
{
v___x_1643_ = v_x_1519_;
v_isShared_1644_ = v_isSharedCheck_1650_;
goto v_resetjp_1642_;
}
else
{
lean_inc(v_b_1641_);
lean_inc(v_x_1640_);
lean_dec(v_x_1519_);
v___x_1643_ = lean_box(0);
v_isShared_1644_ = v_isSharedCheck_1650_;
goto v_resetjp_1642_;
}
v_resetjp_1642_:
{
lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1648_; 
lean_inc_ref(v_f_1518_);
v___x_1645_ = lean_apply_1(v_f_1518_, v_x_1640_);
v___x_1646_ = l_Lean_IR_MapVars_mapFnBody(v_f_1518_, v_b_1641_);
if (v_isShared_1644_ == 0)
{
lean_ctor_set(v___x_1643_, 1, v___x_1646_);
lean_ctor_set(v___x_1643_, 0, v___x_1645_);
v___x_1648_ = v___x_1643_;
goto v_reusejp_1647_;
}
else
{
lean_object* v_reuseFailAlloc_1649_; 
v_reuseFailAlloc_1649_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1649_, 0, v___x_1645_);
lean_ctor_set(v_reuseFailAlloc_1649_, 1, v___x_1646_);
v___x_1648_ = v_reuseFailAlloc_1649_;
goto v_reusejp_1647_;
}
v_reusejp_1647_:
{
return v___x_1648_;
}
}
}
case 9:
{
lean_object* v_tid_1651_; lean_object* v_x_1652_; lean_object* v_xType_1653_; lean_object* v_cs_1654_; lean_object* v___x_1656_; uint8_t v_isShared_1657_; uint8_t v_isSharedCheck_1665_; 
v_tid_1651_ = lean_ctor_get(v_x_1519_, 0);
v_x_1652_ = lean_ctor_get(v_x_1519_, 1);
v_xType_1653_ = lean_ctor_get(v_x_1519_, 2);
v_cs_1654_ = lean_ctor_get(v_x_1519_, 3);
v_isSharedCheck_1665_ = !lean_is_exclusive(v_x_1519_);
if (v_isSharedCheck_1665_ == 0)
{
v___x_1656_ = v_x_1519_;
v_isShared_1657_ = v_isSharedCheck_1665_;
goto v_resetjp_1655_;
}
else
{
lean_inc(v_cs_1654_);
lean_inc(v_xType_1653_);
lean_inc(v_x_1652_);
lean_inc(v_tid_1651_);
lean_dec(v_x_1519_);
v___x_1656_ = lean_box(0);
v_isShared_1657_ = v_isSharedCheck_1665_;
goto v_resetjp_1655_;
}
v_resetjp_1655_:
{
lean_object* v___x_1658_; size_t v_sz_1659_; size_t v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1663_; 
lean_inc_ref(v_f_1518_);
v___x_1658_ = lean_apply_1(v_f_1518_, v_x_1652_);
v_sz_1659_ = lean_array_size(v_cs_1654_);
v___x_1660_ = ((size_t)0ULL);
v___x_1661_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapFnBody_spec__0(v_f_1518_, v_sz_1659_, v___x_1660_, v_cs_1654_);
if (v_isShared_1657_ == 0)
{
lean_ctor_set(v___x_1656_, 3, v___x_1661_);
lean_ctor_set(v___x_1656_, 1, v___x_1658_);
v___x_1663_ = v___x_1656_;
goto v_reusejp_1662_;
}
else
{
lean_object* v_reuseFailAlloc_1664_; 
v_reuseFailAlloc_1664_ = lean_alloc_ctor(9, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1664_, 0, v_tid_1651_);
lean_ctor_set(v_reuseFailAlloc_1664_, 1, v___x_1658_);
lean_ctor_set(v_reuseFailAlloc_1664_, 2, v_xType_1653_);
lean_ctor_set(v_reuseFailAlloc_1664_, 3, v___x_1661_);
v___x_1663_ = v_reuseFailAlloc_1664_;
goto v_reusejp_1662_;
}
v_reusejp_1662_:
{
return v___x_1663_;
}
}
}
case 10:
{
lean_object* v_x_1666_; 
v_x_1666_ = lean_ctor_get(v_x_1519_, 0);
lean_inc(v_x_1666_);
if (!lean_is_scalar(v_x_1666_))
{
lean_object* v___x_1668_; uint8_t v_isShared_1669_; uint8_t v_isSharedCheck_1682_; 
v_isSharedCheck_1682_ = !lean_is_exclusive(v_x_1519_);
if (v_isSharedCheck_1682_ == 0)
{
lean_object* v_unused_1683_; 
v_unused_1683_ = lean_ctor_get(v_x_1519_, 0);
lean_dec(v_unused_1683_);
v___x_1668_ = v_x_1519_;
v_isShared_1669_ = v_isSharedCheck_1682_;
goto v_resetjp_1667_;
}
else
{
lean_dec(v_x_1519_);
v___x_1668_ = lean_box(0);
v_isShared_1669_ = v_isSharedCheck_1682_;
goto v_resetjp_1667_;
}
v_resetjp_1667_:
{
lean_object* v_id_1670_; lean_object* v___x_1672_; uint8_t v_isShared_1673_; uint8_t v_isSharedCheck_1681_; 
v_id_1670_ = lean_ctor_get(v_x_1666_, 0);
v_isSharedCheck_1681_ = !lean_is_exclusive(v_x_1666_);
if (v_isSharedCheck_1681_ == 0)
{
v___x_1672_ = v_x_1666_;
v_isShared_1673_ = v_isSharedCheck_1681_;
goto v_resetjp_1671_;
}
else
{
lean_inc(v_id_1670_);
lean_dec(v_x_1666_);
v___x_1672_ = lean_box(0);
v_isShared_1673_ = v_isSharedCheck_1681_;
goto v_resetjp_1671_;
}
v_resetjp_1671_:
{
lean_object* v___x_1674_; lean_object* v___x_1676_; 
v___x_1674_ = lean_apply_1(v_f_1518_, v_id_1670_);
if (v_isShared_1673_ == 0)
{
lean_ctor_set(v___x_1672_, 0, v___x_1674_);
v___x_1676_ = v___x_1672_;
goto v_reusejp_1675_;
}
else
{
lean_object* v_reuseFailAlloc_1680_; 
v_reuseFailAlloc_1680_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1680_, 0, v___x_1674_);
v___x_1676_ = v_reuseFailAlloc_1680_;
goto v_reusejp_1675_;
}
v_reusejp_1675_:
{
lean_object* v___x_1678_; 
if (v_isShared_1669_ == 0)
{
lean_ctor_set(v___x_1668_, 0, v___x_1676_);
v___x_1678_ = v___x_1668_;
goto v_reusejp_1677_;
}
else
{
lean_object* v_reuseFailAlloc_1679_; 
v_reuseFailAlloc_1679_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1679_, 0, v___x_1676_);
v___x_1678_ = v_reuseFailAlloc_1679_;
goto v_reusejp_1677_;
}
v_reusejp_1677_:
{
return v___x_1678_;
}
}
}
}
}
else
{
lean_dec_ref(v_f_1518_);
return v_x_1519_;
}
}
case 11:
{
lean_object* v_j_1684_; lean_object* v_ys_1685_; lean_object* v___x_1687_; uint8_t v_isShared_1688_; uint8_t v_isSharedCheck_1693_; 
v_j_1684_ = lean_ctor_get(v_x_1519_, 0);
v_ys_1685_ = lean_ctor_get(v_x_1519_, 1);
v_isSharedCheck_1693_ = !lean_is_exclusive(v_x_1519_);
if (v_isSharedCheck_1693_ == 0)
{
v___x_1687_ = v_x_1519_;
v_isShared_1688_ = v_isSharedCheck_1693_;
goto v_resetjp_1686_;
}
else
{
lean_inc(v_ys_1685_);
lean_inc(v_j_1684_);
lean_dec(v_x_1519_);
v___x_1687_ = lean_box(0);
v_isShared_1688_ = v_isSharedCheck_1693_;
goto v_resetjp_1686_;
}
v_resetjp_1686_:
{
lean_object* v___x_1689_; lean_object* v___x_1691_; 
v___x_1689_ = l_Lean_IR_MapVars_mapArgs(v_f_1518_, v_ys_1685_);
if (v_isShared_1688_ == 0)
{
lean_ctor_set(v___x_1687_, 1, v___x_1689_);
v___x_1691_ = v___x_1687_;
goto v_reusejp_1690_;
}
else
{
lean_object* v_reuseFailAlloc_1692_; 
v_reuseFailAlloc_1692_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1692_, 0, v_j_1684_);
lean_ctor_set(v_reuseFailAlloc_1692_, 1, v___x_1689_);
v___x_1691_ = v_reuseFailAlloc_1692_;
goto v_reusejp_1690_;
}
v_reusejp_1690_:
{
return v___x_1691_;
}
}
}
case 12:
{
lean_dec_ref(v_f_1518_);
return v_x_1519_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapFnBody_spec__0(lean_object* v_f_1694_, size_t v_sz_1695_, size_t v_i_1696_, lean_object* v_bs_1697_){
_start:
{
uint8_t v___x_1698_; 
v___x_1698_ = lean_usize_dec_lt(v_i_1696_, v_sz_1695_);
if (v___x_1698_ == 0)
{
lean_dec_ref(v_f_1694_);
return v_bs_1697_;
}
else
{
lean_object* v_v_1699_; lean_object* v___x_1700_; lean_object* v_bs_x27_1701_; lean_object* v___y_1703_; 
v_v_1699_ = lean_array_uget(v_bs_1697_, v_i_1696_);
v___x_1700_ = lean_unsigned_to_nat(0u);
v_bs_x27_1701_ = lean_array_uset(v_bs_1697_, v_i_1696_, v___x_1700_);
if (lean_obj_tag(v_v_1699_) == 0)
{
lean_object* v_info_1708_; lean_object* v_b_1709_; lean_object* v___x_1711_; uint8_t v_isShared_1712_; uint8_t v_isSharedCheck_1717_; 
v_info_1708_ = lean_ctor_get(v_v_1699_, 0);
v_b_1709_ = lean_ctor_get(v_v_1699_, 1);
v_isSharedCheck_1717_ = !lean_is_exclusive(v_v_1699_);
if (v_isSharedCheck_1717_ == 0)
{
v___x_1711_ = v_v_1699_;
v_isShared_1712_ = v_isSharedCheck_1717_;
goto v_resetjp_1710_;
}
else
{
lean_inc(v_b_1709_);
lean_inc(v_info_1708_);
lean_dec(v_v_1699_);
v___x_1711_ = lean_box(0);
v_isShared_1712_ = v_isSharedCheck_1717_;
goto v_resetjp_1710_;
}
v_resetjp_1710_:
{
lean_object* v___x_1713_; lean_object* v___x_1715_; 
lean_inc_ref(v_f_1694_);
v___x_1713_ = l_Lean_IR_MapVars_mapFnBody(v_f_1694_, v_b_1709_);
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
v___y_1703_ = v___x_1715_;
goto v___jp_1702_;
}
}
}
else
{
lean_object* v_b_1718_; lean_object* v___x_1720_; uint8_t v_isShared_1721_; uint8_t v_isSharedCheck_1726_; 
v_b_1718_ = lean_ctor_get(v_v_1699_, 0);
v_isSharedCheck_1726_ = !lean_is_exclusive(v_v_1699_);
if (v_isSharedCheck_1726_ == 0)
{
v___x_1720_ = v_v_1699_;
v_isShared_1721_ = v_isSharedCheck_1726_;
goto v_resetjp_1719_;
}
else
{
lean_inc(v_b_1718_);
lean_dec(v_v_1699_);
v___x_1720_ = lean_box(0);
v_isShared_1721_ = v_isSharedCheck_1726_;
goto v_resetjp_1719_;
}
v_resetjp_1719_:
{
lean_object* v___x_1722_; lean_object* v___x_1724_; 
lean_inc_ref(v_f_1694_);
v___x_1722_ = l_Lean_IR_MapVars_mapFnBody(v_f_1694_, v_b_1718_);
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
v___y_1703_ = v___x_1724_;
goto v___jp_1702_;
}
}
}
v___jp_1702_:
{
size_t v___x_1704_; size_t v___x_1705_; lean_object* v___x_1706_; 
v___x_1704_ = ((size_t)1ULL);
v___x_1705_ = lean_usize_add(v_i_1696_, v___x_1704_);
v___x_1706_ = lean_array_uset(v_bs_x27_1701_, v_i_1696_, v___y_1703_);
v_i_1696_ = v___x_1705_;
v_bs_1697_ = v___x_1706_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapFnBody_spec__0___boxed(lean_object* v_f_1727_, lean_object* v_sz_1728_, lean_object* v_i_1729_, lean_object* v_bs_1730_){
_start:
{
size_t v_sz_boxed_1731_; size_t v_i_boxed_1732_; lean_object* v_res_1733_; 
v_sz_boxed_1731_ = lean_unbox_usize(v_sz_1728_);
lean_dec(v_sz_1728_);
v_i_boxed_1732_ = lean_unbox_usize(v_i_1729_);
lean_dec(v_i_1729_);
v_res_1733_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapFnBody_spec__0(v_f_1727_, v_sz_boxed_1731_, v_i_boxed_1732_, v_bs_1730_);
return v_res_1733_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_mapVars(lean_object* v_f_1734_, lean_object* v_b_1735_){
_start:
{
lean_object* v___x_1736_; 
v___x_1736_ = l_Lean_IR_MapVars_mapFnBody(v_f_1734_, v_b_1735_);
return v___x_1736_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_replaceVar___lam__0(lean_object* v_x_1737_, lean_object* v_y_1738_, lean_object* v_z_1739_){
_start:
{
uint8_t v___x_1740_; 
v___x_1740_ = l_Lean_IR_instBEqVarId_beq(v_x_1737_, v_z_1739_);
if (v___x_1740_ == 0)
{
lean_inc(v_z_1739_);
return v_z_1739_;
}
else
{
lean_inc(v_y_1738_);
return v_y_1738_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_replaceVar___lam__0___boxed(lean_object* v_x_1741_, lean_object* v_y_1742_, lean_object* v_z_1743_){
_start:
{
lean_object* v_res_1744_; 
v_res_1744_ = l_Lean_IR_FnBody_replaceVar___lam__0(v_x_1741_, v_y_1742_, v_z_1743_);
lean_dec(v_z_1743_);
lean_dec(v_y_1742_);
lean_dec(v_x_1741_);
return v_res_1744_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_replaceVar(lean_object* v_x_1745_, lean_object* v_y_1746_, lean_object* v_b_1747_){
_start:
{
lean_object* v___f_1748_; lean_object* v___x_1749_; 
v___f_1748_ = lean_alloc_closure((void*)(l_Lean_IR_FnBody_replaceVar___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1748_, 0, v_x_1745_);
lean_closure_set(v___f_1748_, 1, v_y_1746_);
v___x_1749_ = l_Lean_IR_MapVars_mapFnBody(v___f_1748_, v_b_1747_);
return v___x_1749_;
}
}
lean_object* runtime_initialize_Lean_Compiler_IR_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_IR_NormIds(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_IR_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_IR_NormIds(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_IR_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_IR_NormIds(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_IR_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_IR_NormIds(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_IR_NormIds(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_IR_NormIds(builtin);
}
#ifdef __cplusplus
}
#endif
